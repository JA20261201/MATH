#!/usr/bin/env python3
"""Replay hash-pinned, self-contained Lean 4.37.1 certificates.

Run: python3 -I -B verify.py
Tools: lean, leanchecker, leanexport and nanoda_bin from the official
Lean 4.37.1 release on PATH. No downloads or Python dependencies.
This verifies only the declared Lean statements, not entire manuscripts.
The controlled manifest must come from the release; this is not a sandbox
for executing arbitrary untrusted Lean programs.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


VERSION = "4.37.1"
ALLOWED_AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
TOOLS = ("lean", "leanchecker", "leanexport", "nanoda_bin")
MODULE_FILE = re.compile(r"[A-Za-z][A-Za-z0-9_]*\.lean\Z")
DECL_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+\Z")
HEX_HASH = re.compile(r"[a-f0-9]{64}\Z")
AXIOM_LINE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
AXIOM_FREE = re.compile(r"^'([^']+)' does not depend on any axioms$")
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|"
    r"ofReduceNat|panic|unreachable|implemented_by|extern|prelude|"
    r"run_tac|run_meta|elab|elab_rules|macro|macro_rules|syntax|set_option)\b"
)


class Failure(Exception):
    pass


def require(ok, message):
    if not ok:
        raise Failure(message)


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, "duplicate JSON key: " + key)
        obj[key] = value
    return obj


def read_manifest(root):
    path = root / "manifest.json"
    require(path.is_file() and not path.is_symlink(), "missing/invalid manifest.json")
    obj = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    require(isinstance(obj, dict) and set(obj) == {"lean_version", "modules"},
            "manifest must contain exactly lean_version and modules")
    require(obj["lean_version"] == VERSION, "wrong manifest Lean version")
    entries = obj["modules"]
    require(isinstance(entries, list) and bool(entries), "empty/invalid module list")
    seen_files, seen_targets = set(), set()
    for entry in entries:
        core = {"file", "sha256", "targets"}
        metadata = {"paper", "source", "tex_sha256", "label"}
        require(isinstance(entry, dict) and core <= set(entry) <= core | metadata,
                "invalid module entry")
        for key in metadata & set(entry):
            require(isinstance(entry[key], str) and bool(entry[key]), "invalid provenance: " + key)
        if "tex_sha256" in entry:
            require(HEX_HASH.fullmatch(entry["tex_sha256"]), "invalid source SHA256")
        name, digest, targets = entry["file"], entry["sha256"], entry["targets"]
        require(isinstance(name, str) and MODULE_FILE.fullmatch(name), "invalid module filename")
        require(name not in seen_files, "duplicate module: " + name)
        seen_files.add(name)
        require(isinstance(digest, str) and HEX_HASH.fullmatch(digest), "invalid SHA256: " + name)
        require(isinstance(targets, list) and bool(targets), "empty targets: " + name)
        for target in targets:
            require(isinstance(target, str) and DECL_NAME.fullmatch(target),
                    "invalid fully qualified target: " + name)
            require(target not in seen_targets, "duplicate target: " + target)
            seen_targets.add(target)
    require({p.name for p in root.glob("*.lean")} == seen_files,
            "flat Lean files differ from manifest")
    return entries


def lean_code(source):
    """Mask nested Lean comments (and escaped strings) while preserving newlines."""
    out = []
    i = 0
    depth = 0
    line = False
    string = False
    while i < len(source):
        c = source[i]
        pair = source[i:i + 2]
        if line:
            out.append("\n" if c == "\n" else " ")
            line = c != "\n"
        elif depth:
            if pair == "/-":
                out.extend("  ")
                depth += 1
                i += 2
                continue
            if pair == "-/":
                out.extend("  ")
                depth -= 1
                i += 2
                continue
            out.append("\n" if c == "\n" else " ")
        elif string:
            if c == "\\" and i + 1 < len(source):
                out.extend((" ", "\n" if source[i + 1] == "\n" else " "))
                i += 2
                continue
            out.append("\n" if c == "\n" else " ")
            if c == '"':
                string = False
        elif pair == "/-":
            out.extend("  ")
            depth = 1
            i += 2
            continue
        elif pair == "--":
            out.extend("  ")
            line = True
            i += 2
            continue
        elif c == '"':
            string = True
            out.append(" ")
        else:
            out.append(c)
        i += 1
    require(depth == 0 and not string, "unterminated comment/string")
    return "".join(out)


def check_source(raw, entry):
    name = entry["file"]
    require(hashlib.sha256(raw).hexdigest() == entry["sha256"], "hash mismatch: " + name)
    text = raw.decode("utf-8")
    code = lean_code(text)
    imports = re.findall(r"(?m)^\s*import\b[^\n]*", code)
    require(len(imports) == 1 and imports[0].split() == ["import", "Std"],
            "only import Std is allowed: " + name)
    require(not FORBIDDEN.search(code), "forbidden proof/command token: " + name)
    require("«" not in code and "»" not in code, "quoted identifiers not allowed: " + name)
    commands = re.findall(r"(?m)^\s*#[^\n]*", code)
    require(all(re.fullmatch(r"\s*#print\s+axioms\s+[A-Za-z_][A-Za-z0-9_'.]*\s*", c)
                for c in commands), "only #print axioms commands allowed: " + name)
    require(len(commands) == len(entry["targets"]), "wrong number of #print axioms commands: " + name)


def tool_paths():
    paths = {}
    for tool in TOOLS:
        path = shutil.which(tool)
        require(path is not None, "missing PATH tool: " + tool)
        paths[tool] = str(Path(path).resolve())
    require(len({Path(p).parent for p in paths.values()}) == 1,
            "Lean tools must come from one release bin directory")
    return paths


def clean_env(work):
    env = os.environ.copy()
    for key in list(env):
        if key.startswith("LEAN_"):
            del env[key]
    env["LEAN_PATH"] = str(work)
    return env


def run_checked(command, work, env, stage, output_file=None):
    if output_file is None:
        proc = subprocess.run(command, cwd=work, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              timeout=600, check=False)
    else:
        with output_file.open("w", encoding="utf-8") as stream:
            proc = subprocess.run(command, cwd=work, env=env, text=True,
                                  stdout=stream, stderr=subprocess.PIPE,
                                  timeout=600, check=False)
    if proc.returncode:
        # Only show tool diagnostics on failure, never treat output as success.
        detail = (proc.stderr or "") + (proc.stdout or "")
        raise Failure(f"{stage}: exit {proc.returncode}\n{detail[-4000:].strip()}")
    return proc


def check_lean_version(tools, work, env):
    output = run_checked([tools["lean"], "--version"], work, env, "Lean version").stdout
    require(re.search(r"\bversion " + re.escape(VERSION) + r"(?=,|\s|\))", output),
            "Lean version is not " + VERSION)


def check_axioms(output, targets):
    parsed = {}
    for line in output.splitlines():
        match = AXIOM_LINE.fullmatch(line.strip())
        if match:
            name, data = match.groups()
            items = [x.strip() for x in data.split(",") if x.strip()]
        else:
            match = AXIOM_FREE.fullmatch(line.strip())
            if not match:
                require(not line.strip(), "unexpected Lean output: " + line[:200])
                continue
            name, items = match.group(1), []
        require(name not in parsed, "duplicate printed axiom result: " + name)
        require(len(items) == len(set(items)), "duplicate printed axiom: " + name)
        require(set(items) <= ALLOWED_AXIOMS, "unpermitted axiom in " + name)
        parsed[name] = items
    require(set(parsed) == set(targets), "printed axiom targets differ from manifest")
    return parsed


def validate_export(path, targets):
    """Read leanexport JSONL names and actual declaration records, not substrings."""
    names = {0: ""}
    declared = {}
    meta = None
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            obj = json.loads(line)
            if "meta" in obj:
                require(meta is None, "duplicate export metadata")
                meta = obj["meta"]
                continue
            if "in" in obj:
                key = obj["in"]
                require(key not in names, "duplicate exported name index")
                node = obj.get("str", obj.get("num"))
                require(isinstance(node, dict) and node["pre"] in names,
                        "invalid exported name")
                part = str(node["str"] if "str" in node else node["i"])
                pre = names[node["pre"]]
                names[key] = pre + "." + part if pre else part
            for kind in ("thm", "def", "opaque", "axiom"):
                if kind in obj:
                    decl = obj[kind]
                    require(decl["name"] in names, "unknown exported declaration name")
                    name = names[decl["name"]]
                    require(name not in declared, "duplicate exported declaration: " + name)
                    declared[name] = kind
                    if kind == "axiom":
                        require(name in ALLOWED_AXIOMS, "unpermitted exported axiom: " + name)
    require(meta is not None and meta.get("lean", {}).get("version") == VERSION,
            "missing/wrong Lean export metadata")
    require(all(declared.get(t) in {"thm", "def", "opaque"} for t in targets),
            "target missing as a checked declaration in Lean export")


def verify_module(root, entry, tools, scratch):
    name, targets = entry["file"], entry["targets"]
    source = root / name
    require(source.is_file() and not source.is_symlink(), "invalid source file: " + name)
    raw = source.read_bytes()
    check_source(raw, entry)
    stem = Path(name).stem
    work = scratch / stem
    work.mkdir()
    (work / name).write_bytes(raw)
    env = clean_env(work)
    proc = run_checked([tools["lean"], "-j2", "-DwarningAsError=true",
                        "-o", stem + ".olean", name], work, env, name + " kernel")
    require(not proc.stderr.strip(), name + ": unexpected Lean stderr")
    check_axioms(proc.stdout, targets)
    run_checked([tools["leanchecker"], "-v", stem], work, env, name + " leanchecker")
    export = work / (stem + ".jsonl")
    run_checked([tools["leanexport"], stem, "--", *targets], work, env,
                name + " leanexport", output_file=export)
    validate_export(export, targets)
    run_checked([tools["leanchecker"], "--from-export", export.name], work, env,
                name + " export kernel")
    config = {
        "export_file_path": export.name,
        "num_threads": 2,
        "nat_extension": True,
        "string_extension": True,
        "permitted_axioms": sorted(ALLOWED_AXIOMS),
        "unpermitted_axiom_hard_error": True,
    }
    (work / "nanoda.json").write_text(json.dumps(config), encoding="utf-8")
    run_checked([tools["nanoda_bin"], "nanoda.json"], work, env, name + " nanoda")
    print(f"PASS {name}: {len(targets)} declarations; "
          "SHA256, Lean, axioms, leanchecker, export, export kernel, nanoda", flush=True)


def negative_fixture(tools, scratch):
    env = clean_env(scratch)
    source = scratch / "FalseTheorem.lean"
    source.write_text("import Std\ntheorem falseClaim : (0 : Nat) = 1 := by decide\n",
                      encoding="utf-8")
    proc = subprocess.run([tools["lean"], "-j2", "-DwarningAsError=true",
                           "-o", "FalseTheorem.olean", source.name],
                          cwd=scratch, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, timeout=120, check=False)
    output = (proc.stdout or "") + (proc.stderr or "")
    require(proc.returncode != 0 and "decide" in output and "false" in output.lower(),
            "negative fixture did not fail for the intended false proposition")
    print("EXPECTED REJECTION: Lean rejected the false theorem", file=sys.stderr)
    return 1


def main():
    require(sys.argv[1:] in ([], ["--negative-fixture"]),
            "usage: python3 -I -B verify.py [--negative-fixture]")
    root = Path(__file__).resolve().parent
    tools = tool_paths()
    with tempfile.TemporaryDirectory(prefix="lean-milestone-") as directory:
        scratch = Path(directory)
        check_lean_version(tools, scratch, clean_env(scratch))
        if sys.argv[1:]:
            return negative_fixture(tools, scratch)
        entries = read_manifest(root)
        print(f"Lean {VERSION}: verification of {len(entries)} pinned modules", flush=True)
        for entry in entries:
            verify_module(root, entry, tools, scratch)
        print("PASS: all declared certificates; manuscript-wide formalization not claimed")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (Failure, OSError, ValueError, KeyError, TypeError,
            subprocess.TimeoutExpired) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        sys.exit(1)
