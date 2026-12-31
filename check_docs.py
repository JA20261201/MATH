"""Smoke-test the root papers' Markdown conventions, without rendering or network access."""

import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent
# Scan code and math before links. For example, [t^j](FG) is a coefficient.
INLINE = re.compile(r"\\\$|(`+).*?\1|\$([^$]*)\$|\$|\\(?:[()\[\]]|[A-Za-z]+)")
LINK = re.compile(r'\[[^\]]*\]\(([^\s)]+)(?:\s+"[^"]*")?\)')


def check_math(where, body):
    if not body or body != body.strip() or "`" in body or "$" in body:
        raise ValueError(f"{where} malformed math delimiters or padding")
    if re.search(r"\\operatorname\b", body):
        raise ValueError(f"{where} use mathrm in place of operatorname on GitHub")
    depth = 0
    for brace in re.findall(r"(?<!\\)[{}]", body):
        depth += 1 if brace == "{" else -1
        if depth < 0:
            break
    if depth:
        raise ValueError(f"{where} unmatched math braces")


def scan(path, links):
    headings = set()
    fence = None
    count = 0
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        where = f"{path.name}:{number}"
        text = line.strip()
        if fence:
            if text == fence:
                if math_block:
                    check_math(start, "\n".join(body).strip())
                    count += 1
                fence = None
            elif math_block:
                body.append(line)
            continue
        marker = re.match(r"^(`{3,}|~{3,})(.*)$", text)
        if text == "$$":
            raise ValueError(f"{where} use a fenced math block to preserve matrix rows")
        if marker:
            fence = marker[1]
            math_block = marker[2].strip() == "math"
            start, body = where, []
            continue

        for token in INLINE.finditer(line):
            expr = token[2]
            if expr is not None:
                if expr.startswith("`") and expr.endswith("`"):
                    expr = expr[1:-1]
                else:
                    raise ValueError(f"{where} use GitHub backtick-delimited inline math")
                check_math(where, expr)
                count += 1
            elif not token[1] and token[0] != r"\$":
                raise ValueError(f"{where} stray math token {token[0]!r}")

        plain = INLINE.sub("", line)
        # The papers link to plain ATX headings. Use GitHub's lowercase hyphen form.
        heading = re.match(r"^#{1,6}\s+(.+)", plain)
        if heading:
            slug = re.sub(r"[^\w -]", "", heading[1].strip().lower()).replace(" ", "-")
            headings.add(slug)
        for match in LINK.finditer(plain):
            url = urlsplit(match[1].strip("<>"))
            if not url.scheme and not url.netloc:
                target = (path.parent / unquote(url.path)).resolve() if url.path else path
                links.append((where, target, unquote(url.fragment)))
    if fence:
        raise ValueError(f"{start} unclosed block {fence!r}")
    return headings, count


def main():
    links, headings = [], {}
    formulas = 0
    for path in sorted(ROOT.glob("*.md")) + sorted((ROOT / "lean").glob("*.md")):
        if path.name in {"README.md", "README.zh-CN.md", "RESEARCH-ROADMAP.md"} and path.parent == ROOT:
            titles = re.findall(r"^# +.+$", path.read_text(encoding="utf-8"), re.MULTILINE)
            if len(titles) != 1:
                raise ValueError(f"{path.name}: expected exactly one top-level title, found {len(titles)}")
        headings[path], count = scan(path, links)
        formulas += count
    if not headings:
        raise ValueError("No root Markdown files found")
    for where, target, anchor in links:
        if not target.is_relative_to(ROOT) or not target.exists():
            raise ValueError(f"{where} missing or out-of-repository link {target}")
        if anchor and target in headings and anchor not in headings[target]:
            raise ValueError(f"{where} unknown heading {target.name}#{anchor}")
    print(f"OK, {len(headings)} documents, {len(links)} local links, {formulas} formulas")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        raise SystemExit(str(error)) from None
