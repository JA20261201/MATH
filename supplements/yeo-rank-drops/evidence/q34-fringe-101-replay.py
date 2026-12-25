"""Replay the three-stage certificate (Node.js required). No external input."""
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
def load(name):
    return json.loads((HERE / name).read_text())

def run(source, receipt, roots=1, expect_closed=False):
    want = load(receipt)
    proc = subprocess.run(["node", str(HERE / source)], capture_output=True, text=True)
    if expect_closed:
        assert proc.returncode == 0, proc.stderr
        got = json.loads(proc.stdout.splitlines()[-1])
    else:
        # This stage intentionally stops at its visit cap, not a proof of closure.
        assert proc.returncode != 0
        m = re.search(r"^Error: (\{.*\})$", proc.stderr, re.M)
        assert m, proc.stderr
        got = json.loads(m.group(1))
    assert got == want, (source, got, want)
    assert not got.get("fail")
    assert got["left"] == len(got["pending"])
    assert got["count"] == got["steps"] + sum(got["hist"])
    assert got["steps"] + roots == got["left"] + sum(got["hist"])
    if expect_closed:
        assert got["left"] == 0
    print(source, "matched", got["count"], "visits,", got["left"], "pending", flush=True)
    return got

def main():
    p = run("q34-fringe-prefix-300000.js", "q34-fringe-prefix-300000.json")
    q = run("q34-fringe-correlated-prefix-450000.js", "q34-fringe-correlated-prefix-450000.json")
    clipped = []
    for box in q["pending"]:
        box = [list(map(int, pair)) for pair in box]
        box[0][1] = min(box[0][1], 1010000000)
        if box[0][0] <= box[0][1]:
            clipped.append([[str(v) for v in pair] for pair in box])
    assert clipped == load("q34-fringe-101-clipped-roots.json")
    source = (HERE / "q34-fringe-101-clipped.js").read_text()
    m = re.search(r"const ROOT_BOXES=(\[.*?\]);", source)
    assert m and json.loads(m.group(1)) == clipped
    # Check source initialization for the full-domain continuation as well.
    source = (HERE / "q34-fringe-correlated-prefix-450000.js").read_text()
    m = re.search(r"let q=(\[.*?\])\.map\(b=>b\.map", source)
    assert m and json.loads(m.group(1)) == p["pending"]
    run("q34-fringe-101-clipped.js", "q34-fringe-101-clipped-result.json", roots=len(clipped), expect_closed=True)
    print("PASS: clipped region 1 <= b1 <= 101/100 exhausted. Wider fringe not claimed.")

if __name__ == "__main__":
    main()
