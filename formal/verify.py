#!/usr/bin/env python3
"""Check axiom sets and reject altered public signatures. Run in formal/."""
from pathlib import Path
import re
import subprocess as sp
import tempfile

names = {"Local616." + s for s in ("toLocal", "minimumPair", "core", "denseCore", "nearCore")}
names.update(("Audit616.finite_dense", "Audit616.finite_near"))
standard = {"propext", "Classical.choice", "Quot.sound"}
source = Path("Audit.lean").read_text(encoding="utf-8")

def run(path):
    return sp.run(["lean", "-DwarningAsError=true", str(path)], text=True,
                  stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)

result = run("Audit.lean")
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(rows) != len(names) or {n for n, _ in rows} != names:
    raise SystemExit("incomplete axiom reports")
if any(set(s.split(", ")) != standard for _, s in rows):
    raise SystemExit("unexpected axioms")
for label, old, new in [
    ("conclusion", "16*t ≤ 3*r", "16*t+1 ≤ 3*r"),
    ("trace", "3*t+2 ≤ 3*", "3*t+1 ≤ 3*"),
    ("deficit", "8550*z", "8551*z"),
    ("scale", "100000*z", "99999*z"),
]:
    if source.count(old) != 1:
        raise SystemExit("ambiguous mutation")
    with tempfile.TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        path.write_text(source.replace(old, new), encoding="utf-8")
        bad = run(path)
        message = bad.stdout.lower()
        if bad.returncode != 1 or "type mismatch" not in message or "unknown" in message:
            print(bad.stdout)
            raise SystemExit(f"unexpected result for {label}")
        print(f"Rejected altered interface: {label}")
