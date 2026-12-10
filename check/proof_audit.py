"""Audit the proof library SofaProof. Run after lake build.

1. Rejects trust-changing constructs anywhere in SofaProof (new axioms, native_decide,
   implemented_by/extern, unsafe, kernel-check switches).
2. Counts the remaining `sorry`s per file. They are allowed while the work is in progress.
3. If `AngledSofa.fullStatement` exists, checks that its type is exactly
   `AngledSofa.FullStatement` and reports its axioms. The formalization is complete
   when they are only propext, Classical.choice and Quot.sound.

With --final the audit also fails unless the formalization is complete.
"""
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = [
    (r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*axiom\b", "axiom declaration"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"@\[\s*extern\b", "extern"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bdebug\.skipKernelTC\b", "debug.skipKernelTC"),
    (r"\bsorryAx\b", "explicit sorryAx"),
    (r"\badmit\b", "admit (use sorry)"),
]


def strip_comments(text: str) -> str:
    """Remove Lean comments (nested block comments and line comments), keep line breaks."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else "")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


files = sorted([ROOT / "SofaProof.lean", *(ROOT / "SofaProof").rglob("*.lean")])
problems, sorries = [], {}
for path in files:
    code = strip_comments(path.read_text())
    rel = path.relative_to(ROOT)
    for lineno, line in enumerate(code.splitlines(), 1):
        for pattern, what in FORBIDDEN:
            if re.search(pattern, line):
                problems.append(f"{rel}:{lineno}: {what} is not allowed")
    if count := len(re.findall(r"\bsorry\b", code)):
        sorries[str(rel)] = count

report = ["# SofaProof audit", ""]
report.append(f"{sum(sorries.values())} `sorry` in {len(sorries)} of {len(files)} files")
report += [f"- {f}: {c}" for f, c in sorted(sorries.items())]
report.append("")

modules = [".".join(p.relative_to(ROOT).with_suffix("").parts) for p in files]
final_decl = any(re.search(r"\btheorem\s+(?:AngledSofa\.)?fullStatement\b", strip_comments(p.read_text()))
                 for p in files)
complete = False
if final_decl:
    program = "".join(f"import {m}\n" for m in modules) + (
        "example : AngledSofa.FullStatement := AngledSofa.fullStatement\n"
        "#print axioms AngledSofa.fullStatement\n")
    env = dict(os.environ, PATH=str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"])
    out = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, env=env,
                         input=program, capture_output=True, text=True)
    text = out.stdout + out.stderr
    if out.returncode:
        problems.append("AngledSofa.fullStatement does not have type AngledSofa.FullStatement:\n" + text)
    else:
        m = re.search(r"depends on axioms: \[([^\]]*)\]", text)
        axioms = {a.strip() for a in m[1].split(",")} if m else set()
        complete = axioms <= STANDARD
        report.append(f"AngledSofa.fullStatement axioms: {', '.join(sorted(axioms)) or 'none'}")
        report.append("STATUS: COMPLETE (standard axioms only)" if complete
                      else "STATUS: in progress (depends on sorryAx or other axioms)")
else:
    report.append("STATUS: in progress (AngledSofa.fullStatement not declared yet)")

print("\n".join(report))
if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
    with open(summary, "a") as f:
        f.write("\n".join(report) + "\n")
if problems:
    sys.exit("\n".join(["", "FAILED:"] + problems))
if "--final" in sys.argv and not complete:
    sys.exit("FAILED: the formalization is not complete yet")
