"""Check that the Lean names cited in PAPER_MAP.md exist. Run after `lake build`.

Every backticked token in PAPER_MAP.md that looks like a Lean identifier is looked up in the
environment of `import SofaProof` (which includes SofaStatement, sofa-formal and Mathlib). A
cited name `A.b` passes if it is a namespace or a constant (e.g. of Mathlib), or if some constant of the project's
namespaces (`AngledSofa`, sofa-formal's `Sofa`) has a full name ending with the components `A.b`, as when it is written relative to an opened namespace. Module names
(stems of files under SofaProof/ or SofaStatement/) are also accepted. The names that are
not found are listed; with --strict the script fails if there are any.
"""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
stems = {p.stem for d in ("SofaProof", "SofaStatement") for p in (ROOT / d).rglob("*.lean")}
IDENT = re.compile(r"^[^\W\d][\w.'!?]*$")
cites = {}
for lineno, line in enumerate((ROOT / "PAPER_MAP.md").read_text().splitlines(), 1):
    for tok in re.findall(r"`([^`]+)`", line):
        tok = tok.strip()
        if tok.endswith(".lean") or "/" in tok or tok in stems or not IDENT.match(tok) \
                or tok.startswith("_") or tok.endswith("."):
            continue
        cites.setdefault(tok, []).append(lineno)

program = """import SofaProof
open Lean Elab Command
def toks : Array String := #%s
run_cmd do
  let env ← getEnv
  let want : Std.HashSet Name := toks.foldl (fun s t => s.insert t.toName) {}
  let found : Std.HashSet Name := {}
  let roots : List Name := [`AngledSofa, `Sofa, `SofaSubmission, `MovingSofa]
  let found := env.constants.map₁.fold (init := found) fun found n _ =>
    if !roots.contains n.getRoot then found else
    let cs := n.components
    (List.range cs.length).foldl (init := found) fun found i =>
      let suf := (cs.drop i).foldl Name.append Name.anonymous
      if want.contains suf then found.insert suf else found
  for t in toks do
    let n := t.toName
    unless found.contains n || env.isNamespace n || env.isNamespace (`AngledSofa ++ n) || env.contains n do
      logInfo m!"MISSING {t}"
""" % json.dumps(sorted(cites), ensure_ascii=False)
env = dict(os.environ, PATH=str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"])
out = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, env=env, input=program,
                     capture_output=True, text=True)
text = out.stdout + out.stderr
if out.returncode and "MISSING" not in text:
    sys.exit("lean failed:\n" + text)
missing = sorted(set(re.findall(r"MISSING (\S+)", text)))
print(f"{len(cites)} cited names checked, {len(missing)} not found")
for m in missing:
    print(f"- `{m}` (PAPER_MAP.md lines {', '.join(map(str, cites[m]))})")
if "--strict" in sys.argv and missing:
    sys.exit(1)
