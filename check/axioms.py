"""Check the Lean declarations, including the propositions and their definitions.

Run after lake build. The only accepted use of sorryAx is the pinned external
Gerver constant selector, and only in the two comparison modules.
"""
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
BRIDGES = {"BridgeGerver", "BridgeObtuse"}
UPSTREAM = "MovingSofa.GerversSofa.ABφθSpec.existsUnique"
TARGETS = ["MainTheoremStatement", "MonotonicityStatement", "HardestCornerStatement",
           "FullStatement", "mainTheorem", "fullStatement_of_components", "hardestCorner",
           "Bridge.pathOfArm_eq_gerverFormula", "Bridge.fivePhaseSofa_eq_gerverFormula",
           "Bridge.G_eq_gerverFormula",
           "IsMovingSofa.isCompact", "paperConstant_eq_sofaConstant"]
targets = ["AngledSofa." + name for name in TARGETS]

# Keep file and source order for the human-readable report.
declarations = {}
for path in sorted((ROOT / "SofaStatement").glob("*.lean")):
    names = declarations[path.stem] = []
    stack = []
    for line in path.read_text().splitlines():
        if m := re.match(r"namespace\s+(\S+)", line):
            stack.append(m[1])
        elif (m := re.match(r"end\s+(\S+)", line)) and stack and stack[-1] == m[1]:
            stack.pop()
        elif m := re.match(r"(?:theorem|lemma|def|abbrev|structure|instance|axiom|class)\s+([^\s:({\[]+)", line):
            name = m[1]
            names.append(name[7:] if name.startswith("_root_.") else ".".join(stack + [name]))

all_names = [n for names in declarations.values() for n in names]
if set(targets) - set(all_names):
    sys.exit(f"Missing public declarations: {set(targets) - set(all_names)}")

# Traverse the named bridge dependencies too. Reject local placeholders even if
# they occur inside a theorem that already inherits the upstream dependency.
program = """import SofaStatement
/-! Check the origin of every allowed external admission. -/
open Lean
partial def checkOrigins (env : Environment) (nm : Name) (seen : NameSet := {}) :
    Except String NameSet := do
  if seen.contains nm then return seen
  let some ci := env.find? nm | throw s!"missing declaration {nm}"
  let mut visited := seen.insert nm
  for dep in ci.getUsedConstantsAsSet do
    if dep == ``sorryAx && nm != `MovingSofa.GerversSofa.ABφθSpec.existsUnique then
      throw s!"unexpected admission in {nm}"
    if (`AngledSofa).isPrefixOf dep || (`MovingSofa).isPrefixOf dep then
      visited ← checkOrigins env dep visited
  return visited
run_cmd do
  let mut seen : NameSet := {}
  for nm in [""" + ", ".join("`" + name for name in all_names) + """] do
    match checkOrigins (← getEnv) nm seen with
    | .error e => throwError e
    | .ok names => seen := names
"""
program += "".join(f"#print axioms {name}\n" for name in all_names)
env = dict(os.environ, PATH=str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"])
out = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, env=env,
                     input=program, capture_output=True, text=True)
text = out.stdout + out.stderr
if out.returncode:
    sys.exit(text)
found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]|'([^']+)' does not depend on any axioms", text):
    found[m[3] or m[1]] = set() if m[3] else {a.strip() for a in m[2].split(",")}
if missing := set(all_names) - set(found):
    sys.exit(f"No axiom result for {sorted(missing)}")

report = ["PUBLIC TARGETS AND PROOFS", "The assembly theorems take explicit hypotheses.",
          "An axiom check on a proposition checks its definition, not its truth.", ""]
for name in targets:
    report.append(f"{name}: {', '.join(sorted(found[name])) or 'none'}")
report += ["", "Only comparisons with the pinned Gerver constants may inherit sorryAx.",
           f"The external theorem is {UPSTREAM}.", ""]
violations = []
for module, names in declarations.items():
    clean = [n for n in names if found[n] <= STANDARD]
    external = [n for n in names if "sorryAx" in found[n]]
    for n in names:
        allowed = STANDARD | ({"sorryAx"} if module in BRIDGES and n not in targets else set())
        if not found[n] <= allowed:
            violations.append(f"{n} uses {sorted(found[n] - allowed)}")
    report += [f"== {module}.lean: {len(names)} declarations ==",
               f"-- {len(clean)} use only standard axioms or none"]
    report += [f"   {n}" for n in clean]
    if external:
        report.append(f"-- {len(external)} inherit sorryAx from the pinned external constants")
        report += [f"   {n}" for n in external]
    report.append("")
if violations:
    sys.exit("\n".join(violations))
(ROOT / "AXIOMS.txt").write_text("\n".join(report))
print("\n".join(report[:len(targets) + 4]))
print(f"Checked {len(all_names)} declarations in {len(declarations)} modules.")
print(f"{sum('sorryAx' in found[n] for n in all_names)} comparisons inherit the upstream admission.")
