"""Print forty Lean equality checks against the published sparse series.

Run from a Git checkout containing the v1.4.0 commit. Read the current
expressions from Kitaev/Stages and the v1.4.0 literals from Git.
"""
from pathlib import Path
import re
import subprocess

BASE = "91b738f452406f1a8356e26ad8c3cd294798b6b8"
ROOT = Path(__file__).resolve().parents[2]
FOLDER = ROOT / "Kitaev" / "Stages"
MODULES = ("WordsBase", "WordsShifted", "WordsLoFeed", "WordsHiFeed",
           "ExpandFixed", "ExpandLinear", "AngleIdentity")
LITERAL = re.compile(
    r"^(?:private )?def (\w+) :=\n((?:  (?:\(join )*\(tip \d+\)+\n)+)", re.M
)
FORMULA = re.compile(
    r"^(?:private )?def (\w+) : Series :=\n  (by_elab return quoteSeries .+)$", re.M
)
IMPORTS = ("QuoteSeries", "AngleData", "RotorBaseData", "RotorShiftedData",
           "RotorLoFeedData", "RotorHiFeedData")
NAMESPACE = "Theory.KitaevStrict.JW.Stages.Rotor.Formula"
lines = [f"import Kitaev.Stages.{name}" for name in IMPORTS]
lines += [
    "", "set_option autoImplicit false", "set_option maxRecDepth 65536",
    "set_option maxHeartbeats 0", "set_option Elab.async false", "",
    f"namespace {NAMESPACE}", "open Words Words.Series", "",
]
seen, terms = set(), 0
for module in MODULES:
    path = f"Kitaev/Stages/{module}.lean"
    old = subprocess.check_output(["git", "show", f"{BASE}:{path}"], cwd=ROOT, text=True)
    new = (FOLDER / f"{module}.lean").read_text(encoding="utf-8")
    literals = LITERAL.findall(old)
    formulas = dict(FORMULA.findall(new))
    assert {n for n, _ in literals} == set(formulas), path
    if module == "AngleIdentity":
        pattern = r"private def block[01]{3} :=\n(?:  .+\n)+"
        blocks = re.findall(pattern, old)
        assert blocks and blocks == re.findall(pattern, new)
        lines.extend(blocks)
    for name, tree in literals:
        assert name not in seen
        seen.add(name)
        terms += tree.count("(tip ")
        lines += [
            f"private def generated_{name} : Series := {formulas[name]}",
            f"private def original_{name} : Series :=\n{tree}",
            f"theorem equal_{name} : generated_{name} = original_{name} := rfl",
            f"#print axioms equal_{name}", "",
        ]
assert (len(seen), terms) == (40, 21181)
lines.append(f"end {NAMESPACE}")
print("\n".join(lines))
