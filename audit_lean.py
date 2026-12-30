"""Audit the local Lean modules and their locked dependency revisions."""
import json
from pathlib import Path
import re
import subprocess

sources = {
    "Conjectures.Erdos554OddCycleRatios.Defs": "Erdos554OddCycleRatios",
    "Conjectures.Erdos554OddCycleRatios.Five": "Erdos554OddCycleRatios",
    "Pentagon": "Pentagon",
}
names = []
for module, namespace in sources.items():
    source = Path(module.replace(".", "/") + ".lean").read_text()
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", source):
        raise SystemExit(f"disallowed token in {module}")
    for name in re.findall(r"^(?:noncomputable )?(?:def|theorem|lemma) (\S+)", source, re.M):
        names.append(f"{namespace}.{name}")
if len(names) != 54 or "Pentagon.ramsey_five" not in names:
    raise SystemExit("unexpected Lean declaration inventory")

subprocess.run(["lake", "build", "Pentagon"], check=True)
for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    directory = Path(".lake/packages") / pkg["name"]
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory, text=True)
    if rev.strip() != pkg["rev"]:
        raise SystemExit(f"revision mismatch in {directory}")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=directory, check=True)

subprocess.run(["lake", "env", "leanchecker", *sources], check=True)
print("Replayed", *sources, flush=True)
audit = "import Pentagon\nset_option format.width 1000\n" + "".join(f"#print axioms {n}\n" for n in names)
run = subprocess.run(["lake", "env", "lean", "--stdin"], input=audit, text=True,
                     stdout=subprocess.PIPE)
output = run.stdout
print(output, end="")
run.check_returncode()
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in names:
    result = re.search(r"^'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", output, re.M)
    if not result or (result[1] and not set(result[1].split(", ")) <= allowed):
        raise SystemExit(f"unexpected axiom report for {name}")
print(f"Axiom audit passed for {len(names)} declarations")
