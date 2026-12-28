"""Build the project, check the main statements and audit the named proofs."""

from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RESULT = re.compile(
    r"'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)


def check_output(expected, output):
    rows = RESULT.findall(output)
    counts = Counter(name for name, _ in rows)
    errors = []
    names = set(expected)
    if len(expected) != len(names) or len(expected) != 3413:
        errors.append("The audit list must contain 3,413 distinct declarations.")
    for name in sorted(names | set(counts)):
        if name not in names:
            errors.append(f"Unexpected declaration {name}")
        elif counts[name] != 1:
            errors.append(f"Expected one report for {name}, found {counts[name]}")
    for name, raw in rows:
        used = {a.strip() for a in raw.split(",") if a.strip()}
        if used - ALLOWED:
            errors.append(f"{name} uses {sorted(used - ALLOWED)}")
    if errors:
        raise ValueError("\n".join(errors[:15]))
    return len(rows)


def main():
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 Scripts/verify.py")
    audit = Path("Scripts/Audit.lean")
    expected = re.findall(r"^#print axioms (\S+)$",
                          (ROOT / audit).read_text(encoding="utf-8"), re.M)
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    lean = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    subprocess.run(lean + ["Scripts/CheckPaper01.lean"], cwd=ROOT, check=True)
    report = subprocess.run(lean + [audit.as_posix()], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8")
    if report.returncode:
        print(report.stdout, file=sys.stderr)
        raise SystemExit(report.returncode)
    count = check_output(expected, report.stdout)
    print(f"Axiom check passed for {count:,} declarations.")


if __name__ == "__main__":
    main()
