"""Check the standalone extension lemmas and finite examples. See extensions/README.md."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "EffectiveBogomolov"
MODULES = [("ExtensionChecks", "BogomolovExtensions", 13),
           ("OneTorusChecks", "OneTorusChecks", 14),
           ("ProjectedChecks", "ProjectedChecks", 11)]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def mathlib_pin(project):
    data = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    return next(p["rev"] for p in data["packages"] if p["name"] == "mathlib")


def run_lean(project):
    if mathlib_pin(project) != mathlib_pin(PROJECT):
        raise RuntimeError("Use the mathlib revision in EffectiveBogomolov/lake-manifest.json")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=project,
                                      encoding="utf-8").strip()
    print(version, flush=True)
    if not re.search(r"\bversion 4\.37\.0[, )]", version):
        raise RuntimeError("Lean 4.37.0 is required")
    total = 0
    for stem, ns, count in MODULES:
        path = ROOT / "extensions" / "lean" / (stem + ".lean")
        src = path.read_text(encoding="utf-8")
        names = re.findall(r"^theorem\s+(\S+)", src, flags=re.MULTILINE)
        if len(names) != count or len(set(names)) != count:
            raise RuntimeError("Unexpected declaration count in " + stem)
        cmd = ["lake", "env", "lean", "-j", "2", "-DwarningAsError=true", str(path)]
        proc = subprocess.run(cmd, cwd=project, encoding="utf-8", stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, errors="replace")
        print(proc.stdout, flush=True, end="")
        proc.check_returncode()
        entries = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$",
                             proc.stdout, flags=re.MULTILINE)
        reports = dict(entries)
        if len(entries) != count or set(reports) != {ns + "." + name for name in names}:
            raise RuntimeError("Missing or duplicate axiom reports in " + stem)
        for name, raw in reports.items():
            extra = {a.strip() for a in raw.split(",") if a.strip()} - AXIOMS
            if extra:
                raise RuntimeError(f"Unexpected axioms for {name}: {sorted(extra)}")
        total += count
    print(f"PASS  {total} Lean declarations. The geometric theorems remain research claims.",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=PROJECT,
                        help="prepared Lake project with the same mathlib pin")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean-only", action="store_true")
    mode.add_argument("--examples-only", action="store_true")
    args = parser.parse_args()
    if not args.examples_only:
        run_lean(args.project.resolve())
    if not args.lean_only:
        for name in ("check_bogomolov_extensions", "check_one_torus", "check_projected_equations"):
            subprocess.run([sys.executable, "-X", "utf8", str(ROOT / "scripts" / (name + ".py"))],
                           cwd=ROOT, check=True)
        print("PASS  Finite identities, numerical models and budget checks.")


if __name__ == "__main__":
    main()
