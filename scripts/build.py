"""Build the selected research papers using pdfLaTeX. No external Python packages."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "tex"
PAPERS = ROOT / "papers"
BUILD = ROOT / "build"
SOURCES = {p.stem: p for p in sorted(TEX.glob("*.tex"))}


def build(stem):
    source = SOURCES[stem]
    folder = BUILD / stem
    folder.mkdir(parents=True, exist_ok=True)
    command = [
        "pdflatex", "-no-shell-escape", "-halt-on-error", "-file-line-error",
        "-interaction=nonstopmode", "-output-directory=" + str(folder), source.name,
    ]
    env = dict(os.environ, max_print_line="2000")
    for iteration in range(5):
        proc = subprocess.run(command, cwd=TEX, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, check=False)
        if proc.returncode:
            print(proc.stdout.decode("utf-8", "replace")[-2000:], file=sys.stderr)
            raise RuntimeError("Compilation failed for " + stem)
        log = (folder / (stem + ".log")).read_text(encoding="utf-8", errors="replace")
        if iteration and not re.search(r"Rerun to get|may have changed|undefined references|rerun LaTeX", log):
            break
    notices = [line for line in log.splitlines() if re.search(
        r"Overfull|Missing character|LaTeX Warning|Package (hyperref|fancyhdr) Warning|undefined references", line)]
    if notices:
        raise RuntimeError(stem + "\n" + "\n".join(notices))
    PAPERS.mkdir(exist_ok=True)
    shutil.copyfile(folder / (stem + ".pdf"), PAPERS / (stem + ".pdf"))
    print("Built papers/" + stem + ".pdf", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*", help="Source stems, e.g. affine-inertia. Defaults to all papers.")
    args = parser.parse_args()
    unknown = set(args.names) - set(SOURCES)
    if unknown:
        parser.error("Unknown source. Choose from " + ", ".join(SOURCES))
    if shutil.which("pdflatex") is None:
        parser.error("Install pdfLaTeX and the packages listed in README.md.")
    for name in args.names or SOURCES:
        build(name)


if __name__ == "__main__":
    main()
