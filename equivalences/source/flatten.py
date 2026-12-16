"""Flatten either LaTeX main file, keeping named boundaries for editing."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
CALL = re.compile(r"^\\input\{([a-z0-9-]+)\}[ \t]*$", re.MULTILINE)


def flatten(name, trail=()):
    if name in trail:
        raise ValueError("Recursive input " + name)
    source = (ROOT / (name+".tex")).read_text(encoding="utf-8").rstrip()

    def expand(match):
        child = match.group(1)
        code = flatten(child, trail+(name,))
        return f"% --- {child}.tex ---\n{code}\n% --- end {child}.tex ---"

    return CALL.sub(expand, source)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edition", choices=("tables","full"))
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    output = args.destination.resolve()
    if output.parent == ROOT and output in ROOT.glob("*.tex"):
        parser.error("Choose an output path other than an existing source file.")
    header = ("% Gibbs sampling and thermalization on open cubes\n"
              "% Proposed mathematical arguments for independent review.\n"
              "% Compile using Tectonic or XeLaTeX. All diagrams are embedded.\n")
    output.write_text(header+flatten(args.edition)+"\n", encoding="utf-8")
