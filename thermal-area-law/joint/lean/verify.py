"""Build the library and run its transitive axiom check and kernel replay."""

import argparse
import os
import re
import shutil
import subprocess
from pathlib import Path

from package import BUNDLED_REVISION, PROJECT, source_files


def imported_mathlib(sources):
    pattern = re.compile(rb"^(?:public\s+)?import\s+(Mathlib[.\w]*)", re.M)
    modules = {
        module.decode()
        for name, content in sources.items()
        if name.endswith(".lean")
        for module in pattern.findall(content)
    }
    if not modules:
        raise RuntimeError("No Mathlib modules found")
    return sorted(modules)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true",
                        help="fetch the Mathlib cache for the modules in use before building")
    args = parser.parse_args()
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "3")
    lake = shutil.which("lake")
    if not lake:
        elan = Path.home() / ".elan" / "bin"
        env["PATH"] = os.pathsep.join([str(elan), env.get("PATH", "")])
        lake = shutil.which("lake", path=env["PATH"])
    if not lake:
        parser.error("Lake is missing. Install Elan and the pinned Lean toolchain.")

    def run(*argv):
        print("+ lake", *argv, flush=True)
        subprocess.run([lake, *argv], check=True, cwd=PROJECT, env=env)

    files = source_files()
    print("Validated the local import graph.", flush=True)
    if args.fetch:
        run("exe", "cache", "get", *imported_mathlib(files))
    run("build")
    run("env", "lean", "Audit.lean")
    options = ["--revised"] if BUNDLED_REVISION else []
    run("env", "lean", "--run", "Replay.lean", *options)


if __name__ == "__main__":
    main()
