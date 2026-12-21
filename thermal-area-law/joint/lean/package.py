"""Create a portable source archive, including the local proof dependencies."""

import argparse
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

PROJECT = Path(__file__).resolve().parent
ROOT = "JointAreaLaws"
SUPPORT = "GibbsSupport"
DISTILL_ENTRY = b"import JointAreaLaws.Distillable\n"
BUNDLED_DISTILLATION = (PROJECT / "JointAreaLaws.lean").read_bytes() == DISTILL_ENTRY
BUNDLED_REVISION = (PROJECT / "ThermalSeparability").is_dir()
IMPORTS = re.compile(
    r"^(?:public\s+)?import\s+((?:Gibbs|JointAreaLaws|ThermalSeparability|RevisedDraft)(?:\.\w+)*)",
    re.M,
)


def source_files(revised=BUNDLED_REVISION, distillation=BUNDLED_DISTILLATION):
    if revised and distillation:
        raise ValueError("Choose one edition for each archive.")
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
    entry, = [p for p in manifest["packages"] if p["name"] == "Gibbs"]
    local = entry["dir"]
    gibbs = (PROJECT / local).resolve()
    thermal = PROJECT if BUNDLED_REVISION else (PROJECT / "../../thermal-separability/lean").resolve()
    if revised and not ((PROJECT / "RevisedDraft.lean").exists() and
                        (thermal / "ThermalSeparability").is_dir()):
        raise ValueError("The revised edition requires the repository's ThermalSeparability sources.")
    paths = {"Gibbs": gibbs, "ThermalSeparability": thermal}
    files = {}
    pending = ["RevisedDraft" if revised else ROOT]
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        src = Path(*module.split(".")).with_suffix(".lean")
        prefix = module.split(".")[0]
        name = Path(SUPPORT) / src if prefix == "Gibbs" else src
        if module == ROOT and distillation:
            content = DISTILL_ENTRY
        else:
            content = (paths.get(prefix, PROJECT) / src).read_bytes()
        files[name.as_posix()] = content
        pending.extend(IMPORTS.findall(content.decode("utf-8")))

    scope = PROJECT / ROOT
    if distillation and not BUNDLED_DISTILLATION:
        scope = scope / "Distill"
    for path in scope.rglob("*.lean"):
        if path.relative_to(PROJECT).as_posix() not in files:
            raise ValueError(f"Unimported module {path}")

    entry["dir"] = SUPPORT
    files["lake-manifest.json"] = (json.dumps(manifest, indent=2) + "\n").encode()
    for name in ["README.md", "lakefile.toml"]:
        content = (PROJECT / name).read_text()
        files[name] = content.replace(local, SUPPORT).encode()
    for name in ["lean-toolchain", "Audit.lean", "Replay.lean", "package.py", "verify.py", ".gitignore"]:
        files[name] = (PROJECT / name).read_bytes()
    for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json",
                 "Gibbs/Reference/LICENSE", "Gibbs/Reference/NOTICE.md"]:
        files[f"{SUPPORT}/{name}"] = (gibbs / name).read_bytes()
    imports = sorted(m for m in seen if m.startswith("Gibbs."))
    files[f"{SUPPORT}/Gibbs.lean"] = "".join(f"import {m}\n" for m in imports).encode()
    if revised and not BUNDLED_REVISION:
        # The supplement consumes this library. Build both inside the extracted
        # directory, avoiding a circular package dependency in the repository.
        config = files["lakefile.toml"].replace(
            b'defaultTargets = ["JointAreaLaws"]', b'defaultTargets = ["RevisedDraft"]')
        files["lakefile.toml"] = config + (
            b'\n[[lean_lib]]\nname = "ThermalSeparability"\n'
            b'\n[[lean_lib]]\nname = "RevisedDraft"\n')
        files["Audit.lean"] = files["Audit.lean"].replace(
            b"import JointAreaLaws\n", b"import RevisedDraft\n", 1)
    if revised:
        if not files["Audit.lean"].startswith(b"import RevisedDraft\n"):
            raise ValueError("The revised audit must import the combined library.")
        if b'defaultTargets = ["RevisedDraft"]' not in files["lakefile.toml"]:
            raise ValueError("The revised library must be the default target.")
    if distillation:
        if not BUNDLED_DISTILLATION:
            files["README.md"] = (PROJECT / "Distillation.md").read_bytes()
            files["Audit.lean"] = files["Audit.lean"].replace(
                b"let checkPaper := true", b"let checkPaper := false", 1)
        if b"let checkPaper := false" not in files["Audit.lean"]:
            raise ValueError("The stand-alone theorem list is missing from the audit.")
    else:
        for name in ["Verification.md", "Distillation.md"]:
            if (PROJECT / name).is_file():
                files[name] = (PROJECT / name).read_bytes()
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revised", action="store_true", default=BUNDLED_REVISION,
                        help="include the later thermal separability theorem and its dependencies")
    parser.add_argument("--distillation", action="store_true", default=BUNDLED_DISTILLATION,
                        help="only the distillation examples and the modules they require")
    args = parser.parse_args()
    revised = args.revised
    name = "joint-area-laws-revised.zip" if revised else "joint-area-laws-lean.zip"
    root = "JointAreaLawsRevised" if revised else ROOT
    if args.distillation:
        name, root = "joint-area-laws-distillation.zip", "ThermalDistillation"
    output = PROJECT / "dist" / name
    files = source_files(revised, args.distillation)
    files["SHA256SUMS"] = "".join(
        f"{hashlib.sha256(files[name]).hexdigest()}  {name}\n"
        for name in sorted(files)
    ).encode()
    output.parent.mkdir(exist_ok=True)
    temp = output.with_suffix(".zip.tmp")
    with ZipFile(temp, "w", compression=ZIP_DEFLATED) as archive:
        for name in sorted(files):
            info = ZipInfo(f"{root}/{name}", date_time=(2026, 1, 1, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, files[name])
    temp.replace(output)
    print(f"Packed {len(files)} files into {output}")


if __name__ == "__main__":
    main()
