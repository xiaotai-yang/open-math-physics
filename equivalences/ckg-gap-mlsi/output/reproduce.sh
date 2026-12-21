#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dest="$(mktemp -d)"
printf 'Rebuilding in %s\n' "$dest"
export OPENBLAS_NUM_THREADS=1
for f in ./*.tex; do
    n="$(basename "$f" .tex)"
    if [[ "$n" = "ckgdefs" ]]; then continue; fi
    latexmk -pdf -outdir="$dest" -interaction=nonstopmode -halt-on-error "$f" > "$dest/$n.stdout"
    if grep -E '(^!|Overfull|LaTeX Warning:|Package .* Warning:)' "$dest/$n.log"; then exit 1; fi
    printf 'Built %s.pdf\n' "$n"
done
for f in check_*.py; do
    printf 'Running %s\n' "$f"
    "${PYTHON:-python3}" "$f" | tee "$dest/$f.txt"
done
