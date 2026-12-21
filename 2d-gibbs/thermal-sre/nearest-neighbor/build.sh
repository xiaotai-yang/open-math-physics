#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1797811200 TZ=UTC
work="$PWD/tmp/pdfs"
mkdir -p "$work" output/pdf
for pass in 1 2 3; do
    if ! pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode \
        -output-directory="$work" main.tex > "$work/build-$pass.log"; then
        tail -50 "$work/build-$pass.log"
        exit 1
    fi
done
if grep -Ei 'undefined references|Citation .* undefined|Reference .* undefined|multiply defined|Overfull|LaTeX Error|Rerun to get' "$work/main.log" ; then
    exit 1
fi
cp "$work/main.pdf" output/pdf/nearest-neighbor-gibbs.pdf
printf 'Compiled output/pdf/nearest-neighbor-gibbs.pdf\n'
