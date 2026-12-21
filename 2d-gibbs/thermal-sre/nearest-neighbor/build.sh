#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
export SOURCE_DATE_EPOCH=1797811200 TZ=UTC
mkdir -p output/pdf
compile_draft() {
    local folder="$1" doc="$2" dest="$3"
    local work="$root/tmp/pdfs/$doc"
    mkdir -p "$work"
    cd "$root/$folder"
    for pass in 1 2 3; do
        if ! pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode \
           -output-directory="$work" "$doc.tex" > "$work/build-$pass.log"; then
            tail -50 "$work/build-$pass.log"
            exit 1
        fi
    done
    if grep -Ei 'undefined references|Citation .* undefined|Reference .* undefined|multiply defined|Overfull|LaTeX Error|Rerun to get' "$work/$doc.log"; then
        exit 1
    fi
    cp "$work/$doc.pdf" "$root/output/pdf/$dest.pdf"
    printf 'Compiled output/pdf/%s.pdf\n' "$dest"
}
compile_draft . main nearest-neighbor-gibbs
compile_draft thermal thermal starting-decomposition
