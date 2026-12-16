#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for f in "$@"; do
  for n in 1 2 3; do
    pdflatex -halt-on-error -file-line-error -interaction=nonstopmode "$f.tex" > "$f.compile" || { tail -n 45 "$f.compile"; exit 1; }
  done
  grep -E 'Warning|Overfull|Underfull|Output written on' "$f.compile" || true
done
