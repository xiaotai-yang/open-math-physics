#!/usr/bin/env bash
# Run from the root of the elementary-depth folder. All outputs go into one separate folder.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd -P)"
dest="${1:-$root/rebuild}"
mkdir -p "$dest"
dest="$(cd "$dest" && pwd -P)"
if [[ "$dest" = "$root" || "$dest" = "$root/output/pdf" || "$dest" = "$root/checks" ]]; then
    printf '%s\n' "Choose another directory for generated outputs." >&2
    exit 2
fi
mkdir -p "$dest/tex" "$dest/checks"
export TZ=UTC SOURCE_DATE_EPOCH=1797609600
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python_cmd="${PYTHON:-python3}"
if [[ "$python_cmd" == */* && "$python_cmd" != /* ]]; then
    python_cmd="$(cd "$(dirname "$python_cmd")" && pwd -P)/$(basename "$python_cmd")"
fi
compile_paper() {
    local name="$1" work="$dest/tex/$1" pass
    mkdir -p "$work"
    (
        cd "$root/output/pdf"
        for pass in 1 2 3; do
            if ! pdflatex -halt-on-error -no-shell-escape -file-line-error -interaction=nonstopmode \
                -output-directory="$work" "$name.tex" >"$work/pass-$pass.txt"; then
                tail -50 "$work/pass-$pass.txt" >&2
                exit 1
            fi
        done
        if grep -Ei 'undefined references|Citation .* undefined|Reference .* undefined|multiply defined|Overfull|LaTeX Error|Rerun to get' "$work/$name.log"; then
            printf 'Review the TeX log at %s\n' "$work/$name.log" >&2
            exit 1
        fi
        cp "$work/$name.pdf" "$dest/$name.pdf"
        printf 'Built %s.pdf\n' "$name"
    )
}

run_comparison() {
    local test="$1"
    shift
    "$python_cmd" -B "$root/checks/$test.py" "$@" | tee "$dest/checks/$test.txt"
}

if [[ "${CHECKS_ONLY:-0}" != 1 ]]; then
    for name in entropy elementary-depth corridor honeycomb stability openings; do
        compile_paper "$name"
    done
fi
if [[ "${PDF_ONLY:-0}" != 1 ]]; then
    "$python_cmd" -B -c 'import numpy, scipy, sys; assert __debug__; print("Python",sys.version.split()[0],"NumPy",numpy.__version__,"SciPy",scipy.__version__)'
    for test in phases thermal ports balance prefix windows fixedscale corridor average loss transpose grid openings majorana stability linegraph mixing records entropy; do
        run_comparison "$test"
    done
    run_comparison ladder
    if [[ "${FAST:-0}" != 1 ]]; then
        run_comparison ladder_exact
        run_comparison sweep --runs 128
    fi
fi
printf 'Rebuilt outputs are in %s\n' "$dest"
