#!/usr/bin/env bash
# Rebuild all three manuscripts in a separate directory and run the matrix tests.
set -euo pipefail

source_root="$(cd "$(dirname "$0")" && pwd -P)"
dest="${1:-$source_root/rebuild}"
mkdir -p "$dest"
dest="$(cd "$dest" && pwd -P)"
if [[ "$source_root" = "$dest" ]]; then
    printf '%s\n' "Use a separate destination for the rebuilt artifacts." >&2
    exit 2
fi
mkdir -p "$dest/tex" "$dest/checks"
export TZ=UTC
export SOURCE_DATE_EPOCH=1797552000
export FORCE_SOURCE_DATE=1
python_cmd="${PYTHON:-python3}"
if [[ "$python_cmd" == */* && "$python_cmd" != /* ]]; then
    python_cmd="$(cd "$(dirname "$python_cmd")" && pwd -P)/$(basename "$python_cmd")"
fi

compile_manuscript() {
    local directory="$1" source="$2" name="$3" pass
    local run_dir="$dest/tex/$name"
    mkdir -p "$run_dir"
    (
        cd "$directory"
        for pass in 1 2 3; do
            if ! pdflatex -no-shell-escape -file-line-error -interaction=nonstopmode \
                    -halt-on-error -output-directory="$run_dir" "$source.tex" > "$run_dir/pass-$pass.txt"; then
                tail -60 "$run_dir/pass-$pass.txt" >&2
                exit 1
            fi
        done
        if grep -E "undefined references|Citation .* undefined|Reference .* undefined|Label.s. may have changed|multiply defined|Overfull|LaTeX Error" "$run_dir/$source.log"; then
            printf 'Review the TeX log at %s\n' "$run_dir/$source.log" >&2
            exit 1
        fi
        cp "$run_dir/$source.pdf" "$dest/$name.pdf"
        printf 'Built %s.pdf\n' "$name"
    )
}

compile_manuscript "$source_root/width-proof" main gibbs-polylog-width
compile_manuscript "$source_root" quantum-history-obstruction quantum-history-obstruction
compile_manuscript "$source_root" polylog-bands polylog-bands
if [[ "${BRIEF:-0}" == 1 ]]; then
    compile_manuscript "$source_root/width-proof" short gibbs-polylog-width-core
fi
if [[ "${PDF_ONLY:-0}" != 1 ]]; then
    "$python_cmd" -B -c 'import numpy, sys; assert __debug__; print("Python",sys.version.split()[0],"NumPy",numpy.__version__)'
    for test in algebra geometry obstruction response receivers; do
        "$python_cmd" -B "$source_root/check_$test.py" | tee "$dest/checks/$test.txt"
    done
    if [[ "${STRESS:-0}" == 1 ]]; then
        "$python_cmd" -B "$source_root/stress_checks.py" --runs 64 | tee "$dest/checks/sweep.txt"
    fi
fi
printf 'Rebuilt files are in %s\n' "$dest"
