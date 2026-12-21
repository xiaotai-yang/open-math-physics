#!/usr/bin/env bash
# Run from the root of the gibbs-temperature folder. All outputs go into one separate folder.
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
export TZ=UTC SOURCE_DATE_EPOCH=1797728400
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python_cmd="${PYTHON:-python3}"
if [[ "$python_cmd" == */* && "$python_cmd" != /* ]]; then
    python_cmd="$(cd "$(dirname "$python_cmd")" && pwd -P)/$(basename "$python_cmd")"
fi
compile_paper() {
    local name="$1" work="$dest/tex/$1" input_dir="$root/tex" out_dir="$dest" pass
    mkdir -p "$work"
    (
        cd "$input_dir"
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
        cp "$work/$name.pdf" "$out_dir/$name.pdf"
        printf 'Built %s.pdf\n' "$name"
    )
}

run_comparison() {
    local test="$1"
    "$python_cmd" -B "$root/checks/$test.py" | tee "$dest/checks/$test.txt"
}

if [[ "${CHECKS_ONLY:-0}" != 1 ]]; then
    for name in cubic-temperature first-openings parallel-belts reduced-temperature paired-markov strip-extension ring-transfer separated-arcs uniform-prefactor local-entropy joint-tests scale-iteration physical-labels temperature-rate compact-test fixed-width additive-width mixed-reserve sparse-transport retained-labels compressing-stars precision-coefficient accelerated-test local-triangular sparse-circuits two-inputs mixed-slots polar-scale thermal-columns biased-logs balanced-columns uniform-accuracy exact-compression deterministic-transfer exact-separation many-regions local-repair inverse-blocks finite-repair qubit-obstruction point-openings thermal-openings thermal-workspace thermal-comparison elementary-reduction linear-reduction cut-to-circuit positive-weights temperature-depth; do
        compile_paper "$name"
    done
    if [[ "${SKIP_GUIDE:-0}" != 1 ]]; then
        "${PDF_PYTHON:-$python_cmd}" -B "$root/assemble.py" "$dest" "$dest/temperature-review.pdf"
    fi
fi
if [[ "${PDF_ONLY:-0}" != 1 ]]; then
    "$python_cmd" -B -c 'import numpy, scipy, sys; assert __debug__; print("Python",sys.version.split()[0],"NumPy",numpy.__version__,"SciPy",scipy.__version__)'
    for test in qubit_obstruction point_openings thermal_openings thermal_comparison cut_columns positive_weights clock_lift pressure_strip seam_comparison ensemble_repair mixed_slots polar_scale exact_separation joint_tests biased_logs deterministic_transfer two_stages local_entropy accelerated_test retained_labels balanced_columns physical_labels compact_test; do
        run_comparison "$test"
    done
fi
printf 'Rebuilt outputs are in %s\n' "$dest"
