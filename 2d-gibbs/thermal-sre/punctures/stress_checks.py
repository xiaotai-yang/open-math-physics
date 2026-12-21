"""Optional independent seeded runs of the small algebraic consistency checks.

This uses the same formulas as the component scripts. It complements, and
cannot replace, a mathematical review. Only NumPy is required.
"""
import argparse
import contextlib
import io
import sys
import numpy as np

import check_algebra as algebra
import check_receivers as receivers
import check_response as response


def algebra_run():
    algebra.check_log_polar_ode()
    algebra.check_square_root_flow()
    algebra.check_weight_matching()
    algebra.check_belt_map()
    algebra.check_modular_rotation()
    algebra.check_receiver_moments()
    algebra.check_positive_expansion()
    algebra.check_random_isometry_moment()
    algebra.check_ordered_product()
    algebra.check_hole_trial()
    algebra.check_core_reweighting()


def response_run():
    response.test_quadratic_projection()
    response.test_postselection_support(4)
    response.test_postselection_support(8)
    response.test_flag_integral()
    response.test_compressed_interior()
    response.test_residual_transfer()
    response.test_local_square_variation()
    response.test_processed_purification()


def receivers_run():
    for dims in [(2,2,2), (2,3,2), (3,2,2)]:
        n = int(np.prod(dims))
        receivers.compare(algebra.density(algebra.invertible(n, .43)), *dims)
        receivers.compare(algebra.density(algebra.random_matrix(n, 2)), *dims)
    receivers.list_increase()


def run(count, seed):
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    np.seterr(divide="raise", invalid="raise", over="raise")
    peak = {}
    completed = 0
    for k in range(count):
        algebra.observed.clear()
        algebra.rng = np.random.default_rng(seed+k)
        log = io.StringIO()
        try:
            with contextlib.redirect_stdout(log):
                algebra_run()
                response_run()
                receivers_run()
            assert len(algebra.observed) == 88
        except Exception:
            print(f"Failure on independent seed {seed+k}",file=sys.stderr)
            print(log.getvalue(),file=sys.stderr)
            raise
        for label,error in algebra.observed.items():
            if label not in peak or error > peak[label][0]:
                peak[label] = (error,seed+k)
        completed += 1
    print(f"PASS  {completed} complete sweeps, {len(peak)} checks each, {completed*len(peak)} checks total")
    print(f"Seeds {seed} through {seed+count-1} inclusive")
    print("Largest observed discrepancies by absolute value")
    for name, (err, k) in sorted(peak.items(), key=lambda p: -p[1][0])[:15]:
        print(f"  {err:11.4e}  seed {k:6d}  {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", type=int, default=32)
    parser.add_argument("--seed", type=int, default=41601)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("Specify at least one run")
    run(args.runs,args.seed)
