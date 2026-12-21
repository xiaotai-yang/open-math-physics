"""Arithmetic and periodic boundary tests for the two grids of the Gibbs-width proof.

These are illustrative finite checks. The inequalities and asymptotic argument
are given in the paper. Uses NumPy and the Python standard library.
"""
from fractions import Fraction as Q
import itertools
import numpy as np


def verify_star_partition(side, cells, radius):
    """Exhaust all sites, all cone offsets and all ties for a fixed tiling.

    All comparisons are integer. The physical pitch is side/cells. Each site is
    assigned to the half-open cell and to its lower triangle on a diagonal.
    """
    assert cells % 3 == 0 and side > cells*20*radius
    x, y = np.indices((side, side))
    i, dx = divmod(x*cells, side)
    j, dy = divmod(y*cells, side)
    lower = dy <= dx
    vx = np.stack((i, i+lower, i+1)) % cells
    vy = np.stack((j, j+np.logical_not(lower), j+1)) % cells
    weights = np.stack((side-np.maximum(dx, dy), np.abs(dx-dy), np.minimum(dx, dy)))
    assert (weights.sum(axis=0) == side).all()
    assert (3*weights.max(axis=0) >= side).all()
    assert (weights >= 0).all()
    colors = (vx+vy) % 3
    vertices = vx*cells+vy
    tile = 2*(i*cells+j)+lower
    counts = np.bincount(tile.ravel(), minlength=2*cells*cells)
    assert counts.min() > 0.4*(side/cells)**2
    assert counts.max() < 0.6*(side/cells)**2
    assert np.all(np.sort(colors, axis=0) == np.arange(3)[:, None, None])

    # Label every site by the unique owner of its whole tile in each layer.
    owners = np.stack([np.sum(vertices*(colors == c), axis=0) for c in range(3)])
    for c in range(3):
        v = owners[c]
        assert np.all((v//cells+v%cells) % 3 == c)
        # Every star has exactly six distinct tile indices, including at the seams.
        pairs = np.unique(v*(2*cells*cells)+tile)
        assert len(pairs) == 2*cells*cells
        assert np.all(np.unique(pairs//(2*cells*cells), return_counts=True)[1] == 6)

    # For *every* maximizing barycentric vertex, not just one, its whole
    # 2-radius neighborhood must lie in the same star in the appropriate color.
    checks = 0
    for c in range(3):
        use = np.any((colors == c) & (weights == weights.max(axis=0)), axis=0)
        for px, py in itertools.product(range(-2*radius, 2*radius+1), repeat=2):
            shifted = np.roll(owners[c], (px, py), axis=(0, 1))
            assert not np.any(use & (owners[c] != shifted))
            checks += int(use.sum())
    return checks


def linspaceq(start, end, n):
    return [start+(end-start)*j/(n-1) for j in range(n)]


def verify_sector_geometry(n):
    """Compare aperture spacings as exact fractions in units of the core radius."""
    # Treat core radius r_* as 1 in the formulas. These are finite examples of
    # w << r_*/n << u << m/n. Never instantiate an exponentially large torus.
    w, u = Q(1, 10**7), Q(10**4)
    m = 10**7*u
    lam = Q(1, 10**5)
    product = linspaceq(Q(4,100), Q(8,100), n)
    recovery = linspaceq(Q(20,100), Q(30,100), n)
    angles = sorted([sign*a for a in product+recovery for sign in (-1,1)])
    delta = min(b-a for a,b in zip(angles, angles[1:]))
    assert delta == Q(4,100)/(n-1)
    assert delta*m/16 > 10*u  # distinct mandatory nodes on a first ring
    assert all(abs(a)*m/16 < m/8-10*u for a in angles)
    # Verify closure inside the smallest allowed core, including nested joins.
    product_sums = [Q(1,2)+Q(2,5)*a for a in product]
    recovery_stops = [Q(65,100)-a for a in recovery]
    assert all(t < Q(1,2) for t in recovery_stops)
    assert min(recovery_stops) > Q(1,3)
    assert all(t/(1+a) < Q(1,2) for a,t in zip(product, product_sums))
    assert all(a<b for a,b in zip(product_sums, product_sums[1:]))
    assert all(a>b for a,b in zip(recovery_stops, recovery_stops[1:]))
    assert max(product_sums) < Q(54,100)

    # The half-width bound is piecewise linear, with breakpoints at m/16 for f,
    # n*u-1 for the cap. Check the entire interval by endpoint comparison.
    endpoints = {Q(1,2), Q(1), m/16, m/8, m/6, m}
    if Q(1,2) < n*u-1 < m:
        endpoints.add(n*u-1)
    ratios = []
    for t in endpoints:
        f = min(t, m/16)
        guard = 6*lam*(w+min(u,(1+t)/n))
        ratios.append(delta*f/guard)
        # Account for the graph slope when turning a neighborhood into a band.
        assert delta*f > 10*guard
        assert (Q(12,100)-max(product))*f > 10*guard
        assert (min(recovery)-Q(12,100))*f > 10*guard
        assert (Q(36,100)-max(recovery))*f > 10*guard
        assert max(recovery)*f+2*guard < Q(36,100)*t
        assert min(product)*f > 10*guard
    return float(min(ratios))


def verify_vacancy():
    # At a common tip v, put r = ||x-v||_infty and suppose r >= w/2.
    # Each guard has radius <= 6 lambda (w+r) <= 18 lambda r.
    # Segments vary in slope by at most e. Test the resulting deterministic bounds.
    lam, e = Q(1, 10**5), Q(1, 10**3)
    transverse = 18*lam+e*(1+18*lam)
    assert transverse < Q(1,10)
    # Distinct orthogonal bands cannot meet at an occupied point. A point in
    # both would have |x_i-v_i| <= transverse*r for both i.
    # Diagonal failure centers, even after rounding and a radius 2w enlargement,
    # have both component distances at least (gap-2w)/(gap+2w) times r.
    gap_to_width = 100
    assert Q(gap_to_width-2, gap_to_width+2) > transverse
    # One unwarped guard and its spare margins fit in every retained annulus.
    assert 12*lam < Q(1,100)
    return float(transverse)


def verify_counts():
    """Track powers of (E,s), s = ceil(log E), with exact lexicographic order."""
    def times(*terms):
        return tuple(sum(x) for x in zip(*terms))

    def div(term, denominator):
        return tuple(x-y for x, y in zip(term, denominator))

    # Use a lower bound for D_0*A_0 in the asymptotic comparisons.
    e = (1, 0)
    s = (0, 1)
    trial_cost = (2, 0)
    u = times(trial_cost, s, s, s)
    U = s
    n = times(e, s)
    core = times(e, s, s, s)
    pitch = times(core, s, u)
    rings = div(pitch, u)
    marks = div(e, s)
    checks = {
        "diagonal trial span over u": div(times(trial_cost, s, s), u),
        "list count per disk divided by E^6": div(times(rings, rings), (6, 0)),
        "number of exhausted lists allowed over n": div(e, n),
        "n U/r_*": div(times(n, U), core),
        "m U/u^2": div(times(pitch, U), times(u, u)),
        "core perimeter divided by first contraction exponent": div(core, rings),
        "mark count divided by second contour count": div(marks, n),
        "u divided by flat-part spacing": div(times(u, n), pitch),
        "first contour count divided by E^2": div(rings, times(e, e)),
        "E^4 multiplied by s, divided by exp(10s)": div((4, 1), (10, 0)),
        "E divided by product exponent": div(e, n),
        "E divided by recovery exponent": div(e, times(n, s)),
        "direct-case width divided by E^(2+D_0*A_0)": div(times(s, pitch), times(trial_cost, e, e)),
    }
    assert all(x < (0, 0) for x in checks.values())
    print("Lexicographic powers (E,s), where E=log(L/error), s=ceil(log E)")
    for item, value in checks.items():
        print(f"  {str(value):>10}  {item}")


def verify_uniform_counts():
    """Check the slack in Appendix J after the stated constant choices.

    Powers in s-bound use the conservative Delta <= s^(1/100). Powers in
    E-bound use log(q)<=E, log-dim(a)<=E^2, p>=E^110 and v<=E^(-240).
    This only tests the bookkeeping after the analytical estimates.
    """
    small = Q(1, 100)
    s_bound = {
        "seam clearance / core approach room": 2*small-1,
        "diameter of the longer detector / core approach room": 2*small-1,
        "lost levels / available later levels": -Q(9,10)-1,
        "cost of a core / first product exponent": 3*small-1,
        "required global exponent / last product exponent": 2*small-1,
        "nominal time floor / minimum fine cutoff": Q(9,10)-(1-small),
    }
    assert all(k<0 for k in s_bound.values())
    print("Uniform extension, upper powers of s in vanishing ratios")
    for label,exponent in s_bound.items():
        print(f"  {str(exponent):>8}  {label}")
    # The quantity 1+log(G/v) is bounded by E^2 under the uniform hypotheses.
    dprime = max(Q(2-110,2), -90*110, -Q(240,4)+1)
    near = 2+dprime/2
    far = 4*(5-Q(200,6))
    assert max(near,far) <= -10
    print(f"Upper E-powers for the two detector errors {near}, {far}")
    # The extra suppressed exponential term has exponent E^10.
    assert 10>2+3*small


def verify_blocking():
    # Exhaust the one-coordinate statement used in the range-one blocking.
    trials = 0
    for radius in range(1, 14):
        for side in range(4*radius,15*radius+1):
            n = side//radius
            sizes = [side//n+(i<side%n) for i in range(n)]
            assert radius <= min(sizes) and max(sizes)<=2*radius
            owners = np.repeat(np.arange(n),sizes)
            for delta in range(1,radius+1):
                gap = np.abs(owners-np.roll(owners,delta))
                assert (np.minimum(gap,n-gap)<=1).all()
                trials += side
    print(f"Periodic range-one blocking passed {trials:,} coordinate tests")


def check():
    total = 0
    for side, cells, r in [(123,6,1), (144,6,1), (185,9,1), (243,6,2),
                           (256,6,2), (311,15,1), (365,6,3), (384,9,2)]:
        total += verify_star_partition(side, cells, r)
    print(f"Triangular stars passed {total:,} site/owner/cone checks on eight tori")
    for n in [2, 3, 11, 33, 97, 257]:
        print(f"{n:4d} contours per side, minimal separation over guard radius {verify_sector_geometry(n):.3f}")
    print(f"Maximum tested transverse fraction at a common tip {verify_vacancy():.7f}")
    verify_counts()
    verify_uniform_counts()
    verify_blocking()
    print("PASS  periodic tilings, sector clearances, microscopic apertures and exponent comparisons")


if __name__ == "__main__":
    check()
