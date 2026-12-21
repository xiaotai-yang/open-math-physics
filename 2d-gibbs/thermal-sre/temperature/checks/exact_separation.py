"""Finite checks of the annulus and Choi identities, and of positive regrouping.

These tests do not establish any asymptotic estimate or certify a cone membership
claim for arbitrary regions.
"""
from itertools import combinations
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from numpy.linalg import norm, eigvalsh
from scipy.linalg import expm
from pressure_strip import density, herm, power, entropy, sub, rand, rel

eye = np.eye(2)
pauli = [np.array([[0., 1], [1, 0]]), np.array([[0., -1j], [1j, 0]]),
         np.diag([1., -1])]
povm = [(eye + s*p)/6 for p in pauli for s in [-1, 1]]


def kron(*args):
    a = args[0]
    for b in args[1:]:
        a = np.kron(a, b)
    return a


def vec_state(x):
    return np.outer(x.ravel(), x.ravel().conj())


def gibbs(h):
    z = expm(-h)
    return z/np.trace(z)


def channel(x):
    r = len(x)//2
    # Order X, X', memory.
    w = power(x, .5).reshape(2, r, 2, r).transpose(0, 2, 1, 3).reshape(4*r, r)
    lam = np.trace(x.reshape(2, r, 2, r), axis1=0, axis2=2)
    return w @ power(lam, -.5)


def emissions():
    worst = 0.
    for _ in range(12):
        x = density(8)
        lam = sub(x, [1, 2])
        v = channel(x)
        v0 = kron(channel(sub(x, [0, 1])), eye)
        err = power(x, .5) - (kron(power(sub(x, [0, 1]), .5), eye)
                              @ kron(eye, power(sub(x, [1]), -.5), eye)
                              @ kron(eye, power(lam, .5)))
        worst = max(worst, norm(v.conj().T @ v - np.eye(4)),
                    norm(v0.conj().T @ v0 - np.eye(4)),
                    abs(norm((v-v0) @ power(lam, .5))-norm(err)))
        initial = vec_state(power(lam, .5))
        joint = kron(v, np.eye(4)) @ initial @ kron(v.conj().T, np.eye(4))
        worst = max(worst, norm(sub(joint, [0, 2, 3, 1, 4, 5])
                                - vec_state(power(x, .5))))
        branches = [lam]
        for step in range(2):
            branches = [sub(kron(m, np.eye(8)) @ v @ y @ v.conj().T, [2, 3])
                        for y in branches for m in povm]
            worst = max(worst, norm(sum(branches)-lam))
        t = power(lam, -.5)
        effects = [(t @ b @ t).T for b in branches]
        worst = max(worst, norm(sum(effects)-np.eye(4)))
        for m, b in zip(effects, branches):
            measured = sub(kron(np.eye(16), m) @ joint, [0, 3])
            actual = sub(v @ b @ v.conj().T, [0, 3])
            rebuilt = sum(kron(9*e-eye, sub(kron(e, eye) @ actual, [1]))
                          for e in povm)
            worst = max(worst, norm(measured-actual), norm(rebuilt-actual))
    assert worst < 1.e-10
    print(f"Stationary emission, records, inversion and HJW residual {worst:.3g}")


def variational():
    worst, lowest, least = 0., np.inf, np.inf
    for i in range(24):
        p = (.25 + i/8)*herm(4)
        h = 4*herm(2)
        theta = gibbs(p + kron(eye, h))
        z = sub(theta, [1])
        competitor = density(4)
        t = kron(eye, power(z, .5) @ power(sub(competitor, [1]), -.5))
        competitor = t @ competitor @ t.conj().T
        deficit = entropy(theta)-entropy(competitor)-np.trace(p@(theta-competitor)).real
        worst = max(worst, norm(sub(competitor, [1])-z),
                    abs(deficit-rel(competitor, theta)))
        lowest = min(lowest, eigvalsh(sub(theta, [0])).min()*2*np.exp(2*norm(p, 2)))
        least = min(least, deficit)
    assert worst < 1.e-9 and lowest >= 1.-1.e-9 and least >= -1.e-9
    print(f"Constrained Gibbs relative entropy residual {worst:.3g}")
    print(f"Smallest eigenvalue divided by the claimed floor {lowest:.6g}")


def input_channel():
    worst = 0.
    for _ in range(10):
        s = power(density(4), .5)
        v = kron(eye, expm(.7*rand(4)/4))
        # Output T, other disk site, reference, then both copies.
        f = rand(2)/3
        psi = (kron(s, f) @ v).ravel()
        mm = sub(vec_state(psi), [0, 1, 2])
        ff = f @ f.conj().T
        z = kron(np.eye(4), power(ff, -.5) @ f)
        chi = kron(s @ s, ff)
        n = z @ v @ v.conj().T @ z.conj().T
        worst = max(worst, norm(mm - power(chi, .5) @ n @ power(chi, .5)))
        def coeff(x, y):
            return sub((kron(s, x) @ v) @ (kron(s, y) @ v).conj().T, [0, 2])
        mat = coeff(eye, eye)
        actual = coeff(f, f)
        worst = max(worst, norm(actual - kron(eye, f) @ mat @ kron(eye, f).conj().T))
        q = sub(mat, [1]).T
        cong = kron(eye, power(q, -.5).T)
        choi = cong @ mat @ cong.conj().T
        worst = max(worst, norm(sub(choi, [1])-eye))
        normalized = coeff(f @ power(q, -.5).T, f @ power(q, -.5).T)
        worst = max(worst, norm(sub(normalized, [1])-ff))
    assert worst < 1.e-9
    print(f"Exterior congruence, Choi transpose and channel normalization residual {worst:.3g}")


def regroup():
    # Hard-core sets of overlapping unions. Verify every multi-affine
    # coefficient after the positive shift in exact rational arithmetic.
    units = range(5)
    supports = [frozenset(v) for j in [1, 2] for v in combinations(units, j)]
    labels = frozenset(range(len(supports)))
    costs = [F(j+1, 10000) for j in labels]
    compatible = [frozenset(i for i in labels if not supports[i] & s) for s in supports]
    @lru_cache(None)
    def collections(items):
        if not items:
            return [frozenset()]
        i = min(items)
        return collections(items-{i}) + [v|{i} for v in collections(items & compatible[i])]
    def product(items):
        result = F(1)
        for i in items:
            result *= costs[i]
        return result
    def available(items):
        ans = labels
        for i in items:
            ans = ans & compatible[i]
        return ans
    sizes = collections(labels)
    shifted = {s: sum((-1)**len(k)*product(k) for k in collections(available(s)))
               for s in sizes}
    for sublist in sizes:
        assert sum(z*product(s-sublist) for s, z in shifted.items()
                   if sublist <= s) == 1
    assert min(shifted.values()) > 0
    print(f"Positive regrouping verified for all {len(sizes)} coefficients")
    print(f"Smallest exclusion polynomial {float(min(shifted.values())):.6f}")


if __name__ == "__main__":
    emissions()
    variational()
    input_channel()
    regroup()
