"""Check ordinary spin Kraus operators against the analytical formulas. Requires NumPy."""
from math import sqrt
import numpy as np


def transfer(p):
    """Prepare a fresh pair, mix, apply the conditional sign, discard the two flags."""
    s = 1 / sqrt(2)
    # Rows are (emitted site, discarded site), columns (incoming memory, fresh half).
    U = np.array([[1, 0, 0, 0], [0, -s, s, 0], [0, s, s, 0], [0, 0, 0, -1.0]])
    assert np.allclose(U.T @ U, np.eye(4))
    pair = np.zeros((2, 2, 2))
    pair[0, 0, 0] = sqrt(1 - p)
    pair[1, 1, 0], pair[1, 0, 1] = sqrt(p / 2), -sqrt(p / 2)
    phase = np.array([[1, 1], [1, -1.]])
    K = np.einsum("dexl,zlt,et->zedtx", U.reshape(2, 2, 2, 2),
                  pair, phase).reshape(4, 4, 2)
    assert np.allclose(np.einsum("kij,kil->jl", K, K), np.eye(2))
    return np.einsum("kij,klm->iljm", K, K).reshape(2, 2, 2, 2, 2, 2)


def entropy(w):
    assert min(w) > -1e-12
    w = w[w > 0]
    return -np.dot(w, np.log(w))


def block_spectrum(m, p):
    vals = np.sin(np.pi * np.arange(1, m + 1) / (2 * (m + 1))) ** 2 * p
    w = np.ones(1)
    for v in vals:
        w = np.kron(w, [1 - v, v])
    return np.sort(w)


def block_entropy(m, p):
    vals = np.sin(np.pi * np.arange(1, m + 1) / (2 * (m + 1))) ** 2 * p
    return entropy(vals) + entropy(1 - vals)


def determinant_cmi(n, p, nodes, weights):
    """k=n+1. Change variables to z=(n+1)u. Gauss-Legendre up to z=32."""
    s = n + 1
    total = 0.
    for u0 in (0., np.arccosh(2 / p - 1)):
        lo = s * u0
        if lo > 32.:
            continue
        z = (nodes + 1) * (32 - lo) / 2 + lo
        integrand = -np.log1p(-0.25 / np.cosh(z) ** 2) * (p / (2*s)) * np.sinh(z / s)
        total += np.dot(weights, integrand) * (32 - lo) / 2
    return total


def check():
    nodes, weights = np.polynomial.legendre.leggauss(128)
    for p in (0.001, 0.03, 0.5, 0.95, 1.):
        T = transfer(p)
        omega = np.diag([1-p/2, p/2])
        out = omega.copy()
        spectral_error = 0.
        for m in range(1, 10):
            r = 2 ** (m - 1)
            out = np.einsum("axby,dtfuxy->adtbfu", out.reshape(r, 2, r, 2), T)
            out = out.reshape(4*r, 4*r)
            assert np.allclose(np.einsum("aiaj->ij", out.reshape(2*r, 2, 2*r, 2)), omega)
            emission = np.einsum("aibi->ab", out.reshape(2*r, 2, 2*r, 2))
            w = np.linalg.eigvalsh(emission)
            spectral_error = max(spectral_error, np.max(np.abs(w - block_spectrum(m, p))))
            assert abs(entropy(w) - block_entropy(m, p)) < 2e-11
        assert spectral_error < 1e-12
        ratios = []
        for n in (1, 2, 4, 8, 16, 32, 64, 128):
            direct = 2*block_entropy(2*n+1, p) - block_entropy(n, p) - block_entropy(3*n+2, p)
            exact = determinant_cmi(n, p, nodes, weights)
            assert abs(direct - exact) < 2e-12
            ratios.append(exact * 64 * (n+1)**2 / p)
        assert min(ratios) > 1
        print(f"p={p:5g}   max spectrum error {spectral_error:.2e}"
              f"   min CMI/lower bound {min(ratios):.5f}")



def schur_information(n, p, x, nodes, weights):
    """Direct quadrature of the two Schur ratios from the note.

    The squaring substitution resolves the log singularity at the lower edge.
    The c_delta values are computed without subtracting nearly equal numbers.
    """
    a = p/2
    total = 0.
    stop = 32/n
    for negative in [False, True]:
        u0 = np.arccosh((1-a)/a) if negative else 0.
        if u0 >= stop:
            continue
        z = (nodes+1)/2
        u = u0 + (stop-u0)*z*z
        t = 2*a*np.sinh((u+u0)/2)*np.sinh((u-u0)/2)
        if negative:
            c = (t+(1-x))/a
            denom = a*(t+x)
        else:
            c = (t+x)/a
            denom = a*(t+(1-x))
        cprime = t*(1+t)/denom
        diff = x*(1-x)/denom
        s = np.sinh(u)
        b = np.tanh(n*u)
        # Stable log of the ratio. Direct division loses the tail when tanh(n*u) rounds to 1.
        excess = s*diff / (np.cosh(n*u)**2 * (cprime+s*b) * (c*b+s))
        total += weights @ ((stop-u0)*z * a*s * np.log1p(excess))
    return total


def entropy_from_cov(c):
    eigen = np.linalg.eigvalsh(c)
    return entropy(eigen)+entropy(1-eigen)


def endpoint_cmi(n, p, x):
    a = p/2
    off = np.array([sqrt(x*(1-x)/2)]+[-a/2]*(n-1)+[-a/sqrt(2)])
    c = np.diag([1-x, (x+a)/2]+[a]*n)+np.diag(off, 1)+np.diag(off, -1)
    return (entropy_from_cov(c[:-1, :-1])+entropy_from_cov(c[1:, 1:])
            -entropy_from_cov(c[1:-1, 1:-1])-entropy_from_cov(c))


def endpoint_cmi_spins(state, n):
    d = 2**n
    s = state.reshape(2, d, 2, 2, d, 2)
    at = np.einsum("axbayc->xbyc", s).reshape(2*d, 2*d)
    bt = np.einsum("axbcyb->axcy", s).reshape(2*d, 2*d)
    both = np.einsum("axbayb->xy", s)
    return sum(k*entropy(np.linalg.eigvalsh(v))
               for k,v in [(1, at), (1, bt), (-1, both), (-1, state)])


def check_endpoints():
    nodes, weights = np.polynomial.legendre.leggauss(512)
    zeta3 = 1.2020569031595943
    max_spin = max_schur = 0.
    cases = 0
    for p in (0.001, .03, .5, .95, 1.):
        channel = transfer(p)
        for x in (0., p/2, .13, .71, 1.):
            v = np.array([0, sqrt(x), sqrt(1-x), 0])
            out = np.outer(v, v)
            for n in list(range(1, 7))+[12, 32, 74, 128]:
                result = endpoint_cmi(n, p, x)
                exact = schur_information(n, p, x, nodes, weights)
                assert np.isfinite(exact) and np.isfinite(result)
                max_schur = max(max_schur, abs(result-exact))
                if n <= 6:
                    r = 2**n
                    out = np.einsum("axby,dtfuxy->adtbfu", out.reshape(r, 2, r, 2), channel)
                    out = out.reshape(4*r, 4*r)
                    observed = endpoint_cmi_spins(out, n)
                    max_spin = max(max_spin, abs(result-observed))
                assert -1e-11 < result < 7*zeta3*p/(6*n*n)+1e-11
                if x == p/2:
                    assert result >= 7*zeta3*p/(16*(n+1)**2)-1e-11
                cases += 1
        for n in (256, 4096, 65536):
            limit = 7*zeta3/(8 if p == 1. else 16)
            scaled = n**2/p*schur_information(n, p, p/2, nodes, weights)
            assert abs(scaled-limit) < 3/n, (n, p, scaled, limit)
        print(f"p={p:5g}   n^2 I/p at n=65536 {scaled:.7f}   limit {limit:.7f}")
    assert max_spin < 2e-12
    assert max_schur < 2e-11
    print(f"PASS  {cases} endpoint checks, spin error {max_spin:.2e}, Schur error {max_schur:.2e}")


if __name__ == "__main__":
    np.seterr(divide="raise", invalid="raise", over="raise")
    check()
    check_endpoints()
