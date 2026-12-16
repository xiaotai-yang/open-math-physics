"""Check the projection cuts and Cayley correction in Appendix N on six qubits.

Numerical tests of identities and signs only. The general estimates need the proof.
"""
from itertools import permutations
import numpy as np
from numpy.linalg import norm, solve

rng = np.random.default_rng(2104)
sites = frozenset(range(6))
eye = np.eye(2**len(sites))
atol = 4e-12


def adj(a):
    return a.conj().T


def close(a, b):
    assert norm(a - b) < atol, norm(a - b)


def order(part):
    return sorted(part) + sorted(sites - part)


def lift(x, part):
    perm = np.argsort(order(part)).tolist()
    raw = np.kron(x, np.eye(2**len(sites - part)))
    return raw.reshape((2,)*12).transpose(perm+[6+i for i in perm]).reshape(64, 64)


def blocks(x, part):
    perm = order(part)
    a = 2**len(part)
    return x.reshape((2,)*12).transpose(perm+[6+i for i in perm]).reshape(a, 64//a, a, 64//a)


def reduced(x, part):
    return np.trace(blocks(x, part), axis1=1, axis2=3)


def vac(part):
    p = np.zeros((2**len(part),)*2)
    p[0, 0] = 1.
    return lift(p, part)


def excite(part):
    return eye - vac(part)


def random(n):
    return rng.normal(size=n)+1j*rng.normal(size=n)


def check(tau, centers, region, row):
    # Build test and local first-failure projections. The gate can overlap only part of the test.
    y = lift(row, region)
    close(vac(region)@y@excite(region), y)
    old = frozenset()
    prod = eye
    proj_sum = 0.
    linear = 0.
    amp = 0.
    budget = 0.
    mean = lambda a: np.trace(tau@a)
    for j in centers:
        core = frozenset(i for i in sites if abs(i-j) <= 2)
        w = frozenset(i for i in sites if abs(i-j) <= 3)
        q = lambda d: vac(d & old)@excite(d & core)
        qw, qd = q(w), q(region)
        proj_sum = proj_sum + qd
        rw = vac(w)
        a = qw@lift(reduced(tau, w), w)@rw
        b = a - adj(a)
        v = solve(eye - b/2, eye + b/2)
        close(adj(v)@v, eye)
        t = norm(b, 2)
        assert t <= 2*np.sqrt(max(0., mean(excite(core)).real)) + atol
        assert norm(v-eye, 2) <= t+atol
        assert norm(v-eye-b, 2) <= t*t/2+atol
        prod = prod@v
        linear += (y@b)[0, 0]
        amp += t
        e, f, s = region-w, w-region, region | w
        re, rf = vac(e), vac(f)
        z = lift(blocks(y, w)[:, 0, :, 0], w)
        close(re@y@re, z@re)
        close((y@b)[0, 0], mean(rw@z@qw))
        close(re@rw@z@qw@re, rf@y@q(s)@re)
        close(rf@y@qd@rf, rf@y@q(s))
        joint = max(0., mean(excite(core)@excite(e)).real)
        budget += mean(excite(e)+excite(f)).real + np.sqrt(joint)
        old = old | core
    close(proj_sum, excite(region))
    assert abs(mean(y)-linear) <= budget+atol
    col = np.trace(adj(prod)@tau@prod@y)
    # A conservative error bound obtained by expanding the product to first order.
    err = 2*amp**2 + 4*amp*np.sqrt(max(0., 1-tau[0, 0].real))
    assert abs(col-mean(y)+linear) <= err+atol
    return abs(col), abs(mean(y))


def main():
    pairs = 0
    largest = 0.
    for centers in permutations([0, 2, 4]):
        for region in (frozenset([0, 1, 4, 5]), frozenset([0, 2, 5]), sites):
            row = np.zeros((2**len(region),)*2, complex)
            row[0, 1:] = random(len(row)-1)
            row /= norm(row)
            raw = random((64, 4))
            raw[0] = 1.
            # All one-site excitations have order h. Multiple excitations have order h².
            power = np.array([min(2, i.bit_count()) for i in range(64)])
            for h in (.05, .01, .002, .0004):
                x = raw * (h**power[:, None])
                tau = x@adj(x)/norm(x)**2
                col, old = check(tau, centers, region, row)
                largest = max(largest, col/h**2)
                pairs += 1
            assert col < old, (centers, region, col, old)
    print(f"Checked {pairs} overlapping tests in all 6 gate orders. Max corrected amplitude / h² = {largest:.5g}.")


if __name__ == "__main__":
    main()
