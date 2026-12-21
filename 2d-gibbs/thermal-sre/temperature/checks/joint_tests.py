"""Finite tests for the joint corner argument.

Verify the contraction order, positive branches on arbitrary joint witnesses,
and the effect of omitting a correction before a noncommuting suffix.
No finite calculation certifies a uniform comparison or a spatial estimate.
"""
from itertools import combinations, product
import numpy as np
from numpy.linalg import eigvalsh, norm
from scipy.linalg import expm
from pressure_strip import herm, rand, density, sub, power, fc, trdist


def embed(x, sites, n):
    rest = [j for j in range(n) if j not in sites]
    perm = np.argsort(list(sites) + rest)
    y = np.kron(x, np.eye(2**len(rest)))
    return y.reshape([2]*(2*n)).transpose(list(perm)+list(perm+n)).reshape(y.shape)


def gate(scale, size):
    d = 2**size
    a = rand(d)
    return np.eye(d) + scale*a/norm(a, 2)


def matrix_units():
    out = []
    for j in range(4):
        x = np.zeros((4, 4), dtype=complex)
        x.flat[j*5] = 1
        out.append(x)
    for i, j in combinations(range(4), 2):
        for z in [1, 1j]:
            x = np.zeros((4,4), dtype=complex)
            x[i,j], x[j,i] = z, np.conj(z)
            out.append(x)
    return out


def represent(fun):
    b = matrix_units()
    # Diagonal units and the two Hermitian off-diagonal units have
    # Hilbert-Schmidt squared norms one and two, respectively.
    return sum(x*fun(x)/np.trace(x@x) for x in b)


def cut():
    worst = 0.
    for _ in range(16):
        # Outside sites 0,1. Inside sites 2,3. Cut on 1,2. Test on 0.
        o, i, g = [expm(.4*rand(4)) for _ in range(3)]
        u = expm(2j*herm(16))
        l = u.conj().T @ np.kron(o, i) @ embed(g, [1, 2], 4)
        q = sub(np.kron(np.eye(2), i.conj().T @ i)
                @ embed(g @ g.conj().T, [0, 1], 3), [0], 3)
        assert eigvalsh(q).min()>0
        rec = sub((o.conj().T @ o) @ np.kron(np.eye(2), q), [0])
        target = sub(l.conj().T @ l, [0])
        worst = max(worst, norm(rec-target)/norm(target), norm(q-q.conj().T)/norm(q))
    print(f"Right density, cut weight and gluing relative residual {worst:.3g}")
    assert worst < 1.e-11


def network():
    # Ends 0,5. Three independent positive densities on 01,23,45.
    # Reverse processing starts with the most recent gate on 23.
    n = 6
    eps = .021
    seed = np.kron(np.kron(density(4), density(4)), density(4))
    supports = [(0,), (5,), (1, 2), (3, 4), (2, 3)]
    ds = [gate(eps, len(s)) for s in supports]
    embedded = [embed(d, s, n) for d, s in zip(ds, supports)]
    exact = seed
    for d in embedded:
        exact = d @ exact @ d.conj().T
    target = sub(exact, [0, 5])
    normed = power(target, -.5)
    branches = {}

    def visit(test, active, at, fail, acc):
        if at < 0:
            acc[fail] = np.trace(seed @ test)
            return
        d = embedded[at]
        new = active | set(supports[at])
        if active & set(supports[at]):
            visit(d.conj().T @ test @ d, new, at-1, fail, acc)
        else:
            u = (1-eps)**2
            f = d.conj().T @ d-u*np.eye(2**n)
            assert eigvalsh(f).min() >= -1.e-12
            assert eigvalsh(5*eps*d.conj().T@d-f).min()>=-1.e-12
            visit(u*test, active, at-1, fail, acc)
            visit(test @ f, new, at-1, fail|{at}, acc)

    def value(z):
        acc = {}
        visit(embed(z, (0, 5), n), {0, 5}, len(ds)-1, frozenset(), acc)
        return acc

    for fail in value(np.eye(4)):
        branches[fail] = represent(lambda z: value(z)[fail])
    worst = norm(sum(branches.values())-target)
    peak, min_slack = 0., 1.
    for f, x in branches.items():
        assert eigvalsh(x).min()>=-1.e-12
        if len(f) <= 1 and 4 not in f:
            prod = np.kron(sub(x,[0]),sub(x,[1]))/np.trace(x)
            worst = max(worst, norm(prod-x))
    for k in range(1, 4):
        for j in combinations([2, 3, 4], k):
            y = sum((x for f, x in branches.items() if set(j)<=f), np.zeros_like(target))
            rel = normed @ y @ normed
            peak = max(peak, eigvalsh(rel).max()/(5*eps)**k)
            min_slack = min(min_slack, eigvalsh((5*eps)**k * np.eye(4)-rel).min())
    assert peak <= 1+1.e-10 and worst < 1.e-11
    print(f"Reconstruction and unconnected products residual {worst:.3g}")
    print(f"Number of adaptive branches {len(branches)}")
    print(f"Maximum ratio to the all-positive-test failure bound {peak:.6f}")
    print(f"Least eigenvalue slack in the normalized failure inequality {min_slack:.5g}")


def suffix():
    worst = 0.
    maximum = 0.
    for _ in range(15):
        # The middle gate is omitted. The retained suffix can overlap it.
        n = 4
        first = embed(gate(.08, 2), [0, 1], n)
        omit = embed(gate(.001, 2), [1, 2], n)
        suffix = embed(gate(.06, 2), [2, 3], n)
        init = density(16)
        before = suffix @ omit @ first
        after = suffix @ first
        ratio = suffix @ np.linalg.inv(omit) @ np.linalg.inv(suffix)
        worst = max(worst, norm(after-ratio@before))
        x, y = before@init@before.conj().T, after@init@after.conj().T
        q1, q2 = [expm(2*herm(4)) for _ in range(2)]
        for q in (q1, q2, .5*(q1+q2)):
            sq = power(q, .5)
            w = embed(sq, [0, 3], n)
            op_err = norm(w @ (ratio-np.eye(16)) @ np.linalg.inv(w), 2)
            target = sq @ sub(x, [0, 3]) @ sq
            other = sq @ sub(y, [0, 3]) @ sq
            error = 2*trdist(target, other)
            predicted = (2*op_err+op_err**2)*np.trace(target).real
            maximum = max(maximum, error/predicted)
    assert worst < 1.e-10 and maximum < 1.+1.e-10
    print(f"Conjugated deletion residual {worst:.3g}")
    print(f"Largest weighted error divided by estimate {maximum:.6f}")


if __name__ == "__main__":
    cut()
    network()
    suffix()
