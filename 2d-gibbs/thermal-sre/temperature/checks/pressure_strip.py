"""Finite checks of the Markov, strip-completion, record and activation identities.

Random matrices are small. No finite test establishes a uniform theorem.
"""
import numpy as np
from numpy.linalg import norm, eigvalsh
from numpy.polynomial.legendre import leggauss
from scipy.linalg import expm

rng = np.random.default_rng(4512026)


def rand(n, m=None):
    d = (n, n if m is None else m)
    return rng.normal(size=d) + 1j * rng.normal(size=d)


def herm(n):
    a = rand(n)
    a = (a + a.conj().T) / 2
    return a / norm(a, 2)


def density(n):
    a = rand(n)
    d = a @ a.conj().T + np.eye(n) * (0.01 * n)
    return d / np.trace(d)


def fc(a, fun):
    vals, u = np.linalg.eigh(a)
    assert vals.min() > 0
    return (u * fun(vals)[None, :]) @ u.conj().T


def power(a, z):
    return fc(a, lambda t: t**z)


def entropy(d):
    v = eigvalsh(d)
    assert v.min() >= -1.e-11
    v = v[v > 1.e-14]
    return -sum(v * np.log(v))


def rel(a, b):
    return -entropy(a) - np.trace(a @ fc(b, np.log)).real


def trdist(a, b):
    return sum(abs(eigvalsh(a-b))) / 2


def sub(d, keep, n=None):
    if n is None:
        n = int(round(np.log2(len(d))))
    dropped = [k for k in range(n) if k not in keep]
    ls = list(keep) + dropped
    a = d.reshape([2] * (2*n)).transpose(ls+[k+n for k in ls])
    r, s = 2**len(keep), 2**len(dropped)
    return np.trace(a.reshape(r, s, r, s), axis1=1, axis2=3)


def cmi(d, a, b, c):
    return (entropy(sub(d, a+b)) + entropy(sub(d, b+c))
            - entropy(sub(d, a+b+c)) - entropy(sub(d, b)))


def paired():
    eye = np.eye(2)
    points, weights = leggauss(240)
    worst = 0.
    peak = 0.
    for _ in range(14):
        x = density(8)
        ab = np.kron(sub(x, [0, 1]), eye)
        bc = np.kron(eye, sub(x, [1, 2]))
        b = np.kron(np.kron(eye, sub(x, [1])), eye)
        gap = cmi(x, [0], [1], [2])
        def f(z):
            return np.trace(power(x, 1-z) @ power(ab, z) @ power(b, -z) @ power(bc, z))
        h = 2.e-6
        worst = max(worst, abs((f(h)-f(-h))/(2*h) + gap))
        total = 0.
        for t, w in zip(points*7, weights*7):
            u = power(x, 0.5+1j*t) @ power(bc, -1j*t)
            v = power(ab, 0.5+1j*t) @ power(b, -0.5-1j*t) @ power(bc, 0.5)
            inner = np.trace(u.conj().T @ v)
            worst = max(worst, abs(inner-f(0.5+1j*t)),
                        abs(norm(v)-1), abs(norm(u)-1))
            total += w * norm(u-v)**2 / np.cosh(np.pi*t)**2
        peak = max(peak, total*np.pi/2/gap)
        root = power(x, .5).ravel()
        phi = np.outer(root, root.conj())
        aa = [0, 3]
        cc = [2, 5]
        left = cmi(phi, aa, [1], cc)
        right = 2*(entropy(sub(phi, aa+[1]))-entropy(sub(phi, [1])))
        worst = max(worst, abs(left-right))
        approx = (power(ab, .5) @ power(b, -.5) @ power(bc, .5)).ravel()
        psi = np.outer(approx, approx.conj())
        worst = max(worst, abs(entropy(sub(psi, aa+[1]))-entropy(sub(psi, [1]))))
    assert peak <= 1+1.e-7 and worst < 5.e-8
    print(f"Markov strip and paired entropy residual {worst:.3g}")
    print(f"Largest integrated right-edge term / derivative {peak:.6f} (upper bound 1)")


def lift():
    worst, mine, ratios = 0., 1., []
    for _ in range(30):
        # J, retained T, missing T, deep interior, in that order.
        sigma = density(16)
        sm = sub(sigma, [0, 1, 2])
        old = sub(sigma, [0, 1])
        d = .99*old + .01*density(4)
        # Explicit Uhlmann extension, matching J and retained T jointly.
        f = power(old, -.5) @ power(power(old, .5) @ d @ power(old, .5), .5) @ power(old, -.5)
        op = np.kron(f, np.eye(2))
        lifted = op @ sm @ op.conj().T
        worst = max(worst, norm(sub(lifted, [0, 1])-d))
        assert trdist(lifted, sm) <= np.sqrt(2*trdist(d, old))+1.e-10
        k = 2*herm(16)
        e = expm(-k)
        logz = np.log(np.trace(e)).real
        tau = e / np.trace(e)
        tm = sub(tau, [0, 1, 2])
        inv = power(tm, -.5)
        def petz(x):
            return power(tau, .5) @ np.kron(inv @ x @ inv, np.eye(2)) @ power(tau, .5)
        recovered = petz(lifted)
        worst = max(worst, norm(petz(tm)-tau), abs(np.trace(recovered)-1))
        lo = entropy(recovered) - np.trace(k @ recovered).real - logz + rel(lifted, tm)
        hi = logz - rel(sm, tm) - entropy(sigma) + np.trace(k @ sigma).real
        mine = min(mine, lo, hi)
        # Near = J and missing T. Far = retained T.
        mat = fc(tm, np.log)
        twirled = np.kron(np.eye(2), np.kron(sub(mat, [1])/4, np.eye(2)))
        cost = (2*trdist(lifted, sm)*norm(mat-twirled, 2)
                + 2*trdist(sub(d, [1]), sub(old, [1]))*norm(mat, 2))
        ratios.append(abs(np.trace((lifted-sm)@mat))/cost)
    assert mine >= -1.e-10 and worst < 2.e-10 and max(ratios) <= 1+1.e-10
    print(f"Uhlmann extension and Petz residual {worst:.3g}")
    print(f"Least slack in opposite relative entropy bounds {mine:.6f}")
    print(f"Largest cap / two-scale estimate ratio {max(ratios):.6f}")


def records():
    worst = 0.
    least = 100.
    for _ in range(10):
        # Three quantum B registers, three F registers, an additional A register.
        # Each record is a classical index. A low-rank state suffices here.
        law = {}
        for y in range(2):
            for h in range(8):
                v = rand(128, 3)
                law[(y,)+tuple((h >> i) & 1 for i in range(3))] = v @ v.conj().T
        z = sum(np.trace(mat).real for mat in law.values())
        law = {k: mat/z for k, mat in law.items()}
        cache = {}
        def H(qregs, flags):
            qregs = tuple(sorted(qregs))
            flags = tuple(sorted(flags))
            key = (qregs, flags)
            if key in cache:
                return cache[key]
            blocks = {}
            for label, mat in law.items():
                j = tuple(label[k] for k in flags)
                block = sub(mat, qregs)
                blocks[j] = blocks.get(j, 0) + block
            cache[key] = sum(entropy(b) for b in blocks.values())
            return cache[key]
        A, F, y, h, allreg = [0, 1, 2, 6], [3, 4, 5], [0], [1, 2, 3], list(range(7))
        mismatch = (H(A+F, y+h) - H(A, y+h))
        info = H(A, y)+H([], y+h)-H(A, y+h)-H([], y)
        cost = 0.
        for i in range(3):
            b, f = [i], [i+3]
            prev = y+h[:i]
            mismatch -= H(b+f, y+h)-H(b, y+h)
            info -= H(b, prev)+H([], prev+[i+1])-H(b, prev+[i+1])-H([], prev)
            cost += (H([r for r in allreg if r != i+3], [j for j in y+h if j != i+1])
                     + H(b+f, y+[i+1]) - H(b, y) - H(allreg, y+h))
        least = min(least, cost - info + mismatch)
        worst = max(worst, abs(H([], []) - 0.))
    assert least >= -1.e-9 and worst < 1.e-10
    print(f"Three separate fields, least slack in the two-record chain rule {least:.6f}")


def trials():
    # Exact positive test from comparing two finite roots. Distinct exterior terms
    # are covered in the proof by the norm estimate for replacing this test.
    ratio = 0.
    for i in range(18):
        k = herm(8)
        p = .7*herm(8)
        w = expm((k-p)/2) @ expm(-k/2)
        z = expm(-k)
        t0 = np.linalg.inv(w) @ np.linalg.inv(w).conj().T
        # S(K) W^{-1} = S(K-P).
        assert norm(expm(-k/2) @ t0 @ expm(-k/2) - expm(-k+p)) < 1.e-11
        for t in (1.e-2, 1.e-3, 1.e-4):
            val = (t*np.trace(expm(-k+p)) + np.trace(expm(-k-t*t0)))/np.trace(z)
            ratio = max(ratio, abs(val-1)/(.5*t*t*norm(t0, 2)**2))
    assert ratio <= 1+1.e-5
    print(f"Positive trial, largest Taylor remainder ratio {ratio:.6f}")


if __name__ == "__main__":
    paired()
    lift()
    records()
    trials()
