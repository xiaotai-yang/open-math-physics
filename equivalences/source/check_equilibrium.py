"""Independent numerical checks of the local equilibrium proof.

All Hamiltonians and amplitudes are on three qubits. Rank deficient amplitudes
are included. This tests identities and conventions, not uniformity in size.
"""
from itertools import product
import numpy as np
from numpy.linalg import eigh, eigvalsh, norm

rng = np.random.default_rng(99117)
I = np.eye(8)
pauli = [np.eye(2), np.array([[0, 1], [1, 0]]),
         np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]


def adj(a):
    return a.conj().T


def close(a, b):
    diff = norm(a - b)
    assert diff < 3e-9 * (1 + norm(b)), diff


def psd(a):
    close(a, adj(a))
    assert eigvalsh(a)[0] > -2e-9


def calc(a, f):
    e, u = eigh(a)
    return (u * f(e)) @ adj(u)


def rnd(cols=8):
    return rng.normal(size=(8, cols)) + 1j * rng.normal(size=(8, cols))


def verify(rank, m, eps):
    d = 2**m
    words = []
    for w in product(pauli, repeat=m):
        p = np.eye(1)
        for a in w:
            p = np.kron(p, a)
        words.append(np.kron(p, np.eye(8 // d)))
    y = rnd(rank) @ adj(rnd(rank))
    y /= norm(y)
    sigma = y @ adj(y)
    tau = (sum(p @ sigma @ p for p in words) / d**2 + I / 8) / 2
    q = (1 - eps) * sigma + eps * tau
    r, h = calc(q, np.sqrt), calc(tau, np.sqrt)
    psd(q - eps * tau)
    psd(2 * d**2 * tau - q)
    v = np.linalg.solve(r, np.sqrt(1-eps) * y)
    w = np.linalg.solve(r, np.sqrt(eps) * h)
    close(v @ adj(v) + w @ adj(w), I)

    def compress(a):
        return v @ a @ adj(v) + w @ a @ adj(w)

    mid = rnd()
    D = (mid + adj(mid)) / 9
    logq = calc(q, np.log)
    assert norm(D @ q - q @ D) > 1e-4
    l = D + logq
    orbit = [p @ l @ p for p in words]
    mean = sum(orbit) / d**2
    var = sum((b - mean) @ (b - mean) for b in orbit)
    M = l - mean
    close(var, sum((b-l) @ (b-l) for b in orbit) - d**2 * (M @ M))
    psd(var - M @ M)
    loss = []
    for p in words:
        for obj in [tau, mean, var]:
            close(p @ obj, obj @ p)
        loss.append(norm((l @ p - p @ l) @ r)**2)
        close(r @ compress(p) @ r, (1-eps)*y @ p @ adj(y) + eps*h @ p @ h)
        close(norm(r @ p), 1.)
        assert norm(np.linalg.solve(r, p @ q))**2 <= 2 * d**2 / eps
    cost = np.trace(q @ var).real
    assert cost <= sum(loss) + 1e-9
    t = np.sqrt(sum(loss))
    adjust = M + var / (2*t)
    psd(adjust + t*I/2)
    psd(t*I/2 + var/t - adjust)
    xi = calc(-D + mean - var/(2*t), np.exp)
    xi /= np.trace(xi)
    entropy = np.trace((q-xi) @ (logq - calc(xi, np.log))).real
    close(entropy, np.trace((q-xi) @ adjust))
    assert -2e-9 <= entropy <= 2*t + 2e-9

    # Input frequencies y for -ad_D and output frequencies x for ad_logq.
    E, S = eigh(D)
    X, R = eigh(logq)
    x = X[:, None] - X[None, :]
    A = rnd()
    A /= norm(A)
    A0 = adj(S) @ A @ S
    s = rng.uniform(-1, 1)
    for shift in [-.25, 0., .25]:
        B = A0 * np.exp((shift-1j*s)*(E[None, :]-E[:, None]))
        F = S @ B @ adj(S)
        thetaF = S @ (B * np.exp((E[:, None]-E[None, :])/2)) @ adj(S)
        r1 = F @ r - r @ compress(thetaF)
        r2 = r @ thetaF - compress(F) @ r
        close(r1, np.sqrt(1-eps)*(F @ y - y @ thetaF) @ adj(v) +
              np.sqrt(eps)*(F @ h - h @ thetaF) @ adj(w))
        close(r2, adj(np.sqrt(1-eps)*(adj(thetaF) @ y - y @ adj(F)) @ adj(v) +
                      np.sqrt(eps)*(adj(thetaF) @ h - h @ adj(F)) @ adj(w)))
        u1, u2 = np.zeros_like(A), np.zeros_like(A)
        for i, j in product(range(8), repeat=2):
            freq = E[j] - E[i]
            aij = B[i, j] * np.outer(S[:, i], S[:, j].conj())
            a = adj(R) @ aij @ r @ R
            b = adj(R) @ compress(aij) @ r @ R
            u = x - freq
            stretch = np.exp(u/2)
            left, right = a-stretch*b, stretch*a-b
            u1 += left
            u2 += right
            f, g = 1/(1+stretch), .5/np.cosh(u/4)
            psi = np.divide(u, 2*np.sinh(u/2), out=np.ones_like(u), where=(u != 0))
            close(f, np.where(x >= 0, np.exp(-x/4)*g*np.exp(freq/4),
                              1-np.exp(x/4)*g*np.exp(-freq/4)))
            close(a-b, f*(left+right))
            close(u*(a-f*left), psi*(right-left))
        close(R @ u1 @ adj(R), r1)
        close(R @ u2 @ adj(R), r2)


cases = list(product((1, 3, 8), (1, 2), (.002, .1, .7)))
for case in cases:
    verify(*case)
print(f"Local equilibrium identities passed on {len(cases)} systems and {3*len(cases)} shifted tests.")
