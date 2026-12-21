"""Numerical identity checks for formation-bridges.tex. Requires NumPy and SciPy.

The systems here are intentionally tiny. These checks test identities,
including complex phases and noncommuting terms, not asymptotic estimates.
"""
from math import exp, log
import numpy as np
from numpy.linalg import eigh, norm
from scipy.integrate import solve_ivp
from scipy.linalg import expm, null_space

rng = np.random.default_rng(604303)
h = 0.5


def rand(n, m):
    return rng.normal(size=(n, m)) + 1j * rng.normal(size=(n, m))


def herm(n, a=0.5):
    x = rand(n, n)
    x += x.conj().T
    return a * x / norm(x, 2)


def power(x, s):
    lam, u = eigh(x)
    assert lam[0] > 0
    return (u * lam**s) @ u.conj().T


def err(x, y):
    return norm(x - y) / max(1, norm(x), norm(y))


def check_change_of_variables():
    # The omitted term crosses the edge of the restricted neighborhood.
    k_in, p = herm(4), herm(4, .39)
    p += .05 * np.eye(4)
    k_out = np.kron(np.eye(4), herm(2)) + np.kron(np.eye(2), herm(4))
    k0 = np.kron(k_in, np.eye(2)) + k_out
    k = k0 + np.kron(p, np.eye(2))
    t, weight = np.polynomial.legendre.leggauss(130)
    t *= 6
    weight *= np.exp(-np.cosh(t))
    weight /= weight.sum()

    def ode(x):
        def derivative(u, array):
            q, dq, b = array.reshape(3, 8, 8)
            lam, w = eigh(k_in + u * p)
            dy = lam[:, None] - lam[None, :]
            phi = np.cos(dy[:, :, None] * t) @ weight
            e = np.exp((h - x) * dy) * phi
            g = np.divide(e - 1, dy, out=np.full_like(dy, h - x),
                          where=dy != 0)
            wpw = w.conj().T @ p @ w
            a = np.kron(w @ (g * wpw) @ w.conj().T, np.eye(2))
            da = np.kron(w @ (-e * wpw) @ w.conj().T, np.eye(2))
            defect = k_out @ a - a @ k_out
            return np.stack((a @ q, a @ dq + da @ q,
                             a @ b - b @ a + defect)).ravel()
        y0 = np.zeros((3, 8, 8), complex)
        y0[0] = np.eye(8)
        sol = solve_ivp(derivative, (0., 1.), y0.ravel(),
                        method='DOP853', atol=1e-13, rtol=2e-12)
        assert sol.success
        return sol.y[:, -1].reshape(3, 8, 8)

    q0, *_ = ode(0.)
    qh, *_ = ode(h)
    worst = err(qh.conj().T @ qh, np.eye(8))
    for x in [0., .07, .31, .48, .5]:
        q, dq, b = ode(x)
        worst = max(worst, err(b, k + (dq - q @ k0) @ np.linalg.inv(q)))
    # Independent integration of the transformed full generator.
    def flow(x, y):
        q, _, b = ode(x)
        generator = -k0 - np.linalg.solve(q, b @ q)
        return (generator @ y.reshape(8, 8)).ravel()
    sol = solve_ivp(flow, (0., h), np.eye(8, dtype=complex).ravel(),
                    method='DOP853', atol=4e-12, rtol=4e-11)
    assert sol.success
    recovered = qh @ sol.y[:, -1].reshape(8, 8) @ np.linalg.inv(q0)
    worst = max(worst, err(recovered, expm(-h * k)))
    print('Gauge, unitarity and full propagator, largest residual', worst)
    assert worst < 3e-9


def check_ports():
    worst = 0.
    for _ in range(12):
        # Two end qubits in the middle piece and two exterior qubits.
        # Order D_l, D_r, U_l, U_r for rows and columns of V.
        v = np.kron(expm(herm(4) + 1j * herm(4)),
                    expm(herm(4) + 1j * herm(4)))
        v = v.reshape((2,)*8).transpose(0, 2, 1, 3, 4, 6, 5, 7).reshape(16,16)
        chi = expm(herm(4))
        chi /= np.trace(chi)
        arr = np.kron(power(chi, .5), np.eye(4)) @ v
        mat = arr.reshape(4,4,16).transpose(1,0,2).reshape(4,64)
        x = mat @ mat.conj().T
        shadow = np.kron(chi, np.eye(4)) @ v @ v.conj().T
        worst = max(worst, err(x, np.einsum('abad->bd',
                                              shadow.reshape(4,4,4,4))))
        # Exercise the construction on a close perturbation of a product ensemble.
        w = np.column_stack([np.kron(rand(2,1),rand(2,1)).ravel()
                             for _ in range(64)]) / 15
        sigma = w @ w.conj().T
        sh = power(sigma, .5)
        x = sh @ (np.eye(4) + herm(4,.026)) @ sh
        xh = power(x, .5)
        xi = power(x, -.5)
        f = xi @ sigma @ xi
        cols = xh @ power(f,-.5) @ xi @ w
        e = cols - w
        worst = max(worst, err(cols @ cols.conj().T, x),
                    err(e @ e.conj().T,
                         xh @ np.linalg.matrix_power(np.eye(4)-power(f,.5),2) @ xh))
        assert norm(xi @ e, 2) <= .03
        # HJW change of columns including complex phases.
        m = rand(4,64)
        m = power(m @ m.conj().T, -.5) @ m
        n = xi @ cols
        unit = m.conj().T @ n + null_space(m) @ null_space(n).conj().T
        worst = max(worst, err(xh @ m @ unit, cols),
                    err(unit @ unit.conj().T, np.eye(64)))
    print('Port contraction, relative error and HJW, largest residual', worst)
    assert worst < 5e-10


def check_two_inputs():
    # The reservoirs can correlate the two input pairs arbitrarily on each side.
    # Verify the measured pure-state entropy and the Schatten inequality.
    gamma = .25
    p = 2/(1+gamma)
    for _ in range(5):
        columns = []
        xis = []
        eps = .02
        for i in range(2):
            w = np.column_stack([np.kron(rand(2,1),rand(2,1)).ravel()
                                 for _ in range(8)])
            sigma = w @ w.conj().T
            perturb = np.eye(4)+herm(4,.015)
            v = power(sigma,.5) @ power(perturb,.5) @ power(sigma,-.5) @ w
            columns.append((v,w,v-w))
            xis.append(v @ v.conj().T)
        left, right = rand(5,4), rand(6,4)
        left[:,0] *= 15
        right[:,1] *= 8
        def image(i,j):
            a = np.kron(columns[0][i], columns[1][j])
            return np.einsum('pq,qrh,sr->hps',left,
                             a.reshape(2,2,2,2,64).transpose(0,2,1,3,4)
                              .reshape(4,4,64),right)
        exact = image(0,0)
        z = norm(exact)**2
        parts = [image(i,j) for i in [1,2] for j in [1,2]]
        assert err(exact, sum(parts)) < 1e-12
        for i, part in enumerate(parts):
            k = [0,1,1,2][i]
            assert norm(part)**2/z <= eps**(2*k)*(1+eps)**(2-k)
        s = np.linalg.svd(exact, compute_uv=False)
        normp2 = ((s**p).sum(axis=1)**(2/p)).sum()
        probs = s*s/z
        post = probs / probs.sum(axis=1,keepdims=True)
        entropy = -(probs*np.log(np.maximum(1e-300,post))).sum()
        assert entropy <= log(normp2/z)/gamma + 1e-12
        assert normp2/z <= ((1+eps)**.5+2**(gamma/2)*eps)**4
    print('Two coupled inputs with independent replacements passed')


if __name__ == '__main__':
    check_change_of_variables()
    check_ports()
    check_two_inputs()
