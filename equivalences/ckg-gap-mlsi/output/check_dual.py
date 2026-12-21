"""Numerical checks of the second-equilibrium equation.

All frequencies are integrated analytically. The stationary point solver
need not find the global minimum. Thus the tests check identities and
inequalities at the outputs, without certifying the first parameter.
"""
from itertools import product
import numpy as np
from numpy.linalg import norm, eigh, eigvalsh
from scipy.optimize import minimize
from scipy.special import ndtr
from check_sector import kron, I, P, vec, dag


def log_mat(a):
    w, u = eigh(a)
    return (u * np.log(np.maximum(w, 1.e-300))) @ dag(u)


def sqrt_mat(a):
    w, u = eigh(a)
    return (u * np.sqrt(np.maximum(w, 0.))) @ dag(u)


def ant(A):
    eye = np.eye(A.shape[0])
    return (np.kron(A, eye) + np.kron(eye, A.T)) / 2


def system(n, strength, rng):
    d = 2**n
    words = [kron(a) for a in product([I, *P], repeat=n)]
    seeds = [kron([p if k == i else I for k in range(n)])
             for i in range(n) for p in P]
    D = sum(c * w for c, w in zip(rng.normal(size=d*d-1), words[1:]))
    D *= strength/norm(D, 2)
    e, u = eigh(D)
    w = np.exp(-e)
    rho = np.diag(w/sum(w))
    # Shifted Metropolis Gram matrix in the physical representation.
    x = e[:, None] - e[None, :]
    v, b = x[:, :, None, None], x[None, None, :, :]
    h = (v+b)/2
    gram = np.exp(-(v-b)**2/8)*(ndtr(-h-.5)+np.exp(-h)*ndtr(h-.5))
    cols = [dag(u) @ w @ u for w in seeds]
    term = sum(A[:, :, None, None] * A.conj()[None, None, :, :] for A in cols)
    G = (term*gram*np.exp(h/2)).transpose(0, 2, 1, 3).reshape(d*d, d*d)
    Q = (term.conj()*gram).transpose(1, 3, 0, 2).reshape(d*d, d*d)
    m = vec(rho.diagonal()[:, None]**.25 * rho.diagonal()[None, :]**.25)
    assert norm(G - Q*m[:, None]/m[None, :]) < 1.e-10
    assert norm(G-dag(G)) < 1.e-10
    return np.asarray(words)/np.sqrt(d), rho, G


def B(G, Y):
    y, u = eigh(Y)
    R = (G @ vec(Y)).reshape(Y.shape)
    return u @ (2*(dag(u)@R@u)/(y[:, None]+y[None, :])) @ dag(u)


def test(n, strength, rng):
    basis, rho, G = system(n, strength, rng)
    d = 2**n
    psi = sqrt_mat(rho)
    lr = log_mat(rho)
    Br = B(G, psi)
    K = ant(Br) - G
    g = eigvalsh(K)[1]
    def objective(z):
        Y = np.tensordot(z/norm(z), basis, axes=1)
        a = Y@Y
        H = log_mat(a) - lr
        D = np.trace(a@H).real
        E = np.vdot(vec(Y), K@vec(Y)).real
        t = (E+g)/D
        deriv = (K - t*ant(H)+g*np.eye(d*d))@vec(Y)
        return t, (2/((norm(z)*D)))*(basis.reshape(d*d,d*d).conj()@deriv).real
    def coords(a):
        return (basis.reshape(d*d,d*d).conj() @ vec(a)).real
    best = None
    for k in range(5):
        j = rng.normal(size=(d,d)) + 1j*rng.normal(size=(d,d))
        Y = j@dag(j)
        for loop in range(3):
            opt = minimize(objective, coords(Y/norm(Y)), jac=True, method="BFGS",
                           options={"gtol": 1.e-11, "maxiter": 1200})
            Z = np.tensordot(opt.x/norm(opt.x), basis, axes=1)
            Y = sqrt_mat(Z@Z)
        t, res = objective(coords(Y))
        if best is None or t < best[0]:
            best = t, Y, norm(res)
    t, Y, gradient = best
    a = Y@Y
    H = log_mat(a)-lr
    Ba = B(G, Y)
    Ka = ant(Ba) - G
    equation = Br-Ba+g*np.eye(d)-t*H
    overlap = np.trace(psi@Y).real
    ratio = overlap * np.exp(g/(2*t))
    gap_ratio = eigvalsh(Ka)[1]/t
    slope = np.vdot(vec(psi), ant(H)@vec(Y)).real
    err = max(norm(equation), norm(Ka@vec(Y)), abs(t*slope-g*overlap),
              gradient, norm(K@vec(psi)))
    for k in range(6):
        Z = np.tensordot(rng.normal(size=d*d), basis, axes=1)
        Z /= norm(Z)
        l = log_mat(Z@Z)
        old = np.vdot(vec(Z), K@vec(Z)) + g - t*np.trace(Z@Z@(l-lr))
        new = np.vdot(vec(Z), Ka@vec(Z)) - t*np.trace(Z@Z@(l-log_mat(a)))
        err = max(err, abs(old-new))
    # Joint witness. Test both forms of the weighted variance.
    E = np.vdot(vec(Y), K@vec(Y)).real
    D = np.trace(a@H).real
    x, R = eigh(Y)
    l = np.log(x)
    r = l[:,None]-l[None,:]
    q = np.divide(r,np.sinh(r),out=np.ones_like(r),where=abs(r)>1.e-10)
    drift = dag(R)@((K@vec(Y)).reshape(d,d)-E*Y)@R
    weighted = (q*abs(drift)**2).sum()
    mean = np.trace(Y@(H-D*np.eye(d))@Y@(H-D*np.eye(d))).real
    # Compute f'' on the central line by differentiating the matrix product.
    V = ant(lr)
    la = log_mat(a)
    tangent = (ant(H)@vec(Y))
    dd = -(V@V@vec(Y)-2*V@vec(la@Y)+vec(la@la@Y))
    second = 2*(np.vdot(tangent,K@tangent)+np.vdot(dd,K@vec(Y))).real
    assert t*t*mean <= weighted+5.e-6
    assert 4*weighted <= t*second+5.e-6
    assert second <= np.pi**2*E+5.e-6 and second >= -1.e-6
    print(f"n={n}, ||D||={strength:.2g}, t={t:.6g}, g={g:.5g}, "
          f"overlap/bound={ratio:.5g}, dual gap/t={gap_ratio:.5g}, "
          f"identity error={err:.3g}")
    assert err < 3.e-5 and ratio < 1.000001 and t <= 2*g/np.log(2.)
    assert gap_ratio > np.pi/2-1.e-5


if __name__ == "__main__":
    rng = np.random.default_rng(6581)
    for n, scale in product((2, 3), (.4, 1.3, 2.5)):
        test(n, scale, rng)
