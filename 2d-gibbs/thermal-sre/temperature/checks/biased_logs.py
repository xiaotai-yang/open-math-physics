"""Finite checks of product-biased logarithms and one-site coherent channels.

All input logarithms in these checks are evaluated by dense diagonalization.
This tests the identities, not the proposed circuit cost of supplying the logs.
"""
import numpy as np
from numpy.linalg import norm, eigvalsh
from scipy.linalg import expm, polar
from scipy.integrate import quad_vec
from scipy.special import binom
from numpy.polynomial.chebyshev import chebder, chebval, chebinterpolate
from pressure_strip import herm, density, rand, sub, fc, power


def pol(a):
    return polar(a)[0]


def bias_path():
    worst = 0.
    for _ in range(10):
        u = expm(2j*herm(8))
        x = expm(-.5*herm(8)) @ u
        a = x @ x.conj().T
        w = 1.
        k, t = 2, 6
        bits = np.diag([j.bit_count() for j in range(4)])
        h = np.kron(np.eye(2), bits)
        j = np.eye(8)[:, [0, 4]]
        v = pol(x.conj().T)
        for n in range(k*t):
            d = expm(-h*n/k)
            factor = pol(expm(-h/k) @ power(d@a@d, .5)).conj().T
            v = v @ factor
        d = expm(-h*t)
        b = d @ a @ d
        root = power(b, .5)
        l = root @ j
        worst = max(worst, norm(pol(x.conj().T @ j)-v @ pol(l)),
                    norm(v-pol(x.conj().T @ d)))
    assert worst < 1.e-8
    print(f"Square polar transport and final restricted polar residual {worst:.3g}")


def final_column():
    worst = 0.
    for _ in range(6):
        n = 8
        j = np.eye(n)[:, :3]
        q = np.eye(n)-j @ j.T
        d = np.eye(n)-q+np.exp(-6)*q
        b = d @ expm(herm(n)) @ d
        w, ell = 1., np.exp(-1.)/2
        root = power(b, .5)
        l = root @ j
        a = l @ l.conj().T
        assert norm(q@b@q, 2) < ell/8
        def res(lam):
            f = fc(b, lambda x: np.sqrt(x/(x+lam)))
            g = fc(b, lambda x: np.sqrt(lam/(x+lam)))
            h = np.linalg.inv(np.eye(n)-f@q@f)
            return g@h@f@j, g@h@g
        y, r = res(ell)
        reference = np.linalg.inv(a+ell*np.eye(n))
        worst = max(worst, norm(y-np.sqrt(ell)*reference@l),
                    norm(r-ell*reference))
        high = quad_vec(lambda u: res(np.exp(u))[0],
                        np.log(ell), 68, epsabs=1.e-12, epsrel=1.e-12)[0]
        # h(x) = sum_j Beta(1/2,j+1) x^j on the range of L.
        tail = 0.
        at = y
        for ii in range(40):
            tail += (2*4**ii / ((2*ii+1)*binom(2*ii, ii)))*at
            at = r @ at
        worst = max(worst, norm(pol(l)-(high+tail)/np.pi))
    assert worst < 2.e-10
    print(f"Fixed-bias resolvent and integrated low tail residual {worst:.3g}")


def flagged():
    worst, channel = 0., 0.
    for project in (True, False):
        for _ in range(5):
            a = density(8)
            j = (np.kron(np.eye(4), np.array([[0.], [1.]])) if project
                 else np.kron(np.eye(4), np.eye(2).reshape(4, 1)/np.sqrt(2)))
            b = a if project else np.kron(a, np.eye(2))
            c = j.conj().T@b@j
            target = power(b, .5)@j@power(c, -.5)
            n = len(b)
            u, v = .47, -.83
            s, t = np.exp(u), np.exp(v)
            def mat(z):
                return np.block([[s*b, z*np.sqrt(s*t)*b@j],
                                 [z*np.sqrt(s*t)*j.conj().T@b, t*c]])
            def logistic(z):
                # Interpolate each real component of the upper right block.
                m = mat(z/2)
                return fc(fc(m, np.log) + 50*np.eye(n+4),
                          lambda x: 1/(1+np.exp(x-50)))[:n, n:]
            m = mat(-.43)
            exc = t*np.trace(a[::2,::2]).real if project else 0.
            den = s+t if project else 2*s+t/2
            channel = max(channel, abs((np.trace(m)+exc)/den-1))
            assert eigvalsh(m).min()>0
            # First derivative at zero by cosine interpolation, including
            # the factor for the half-interval.
            k = 35
            angles = np.pi*(np.arange(k)+.5)/k
            vals = np.stack([logistic(np.cos(theta)) for theta in angles])
            weights = (np.sin(np.arange(k)*np.pi/2)*np.arange(k)
                       @ np.cos(np.arange(k)[:, None]*angles)*4/k)
            derivative = -np.tensordot(weights, vals, axes=1)
            f = lambda x: np.sqrt(x)/(1+x)
            exact = fc(s*b, f)@target@fc(t*c, f)
            worst = max(worst, norm(derivative-exact))
            def integral(r):
                return quad_vec(lambda t: fc(r*np.exp(t), f),
                                -80., 80., epsabs=1.e-12, epsrel=1.e-12)[0]/np.pi
            prod = integral(b)@target@integral(c)
            worst = max(worst, norm(target-prod), norm(target.conj().T@target-np.eye(4)))
    assert worst < 2.e-10 and channel < 1.e-11
    print(f"Flag derivative, double integral and isometry residual {worst:.3g}")
    print(f"Trace-preserving channel residual {channel:.3g}")


def telescopes():
    worst = 0.
    for _ in range(8):
        a = density(8)
        for y in range(8):
            vs = []
            mat = a
            for i in range(3):
                j = np.eye(len(mat))[:, ((y >> i) & 1)::2]
                smaller = j.T@mat@j
                vs.append(power(mat, .5)@j@power(smaller, -.5))
                mat = smaller
            worst = max(worst, norm((vs[0]@vs[1]@vs[2]).ravel()
                                    -power(a, .5)[:, y]/np.sqrt(a[y,y])))
        x = expm(.27*rand(8))
        a = x@x.conj().T
        vs, mat = [], a
        for i in range(2):
            j = np.kron(np.eye(len(mat)//2), np.eye(2).reshape(4,1)/np.sqrt(2))
            b = np.kron(mat, np.eye(2))
            smaller = j.T@b@j
            vs.append(power(b, .5)@j@power(smaller, -.5))
            mat = smaller
        # Site 2 is appended last. Swap the two copy coordinates.
        v = (np.kron(pol(x.conj().T),np.eye(4))
             @ np.kron(vs[0],np.eye(2)) @ vs[1])
        v = v.reshape(8,2,2,2).transpose(0,2,1,3).reshape(32,2)
        ref = pol(np.kron(x.conj().T, np.eye(4))
                  @ np.kron(np.eye(2),np.eye(4).reshape(16,1)))
        worst = max(worst, norm(v-ref))
    assert worst < 1.e-10
    print(f"Known-letter and partial-trace telescopes residual {worst:.3g}")


def square():
    worst = 0.
    unit = lambda n: expm(1j*herm(n))
    gen = lambda n: expm(.2*rand(n))
    for _ in range(12):
        vd, vc, ea, ed, ec = gen(2), gen(4), gen(8), gen(2), gen(4)
        sd, sc = expm(herm(2)), expm(herm(4))
        ud, uc, ua = unit(2), unit(4), unit(8)
        sa = expm(herm(8))
        va = np.linalg.inv(np.kron(sd,sc))@ua@sa
        g = np.linalg.inv(np.kron(vd@ed,vc@ec)) @ va @ ea
        x = np.kron(ud.conj().T@sd@vd,uc.conj().T@sc@vc@ec)@g
        z = np.kron(ud.conj().T,uc.conj().T)@ua
        r = ea@np.linalg.inv(g)@np.kron(np.linalg.inv(ed),np.eye(4))@g
        worst = max(worst, norm(x-z@sa@r),
                    norm(pol(x.conj().T)-pol(r.conj().T@sa)@z.conj().T))
    assert worst < 1.e-10
    print(f"Thermal square factorization and polar residual {worst:.3g}")


if __name__ == "__main__":
    bias_path()
    final_column()
    flagged()
    telescopes()
    square()
