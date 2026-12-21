"""Tests for erasure, block identities and the finite circuit reduction."""
from itertools import product
from math import factorial, prod
from fractions import Fraction as Fr
import numpy as np
from numpy.linalg import norm, inv
from scipy.linalg import expm, polar
from pressure_strip import density, rand, herm, sub
from ensemble_repair import adj, project


def slots():
    worst = 0.
    for q in [2,3,4]:
        # Arbitrary input on a spectator and the old disk, with a blank site.
        rho = density(2*q)
        rho_spec = np.trace(rho.reshape(2,q,2,q),axis1=1,axis2=3)
        blank = np.diag([1.]+[0.]*(q-1))
        perm = np.eye(2*q*q).reshape(2,q,q,2,q,q).transpose(0,2,1,3,4,5).reshape(2*q*q,2*q*q)
        moved = perm@np.kron(rho,blank)@perm.T
        twirled = 0j
        for j,k in product(range(q),repeat=2):
            p = np.roll(np.eye(q),j,axis=0)@np.diag(np.exp(2j*np.pi*k*np.arange(q)/q))
            u = np.kron(np.eye(2*q),p)
            twirled += u@moved@adj(u)/q**2
        worst = max(worst,norm(twirled-np.kron(np.kron(rho_spec,blank),np.eye(q)/q)))
        # Decompose a product distribution into uniform q-letter subsets.
        p = np.ones(1)
        for j in range(5):
            v = np.arange(1.,q+1)
            p = np.kron(p,v/sum(v))
        assert p.max() <= 1/q
        # Stratify by a common shift of q equally spaced points. Each interval
        # of the input CDF is shorter than the point spacing.
        cdf = np.cumsum(p)
        knots = np.unique(np.r_[0.,1., np.remainder(q*cdf,1.)])
        ans = np.zeros_like(p)
        for a,b in zip(knots[:-1],knots[1:]):
            if b-a < 5.e-14:
                continue
            sel = np.searchsorted(cdf,(np.arange(q)+(a+b)/2)/q,side='right')
            assert len(set(sel))==q
            ans[sel] += (b-a)/q
        worst = max(worst,norm(ans-p,1))
    assert worst < 1.e-10
    print(f"Swap, full Weyl average and q-letter decomposition residual {worst:.3g}")


def shear():
    worst = 0.
    for n in range(1,5):
        size = 2**n
        a = rand(size)
        old = a
        res = 0j
        for j in range(n):
            remain = size//2**(j+1)
            view = old.reshape(2,remain,2,remain)
            tr = (view[0,:,0,:]+view[1,:,1,:])/2
            part = view[0,:,0,:]-tr
            X = np.array([[0,1],[0,0]])
            Y = np.array([[1,-1],[1,-1]])
            for p, mat in [(Y,part),(X,view[0,:,1,:]+part),(X.T,view[1,:,0,:]-part)]:
                term = np.kron(np.eye(2**j), np.kron(p,mat))
                res += term
                worst = max(worst, norm(term@term))
            old = tr
        worst = max(worst, norm(res+np.eye(size)*old[0,0]-a))
    assert worst < 1.e-11
    print(f"Square-zero identities and full traceless reconstruction residual {worst:.3g}")


def column():
    worst = 0.
    for _ in range(16):
        inside = rand(2)
        inside /= norm(inside)
        x = rand(4,2)
        rho = x@adj(x)
        rho /= np.trace(rho)
        T = expm(.11*rand(4))
        # exterior and inside output, then inside copy. Reference goes first.
        A = np.kron(T, np.eye(2)) @ np.kron(np.eye(2),inside.ravel()[:,None])
        out = np.kron(np.eye(2),A)
        expected = np.kron(np.eye(2),T) @ np.kron(rho,inside@adj(inside)) @ np.kron(np.eye(2),adj(T))
        actual = sub(out@rho@adj(out),[0,1,2])
        gram = sub(np.kron(np.eye(2),inside@adj(inside))@adj(T)@T,[0])
        worst = max(worst,norm(expected-actual),norm(adj(A)@A-gram))
    assert worst < 1.e-11
    print(f"Copied inside and column Gram residual with a reference {worst:.3g}")


def weak_log():
    worst = 0.
    for b in (.01,.03,.09):
        d = b*herm(8)
        s = (expm(1j*d/(2*b))-expm(-1j*d/(2*b)))/(2j)
        rec = sum((float(Fr(factorial(2*k),4**k*factorial(k)**2*(2*k+1)))
                   *np.linalg.matrix_power(s,2*k+1)) for k in range(32))*2*b
        a = rand(8,3)
        a = polar(a)[0]
        bmat = expm(1j*.001*herm(8))@a
        p = a@adj(a)
        q = bmat@adj(bmat)
        u = polar(q@p+(np.eye(8)-q)@(np.eye(8)-p))[0]
        v = bmat@adj(u@a)+(np.eye(8)-q)
        worst=max(worst,norm(rec-d),norm(v@u@a-bmat),norm(v@adj(v)-np.eye(8)))
    assert worst < 1.e-10
    print(f"Scale improvement and polar extension residual {worst:.3g}")


def local_condition():
    worst = 0.
    for _ in range(10):
        B = expm(.22*rand(4))
        R = expm(.22*rand(4))
        P = np.kron(B,R)
        d = .001*rand(4)
        Db = inv(B)@d@B
        vec = rand(4,1)[:,0]
        vec /= norm(vec)
        r = rand(4,1)[:,0]
        inp = np.kron(vec,r/norm(r))
        out = P@inp
        e = np.kron(d,np.eye(4))
        approx = np.kron(Db@project(vec),np.eye(4))
        worst = max(worst,norm(P@approx@inp-e@out))
        assert norm(Db@vec) <= np.linalg.cond(B)*norm(e@out)/norm(out)+1.e-12
        # Ordered simplex by successive independent ratios.
        for v in [(1,2,0,4),(2,5,1,0,1),(1,3,4,5,7,0)]:
            n = len(v)
            a = prod(Fr(1,n-j+sum(v[j:])) for j in range(n))
            b = prod(Fr(n-j,n-j+sum(v[j:])) for j in range(n))/factorial(n)
            assert a==b
    assert worst < 1.e-10
    print(f"Local transport residual {worst:.3g}. Ordered moments verified by rational arithmetic.")


if __name__=="__main__":
    slots()
    shear()
    column()
    weak_log()
    local_condition()
