"""Finite tests for PL and SI. These do not certify the asymptotic claims."""
from itertools import product
from fractions import Fraction as Q
from math import comb
import numpy as np
from scipy.linalg import polar, null_space, expm, norm
from retained_labels import den, tetra, l2, adj, I, rand, herm

rng=np.random.default_rng(7892612)


def polynomials():
    # Verify the low-degree sign estimate by full enumeration.
    s=np.array(list(product((-1,1),repeat=10)),dtype=float)
    for _ in range(40):
        a=rng.normal(size=10)
        b=rng.normal(size=(10,10))
        c=rng.normal()
        f=(s@a)+(s*(s@b)).sum(axis=1)+c
        r1=np.mean(abs(f)); r2=np.mean(f**2)**.5; r4=np.mean(f**4)**.25
        assert r2<=9*r1 and r4<=3*r2
    print("PL sign inequality checked on 40 real quadratics on 1024 inputs")


def bit_reset(n,k):
    p=[[Q(1,3),Q(2,3)] if i%2==0 else [Q(4,7),Q(3,7)] for i in range(n)]
    t=Q(1,9)
    mass=sum(Q(comb(n,h))*t**h*(1-t)**(n-h) for h in range(k+1))
    joint={z:Q(0) for z in product((0,1),repeat=n)}
    for a in joint:
        wa=np.prod([p[i][x] for i,x in enumerate(a)])
        for bits in joint:
            h=sum(bits)
            if h>k:continue
            u=wa*t**h*(1-t)**(n-h)/mass
            for red in product((0,1),repeat=h):
                it=iter(red)
                z=tuple(next(it) if flag else v for flag,v in zip(bits,a))
                joint[z]+=u*np.prod([Q(1)]+[p[i][x] for i,x in enumerate(z) if bits[i]])
    for z in joint:
        assert joint[z]==np.prod([p[i][x] for i,x in enumerate(z)])
    print(f"PL exact stationary label law verified for {n} sites with at most {k} redraws")


def lifting():
    t=.04
    a=1
    p=np.array([.27,.22,.31,.20])
    frame=I/2+.032*tetra
    pt=np.r_[1-t,t*p]
    frame2=np.concatenate([frame[a:a+1],frame],axis=0)
    tau=np.einsum("i,ijk->jk",pt,frame2)
    basis=np.column_stack([x.ravel() for x in frame])
    def coeff(x):
        y=np.linalg.solve(basis,x.ravel())
        w=(1-t)*np.trace(x)
        y[a]-=w
        return np.r_[w,y]
    assert norm(coeff(tau)-pt)<1.e-12
    for i in range(12):
        x=rand(2)
        assert l2(np.einsum("i,ijk->jk",coeff(x),frame2)-x)<1.e-12
    stock=np.kron(tau,tau)
    projected=sum(pt[i]*pt[j]*np.kron(frame2[i],frame2[j])
                  for i in range(5) for j in range(5) if i*j==0)/(1-t*t)
    assert norm(projected-stock,'nuc')<=2*t**2
    print("PL new ideal center, exact coordinate identity and conditioned tail verified")


def joint_gram():
    # Four simultaneous tags. Each receives an additional two-dimensional open input.
    d=16
    direct=np.linalg.qr(rng.normal(size=(d,4))+1j*rng.normal(size=(d,4)))[0]
    for _ in range(16):
        x=direct+.0003*rand(d)[:,:4]
        y=expm(1j*herm(d))@direct+.0004*rand(d)[:,:4]
        f=np.eye(2*d)+.0005*rand(2*d)
        g=np.eye(2*d)+.0003*rand(2*d)
        L=f@np.kron(x,I); M=g@np.kron(y,I)
        U,A=polar(L); V,B=polar(M)
        eu=np.column_stack([U,null_space(adj(U))]); ev=np.column_stack([V,null_space(adj(V))])
        J=ev@adj(eu)
        W=np.eye(2*d)+V@(B@np.linalg.inv(A)-np.eye(8))@adj(V)
        assert l2(W@J@L-M)<1.e-11
        assert l2(W-np.eye(2*d))<=1.05*l2(adj(L)@L-adj(M)@M)
        y0=den(2)
        prob=np.diag([.1,.3,.4,.2])
        assert l2(M@np.kron(prob,y0)@adj(M)-W@J@L@np.kron(prob,y0)@adj(W@J@L))<1.e-11
    print("PL simultaneous polar extension with four joint labels and an open spin, 16 trials")


def scales():
    # Exact integer tests at modest exponents for the choice of predecessor.
    n=0
    for p in range(2,9):
        for m in (2,3,5,10):
            for j in range(3):
                x=m**(p**j)
                for target in (x**p, x**p+1, x**(p*p)-1):
                    last=m
                    while (last**p)**p<=target:
                        last=last**p
                    assert x==last and last**p<=target<last**(p*p)
                    n+=1
    assert Q(5,4)<Q(4,3)<Q(29,20)<Q(3,2)<Q(19,10)
    assert 2-Q(2,40)>Q(19,10)
    print("SI predecessor interval exact for",n,"endpoint and near-endpoint tests")


if __name__=="__main__":
    polynomials()
    for k in (0,1,2,3):
        bit_reset(4,k)
    lifting()
    joint_gram()
    scales()
