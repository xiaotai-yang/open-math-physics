"""Checks the Clifford moment and PPT effect and the weak input resolvent."""
from math import sqrt,pi,exp,cosh,sinh
from itertools import product
import numpy as np
Id=np.eye(2)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1,-1])
def kron(*seq):
    q=np.array([[1.]])
    for a in seq: q=np.kron(q,a)
    return q
def cliff(k):
    d=(k+1)//2
    return [kron(*([Z]*(i//2)+[[X,Y][i%2]]+[Id]*(d-1-i//2))) for i in range(k)]
def check(a,b): np.testing.assert_allclose(a,b,atol=1.e-10,rtol=1.e-9)
def pt(a,d):
    return a.reshape((d,d,d,d)).transpose(0,3,2,1).reshape((d*d,d*d))
def ff(H,f):
    e,V=np.linalg.eigh(H)
    return (V*f(e))@V.conj().T
for m in range(2,9):
    G=cliff(m); d=len(G[0]); I=np.eye(d*d)
    S=sum(kron(x,x.T) for x in G)
    Sp=pt(S,d)
    check(pt(S@S,d),2*m*I-Sp@Sp)
    for s in [-.25,.65]:
        D=I
        for x in G:
            D=D@(cosh(s)*I+1j*sinh(s)*kron(x,x))
        check(pt(ff(S,lambda z:np.exp(s*z)),d), (D+D.conj().T)/2+(D-D.conj().T)/(2j))
    moment=max(abs(np.linalg.eigvalsh(pt(ff(S@S,lambda z:np.exp(z/(8*m))),d))))
    assert moment<2
    Q=I/2+(S@S-2*m*I)/(2*m*m)
    vals=np.linalg.eigvalsh(Q); ptvals=np.linalg.eigvalsh(pt(Q,d))
    assert min(vals)>=-1e-12 and max(vals)<=1+1e-12
    assert min(ptvals)>=-1e-12 and max(ptvals)<=.5+1e-12
    print(f'm={m}  transpose moment norm {moment:.8f}   PPT effect spectrum [{min(ptvals):.7f},{max(ptvals):.7f}]')
for t in [4.,8.,20.,80.,1000.]:
    s=t/4
    for ell in [5,7,11,25,51,101,151]:
        n=ell+1
        a=np.ones(ell);a[0]=1/s; a[1]=a[-1]=1/sqrt(s)
        h=np.diag(a,1)+np.diag(a,-1)
        v=np.linalg.eigvalsh(h)
        q=abs(ff(h,lambda x:np.tanh(s*x))[0,-1])
        w=pi/(2*s)
        p0,p1=1,w
        for t0 in a: p0,p1=p1,w*p1+t0*t0*p0
        first=2/s*np.prod(a)/p1
        assert q>=first-1e-12
        assert first>=.001*exp(-pi*ell/t)
        if ell<=11:
            gs=cliff(n)
            H=sum(1j*ai*g@g1 for g,g1,ai in zip(gs,gs[1:],a))
            rho=ff(H,lambda x:np.exp(-s*(x-min(x))))
            rho/=np.trace(rho)
            check(abs(np.trace(rho@(1j*gs[0]@gs[-1]))),q)
print('35 resolvent comparisons including 15 direct Clifford thermal traces passed.')
for r in [0,.12,.5,1]:
    for x in np.arange(.5,.900001,.0005):
        q=(1-x)/3
        P=(x+q)**2+4*q*q
        f=(x*x+q*q)/P
        assert f-.5>=1.05*(x-.5)-1e-14 and P>5/9-1e-14
print('Recurrence probability and gain check passed.')
