"""Checks for thermal-openings.tex and thermal-workspace.tex.
These are finite-dimensional checks of formulas, not a test of the asymptotic bounds.
"""
from itertools import product
import numpy as np
from scipy.linalg import expm, norm, expm_frechet
from numpy.polynomial.legendre import leggauss


rng=np.random.default_rng(301947)


def rand_h(n,scale):
    a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    a=a+a.conj().T
    return a*(scale/norm(a,2))


def log_pos(A):
    d,U=np.linalg.eigh(A)
    assert min(d)>0
    return (U*np.log(d))@U.conj().T


def times(K,O,t):
    d,U=np.linalg.eigh(K)
    f=U.conj().T@O@U
    return U@(np.exp(1j*np.array(t)[...,None,None]*(d[:,None]-d[None,:]))*f)@U.conj().T


def ad_fun(K,O,func):
    d,U=np.linalg.eigh(K)
    return U@(func(d[:,None]-d[None,:])*(U.conj().T@O@U))@U.conj().T


def g(x):
    return np.where(abs(x)<1e-12,1.,x/(2*np.sinh(np.where(abs(x)<1e-12,1.,x)/2)))


def polar_check():
    maximum=0.
    for n,w in product((2,4,9),np.linspace(0,1,7)):
        K=rand_h(n,1.3)
        X=rand_h(n,.4)
        S=expm(-K/2)
        H=-log_pos(S@expm(w*X)@S)
        Sw=expm(-H/2)
        W=np.linalg.solve(Sw,S@expm(w*X/2))
        Z=W@X@W.conj().T
        Hdot=-ad_fun(H,Z,g)
        Wgen=-.5*ad_fun(H,Z,lambda x:np.tanh(x/4))
        D=.5*Z-Wgen
        _,Sdot=expm_frechet(-H/2,-Hdot/2)
        lhs=Sdot@W+Sw@Wgen@W
        rhs=S@expm(w*X/2)@X/2
        assert norm(H-K,2)<=w*norm(X,2)+1e-11
        maximum=max(maximum,norm(W.conj().T@W-np.eye(n)),norm(lhs-rhs),
                    norm(Sdot-Sw@D),norm(Sw-S@expm(w*X/2)@W.conj().T))
    assert maximum<2e-11
    print(f"21 polar differential and unitary checks, largest residual {maximum:.3g}")


def transport_check():
    pts,wt=leggauss(360)
    timespan=7
    t=timespan*pts
    weights=wt*timespan
    c=1/(weights@np.exp(-np.cosh(t)))
    # Treat two Hamiltonians on the same space; no commutation is assumed.
    mu=c*weights*np.exp(-np.cosh(t))
    shift=c*weights*np.exp(-np.cosh(t+.5j))
    maximum=0.
    for n in (2,4,7,9):
        K=rand_h(n,2.8)
        H=rand_h(n,2.)
        X=1j*rand_h(n,1)
        Y=expm(H/2)@X@expm(-H/2)
        A=np.einsum('a,aij->ij',mu,times(K,times(H,X,-t),t))
        J=np.einsum('a,aij->ij',shift,times(K,times(H,Y,-t),t))
        S=expm(-K/2)
        maximum=max(maximum,norm(A@S-S@J),norm(A+A.conj().T))
    assert maximum<2e-11
    print(f"Shifted transport and anti-Hermiticity residual {maximum:.3g}")
    # The integral representations have removable singularities in the combination.
    t=6*pts
    x=np.linspace(-10,10,51)[:,None]
    greal=np.sum((6*wt*np.pi/(2*np.cosh(np.pi*t)**2))*np.exp(1j*x*t),axis=1)
    freal=np.sum((-12j*wt/np.sinh(2*np.pi*t))*np.expm1(1j*x*t),axis=1)
    e=max(np.max(abs(greal-g(x[:,0]))),np.max(abs(freal-np.tanh(x[:,0]/4))))
    assert e<2e-11
    print(f"Fourier multiplier discrepancy including time cutoff {e:.3g}")


def nested_test():
    # Check the nested change of picture on a four-spin chain split in half.
    I=np.eye(2)
    X=np.array([[0.,1],[1.,0]])
    Y=np.array([[0.,-1j],[1j,0]])
    Z=np.diag([1.,-1.])
    id4=np.eye(4)
    kron=np.kron
    H1=kron(Y,X)*.43+kron(Z,I)*.72
    H2=kron(X,Z)*.37+kron(I,X)*.59
    W1=kron(X,I)*.18
    W2=kron(I,Y)*.25
    for coupling in (0.,1.e-3,.05,.3):
        H=kron(H1,id4)+kron(id4,H2)+coupling*kron(kron(I,Y),kron(Y,I))
        S=expm(-H/2)
        effective=-log_pos(S@kron(expm(W1),expm(W2))@S)
        A=-log_pos(expm(-H1/2)@expm(W1)@expm(-H1/2))-H1
        B=-log_pos(expm(-H2/2)@expm(W2)@expm(-H2/2))-H2
        err=norm(effective-H-kron(A,id4)-kron(id4,B),2)
        if coupling==0:
            assert err<2e-13
        else:
            assert err<.2*coupling
        print(f"Adjacent test balls, boundary coupling {coupling:.3g}, actual log error {err:.4g}")


def compression():
    # Check explicitly the scalar transfer and dyadic inequalities in the unweighted case.
    maxerr=0.
    for n in (3,4,8):
        H=rand_h(n,3.)
        S=expm(-H/2)
        L=S/norm(S)
        O=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
        A=lambda s:expm(-s*H)@O@expm(s*H)
        val=lambda s:norm(A(s)@L)**2
        assert val(.25)>=np.exp(-.5*norm(H@O-O@H,2))-1e-12
        a=np.trace(L.conj().T@O.conj().T@L@O)
        maxerr=max(maxerr,abs(a-val(.25)))
        for s in np.linspace(0,.25,31):
            shift=np.trace(L.conj().T@A(0).conj().T@A(2*s)@L)
            maxerr=max(maxerr,abs(shift-val(s)))
            assert val(s)**2<=val(0)*val(2*s)+1.e-11
    print(f"Dyadic identity and correlation residual {maxerr:.3g}")
    assert maxerr<1e-11
    # Full non-diagonal transformations on the paired spectators that commute with the local thermal field.
    maximum=0.
    H=np.kron(rand_h(2,2),np.eye(4))+np.kron(np.eye(2),rand_h(4,2.))
    S=expm(-H/2)
    for rep in range(30):
        W=expm(rand_h(16,.4))
        paired=S.reshape(2,4,2,4).transpose(0,2,1,3).reshape(4,16)
        L=(paired@W.T).reshape(2,2,4,4).transpose(0,2,1,3).reshape(8,8)
        L/=norm(L)
        C=np.kron(rand_h(2,.6),np.eye(4))
        plus=expm(-H/2)@C@expm(H/2)
        minus=expm(H/2)@C@expm(-H/2)
        maximum=max(maximum,norm(L@C-plus@L),abs(np.trace(L.conj().T@(plus-minus)@L)))
    print(f"Pair-weight stationarity on 30 disconnected tests, residual {maximum:.3g}")
    assert maximum<1e-11
    samples=0
    for q,n in ((2,10),(3,7),(4,6)):
        for data in product(range(q),repeat=n):
            hist=np.bincount(data,minlength=q)
            first,*tail=data
            suffix=[(x-first)%q for x in tail]
            values=np.bincount(suffix,minlength=q)
            pl=np.where(values==values.max())[0]
            out=(first+pl[0])%q if len(pl)==1 else first
            if hist[0]>=2+max(hist[1:]):
                assert out==0
            samples+=1
    print(f"Reversible plurality step tested on {samples} words.")


if __name__=="__main__":
    polar_check()
    transport_check()
    nested_test()
    compression()
    print("All finite thermal opening and work-space checks passed.")
