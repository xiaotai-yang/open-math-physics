"""Finite checks for the product frame and the marginal path."""
from itertools import product
import numpy as np
from scipy.linalg import polar, norm
from retained_labels import tetra, power, rand, adj, den, l2, tr_last, I


def mpo(x):
    a=1.
    for b in x:a=np.kron(a,b)
    return np.asarray(a)


def state():
    n=4
    D=2**n
    # The four one-site labels are a resolution. The matrices are chosen
    # so the finite examples all obey (2), including a rank-one dominated input.
    axes=[]
    for P in (I+tetra)/2:
        w,V=np.linalg.eigh(P)
        axes.append(V[:,1])
    yv=[mpo(axes[a] for a in y) for y in product(range(4),repeat=n)]
    assert l2(sum(np.outer(x,x.conj()) for x in yv)*D/len(yv)-np.eye(D))<1.e-12
    a=rand(D)[:,0]
    for A in (den(D),np.outer(a,a.conj())+1.e-9*np.eye(D)):
        R=(500*n)**2
        T=.5*np.log(8*n*2*R)
        F=power(A,.5)
        total=0
        for y,label in zip(yv,product(range(4),repeat=n)):
            pp=[(I+tetra[i])/2 for i in label]
            p=np.vdot(y,A@y).real
            for mask in product(range(2),repeat=n):
                pin=mpo([I/2 if k else v for k,v in zip(mask,pp)])
                assert np.trace(pin@A).real<=p*R**sum(mask)+1.e-12
            Dp=mpo(v+np.exp(-T)*(I-v) for v in pp)
            assert norm(Dp@y-y)<1.e-12
            assert np.trace(Dp@A@Dp).real/p<np.exp(.125)+1.e-9
            total+=np.outer(F@y,(F@y).conj())*D/len(yv)
        assert l2(total-A)<1.e-11
    # Less ill-conditioned bias for double precision polar identities.
    A=den(D)
    F=power(A,.5)
    y=yv[0]
    p=np.vdot(y,A@y).real
    V=np.eye(D); U=np.eye(D)
    for k in range(n):
        dl=(I+tetra[0])/2
        P=mpo([I]*k+[dl+.55*(I-dl)]+[I]*(n-k-1))
        V=V@polar(P@power(U@A@U,.5))[0].conj().T
        U=U@P
        assert l2(V-polar(F@U)[0])<1.e-11
    assert norm(F@y/np.sqrt(p)-V@power(U@A@U/p,.5)@y)<1.e-11
    print("BC product frame, all subsets on 512 columns and prefix polar identities verified")


def relative():
    q=2
    for _ in range(20):
        B=den(8)
        C=tr_last(B,q)/q
        La=np.kron(C,I)
        J=np.kron(np.eye(4),np.eye(q).reshape(-1,1)/np.sqrt(q))
        r=11
        V=np.eye(8)
        F=power(La,-.5/r)
        for j in range(r):
            D=power(La,-j*.5/r)
            V=V@adj(polar(F@power(D@B@D,.5))[0])
        L=power(La,-.5)
        assert l2(L@B@L)<q*q+1.e-10
        U=V@power(L@B@L,.5)
        assert l2(U-power(B,.5)@L)<1.e-11
        K=np.kron(U,I)@J
        assert l2(adj(K)@K-np.eye(4))<1.e-11
    print("BC path of relative logarithms and open-input isometry tested on 20 systems")


def matrixlog(a):
    w,v=np.linalg.eigh(a)
    return (v*np.log(w))@adj(v)


def sign():
    print("BC partial-trace example, endpoint log distances and output overlap")
    for t in (.1,.01,.001,.0001):
        C=np.diag([t**-2,t*t])
        L=power(C,-.5)
        a=[]; logs=[]
        for s in (1.,-1.):
            v=np.array([1.,s*t])
            b=np.outer(v,v)+t**4*I
            d=2*C-b
            assert l2((b+d)/2-C)<1.e-11
            logs.append([[matrixlog(g@a@g) for a in (b,d)] for g in (I,L)])
            a.append(np.hstack([power(a,.5)@L[:,1] for a in (b,d)])/np.sqrt(2))
        dx=[max(l2(x-y) for x,y in zip(u,v)) for u,v in zip(*logs)]
        ol=abs(np.vdot(*a))
        assert ol<3*t and max(dx)<20*t*np.log(1/t)
        print(f"t={t:g}  endpoints={dx[0]:.3g},{dx[1]:.3g}  overlap below {3*t:g}")


if __name__=="__main__":
    state()
    relative()
    sign()
