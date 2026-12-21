"""Finite checks for localizing entropy by product measurements.

The calculations exhaust Boolean supports of a short weak circuit, and construct
the adaptive single-site bases in the covariance step on random pure states.
"""
from itertools import product
from math import sqrt
import numpy as np
rng=np.random.default_rng(351821)
def random(shape):
    return rng.standard_normal(shape)+1j*rng.standard_normal(shape)
def state(shape):
    x=random(shape)
    return x/np.linalg.norm(x)
def density(v):
    return v.conj().T@v

def cov(v,P,Z):
    p=np.vdot(v,v).real
    a=np.einsum("jk,k...m->j...m",P,v)
    b=np.einsum("ml,i...l->i...m",Z,v)
    return np.vdot(a,b).real/p-(np.vdot(v,a)*np.vdot(v,b)).real/p**2

def preserve(v,P,Z,errs):
    p=np.vdot(v,v).real
    if v.ndim==2:
        mat=(v@v.conj().T)/p
        prob=np.trace(mat@mat).real
        assert abs(cov(v,P,Z))<=6*sqrt(max(0,1-prob))+1e-10
        return p*cov(v,P,Z)
    d=v.shape[1]
    expect=np.vdot(v,np.einsum("ml,i...l->i...m",Z,v)).real/p
    w=np.einsum("ml,i...l->i...m",Z-expect*np.eye(len(Z)),v)
    A=np.swapaxes(v,0,1).reshape(d,-1)
    B=np.swapaxes(w,0,1).reshape(d,-1)
    rho=B@A.conj().T
    _,U=np.linalg.eigh(rho)
    U=U@np.fft.fft(np.eye(d))/sqrt(d)
    errs.append(np.max(np.abs(np.diag(U.conj().T@rho@U))))
    children=np.einsum("ki,ji...m->kj...m",U.conj().T,v)
    return sum(preserve(child,P,Z,errs) for child in children)

def test_measures():
    errs=[]
    for _ in range(25):
        psi=state((3,2,3,2,4))
        P=np.diag([1,0,0])
        H=random((4,4)); H=H+H.conj().T
        Y=H/np.linalg.norm(H,2)
        original=cov(psi,P,Y)
        reduced=preserve(psi,P,Y,errs)
        errs.append(abs(original-reduced))
    assert max(errs)<1e-10
    print("25 adaptive measurements, largest discrepancy",f"{max(errs):.3g}")

def apply(v,O,idx):
    order=tuple(idx)+tuple(i for i in range(v.ndim) if i not in idx)
    u=v.transpose(order)
    return (O@u.reshape(len(O),-1)).reshape(u.shape).transpose(np.argsort(order))

def test_supports():
    # Two input copies, five nearest-neighbor gates. Only a complete chain
    # should survive projecting intermediate sites onto a product basis.
    n=6
    v=np.array([1])
    for _ in range(n):
        v=np.kron(v,state(2))
    v=v.reshape((2,)*n)
    changes=[]
    for _ in range(n-1):
        D=random((4,4))
        changes.append(.15*D/np.linalg.norm(D,2))
    def get(S):
        w=v
        for i in [0,2,4,1,3]:
            if (S>>i)&1:
                w=w+apply(w,changes[i],(i,i+1))
        return w
    # Product measurement in a random local basis.
    U=np.eye(1)
    for _ in range(n-2):
        U=np.kron(U,np.linalg.qr(random((2,2)))[0])
    def two(S):
        w=get(S).transpose(0,n-1,*range(1,n-1)).reshape((4,-1))@U
        y=np.einsum('ij,kj->jik',w,w).reshape((-1,2,2,2,2))
        return y-y.transpose(0,3,2,1,4)
    arr=np.stack([two(S) for S in range(1<<(n-1))])
    base=arr[-1].copy()
    for i in range(n-1):
        for S in range(len(arr)):
            if S>>i&1:
                arr[S]-=arr[S^(1<<i)]
    err=max(abs(arr[:-1]).max(),abs(arr[-1]-base).max())
    assert err<1e-12
    print(f"32 active gate supports, largest disconnected coefficient {err:.3g}, "
          f"connected coefficient norm {np.linalg.norm(base):.3g}")

def test_masks():
    # Four overlapping ternary-of-four children, with two terminal bits.
    def test(bits):
        kids=[sum(bits[i] for i in seq)>=3 for seq in
              [[0,1,2,3],[1,2,4,5],[3,5,6,7],[4,5,7,8]]]
        return int((sum(kids)>=2) or bits[9] or bits[10])
    n=11
    all_supports=range(1<<n)
    y=np.array([test([(i>>k)&1 for k in range(n)]) for i in all_supports])
    c=y.copy()
    for i in range(n):
        for S in all_supports:
            if (S>>i)&1: c[S]-=c[S^(1<<i)]
    F=random((1<<n,6))*y[:,None]
    z=np.zeros(6,complex)
    for S in all_supports:
        if c[S]:
            assert abs(c[S])<=2**S.bit_count()
            for j in range(n):
                if (S>>j)&1:
                    assert any((v|S)==S and y[v] and ((v>>j)&1) and not y[v^(1<<j)]
                               for v in all_supports)
            z+=c[S]*sum(F[v] for v in all_supports if (v&S)==S)
    err=np.max(abs(z-F.sum(axis=0)))
    assert err<1e-10
    print(f"2048 Boolean inputs with shared children, {np.count_nonzero(c)} nonzero coefficients, "
          f"reconstruction discrepancy {err:.3g}")

if __name__=="__main__":
    test_measures()
    test_supports()
    test_masks()
