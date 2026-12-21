"""Check product coordinates, two marginal entropy derivatives and spectral transport.

The final loop validates the deterministic occupied-box dichotomy used
before averaging the grid. This script does not test infinite-size rates.
"""
from itertools import product
import numpy as np
from numpy.linalg import norm,eigh
from scipy.linalg import expm
from check_sector import P, I, vec, dag, kron
from check_dual import log_mat
from check_encoding import parent


def marginals(s,d):
    v=s.reshape(d,d,d,d)
    return np.trace(v,axis1=1,axis2=3), np.trace(v,axis1=0,axis2=2).T


def test(n,rng):
    d=2**n
    words=[kron(p if j==i else I for j in range(n))
           for i in range(n) for p in P]
    H=sum(a*b for a,b in zip(rng.normal(size=d*d),map(kron,product([I,*P],repeat=n))))
    H*=1.6/norm(H,2)
    def data(t):
        e,U=eigh(H*t)
        w=np.exp(-e/2)
        Y=(U*(w/norm(w)))@dag(U)
        A=parent(e,[dag(U)@o@U for o in words])
        Q=np.kron(U,U.conj())
        return Y,Q@A@dag(Q)
    s=.87
    Y,K=data(s)
    step=1.e-5
    y1,k1=data(s+step)
    y0,k0=data(s-step)
    der=(k1-k0)/(2*step)
    ev,V=eigh(K)
    delta=ev[:,None]-ev[None,:]
    filt=np.divide(-1.,delta,out=np.zeros_like(delta),where=np.abs(delta)>=ev[1]/2)
    G=V@(filt*(dag(V)@der@V))@dag(V)
    err=norm(G@vec(Y)-vec(y1-y0)/(2*step))
    assert err<1.e-7 and norm(G+dag(G))<1.e-7
    om=vec(np.eye(d)/np.sqrt(d))
    v=vec(Y)-om
    W=np.eye(d*d)-2*np.outer(v,v.conj())/np.vdot(v,v)
    assert norm(W@om-vec(Y))<1.e-9
    # The finite Householder map here is only for testing the identities.
    # It is not used as a local transport in the proof.
    vac=vec(np.eye(2))/np.sqrt(2)
    def interlace(A):
        ix=[j for j in range(0,2*n,2)]+[j for j in range(1,2*n,2)]
        return A.reshape((2,)*(4*n)).transpose(ix+[i+2*n for i in ix]).reshape(A.shape)
    ops=[W@interlace(kron(np.outer(vac,vec(p).conj()/np.sqrt(2))
                    if j==i else np.eye(4) for j in range(n)))@dag(W)
          for i in range(n) for p in P]
    Q=sum(dag(L)@L for L in ops)
    assert norm(Q@vec(Y))<1.e-9
    R=rng.normal(size=(d*d,d*d))+1j*rng.normal(size=(d*d,d*d))
    sig=R@dag(R)+np.eye(d*d)
    sig/=np.trace(sig)
    ds=sum(L@sig@dag(L) for L in ops)-(Q@sig+sig@Q)/2
    assert abs(np.trace((ds+sig)@Q))<1.e-9
    A,B=marginals(sig,d)
    H0=log_mat(Y@Y)
    H1=np.kron(log_mat(A),np.eye(d))-np.kron(np.eye(d),H0.T)
    H2=np.kron(np.eye(d),log_mat(B).T)-np.kron(H0,np.eye(d))
    J=(H1+H2)/2
    def cost(z):
        return sum(np.trace(a@(log_mat(a)-H0)).real for a in marginals(z,d))/2
    slope=(cost(sig+step*ds)-cost(sig-step*ds))/(2*step)
    calculated=sum(np.trace(sig@dag(L)@(J@L-L@J)).real for L in ops)
    assert abs(slope-calculated)<2.e-6
    print(f"{n} qubits, transport residual={err:.3g}, "
          f"entropy derivative residual={abs(slope-calculated):.3g}")


def occupied():
    size=14
    for support in range(1,1<<size):
        X=[j for j in range(size) if (support>>j)&1]
        r=1
        for tile in [4,6,9]:
            offset=support%tile
            count=len({(j+offset)//tile for j in X})
            near=sum(any(3*r<=abs(j-i)<=2*tile for i in X) for j in X)
            assert len(X) <= (6*r+1)*count+near
    print("Checked occupied-box inequality on 16383 nonempty supports.")


if __name__=='__main__':
    rng=np.random.default_rng(180413)
    for n in [2,3,2,3]:
        test(n,rng)
    occupied()
