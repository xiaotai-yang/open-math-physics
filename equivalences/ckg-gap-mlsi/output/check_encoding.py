"""Test the full row comparison under a non-Clifford cell gate.

Checks small, genuinely noncommuting data and auxiliary Hamiltonians.
The numerical condition numbers illustrate the matrix inequalities only.
"""
import numpy as np
from numpy.linalg import eigh, norm, svd
from scipy.linalg import expm, eigvalsh
from scipy.special import ndtr
from check_sector import P, I, vec, dag, kron
from check_dual import ant, B


def parent(e, ops):
    d = len(e)
    p = np.exp(-e)
    psi = np.diag(np.sqrt(p / p.sum()))
    freq = e[:, None] - e[None, :]
    a = freq[:, :, None, None]
    b = freq[None, None, :, :]
    t = (a+b)/2
    gram = np.exp(-(a-b)**2/8) * (ndtr(-t-.5) + np.exp(-t)*ndtr(t-.5))
    tensors = sum(X[:, :, None, None]*X.conj()[None, None, :, :] for X in ops)
    G = (np.exp(t/2) * gram * tensors).transpose(0,2,1,3).reshape(d*d,d*d)
    K = ant(B(G,psi))-G
    assert norm(K @ vec(psi)) < 1.e-9 and norm(K-dag(K)) < 1.e-9
    return K


def test(w, h):
    ctrl = np.eye(4)[[0,1,3,2]]
    rng = np.random.default_rng(85)
    A = rng.normal(size=(4,4))+1j*rng.normal(size=(4,4))
    U = ctrl @ expm(1j*.08*(A+dag(A))/2)
    def image(p,c):
        z = kron([p,I] if c==0 else [I,p])
        return np.trace((dag(U)@z@U).reshape(2,2,2,2),axis1=0,axis2=2)/2
    for c in [0,1]:
        m=np.array([[np.vdot(q,image(p,c)).real/2 for q in P] for p in P])
        assert min(svd(m,compute_uv=False)) > 1.e-5
    X,Y,Z=P
    d = 16
    ops=[[kron(p if j==i else I for j in range(4)) for p in P] for i in range(4)]
    D = (ops[0][0]+.35*ops[2][2]+.7*ops[0][2]@ops[2][1])*w
    G = -h*(ops[1][0]+ops[3][0]+ops[1][2]@ops[3][2])
    e,V=eigh(D+G)
    p=[item for t in ops for item in t]
    F=np.kron(U,U)
    a=parent(e,[dag(V)@B@V for B in p])
    b=parent(e,[dag(F@V)@B@(F@V) for B in p])
    ev,R=eigh(a)
    assert ev[1]>0
    z=R[:,1:]/np.sqrt(ev[1:])
    ratios=eigvalsh(dag(z)@b@z)
    assert min(ratios)>0
    # Verify equivariance, including degeneracies if present.
    f,W=eigh(F@(D+G)@dag(F))
    K=parent(f,[dag(W)@B@W for B in p])
    T=dag(W)@F@V
    S=np.kron(T,T.conj())
    err=norm(S@b@dag(S)-K)
    print(f"data strength={w}, auxiliary strength={h}, full form ratios "
          f"[{ratios.min():.4g},{ratios.max():.4g}], conjugation residual {err:.2g}")
    assert err<1.e-7


if __name__=="__main__":
    for w,h in [(.7,.2),(.3,1.4),(1.7,.7)]:
        test(w,h)
