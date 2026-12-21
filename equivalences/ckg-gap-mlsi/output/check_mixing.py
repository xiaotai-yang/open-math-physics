"""Check the fixed-rotation finite-time identity in mixing.tex.

The computation compares the unaveraged non-Hermitian drift to the
Hermitian parent and checks the actual positive remainder in the physical
state channel. The rotation integral is evaluated using its analytic
Fourier transform. Requires NumPy and SciPy.
"""
from itertools import product
import numpy as np
from scipy.linalg import expm
from scipy.special import ndtr
from check_sector import dag,vec,kron,P,smallest,norm,eigh


def test(n,centers,strength,rng):
    d=2**n
    seeds=[[kron(p if j==i else np.eye(2) for j in range(n)) for p in P] for i in range(n)]
    H=sum(rng.normal()*p for row in seeds for p in row)
    for j in range(n-1):
        H=H+sum(rng.normal()*a@b for a,b in product(seeds[j],seeds[j+1]))
    e,U=eigh(H*strength/norm(H,2))
    w=np.exp(-e/2)
    w=w/norm(w)
    freqs=e[:,None]-e[None,:]
    z=vec(freqs)
    m=(z[:,None]+z[None,:])/2
    gram=np.exp(-(z[:,None]-z[None,:])**2/8)*(ndtr(-m-.5)+np.exp(-m)*ndtr(m-.5))
    T=sum((vec(dag(U)@a@U).conj()[:,None]*vec(dag(U)@a@U)[None,:]*gram)
          for i in centers for a in seeds[i])
    T=T.reshape(d,d,d,d).transpose(1,3,0,2).reshape(d*d,d*d)
    G=(T@vec(np.eye(d))).reshape(d,d)
    B=G*w[:,None]/(w[:,None]+w[None,:])
    L=T-np.kron(dag(B),np.eye(d))-np.kron(np.eye(d),B.T)
    kms=vec(np.sqrt(w[:,None]*w[None,:]))
    right=np.tile(w,d)
    K=-L*kms[:,None]/kms[None,:]
    Z=-L*right[:,None]/right[None,:]
    avg=1/np.cosh((z[:,None]-z[None,:])/4)
    err=0.
    rem=1.
    for t in [.01,.6,3.,8.]:
        W=expm(-t*dag(Z))
        loss=W*avg
        exact=expm(-t*K)
        err=max(err,norm((loss+dag(loss))/2-exact))
        A=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        for amp in [A,np.diag(w)+.001*A]:
            y=amp/norm(amp)
            y0=(W@vec(y)).reshape(d,d)
            a=(expm(t*dag(L))@vec(y@dag(y))).reshape(d,d)
            rem=min(rem,smallest(a-y0@dag(y0)))
            assert 1-np.vdot(vec(y),exact@vec(y)).real <= t*np.vdot(vec(y),K@vec(y)).real+1.e-10
    assert err<2.e-8 and rem>-2.e-8
    print(f"n={n} centers={centers} strength={strength}, error {err:.3g}, minimum remainder {rem:.3g}")


if __name__=="__main__":
    rng=np.random.default_rng(12)
    for n,strength in product([2,3],[.7,2.,7.]):
        test(n,[0],strength,rng)
        test(n,list(range(n)),strength,rng)
