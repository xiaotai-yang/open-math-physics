"""Relative modular cuts with a memory, KMS columns and conjugate pairs."""
import numpy as np
from scipy.linalg import expm, eigh, norm
from check_sector import dag, vec, kron, P
from scipy.special import ndtr

rng = np.random.default_rng(417)


def mat(n):
    return rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))


def herm(a):
    return (a+dag(a))/2


def state(n, beta):
    a = herm(mat(n))
    b = expm(beta*a/norm(a))
    return b/np.trace(b)


def power(a,p):
    v,u=eigh(a)
    return (u*v**p)@dag(u)


def ptr(a,d):
    m=len(a)//d
    return np.trace(a.reshape(d,m,d,m),axis1=0,axis2=2)


def superop(T,x):
    return (T@vec(x)).reshape(x.shape)


def pairmap(T,S,x):
    d=round(T.shape[0]**.5)
    a=T.reshape(d,d,d,d)
    b=S.reshape(d,d,d,d)
    y=x.reshape(d,d,d,d)
    return np.einsum('ijab,klce,acbe->ikjl',a,b,y,
                     optimize=True).reshape(x.shape)


def check(d,m):
    # Diagonalize the Hamiltonian, leave the memory in its random basis
    H=herm(mat(d))
    e,u=eigh(8*H/norm(H))
    w=np.exp(-e/2)
    w=w/norm(w)
    rho=np.diag(w*w)
    z=vec(e[:,None]-e[None,:])
    v=(z[:,None]+z[None,:])/2
    gram=(np.exp(-(z[:,None]-z[None,:])**2/8)*
          (ndtr(-v-.5)+np.exp(-v)*ndtr(v-.5)))
    seeds=[dag(u)@herm(mat(d))@u for _ in range(3)]
    T=sum(vec(b).conj()[:,None]*vec(b)[None,:]*gram for b in seeds)
    T=T.reshape(d,d,d,d).transpose(1,3,0,2).reshape(d*d,d*d)
    B=superop(T,np.eye(d))*w[:,None]/(w[:,None]+w[None,:])
    L=T-kron([dag(B),np.eye(d)])-kron([np.eye(d),B.T])
    k=vec(np.sqrt(w[:,None]*w[None,:]))
    K=-L*k[:,None]/k[None,:]
    assert norm(K-dag(K))<1.e-10
    a=state(d*m,7)
    eta=ptr(a,d)
    R=kron([rho,eta])
    a0,U=eigh(a)
    r0,V=eigh(R)
    c=dag(U)@V
    X=power(a,.5)
    s=np.log(a0[:,None]/r0[None,:])
    x=np.sqrt(a0[:,None])*c
    rel=np.vdot(x,s*x).real
    assert abs(rel-np.trace(a@((U*np.log(a0))@dag(U)-
                            (V*np.log(r0))@dag(V))).real)<2e-10
    # z(t) = exp(it relative modular generator) sqrt(a)
    for t in [-.8,.12,1.7]:
        zt=U@(x*np.exp(1j*t*s))@dag(V)
        test=power(a,1j*t)@X@power(R,-1j*t)
        assert norm(zt-test)<1e-10
        assert norm(ptr(dag(zt)@zt,d)-eta)<1e-10
        A=herm(mat(d))
        A=kron([A@np.diag(1/w),np.eye(m)])
        def jump(v):
            return power(R,-1j*v)@A@power(R,1j*v)
        def q(v):
            return power(a,1j*v)@jump(v)@power(a,-1j*v)@X
        v=.37
        rows=jump(v)@zt-zt@dag(jump(v))
        lhs=power(a,1j*v)@rows@power(R,1j*t)@power(a,-1j*(v+t))
        assert norm(lhs-(q(v)-dag(q(v+t))))<1.e-7
        assert norm(q(v-.5j)-dag(q(v)))<1.e-7
    for h in [.05,1.,3.,6.,9.]:
        Z=x*np.exp(-np.cosh((s-h)/8))
        cut=Z*(s>=h/2)
        P0=dag(cut)@cut
        ev,vecs=eigh(P0)
        basis=vecs[:,ev>1e-12]
        W=V@basis
        proj=W@dag(W)
        mass=np.trace(R@proj).real
        assert mass<=np.exp(-h/2)+1e-9
        C=ptr(kron([rho,np.eye(m)])@proj,d)
        b,u=eigh(C)
        u=u[:,b<=np.exp(-h/4)]
        Q=kron([np.eye(d),u@dag(u)])
        b,u=eigh(Q@proj@Q)
        proj2=u[:,b>=.5]@dag(u[:,b>=.5])
        assert np.max(eigh(ptr(kron([rho,np.eye(m)])@proj2,d),
                   eigvals_only=True))<=2*np.exp(-h/4)+1e-9

    # The conjugated Choi state and the heat trace identity
    psi=vec(np.diag(w))
    PP=np.outer(psi,psi)
    dual=vec(np.diag(1/w))
    err=0.
    for t in [.018,.21,.6]:
        T=expm(t*dag(L))
        z1=pairmap(T,T.conj(),PP)
        z2=pairmap(T@T,np.eye(d*d),PP)
        tr=np.trace(expm(-2*t*K))
        err=max(err,norm(z1-z2),abs(dual@z2@dual-tr),
                abs(dual@kron([rho,rho])@dual-1))
        vals,F=eigh(K)
        FF=(F/k[:,None]).T.reshape((-1,d,d))
        corrected=sum(np.exp(-2*t*q)*kron([a,a.conj()])
                      for q,a in zip(vals,FF))
        diag=np.kron(1/w,1/w)
        actual=diag[:,None]*z2*diag[None,:]
        assert norm(actual-corrected)<1e-7
    assert err<1e-8
    return err


if __name__ == "__main__":
    print("Maximum pair/trace residual",
           max(check(d,m) for m in [1,2,3] for d in [2,3,4]))
    print("Relative modular flow, right support, and memory checks passed.")
