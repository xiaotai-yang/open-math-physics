"""Checks of the thermal comparison and physical implementation identities."""
import numpy as np
from scipy.linalg import expm, expm_frechet, norm
from scipy.integrate import quad, solve_ivp
from numpy.polynomial.legendre import leggauss
from itertools import product
from math import prod, factorial
from fractions import Fraction as F

rng=np.random.default_rng(227813)
ident=np.eye(2)
sx=np.array([[0.,1.],[1.,0.]])
sy=np.array([[0.,-1j],[1j,0.]])
sz=np.diag([1.,-1.])


def kron(*mats):
    z=np.eye(1)
    for m in mats:
        z=np.kron(z,m)
    return z


def analytic_test():
    n=4
    K0=0.37*np.kron(sz,sx)+np.kron(ident,sy)-.7*np.kron(sx,sz)
    X=.71*np.kron(sx,sx)-.38*np.kron(sz,sy)
    c=1/(2*quad(lambda u:np.exp(-np.cosh(u)),0.,7,epsabs=1e-14)[0])
    pts,wt=leggauss(160)
    grid,weight=7*pts,7*wt*c
    def generators(K):
        vals, vecs=np.linalg.eigh(K)
        diff=vals[:,None]-vals[None,:]
        val_X=vecs.conj().T@X@vecs
        out=[]
        for shift in [0,0.5j]:
            mu=weight*np.exp(-np.cosh(grid+shift))
            # Integrate inner conjugation exactly in the energy basis.
            u=grid[:,None,None]
            y=u*diff
            ratio=-1j*u*np.exp(0.5j*y)*np.sinc(y/(2*np.pi))
            kernel=(mu[:,None,None]*ratio).sum(axis=0)
            out.append(vecs@(val_X*kernel)@vecs.conj().T)
        return out
    maximum=0.
    for t in np.linspace(0,1,19):
        K=K0+t*X
        S,Sprime=expm_frechet(-K/2,-X/2)
        A,B=generators(K)
        maximum=max(maximum,norm(A+A.conj().T),norm(Sprime-(-A@S+S@B)))
    assert maximum<2e-12
    print(f"Local gauge derivative and antisymmetry residual {maximum:.3g}")
    def ode(t,vec):
        U,V=vec.reshape(2,n,n)
        A,B=generators(K0+t*X)
        return np.stack([U@A,V@B]).ravel()
    ans=solve_ivp(ode,(0.,1.),np.stack([np.eye(n),np.eye(n)]).astype(complex).ravel(),
                  rtol=1e-12,atol=1e-13,method="DOP853")
    U,V=ans.y[:,-1].reshape(2,n,n)
    err=max(norm(U@expm(-(K0+X)/2)-expm(-K0/2)@V),
            norm(V.conj().T@expm(-K0)@V-expm(-K0-X)))
    assert err<5e-11
    print(f"Full flow and physical Gram residual {err:.3g}")


def path_test():
    A=kron(sx,sy,ident)
    D=kron(ident,sz,sx)
    P=kron(sz,ident,ident)
    Q=kron(ident,ident,sz)
    H0=A+D
    H1=H0+Q
    roots,weights=leggauss(12)
    def tau(H,t,O):
        U=expm(1j*t*H)
        return U@O@U.conj().T
    def ad(X,Y):
        return X@Y-Y@X
    def integrate(t,fn):
        return (t/2)*sum(w*fn((x+1)*t/2) for x,w in zip(roots,weights))
    maximum=0
    for sig in (1,-1):
        for t in (.16,.65,1.11):
            fun=lambda x:tau(H1,sig*(t-x),tau(H0,sig*x,
                             ad(P,tau(H0,-sig*x,Q))))
            first=-1j*sig*integrate(t, fun)
            second=tau(H1,sig*t,P)-tau(H0,sig*t,P)
            maximum=max(maximum,norm(first-second))
            fun2=lambda x:tau(H0-A,-sig*(t-x),ad(P,ad(A,tau(H0,-sig*x,Q))))
            maximum=max(maximum,norm(-1j*sig*integrate(t,fun2)-ad(P,tau(H0,-sig*t,Q))))
    assert maximum<5e-12
    print(f"Duhamel orientation and propagation recursion residual {maximum:.3g}")
    count=0
    for m in range(1,7):
        for exps in product(range(3),repeat=m):
            left=prod(F(1,m-j+sum(exps[j:])) for j in range(m))
            right=prod(F(m-j,m-j+sum(exps[j:])) for j in range(m))/factorial(m)
            assert left==right
            count+=1
    print(f"Ordered simplex moment tests {count}")


def algebra():
    def unitary(n):
        return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
    def prodm(seq):
        a=np.eye(8)
        for g in seq:
            a=g@a
        return a
    err=0
    for _ in range(96):
        gates=[np.eye(8)+.01*unitary(8) for i in range(5)]
        W=unitary(8)
        T=W.conj().T@prodm(gates)@W
        Ti=np.linalg.inv(T)
        Qs=[]
        for i in range(3):
            P=kron(*[(ident-sz)/2 if j==i else ident for j in range(3)])
            Qs.append(T@P@Ti)
        for mask in range(1,8):
            rows=[q for i,q in enumerate(Qs) if (1<<i)&mask]
            H=sum(q.conj().T@q for q in rows)
            chi=max(sum(norm(u@v.conj().T-v.conj().T@u,2)
                        for v in rows if v is not u) for u in rows)
            assert np.linalg.eigvalsh(H@H-(1-chi)*H)[0]>-1e-11
        # Inserting a gate out of order.
        idx=int(rng.integers(5))
        old=prodm(gates[:idx]+gates[idx+1:])
        later=prodm(gates[idx+1:])
        B=later@gates[idx]@np.linalg.inv(later)
        err=max(err,norm(prodm(gates)-B@old))
        old=old@W[:,0]
        v=old/norm(old)
        u=B@v/norm(B@v)
        f=np.vdot(u,v)
        z=np.exp(1j*np.arccos(1-1/(2*abs(f)**2)))
        w=1-1/(1+(z-1)*abs(f)**2)
        def phase(ray,letter,vec):
            return vec+(letter-1)*np.vdot(ray,vec)*ray
        target=phase(v,w,phase(u,z,v))
        err=max(err,norm(target-(z-1)*f*u))
        # Amplitude amplification with one step.
        A=unitary(16)
        Pi=np.diag([1]*8+[0]*8)
        ref=np.eye(16)-2*Pi
        B=A[:8,:8]
        acc=-A@ref@A.conj().T@ref@A
        err=max(err,norm(acc[:8,:8]-3*B+4*B@B.conj().T@B))
    assert err<1e-11
    print(f"672 sublist gaps, 96 phase, ratio and block trials, max residual {err:.3g}")


def zeros():
    for q in (2,3,4):
        allwords=list(product(range(q),repeat=3))
        ordered=sorted(allwords,key=lambda w:-w.count(0))
        perm=dict(zip(ordered,allwords))
        assert len(set(perm.values()))==q**3
        assert all(perm[w][0]==0 for w in ordered if w.count(0)>=2)
        # Dynamic check of the smallest possible number of bad inputs.
        costs=[0]+[1]*(q-1)
        for t in range(1,14):
            costs=[min(sum(costs[i] for i in w) for w in ordered if perm[w][0]==a)
                   for a in range(q)]
            assert costs[0]==0 and min(costs[1:])>=2**t
        print(f"Reversible ternary tree q={q}, h=13 requires >= {min(costs[1:])} nonzero inputs.")


if __name__=="__main__":
    analytic_test()
    path_test()
    algebra()
    zeros()
    print("Thermal comparison and correction checks passed.")
