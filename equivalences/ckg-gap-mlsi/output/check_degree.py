"""Finite tests of the degree and entropy arguments.

Verify the Bernoulli replacement interpolation in two representations
and the high-degree bandwidth in a classical model. Requires NumPy
and SciPy. No large-volume inference is made.
"""
from itertools import product,combinations
from math import comb,prod
import numpy as np
from scipy.special import expit,softmax
from scipy.linalg import eigh,expm,qr
from check_sector import P,dag,kron,norm


def replacements(n,rng):
    d=2**n
    U=[np.eye(2),*P]
    words=list(product(range(4),repeat=n))
    pauli={u:kron(U[j] for j in u) for u in words}
    degree={u:sum(j!=0 for j in u) for u in words}
    H=sum(.12*rng.normal()*pauli[u] for u in words if degree[u]<=2)
    rho=expm(-H)
    rho/=np.trace(rho)
    w=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    w=w@dag(w)
    w/=np.trace(w)
    def product_marginal(S):
        order=list(S)+[i for i in range(n) if i not in S]
        order=order+[j+n for j in order]
        def reshape(a):
            p=2**len(S)
            return a.reshape((2,)*(2*n)).transpose(order).reshape(p,d//p,p,d//p)
        A=np.trace(reshape(w),axis1=1,axis2=3)
        B=np.trace(reshape(rho),axis1=0,axis2=2)
        inv=np.argsort(order)
        return np.kron(A,B).reshape((2,)*(2*n)).transpose(inv).reshape(d,d)
    averages=[]
    for s in range(n+1):
        averages.append(sum(product_marginal(S) for S in combinations(range(n),s))/comb(n,s))
    err=0.
    for k in range(n+1):
        X=sum(rng.normal()*pauli[u] for u in words if degree[u]<=k)
        dots=np.array([np.trace(v@X) for v in averages])
        f=lambda p:sum(comb(n,m)*p**m*(1-p)**(n-m)*dots[m] for m in range(n+1))
        est=sum(f(i/n)*prod((n-j)/(i-j) for j in range(k+1) if i!=j) for i in range(k+1))
        err=max(err,abs(est-np.trace(w@X)))
    assert err < 1.e-10
    print(f"n={n} Bernoulli interpolation error {err:.4g}")


def classical(n,rng):
    x=np.arange(2**n)
    z=2*((x[:,None]>>np.arange(n))&1)-1
    E=z@rng.uniform(-.5,.5,n)+np.sum(z*np.roll(z,1,axis=1)*rng.uniform(-.5,.5,n),axis=1)
    mu=softmax(-E)
    basis=[S for k in range(n+1) for S in combinations(range(n),k)]
    Q,R=qr(np.stack([np.prod(z[:,S],axis=1) for S in basis],axis=1)*np.sqrt(mu)[:,None])
    K=np.zeros((len(x),len(x)))
    for i in range(n):
        y=x^(1<<i)
        p=expit(E-E[y])
        K[x,x]+=p
        K[x,y]-=np.sqrt(p*p[y])
    weight=np.array(list(map(len,basis)))
    A=Q.T@K@Q
    bandwidth_err=abs(A[abs(weight[:,None]-weight[None,:])>3]).max()
    assert bandwidth_err<1.e-10
    W=np.diag(weight[1:].astype(float))
    L=A[1:,1:]
    exact=eigh(W,L,eigvals_only=True)[-1]
    ratios=[]
    for k in range(1,n+1):
        i=(weight<k).sum()
        ratios.append(k/eigh(A[i:,i:],eigvals_only=True)[0])
        assert eigh(A[:i,:i],eigvals_only=True)[-1] < 3*k+1.e-9
    assert max(ratios)<=exact*(1+1.e-8)
    print(f"n={n} degree bandwidth error {bandwidth_err:.3g}, "
          f"pure ratio {max(ratios):.5g}, expected ratio {exact:.5g}")


if __name__=='__main__':
    rng=np.random.default_rng(442)
    for n in [2,3,4]:
        replacements(n,rng)
    for n in [6,7,8]:
        classical(n,rng)
