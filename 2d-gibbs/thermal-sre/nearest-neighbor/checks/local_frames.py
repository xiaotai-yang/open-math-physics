"""Finite identities for the input frames, thermal tests, and a flag power."""
from itertools import product
import numpy as np

from identities import adj,check,matrix,polar,vector,rng
from scale_identities import positive_power,tensor,hermitian
from circuit_cost import matrix_exp


def haar(d):
    z=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    u,r=np.linalg.qr(z)
    return u*(np.diag(r)/np.abs(np.diag(r)))


def chain():
    # Three blocks, with indices 0--1 and 2--3 paired across their boundaries.
    pair=np.eye(2).reshape(-1)/np.sqrt(2)
    start=np.kron(pair,pair)
    for trial in range(18):
        u,v,w=haar(2),haar(4),haar(2)
        y=tensor([u,v,w])@start
        a=vector(16)
        b=a.reshape(2,4,2)
        b=np.einsum("ia,abc->ibc",adj(u),b)
        b=np.einsum("ibc,rb->irc",b,adj(v)).reshape(2,2,2,2)
        b=np.einsum("ijka,la->ijkl",b,adj(w))
        calc=np.einsum("iikk",b)/2
        check(calc,np.vdot(y,a))
        check(abs(calc)**2,np.vdot(y,np.outer(a,a.conj())@y).real)
    # Averaging the three independent local rotations can be replaced by Weyl twirls.
    w=[np.eye(2),np.diag([1.,-1.]),np.array([[0.,1.],[1.,0.]])]
    w.append(w[1]@w[2])
    twirled=0.
    for word in product(w,repeat=4):
        v=tensor(word)@y
        twirled+=np.outer(v,v.conj())/256
    check(twirled,np.eye(16)/16)
    print("Sequential pair contraction and the exact product twirl of a three-block frame checked.")


def moments():
    # Two columns per contraction and arbitrary entanglement with the incoming leg.
    d=8
    v=vector(2*d).reshape(2,d).T
    x=[]
    for _ in range(4):
        b=np.zeros((d,d),complex)
        j=len(x)
        b[:,2*j:2*j+2]=v
        x.append(b)
    pred=np.zeros((4,4))
    for i,a in enumerate(x):
        for j,b in enumerate(x):
            pos=(1+abs(np.vdot(a,b))**2)/(d*d-1)
            neg=(np.trace(a@adj(a)@b@adj(b))+np.trace(adj(a)@a@adj(b)@b)).real/(d*(d*d-1))
            pred[i,j]=pos-neg
            if pred[i,j]>(1+(i==j))/(d*d-1)+1.e-14:
                raise ArithmeticError("Fourth-moment upper bound failed.")
    # An independent Monte Carlo diagnostic at a fixed seed, not a proof of the bound.
    out=np.array([[abs(np.vdot(b,u))**2 for b in x] for u in (haar(d) for _ in range(8192))])
    if np.max(np.abs(out.T@out/len(out)-pred))>.003:
        raise ArithmeticError("Unexpected Haar moment deviation.")
    print("Contraction moment formula checked against 8192 seeded Haar draws.")


def thermal():
    x=np.array([[0.,1.],[1.,0.]])
    z=np.diag([1.,-1.])
    i=np.eye(2)
    k=tensor([x,z,i])+.79*tensor([i,x,z])+.42*tensor([z,i,x])
    e,u=np.linalg.eigh(k)
    gap=e[:,None]-e[None,:]
    b=haar(8)
    row=b@tensor([i,(i-z)/2,i])@adj(b)
    y=b[:,0]
    check(row@y,np.zeros(8))
    for g in (2.,4.,8.,16.):
        logistic=lambda w:np.exp(-np.logaddexp(0.,-2*w))
        m=logistic(g+gap)-logistic(gap-g)
        cut=u@(m*(adj(u)@row@u))@adj(u)
        for t in (0.,.3,.7,1.):
            s=matrix_exp(-t*k/2)
            f=u@((np.exp(-t*gap/2)*m)*(adj(u)@row@u))@adj(u)
            check(f@s,s@cut)
            check(f@(s@y),s@(cut-row)@y)
            norm=np.linalg.norm(s@y)**2
            check(norm,np.vdot(y,matrix_exp(-t*k)@y).real)
            check(np.trace(s@s),sum(np.linalg.norm(s@c)**2 for c in b.T))
    print("Filtered physical and copy equations checked on 16 noncommuting temperature and cutoff pairs.")


def powers():
    for n in (2,4,7):
        u=haar(2*n)
        p=np.diag([1]*n+[0]*n)
        w=(2*p-np.eye(2*n))@adj(u)@(np.eye(2*n)-2*p)@u
        base=(2*np.eye(2*n)+w+adj(w))/4
        a=u[:n,:n]
        check(base@p,p@base)
        for k in (1,2,5,32):
            check(np.linalg.matrix_power(base,k)[:n,:n],np.linalg.matrix_power(np.eye(n)-adj(a)@a,k))
    # Polynomial column synthesis by peeling its leading vectors.
    for n in (1,2,7,11):
        gates=[]
        coeff=vector(2)[None,:]
        for _ in range(n):
            v=vector(2)
            p=np.outer(v,v.conj())
            gates.append(p)
            coeff=np.vstack((coeff@(np.eye(2)-p).T,np.zeros(2)))+np.vstack((np.zeros(2),coeff@p.T))
        original=coeff.copy()
        peeled=[]
        for _ in range(n):
            v=coeff[-1]/np.linalg.norm(coeff[-1])
            p=np.outer(v,v.conj())
            check(p@coeff[0],np.zeros(2),1.e-8)
            peeled.append(p)
            coeff=coeff[:-1]@(np.eye(2)-p).T+coeff[1:]@p.T
        for t in (.04,.31,1.28,5.2):
            z=np.exp(1j*t)
            x=coeff[0]
            for p in reversed(peeled):
                x=(np.eye(2)+(z-1)*p)@x
            check(x,sum(c*z**k for k,c in enumerate(original)),1.e-8)
    print("Complementary powers on 12 contractions and four two-component polynomial factorizations checked.")


if __name__=="__main__":
    for f in (chain,moments,thermal,powers):
        f()
