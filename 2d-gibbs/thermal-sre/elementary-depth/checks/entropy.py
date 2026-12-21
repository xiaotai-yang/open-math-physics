"""Checks for the entropy comparison and the geometric insertion argument.

These finite tests do not address decay rates or the circuit depth theorem.
"""
from collections import defaultdict
from itertools import product
import numpy as np
from scipy.linalg import expm
from thermal import adj,kron,norm,rand_h
from ports import rand_u

def marginal(r,n,sites):
    rest=sorted(set(range(n))-set(sites))
    perm=list(sites)+rest
    m=2**len(sites)
    v=r.reshape([2]*(2*n)).transpose(perm+[i+n for i in perm])
    return np.trace(v.reshape(m,2**n//m,m,2**n//m),axis1=1,axis2=3)

def entropy(r):
    p=np.linalg.eigvalsh(r)
    p=p[p>1e-14]
    return -float(p@np.log(p))

def glog(a):
    d,u=np.linalg.eigh(a)
    return (u*np.log(d))@adj(u)

def check(seed=1229):
    rng=np.random.default_rng(seed)
    res=defaultdict(list)
    def test(k,x,tol=3e-9):
        err=float(np.max(np.abs(x)))
        res[k].append(err)
        assert err<=tol,(k,err)
    def mat(k):return expm(.6*rand_h(k,rng))@rand_u(k,rng)
    def rho(k):
        a=mat(k)
        return a@adj(a)/np.trace(a@adj(a))
    n=24
    for _ in range(n):
        ps=rng.dirichlet([1.,1.,1.])
        # Marginals are ordered R, B, T, D. The plus trial here uses
        # product of the two requested marginals with J_R = R.
        rhos=[rho(16) for i in range(3)]
        plus=[kron(marginal(r,4,[0]),marginal(r,4,[1,2,3])) for r in rhos]
        avg=lambda states:sum(p*r for p,r in zip(ps,states))
        def meanS(states,sites):
            return sum(p*entropy(marginal(r,4,sites)) for p,r in zip(ps,states))
        def Sbar(states,sites):return entropy(marginal(avg(states),4,sites))
        chi=lambda states,sites:Sbar(states,sites)-meanS(states,sites)
        original=Sbar(rhos,[0,1])
        cost=original-Sbar(rhos,[1])-meanS(rhos,[0,1,2,3])+meanS(rhos,[1,2,3])
        gain=chi(rhos,[1])
        test("entropy transfer identity",original-cost-
            (meanS(rhos,[0,1,2,3])-meanS(rhos,[1,2,3])+meanS(rhos,[1])+gain))
        test("information cost nonnegative",min(cost,0))
        test("Holevo gain lower bound",min(chi(plus,[0,1])-gain,0))
        for r,s in zip(rhos,plus):
            test("first marginal retained",marginal(r-s,4,[1,2,3]))
            test("second marginal retained",marginal(r-s,4,[0]))
        # Overlap repair with unrelated two-qubit marginals on J.
        x,y=rho(8),rho(8)
        a=marginal(x,3,[1,2]);b=marginal(y,3,[0,1])
        e,u=np.linalg.eigh(a-b)
        M=b+(u*np.maximum(e,0))@adj(u)
        xi=abs(e).sum()/2
        test("repair mass",np.trace(M)-1-xi)
        x0=(x+kron(rho(2),M-a))/(1+xi)
        y0=(y+kron(M-b,rho(2)))/(1+xi)
        test("repaired marginals agree",marginal(x0,3,[1,2])-marginal(y0,3,[0,1]))
        test("repaired density positive",min(0.,np.linalg.eigvalsh(x0)[0],np.linalg.eigvalsh(y0)[0]))
        # Two arms, each with a terminal, a neighboring site and an inward site.
        eye=np.eye(2)
        bell=np.array([1.,0.,0.,1.])/np.sqrt(2)
        phi=np.outer(bell,bell)
        rearrange=lambda z:kron(z,np.eye(16)).reshape([2]*12).transpose(
                   0,2,3,1,4,5,6,8,9,7,10,11).reshape(64,64)
        plus_op=rearrange(np.sqrt(1.02)*np.eye(4))
        minus_op=rearrange(np.sqrt(.02)*np.eye(4)+(np.sqrt(2.02)-np.sqrt(.02))*phi)
        W=kron(kron(mat(4),mat(2)),kron(mat(4),mat(2)))
        V=kron(kron(eye,mat(4)),kron(eye,mat(4)))
        def hs2(x):return np.vdot(x,x).real
        gap=hs2(W@plus_op@V)-hs2(W@minus_op@V)
        test("positive terminal comparison",min(gap,0))
        test("right position of terminal weight",W@minus_op@V-W@V@minus_op)
        left,right=np.linalg.qr(mat(4))[0],np.linalg.qr(mat(4))[0]
        # Derivative of log(MM*) for M'=AM+MB at a non-normal matrix M.
        m=left@mat(4)@right
        a=1j*rand_h(4,rng);b=rand_h(4,rng)+1j*rand_h(4,rng)
        gram=m@adj(m)
        w,u=np.linalg.eigh(gram)
        Y=adj(m)@((u*w**-.5)@adj(u))
        delta=np.log(w[:,None]/w[None,:])
        f=np.ones_like(delta)
        ok=abs(delta)>1e-9
        f[ok]=delta[ok]/(2*np.sinh(delta[ok]/2))
        J=glog(gram)
        exact=a@J-J@a+u@(f*(adj(u)@adj(Y)@(b+adj(b))@Y@u))@adj(u)
        def logat(t):
            q=expm(t*a)@m@expm(t*b)
            return glog(q@adj(q))
        dt=2e-5
        test("left Gram log derivative",exact-(logat(dt)-logat(-dt))/(2*dt),1e-8)
    # Entangling two terminals can give the opposite sign.
    bad=rearrange(np.eye(4)+4*phi)
    bad_gap=hs2(plus_op@bad)-hs2(minus_op@bad)
    assert bad_gap < -1
    # A local insertion must be conjugated by all later retained gates.
    errs=[]
    for _ in range(8):
        gs=[kron(np.eye(2**j),mat(4),np.eye(2**(3-j))) for j in range(4)]
        zero=np.eye(32)[:,0]
        def unit(x):return x/np.linalg.norm(x)
        def ordered(subset):
            z=np.eye(32)
            for i in sorted(subset):z=gs[i]@z
            return z
        for bits in product([0,1],repeat=4):
            s={i for i,x in enumerate(bits) if x}
            for j in set(range(4))-s:
                suffix=ordered([i for i in s if i>j])
                b=suffix@gs[j]@np.linalg.inv(suffix)
                before=unit(ordered(s)@zero)
                after=unit(ordered(s|{j})@zero)
                test("single insertion in inherited order",unit(b@before)-after)
                if j+1 in s:errs.append(np.linalg.norm(unit(gs[j]@before)-after))
    assert min(errs)>1.e-4
    return res,bad_gap,min(errs)

if __name__=="__main__":
    r,g,e=check()
    for label,a in r.items():print(f"{label:<39s} n={len(a):4d} max={max(a):.4g}")
    print("Total",sum(map(len,r.values())))
    print("Sign gap with a forbidden joint gate",g)
    print("Smallest discrepancy omitting an overlapping suffix",e)
