"""Small-matrix tests of the uniform grid estimate and the work-square rule."""
import numpy as np
from scipy.linalg import expm
from thermal import rand_h,kron,norm,adj,rapid,propagate
from ports import rand_u,unit,hermfun,embed
from collections import defaultdict

def proj(v):return np.outer(v,v.conj())

def checks(seed=6109):
    rng=np.random.default_rng(seed)
    r=defaultdict(list)
    def test(tag,x,tol=1.e-8):
        s=float(np.max(abs(x)))
        r[tag].append(s);assert s<tol,(tag,s)
    penalties=[];weak=[]
    for _ in range(8):
        a=rand_h(2,rng)
        b=rand_h(2,rng)
        c=rand_h(2,rng)
        h=kron(a,np.eye(4))+kron(np.eye(2),b,np.eye(2))+kron(np.eye(4),c)
        S=expm(-h/2)
        p=.19*kron(rand_h(4,rng),np.eye(2))
        z=.083*kron(np.eye(2),rand_h(4,rng))
        u,v=propagate(h,p,rapid)
        u1,v1=propagate(h+p,z,rapid)
        # Model a restricted update by a small local missing contribution.
        u0,v0=propagate(h,z,rapid)
        A0=adj(v)@S@u
        A1=adj(v0)@A0@u0
        Z=adj(u@u0)@u@u1
        F=np.linalg.inv(v@v1)@v@v0
        test("two updates",A1-adj(F)@expm(-(h+p+z)/2)@adj(Z))
        P=adj(F)@adj(u1)
        C=Z@np.linalg.inv(v1)
        test("update orientation",P@A0-A1@C)
        test("B on the input side",P@A0@np.linalg.inv(C)-A1)
        # A register selected by two blank halves realizes the normalized partial trace.
        U=rand_u(8,rng)
        bell=np.eye(2).ravel()/np.sqrt(2.)
        block=kron(np.eye(4),bell[:,None])
        test("trace by a scratch pair",adj(block)@kron(U,np.eye(2))@block-
             np.trace(U.reshape(4,2,4,2),axis1=1,axis2=3)/2)
        # Preparing a prescribed vector from a non-clean unitary extension.
        v0=unit(rand_u(4,rng)[:,0])
        v0*=-np.exp(-1j*np.angle(v0[0]))
        u0=np.eye(4)[:,0]
        H=np.eye(4)-2*proj(unit(u0-v0))
        test("data reflection",H@u0-v0)
        test("data reflection unitarity",adj(H)@H-np.eye(4))
        # A strongly noncommuting isolated cell with an arbitrary weak word at its input.
        h0=1.7*rand_h(8,rng)
        v=rand_u(8,rng)
        positive=np.eye(8)+.44*(v+adj(v))/2
        T=hermfun(positive,.5)
        S=expm(-h0/2)
        YY=np.linalg.solve(hermfun(S@positive@S,.5),S@T)
        test("cell polar conversion",S@positive@S-YY@T@S@S@T@adj(YY))
        test("cell polar unitarity",YY@adj(YY)-np.eye(8))
        # Restore a 2-qubit work interval in its own correlated Gibbs ensemble.
        h0=kron(rand_h(4,rng),np.eye(4))+kron(np.eye(4),rand_h(4,rng))
        g=.35*embed(rand_h(4,rng),(1,2),4)
        _,v=propagate(h0,g,rapid)
        left=np.trace(h0.reshape(4,4,4,4),axis1=1,axis2=3)/4
        right=np.trace(h0.reshape(4,4,4,4),axis1=0,axis2=2)/4
        a,ua=np.linalg.eigh(left);b,ub=np.linalg.eigh(right)
        vectors=adj(v)@kron(ua,ub)
        weights=np.exp(-(a[:,None]+b[None,:])).ravel()
        x=(vectors*weights)@adj(vectors)
        ref=expm(-(h0+g))
        test("correlated work-square law",x/np.trace(x)-ref/np.trace(ref))
        wrong=adj(v)@kron(expm(-left),np.eye(4))@v
        penalties.append(norm(wrong/np.trace(wrong)-ref/np.trace(ref)))
        # Weak whole-boundary example; PPT is checked here only on one-qubit halves.
        J=kron(1.6*rand_h(2,rng),np.eye(2))+kron(np.eye(2),2.3*rand_h(2,rng))
        u,v=propagate(J,.12*rand_h(4,rng),rapid)
        sigma=v@adj(v)
        g=sigma.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
        weak.append(np.linalg.eigvalsh(g)[0])
        assert weak[-1]>0
    assert min(penalties)>1.e-4
    return r,float(min(penalties)),float(min(weak))

if __name__=="__main__":
    r,p,q=checks()
    for k,v in r.items():print(f"{k:<36s} n={len(v):4d} max={max(v):.3g}")
    print("Total",sum(len(v) for v in r.values()))
    print("Minimum error using an empty work Hamiltonian",p)
    print("Minimum partial transpose eigenvalue in the two-site controls",q)
