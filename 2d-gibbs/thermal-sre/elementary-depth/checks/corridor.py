"""Local switch, exact list openings and two-port reductions on explicit small matrices."""
from thermal import kron,adj,norm,rand_h
from ports import rand_u,unit,hermfun,terminal
from collections import defaultdict
from scipy.linalg import expm
import numpy as np

def checks(seed=824):
    rng=np.random.default_rng(seed)
    results=defaultdict(list)
    bad=[]
    ratios=[]
    def test(tag,y,tol=2e-9):
        x=float(np.max(np.abs(y)))
        results[tag].append(x)
        assert x<tol,(tag,x)
    def E(x):
        return kron(np.trace(x.reshape(4,4,4,4),axis1=1,axis2=3)/4,np.eye(4))
    for rep in range(24):
        s=kron(expm(1.23*rand_h(4,rng)),expm(1.67*rand_h(4,rng)))
        v,u,v0,u0=expm(.35*rand_h(16,rng)),rand_u(16,rng),expm(.4*rand_h(16,rng)),rand_u(16,rng)
        A=adj(v)@s@u
        A0=adj(v0)@s@u0
        p=rand_u(16,rng)@expm(.01*rand_h(16,rng))
        c=np.linalg.inv(A)@p@A0
        x=np.linalg.inv(adj(v))@p@adj(v0)
        y=u@c@adj(u0)
        test("before cropping",x@s-s@y)
        test("whole-cell partial trace",E(x)@s-s@E(y))
        pp=adj(v)@E(x)@np.linalg.inv(adj(v0))
        cc=adj(u)@E(y)@u0
        test("returned to exterior frame",pp@A0-A@cc)
        # Negative control, coupling the retained and deleted cells.
        s1=s+.003*rand_h(16,rng)
        bad.append(norm(E(x)@s1-s1@E(np.linalg.solve(s1,x@s1))))
        # Five independently switchable positions.
        n=5
        L=[expm(.19*rand_h(2,rng))@rand_u(2,rng) for _ in range(n)]
        B=[expm(.32*rand_h(2,rng))@rand_u(2,rng) for _ in range(n)]
        P=[expm(.013*rand_h(2,rng))@rand_u(2,rng) for _ in range(n)]
        A=[p0@a@b for p0,a,b in zip(P,L,B)]
        U=[b@adj(b) for b in B]
        T=[x/norm(x) for x in U]
        p0=min(np.linalg.eigvalsh(x)[0] for x in T)/5
        l=1-p0/2
        dl=[x-p0*np.eye(2) for x in T]
        d=[x/l for x in dl]
        terms=[]
        for i in range(1,n):
            terms.append((i,[dl[0]]+dl[1:i]+[p0*np.eye(2)]+T[i+1:]))
            terms.append((0,[p0*np.eye(2)]+d[1:i]+[T[i]-d[i]]+T[i+1:]))
        terms.append((0,[p0*np.eye(2)+l**(n-1)*dl[0]]+d[1:]))
        ref=kron(*A)
        ref=ref@adj(ref)
        total=np.zeros_like(ref)
        for i,r in terms:
            assert min(np.linalg.eigvalsh(x)[0] for x in r)>-1e-13
            full=[]
            for j in range(n):
                if j==i:
                    d0=L[j]@hermfun(r[i],.5)@np.linalg.inv(L[j])
                    value=P[j]@d0@L[j]
                    full.append(value@adj(value))
                else:
                    bi=np.linalg.inv(B[j])
                    full.append(A[j]@bi@r[j]@adj(bi)@adj(A[j]))
            total+=kron(*full)*np.prod([norm(v) for v in U])
        test("one opening in each summand",total-ref)
        # Index order is exterior L, inner L, inner R, exterior R.
        # A large left and right bias with a small additional corridor entanglement.
        left,right=[rand_u(4,rng)@expm(.8*rand_h(4,rng)) for _ in range(2)]
        K=kron(left,right)
        phi=unit(kron(rand_u(2,rng)[:,0],rand_u(2,rng)[:,0])+.002*rand_u(4,rng)[:,0])
        T=K@kron(np.eye(2),phi[:,None],np.eye(2))
        W=adj(T)@T
        S0,B0=terminal(W)
        q=T@np.linalg.inv(S0)@np.linalg.inv(B0)
        test("individual corridor polar",q@B0@S0-T)
        test("corridor isometry",adj(q)@q-np.eye(4))
        ratios.append(norm(B0-np.eye(4)))
    # A vanishing trace defect with an order-one relative defect in a rare event.
    out=[]
    for e0 in [1.e-2,1.e-4,1.e-6,1.e-8]:
        # On an internal rare mode, each exterior zero letter is much more likely.
        # The joint event occurs at probability e0. The intrinsic weight is e0**.5.
        link=np.diag([e0**.5,1.,1.,1.])
        K=kron(link,link)
        state=np.diag([1.-e0,0.,0.,e0])
        prod=kron(np.diag([1.-e0,e0]),np.diag([1.-e0,e0]))
        def gram(t):
            return np.diag(
                [sum(t[2*i+j,2*i+j]*K[8*a+4*i+2*j+b,8*a+4*i+2*j+b]**2
                     for i in range(2) for j in range(2)) for a in range(2) for b in range(2)])
        w=gram(state)
        # symmetric diagonal product states obey the multiplicative cross-ratio bound
        # W00 W11 / W01 W10 <= ((1+delta)/(1-delta))**2.
        c0=w[0,0]*w[3,3]/(w[1,1]*w[2,2])
        delta=(np.sqrt(c0)-1)/(np.sqrt(c0)+1)
        out.append((e0,np.abs(state-prod).sum(),delta))
    assert out[-1][2]>.98 and out[-1][1]<5e-8
    assert min(bad)>1.e-4
    return results,ratios,bad,out

if __name__=="__main__":
    tests,v,b,f=checks()
    for k,z in tests.items():print(f"{k:<36s} n={len(z):4d} max={max(z):.3g}")
    print("Total",sum(len(z) for z in tests.values()))
    print("Largest two-port polar deviation",max(v))
    print("Minimum error with a nonproduct central root",min(b))
    print("Rare probability, full trace-norm defect, necessary relative tolerance")
    for e0,defect,delta in f:print(f"{e0:.0e}  {defect:.7g}  {delta:.7f}")
