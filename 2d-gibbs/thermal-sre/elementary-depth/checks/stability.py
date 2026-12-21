"""Spin-only checks on a two-dimer loop, including an explicit non-Gaussian perturbation.

The reference is the Gram of two complex Gaussian layers. On four spins
all matrices, including lifts after a nonunitary similarity, are built densely.
This is an identity test. It does not test the asymptotic field threshold.
"""
from majorana import X,Y,Z,I,rep_spin
from thermal import kron,norm,adj,rand_h
from scipy.linalg import expm
from scipy.integrate import solve_ivp
from itertools import product,combinations
from collections import defaultdict
import numpy as np

def check(seed=118):
    rng=np.random.default_rng(seed)
    res=defaultdict(list)
    def test(tag,x,tol=1e-8):
        z=float(np.max(np.abs(x)))
        res[tag].append(z)
        assert z<tol,(tag,z)
    n=4
    e=np.eye(2**n,dtype=complex)
    a=np.eye(n*len(e),dtype=complex)
    edges=[(0,1,Z),(2,3,Z),(0,3,X),(2,1,X)]
    bonds=rep_spin(edges,n)
    flux=bonds[0]@bonds[3]@bonds[1]@bonds[2]
    zs=[kron(*[Z if i==j else I for i in range(4)]) for j in range(4)]
    xs=[kron(*[X if i==j else I for i in range(4)]) for j in range(4)]
    def assemble(D):
        return D.transpose(0,2,1,3).reshape(len(a),len(a))
    def J(D):
        return np.sum(D.reshape(n,len(e),n,len(e)),axis=(0,2))/4
    def diag(D):
        return np.trace(D.reshape(n,len(e),n,len(e)),axis1=0,axis2=2)
    def spinlog(D):
        s,b=np.linalg.eigh(D)
        return (b*np.log(s))@adj(b)
    # M is not required to preserve the loop. This catches implementations that
    # take an adjoint after entrywise similarity instead of transforming T*.
    layers=[]
    ref=e.copy()
    for j in range(2):
        zeta=(.006+.004j)*flux
        coeff=.08*(rng.normal(size=5)+1j*rng.normal(size=5))
        B=np.zeros((n,n,len(e),len(e)),complex)
        H=zeta.copy()
        for (v,w,_),u,t in zip(edges,bonds,coeff):
            x=t*u
            H+=x; B[v,w]+=2*x; B[w,v]+=2*x
        # Oriented two-edge path from vertex 0 to 2.
        x=coeff[-1]*(-1j*bonds[0]@bonds[3])
        H+=x; B[0,2]+=2*x; B[2,0]+=2*x
        B=assemble(B)
        test("spin generator from lift",J(B)+zeta-H)
        layers.append((B,zeta))
        ref=expm(H)@ref
    K=-spinlog(ref@adj(ref))
    perturb=.011*(xs[0]+zs[1]+rand_h(16,rng))
    physical=expm(-K-perturb)
    M=expm(-(K+perturb)/2)@expm(K/2)
    Mi=np.linalg.inv(M)
    test("perturbed right Gram",M@ref@adj(ref)@adj(M)-physical)
    assert norm(M@flux-flux@M)>1e-4
    def lifted(x): return np.kron(np.eye(n),x)
    def sigset(s):
        q=np.zeros((n,n,len(e),len(e)),complex)
        p=e.copy()
        for i in range(2):
            q[2*i,2*i]=q[2*i+1,2*i+1]=e*.5
            q[2*i+1,2*i]=q[2*i,2*i+1]=-.5*s[i]*bonds[i]
            p=p@((e+s[i]*bonds[i])*.5)
        return p,assemble(q)
    def data(t,B,T,q):
        T=expm(-t*adj(B))@T
        W=a-q+q@adj(T)@T@q
        Q=T@q@np.linalg.inv(W)@q@adj(T)
        D=-(a-Q)@adj(B)@Q-Q@B@(a-Q)
        return T,W,Q,D@Q-Q@D
    wrong=[]
    gaps=[]
    comms=[]
    average=np.zeros_like(e)
    for s in product((-1,1),repeat=2):
        p,q=sigset(s)
        U=e.copy()
        f=np.zeros_like(e)
        T=a.copy()
        # Compare conjugation by one local Z to the response formula of section 5.
        # Use a rotated choice to exercise every site across four sign assignments.
        P=zs[(s[0]>0)+2*(s[1]>0)]
        PP=lifted(P)
        V=e.copy()
        D=a.copy()
        for B,zeta in layers:
            t0,T0=T.copy(),T.copy()
            def rhs(t,y):
                U0,F0,V0=[m.reshape(16,16) for m in np.split(y[:768],3)]
                D0=y[768:].reshape(a.shape)
                _,_,Q,O=data(t,B,t0,q)
                OmP=PP@O@PP
                df=zeta+adj(zeta)-.5*(diag(B@Q)+adj(diag(B@Q)))
                # D = O O_P^{-1}. The equation is a left-minus-right action.
                dD=O@D0-D0@OmP
                gen=O-D0@OmP@adj(D0)
                return np.concatenate([(J(O)@U0).ravel(),df.ravel(),
                    (J(gen)@V0).ravel(),dD.ravel()])
            y=solve_ivp(rhs,[0.,1.],np.r_[U.ravel(),f.ravel(),V.ravel(),D.ravel()],
                        method="DOP853",rtol=3e-11,atol=2e-13)
            assert y.success
            U,f,V=[m.reshape(e.shape) for m in np.split(y.y[:768,-1],3)]
            D=y.y[768:,-1].reshape(a.shape)
            T,W,Q,omega=data(1.,B,T0,q)
            test("relative one-particle unitarity",D@adj(D)-a)
            test("spin response differential equation",V-U@P@adj(U)@P)
            # Direct similarity on entries. All adjoints need separate inputs.
            m,mi=lifted(M),lifted(Mi)
            sim=lambda u:m@u@mi
            b,bc,t,tt,qq=map(sim,[B,-adj(B),T,adj(T),q])
            zz=a-qq+qq@tt@t@qq
            proj=t@qq@np.linalg.inv(zz)@qq@tt
            deriv=(a-proj)@bc@proj-proj@b@(a-proj)
            test("deformed inverse",np.linalg.inv(zz)-sim(np.linalg.inv(W)))
            test("deformed projection",proj-sim(Q))
            test("deformed rotation",(deriv@proj-proj@deriv)-sim(omega))
            wrong.append(norm(t@qq@np.linalg.inv(a-qq+qq@adj(t)@t@qq)@qq@adj(t)-sim(Q)))
        test("unitary for sign label",adj(U)@U-e)
        test("Gaussian weight central",np.array([v@f-f@v for v in bonds]))
        test("Gaussian two-layer spin Gram",U@expm(f)@p@adj(U)-ref@p@adj(ref))
        scalar=np.trace(f).real/len(e)
        C=(f-scalar*e)*.5
        G=M@expm(C)@U
        Gi=np.linalg.inv(G)
        X0=M@V@Mi@expm(M@(C-P@C@P)@Mi)@M@P@Mi
        test("nonunitary Pauli response",X0-G@P@Gi)
        average+=np.exp(scalar)*G@p@adj(G)
        for z in np.where(p.diagonal().real>.5)[0]:
            qidx=[G@((e-testz[z,z]*testz)/2)@Gi for testz in zs]
            chi=max(sum(norm(h@adj(k)-adj(k)@h) for j,k in enumerate(qidx) if j!=i)
                    for i,h in enumerate(qidx))
            comms.append(chi)
            for h,k in combinations(qidx,2):
                g=adj(h)@h@adj(k)@k-adj(h@k)@(h@k)-adj(h)@(h@adj(k)-adj(k)@h)@k
                test("commutator square identity",g)
            for mask in range(1,16):
                H=sum(adj(h)@h for i,h in enumerate(qidx) if mask&(1<<i))
                eig=np.linalg.eigvalsh(H)
                nullity=2**(4-bin(mask).count("1"))
                test("subset nullity",eig[:nullity])
                gap=eig[nullity]
                gaps.append(gap)
                assert gap>=1-chi-1e-10
                test("subset gap lower bound",min(0.,gap-1+chi))
    test("perturbed ensemble trace distance",np.linalg.svd(
        average/np.trace(average)-physical/np.trace(physical),compute_uv=False).sum()/2)
    assert min(wrong)>1e-5 and max(comms)<.5
    return res,min(gaps),max(comms),min(wrong)

if __name__=="__main__":
    r,g,c,w=check()
    for k,v in r.items():print(f"{k:<37s} n={len(v):4d} max={max(v):.3g}")
    print("Total",sum(len(v) for v in r.values()))
    print("Minimum subset gap",g)
    print("Maximum commutator row sum",c)
    print("Minimum misplaced adjoint discrepancy",w)
