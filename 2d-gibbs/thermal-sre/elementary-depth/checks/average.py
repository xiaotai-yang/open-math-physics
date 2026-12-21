"""Dense tests for the averaged corridor criterion and the two-copy argument."""
from collections import defaultdict
from itertools import product
import numpy as np
from scipy.linalg import expm
from thermal import rand_h,kron,adj,norm
from ports import hermfun,unit,rand_u
from numpy.polynomial.legendre import leggauss

def gram_value(u,gram,register):
    return np.einsum("ji,aibj->ab",u,
                      gram.reshape(register,len(u),register,len(u)))
def transported(S0,S1,B,x,w):
    # Weighted contour integral and the corresponding shift in the physical frame.
    a,V=np.linalg.eigh(S0)
    b,U=np.linalg.eigh(S1)
    p=np.exp(-np.cosh(x))
    total=np.sum(w*p)
    C=[]
    for i,t in enumerate(x):
        E=(U*b**(-1j*t))@adj(U)@(V*a**(1j*t))@adj(V)
        C.append(E@B@adj(E))
    shifted=[]
    for t in x:
        E=(U*b**(-1j*t))@adj(U)@(V*a**(1j*t))@adj(V)
        shifted.append(E@adj(B)@adj(E))
    return (np.einsum("a,aij->ij",w*p/total,np.array(C)),
            np.einsum("a,aij->ij",w*np.exp(-np.cosh(x+1j))/total,np.array(shifted)))
def tests(seed=748):
    rng=np.random.default_rng(seed)
    result=defaultdict(list)
    def check(k,x,tol=3e-9):
        v=float(np.max(abs(x)))
        result[k].append(v)
        assert v<tol,(k,v)
    x,w=leggauss(240)
    x*=5.9;w*=5.9
    wrong=[]
    for _ in range(12):
        S0=expm(.55*rand_h(4,rng))
        S1=expm(.45*rand_h(4,rng))
        gamma=expm(.52*rand_h(4,rng)); gamma/=np.trace(gamma)
        G=kron(expm(.31*rand_h(4,rng)),expm(.26*rand_h(4,rng)))
        # Reorder registers L,R,x_L,x_R.
        G=G.reshape((2,)*8).transpose(0,2,1,3,4,6,5,7).reshape(16,16)
        Q=gram_value(gamma,G@adj(G),4)
        root=hermfun(Q,.5)
        D=hermfun(S0@Q@S0,.5)
        B=D@np.linalg.inv(S0)
        check("polar Gram",adj(B)@B-Q)
        check("two sides",np.linalg.solve(S0,B@S0)-adj(B))
        U=B@np.linalg.inv(root)
        check("orientation of polar",adj(U)@U-np.eye(4))
        T,T1=transported(S0,S1,B,x,w)
        check("shifted integral",np.linalg.solve(S1,T@S1)-T1)
        # Omitting the imaginary shift leaves an adjoint but spoils the identity.
        wrong.append(norm(np.linalg.solve(S1,T@S1)-adj(T)))
        F=expm(.001*rand_h(4,rng))
        Z=rand_u(4,rng)
        O=expm(.12*rand_h(4,rng))
        Y=rand_u(4,rng)
        A=adj(O)@adj(F)@S1@adj(Z)@Y
        B1=adj(O)@adj(F)@T@np.linalg.inv(adj(O)@adj(F))
        C1=adj(Y)@Z@T1@adj(Z)@Y
        check("transport identity",B1@A-A@C1)
        K=adj(G)
        R=K@kron(np.linalg.inv(B),np.eye(4))
        check("unit trace effect",gram_value(gamma,adj(R)@R,4)-np.eye(4))
        # Exact Gram regrouping after inserting the balancing matrix.
        C=np.linalg.solve(S0,B@S0)
        check("two-sided input-output change",
              K@kron(S0@S0,gamma)@adj(K)-
              R@kron(S0@C@adj(C)@S0,gamma)@adj(R))
        Z0=expm(.79*rand_h(4,rng))
        h=.006
        Y1=hermfun(Z0,.5)
        R1=Y1@(np.eye(4)+h*rand_h(4,rng))@Y1
        ff=hermfun(Z0,-.5)@hermfun(Y1@R1@Y1,.5)@hermfun(Z0,-.5)
        check("relative-order square root",ff@Z0@ff-R1)
        check("square-root loss",max(0.,norm(ff-np.eye(4))-(1-np.sqrt(1-h))))
    return result,min(wrong)

def swapped(seed=782):
    rng=np.random.default_rng(seed)
    # Two paths with a rung give a finite graph with a cycle and entangled terminals.
    # The two inner source ports use labels 0,1. The exterior uses 2,3.
    pairs=[(0,4),(1,7),(5,8),(6,2),(9,3)]
    internal=[(4,5,6),(7,8,9)]
    allowed=[]
    for mask in range(1<<len(pairs)):
        # contracted graph vertices are B, external and two internal vertices
        edges=[(0,2),(0,3),(2,3),(2,1),(3,1)]
        conn={0}
        for _ in range(4):
            for i,(a,b) in enumerate(edges):
                if mask&(1<<i) and (a in conn or b in conn):
                    conn.add(a);conn.add(b)
        allowed.append(1 not in conn)
    allowed=np.array(allowed)
    decoupled=np.array([[allowed[i|j] for j in range(32)] for i in range(32)])
    worst=0; worstloss=0; total=0
    for _ in range(8):
        eta=.07
        G=[eta*(u@np.diag([1,.8,.2,0])@adj(u)) for u in [rand_u(4,rng) for p in pairs]]
        middle=[unit(rng.normal(size=8)+1j*rng.normal(size=8)) for _ in internal]
        source=[unit(rng.normal(size=4)+1j*rng.normal(size=4)) for _ in range(2)]
        outer=[unit(rng.normal(size=4)+1j*rng.normal(size=4)) for _ in range(2)]
        V=[np.linalg.eigh(x) for x in G]
        weights=np.zeros((32,2**10))
        # Each active/inactive choice in the eigenbasis of its own Gram.
        for i in range(32):
            weights[i]=kron(*[np.maximum(y[0],0) if i&(1<<j) else np.ones(4)*(1-eta)
                             for j,y in enumerate(V)])
        def terms(u,v):
            psi=kron(u,v,*middle).reshape((2,)*10)
            psi=psi.transpose([j for edge in pairs for j in edge]).reshape((4,)*5)
            for i,(_,eig) in enumerate(V):
                psi=np.moveaxis(np.tensordot(adj(eig),psi,axes=([1],[i])),0,i)
            return weights@abs(psi.ravel())**2
        A,B,C,D=[terms(source[i],outer[j]) for i,j in product(range(2),repeat=2)]
        noswap=A@decoupled@D
        reverse=C@decoupled@B
        err=abs(noswap-reverse)
        assert err<1.e-11
        worst=max(worst,err)
        # At least one vertex-to-exterior simple path must be open in the union.
        # There are two paths of length 2 and two of length 3.
        bound=2*(2*eta)**2+2*(2*eta)**3
        for p,q,h in [(A,D,noswap),(B,C,reverse)]:
            loss=1-h/(p.sum()*q.sum())
            assert -1.e-10<=loss<=bound+1e-12
            worstloss=max(worstloss,loss)
        total+=1
    return total,float(worst),float(worstloss),bound

if __name__=="__main__":
    r,w=tests()
    for k,v in r.items():print(f"{k:<37s} n={len(v):4d} max={max(v):.3g}")
    print("Total balance comparisons",sum(len(v) for v in r.values()))
    print("Minimum unshifted integral discrepancy",w)
    print("Two-copy trials, swap discrepancy, worst connecting mass, bound",swapped())
