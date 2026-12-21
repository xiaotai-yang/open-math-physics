"""Dense spin checks on the 2 x 2 periodic honeycomb, compared to Majorana evolution."""
from itertools import product
from collections import defaultdict
import numpy as np
from scipy.linalg import expm
from scipy.integrate import solve_ivp
from thermal import kron, norm, adj
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]],complex)
Z=np.diag([1.,-1.]).astype(complex)
I=np.eye(2,dtype=complex)

def graph(l):
    sites=[]
    for i in range(l):
        for j in range(l):
            k=i*l+j
            sites.extend([(2*k,2*k+1,Z),(2*k,2*(((i+1)%l)*l+j)+1,X),
                          (2*k,2*(i*l+(j+1)%l)+1,Y)])
    return sites
def path_sign(edges,steps):
    return np.prod([1 if edges[j][0]==a else -1 for j,a in steps])
def majoranas(n):
    return [kron(*([Z]*j+[a]+[I]*(n-j-1))) for j in range(n) for a in [X,Y]]
def rep_spin(edges,n):
    return [kron(*[p if i in (a,b) else I for i in range(n)]) for a,b,p in edges]
def rep_maj(edges,n,signs):
    c=majoranas(n//2)
    return [1j*u*c[i]@c[j] for u,(i,j,p) in zip(signs,edges)],c

def word(ops,indices):
    a=ops[indices[0]]
    for i in indices[1:]: a=a@ops[i]
    return a

def plaquettes(l):
    out=[]
    for i,j in product(range(l),repeat=2):
        p=i*l+j
        px=((i+1)%l)*l+j
        py=i*l+(j+1)%l
        out.append([3*p+1,3*px,3*px+2,3*py+1,3*py,3*p+2])
    return out

def check_maj(seed=518):
    rng=np.random.default_rng(seed)
    l=2;n=2*l*l
    edges=graph(l)
    r=defaultdict(list)
    def test(tag,x,tol=3e-9):
        z=float(np.max(abs(x)))
        r[tag].append(z); assert z<tol,(tag,z)
    for _ in range(6):
        tags=rng.choice([-1,1],len(edges))
        ops,c=rep_maj(edges,n,tags)
        for p in plaquettes(l):
            F=(1j**(-len(p)))*word(ops,p)
            test("oriented loop",F+np.prod(tags[p])*np.eye(len(F)))
        J=.31*rng.normal(size=len(edges))
        H=sum(k*A for k,A in zip(J,ops))
        D=np.zeros((n,n),complex)
        for k,u,(i,j,_) in zip(J,tags,edges):
            D[i,j]+=1j*k*u
            D[j,i]-=1j*k*u
        # A length-two oriented term B(x,z) across the seam with arbitrary sign.
        g=.19
        i,b=edges[1][:2]
        j=edges[6][0]
        assert b==edges[6][1]
        H+=-1j*g*ops[1]@ops[6]
        D[i,j]+=-1j*g*tags[1]*tags[6]
        D[j,i]-=-1j*g*tags[1]*tags[6]
        e,basis=np.linalg.eigh(D)
        tau=expm(-H/2)
        ensemble=np.zeros_like(H)
        for sample,s in enumerate(product((-1,1),repeat=n//2)):
            idx=sum((int(s[a]*tags[3*a])>0)*2**(n//2-1-a) for a in range(n//2))
            initial=np.eye(len(H),dtype=complex)[:,idx]
            q=np.eye(n,dtype=complex)*.5
            for a,z in enumerate(s):
                i,j,_=edges[3*a]
                q[i,j]=-.5j*z*tags[3*a]
                q[j,i]=-q[i,j]
                test("initial dimer",ops[3*a]@initial-z*initial)
            def projection(t):
                t0=(basis*np.exp(t*e))@adj(basis)
                p=t0@q@np.linalg.inv(np.eye(n)-q+q@t0@t0@q)@q@t0
                return p
            m=projection(1.)
            real=tau@initial
            weight=np.linalg.norm(real)**2
            real/=np.sqrt(weight)
            two=np.array([[np.vdot(real,a@b@real) for b in c] for a in c])
            test("Majorana projector",m*2-two)
            test("real Lie generator",(D@m-m@D).imag)
            def rhs(t,z):
                P=projection(t)
                W=D@P-P@D
                G=sum(W[i,j]*c[i]@c[j] for i in range(n) for j in range(n))/4
                # H = 1/2 sum D_ij c_i c_j
                return np.r_[G@z[:-1],-np.sum(D*P)]
            y=solve_ivp(rhs,(0,1),np.r_[initial,0j],method="DOP853",rtol=2e-10,atol=1e-12)
            assert y.success
            out=y.y[:-1,-1]
            pred=np.exp(y.y[-1,-1])
            test("branch norm",pred/weight-1)
            test("imaginary time ray",out*np.exp(-1j*np.angle(np.vdot(real,out)))-real)
            ensemble+=pred*np.outer(out,out.conj())
        test("Gibbs sum",(ensemble-expm(-H))/np.trace(expm(-H)))
        # Change all edge signs by a vertex gauge and check matrix covariance.
        flip=rng.choice([-1,1],n)
        Q=projection(1.)
        new=flip[:,None]*Q*flip[None,:]
        test("closed weighted entries",np.array([new[i,j]*flip[i]*flip[j]-Q[i,j] for i,j,_ in edges]))
    return r

def check_spin(seed=52):
    rng=np.random.default_rng(seed)
    l=2;n=2*l*l
    E=graph(l)
    S=rep_spin(E,n)
    r=defaultdict(list)
    def test(tag,x,tol=2e-10):
        z=float(np.max(abs(x)))
        r[tag].append(z); assert z<tol,(tag,z)
    loops=plaquettes(l)
    for p in loops:
        f=1j**(-len(p))*word(S,p)
        test("spin loop square",f@f-np.eye(len(f)))
        for a in S: test("spin loop central",a@f-f@a)
    sizes=set()
    # Sum every physical sector in the common representation, using the complete
    # flux basis of the cycle space from a spanning tree in this small graph.
    N=2**n
    parents=list(range(n))
    def find(x):
        if parents[x]!=x: parents[x]=find(parents[x])
        return parents[x]
    paths={j:[] for j in range(n)}
    tree=set()
    for k,(u,v,p) in enumerate(E):
        a,b=find(u),find(v)
        if a==b:continue
        parents[a]=b
        paths[u].append((v,k))
        paths[v].append((u,k))
        tree.add(k)
    def path(u,v,p=-1):
        if u==v:return []
        for w,k in paths[u]:
            if w==p:continue
            g=path(w,v,u)
            if g is not None:return [(k,u)]+g
        return None
    cycledata=[]
    for k,(a,b,p) in enumerate(E):
        if k in tree:continue
        pp=[(k,a)]+path(b,a)
        op=(1j**(-len(pp)))*word(S,[j for j,_ in pp])
        cycledata.append((k,path_sign(E,pp),op))
    # A nonuniform Hamiltonian with chiral hopping, flux-dependent hopping
    # and a flux energy. The spin exponential never uses a sector formula.
    J=.29*rng.normal(size=len(E))
    flux=[1j**(-len(p))*word(S,p) for p in loops]
    T=sum(a*v for a,v in zip(J,S))+.15*flux[0]@S[5]-.17j*S[1]@S[6]+.11*flux[0]@flux[1]
    gibbs=expm(-T)
    ensemble=np.zeros_like(T)
    total=np.zeros_like(T)
    # Path words prepared independently in the spin algebra.
    paths2={}
    for i in range(n):
        for j in range(i):
            pp=path(i,j)
            pathop=1j**(1-len(pp))*word(S,[k for k,_ in pp])
            paths2[i,j]=(pp,path_sign(E,pp),pathop)
    I0=np.eye(N)
    cnt=0
    for c in product((1,-1),repeat=len(cycledata)):
        P=I0
        tags=np.ones(len(E),int)
        for t,(j,b,op) in zip(c,cycledata):
            P=(P+t*P@op)*.5
            tags[j]=t*b
        A,_=rep_maj(E,n,tags)
        fluxes=[-int(np.prod(tags[p])) for p in loops]
        Jp=J.copy()
        Jp[5]+=.15*fluxes[0]
        F0=.11*fluxes[0]*fluxes[1]
        K=sum(a*v for a,v in zip(Jp,A))-.17j*A[1]@A[6]+F0*np.eye(len(A[0]))
        eK=expm(-K)
        g=np.zeros((n,n),complex)
        for k,(a,b,_) in enumerate(E):
            g[a,b]+=1j*Jp[k]*tags[k]
            g[b,a]-=1j*Jp[k]*tags[k]
        i,j=E[1][0],E[6][0]
        g[i,j]-=.17j*tags[1]*tags[6]
        g[j,i]+=.17j*tags[1]*tags[6]
        evals,basis=np.linalg.eigh(g)
        cols=[]
        labels=[]
        for s in product((-1,1),repeat=n//2):
            D=P
            F=np.eye(len(A[0]),dtype=complex)
            for i,z in enumerate(s):
                D=(D+z*D@S[3*i])*.5
                F=(F+z*F@A[3*i])*.5
            rank=round(np.trace(D).real)
            sizes.add(rank)
            if rank==0: continue
            cnt+=1
            # This nonconstant word has modulus one on the given sector.
            idx=loops[0]+[3,9]
            val=np.trace(F@word(A,idx))
            assert abs(abs(val)-1)<1e-12
            test("sector word",np.trace(D@word(S,idx))/rank-val)
            test("spin/Fock partition weights",np.trace(D@gibbs)/rank-np.trace(F@eK))
            total+=D
            j=int(np.argmax(D.diagonal().real))
            cols.append(D[:,j]/np.sqrt(D[j,j]))
            labels.append(s)
        frame=np.column_stack(cols)
        dim=frame.shape[1]
        assert dim==8
        test("sector frame",frame@adj(frame)-P)
        cc=np.zeros((n,n,dim,dim),complex)
        for (a,b),(pp,sign,M) in paths2.items():
            sector_sign=sign*np.prod([tags[k] for k,_ in pp])
            cc[a,b]=(adj(frame)@M@frame)/(1j*sector_sign)
            cc[b,a]=-cc[a,b]
        test("path lift of the generator",
             np.einsum("ab,abij->ij",g,cc)/2+F0*np.eye(dim)-adj(frame)@T@frame)
        Z=np.zeros((dim,dim),complex)
        for k,s in enumerate(labels):
            q=np.eye(n,dtype=complex)*.5
            for a,z in enumerate(s):
                i,j,_=E[3*a]
                q[i,j]=-.5j*z*tags[3*a]
                q[j,i]=-q[i,j]
            def rhs(t,z):
                w=(basis*np.exp(t*evals))@adj(basis)
                pt=w@q@np.linalg.inv(np.eye(n)-q+q@w@w@q)@q@w
                G=np.einsum("ab,abij->ij",g@pt-pt@g,cc)/4
                return np.r_[G@z[:-1],-np.sum(g*pt)-F0]
            y=solve_ivp(rhs,(0,1),np.r_[np.eye(dim,dtype=complex)[:,k],0j],
                        method="DOP853",rtol=2e-11,atol=1e-13)
            assert y.success
            out=y.y[:-1,-1]
            Z+=np.exp(y.y[-1,-1])*np.outer(out,out.conj())
        test("lifted sector Gibbs operator",Z-adj(frame)@gibbs@frame)
        ensemble+=frame@Z@adj(frame)
    test("spin thermal trace distance",np.linalg.svd(
        ensemble/np.trace(ensemble)-gibbs/np.trace(gibbs),compute_uv=False).sum()/2)
    test("sector resolution",total-I0)
    assert sizes=={0,1} and cnt==N,(sizes,cnt,N)
    return r,cnt

if __name__=='__main__':
    r=check_maj()
    s,c=check_spin()
    r.update(s)
    for k,v in r.items():print(f"{k:<36s} n={len(v):4d} max={max(v):.3g}")
    print("Total",sum(len(v) for v in r.values()))
    print("Nonzero joint loop and dimer sectors on 2x2 torus:",c,"of",2*c)
