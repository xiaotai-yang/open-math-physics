"""Independent finite checks for the circuit depth obstruction.

Full operator matrices at each end are used for the coupling and the invariant
space checks. For the joined example we restrict only after verifying
invariance. Matrix exponentials and quadratures are numerical consistency tests.
"""
import math
import itertools
from collections import defaultdict, deque
import numpy as np
from scipy.linalg import expm,eigh
from functools import reduce
I=np.eye(2);Z=np.diag([1.,-1.]);N=np.diag([0.,1.])
sp=np.array([[0.,0.],[1.,0.]])
X=sp+sp.T
tau=.25
def kron(*x):return reduce(np.kron,x)
def onsite(n,m):
    return kron(*(m.get(i,I) for i in range(n)))
def path(k):
    return sum(2*onsite(k,{i:N}) for i in range(k))+tau*sum(
        onsite(k,{i:a,i+1:b}) for i in range(k-1)
        for a,b in ((sp,sp.T),(sp.T,sp)))
def path1(k):
    return np.diag([2.]*k)+tau*(np.diag(np.ones(k-1),1)+np.diag(np.ones(k-1),-1))

def tree(j,ox=0,oy=0):
    """Edges in a square of side 2^j-1 with lower left corner (ox,oy)."""
    if j==1:return []
    a=2**(j-1)-1
    out=[]
    for t in range(2*a):
        out.extend([((ox+t,oy+a),(ox+t+1,oy+a)),
                    ((ox+a,oy+t),(ox+a,oy+t+1))])
    for x,y in itertools.product([0,a+1],repeat=2):
        out.extend(tree(j-1,ox+x,oy+y))
        out.append(((ox+a,oy+y),(ox+(a-1 if x==0 else a+1),oy+y)))
    return out
def orient(j):
    e=tree(j)
    n=2**j-1
    root=(n-1,0)
    assert len(e)==n*n-1
    neigh=defaultdict(list)
    for x,y in e:
        assert abs(x[0]-y[0])+abs(x[1]-y[1])==1
        neigh[x].append(y);neigh[y].append(x)
    par={root:None}
    forq=deque([root])
    while forq:
        x=forq.popleft()
        for y in neigh[x]:
            if y not in par:
                par[y]=x
                forq.append(y)
    assert len(par)==n*n
    vs=list(par)
    ix={x:i for i,x in enumerate(vs)}
    return [-1]+[ix[par[v]] for v in vs[1:]]
def hook(par):
    sz=[1]*len(par)
    for x in range(len(par)-1,0,-1):sz[par[x]]+=sz[x]
    return sz
def ideals(par):
    n=len(par)
    masks=[p for p in range(2**n)
           if all(not (p>>v&1) or (p>>par[v]&1) for v in range(1,n))]
    pos={v:i for i,v in enumerate(masks)}
    mat=np.zeros((len(pos),len(pos)))
    counts={0:1}
    for j,z in enumerate(masks):
        mat[j,j]=z.bit_count()
        for i in range(n):
            y=z^(1<<i)
            if y in pos:
                mat[j,pos[y]]=.125
                if y>z:counts[y]=counts.get(y,0)+counts[z]
    return mat,counts[masks[-1]]
def error_check(d,k,err,tol=1e-10):
    e=float(np.max(abs(np.asarray(err))))
    assert e<tol,(k,e)
    d[k].append(e)
def responses(r,beta,lam):
    eps,U=eigh(path1(r))
    h=path(r)
    e,v=eigh(h);wt=np.exp(-beta*e);z=sum(wt)
    h0=v.T@onsite(r,{0:X})@v
    hr=v.T@onsite(r,{r-1:X})@v
    D=path1(r+1)+(1+lam)*np.eye(r+1)
    d=np.linalg.matrix_power(D,r)[:,-1];norm=np.linalg.norm(d);d=d/norm
    c=tau**r/norm
    big,T=eigh(D)
    b=(T.T@d)*T[0]
    parity=np.prod(np.tanh(.5*beta*eps))
    def exact(t,x):
        return np.exp(-(beta-t)*e)@(h0*x.T)@np.exp(-t*e)/z
    def theory(t,x):
        cross=x is hr
        f=(np.exp(-eps*t)+np.exp(-eps*(beta-t)))/(1+(-1 if cross else 1)*np.exp(-eps*beta))
        return (parity if cross else 1.)*np.sum(U[0]*U[-1 if cross else 0]*f)
    def integral(x):
        return -np.expm1(-beta*x)/x
    def tri(x,y):
        if abs(x-y)<1.e-10:return (1.-(1+beta*x)*np.exp(-beta*x))/(x*x)
        return (integral(x)-integral(y))/(y-x)
    def both(w):
        vals=[(b[i]*b[j],a,x) for i,a in enumerate(big) for j,x in enumerate(big)]
        t1=sum(k*tri(a+w,x+w) for k,a,x in vals)
        t2=2*sum(k*(integral(a+w)-integral(a+x))/(x-w) for k,a,x in vals)
        return np.array([t1,t2])
    A=B=0
    for i,w in enumerate(eps):
        q=np.exp(-beta*w)
        a1,a2=both(w)
        b1,b2=both(-w)
        A+=U[0,i]**2*(a1+q*b1)/(1+q)
        B+=parity*U[0,i]*U[-1,i]*(a2+q*b2)/(1-q)
    return locals()
def full_blocks():
    # N=1, r=2. Each end has physical dimension 32.
    k=3
    H=kron(kron(N,I)+kron(I,N)+.125*kron(N,X),np.eye(2**k))+kron(I,I,path(k))
    V=onsite(2+k,{0:sp,2:sp,1:I-N})
    V=V+V.T
    active=[0]+[16+8*j+(1<<i) for j in (0,1) for i in (2,1,0)]
    P=np.eye(len(H))[:,active]
    eig,u=eigh(N+.125*X)
    lam=eig[-1]
    amp=u[0,-1]
    return H,V,P,lam,amp,u[:,-1]
def test():
    res=defaultdict(list)
    check=lambda *a:error_check(res,*a)
    for j in range(1,8):
        par=orient(j);sz=hook(par)
        check("tree log sum upper bound",max(0,sum(map(math.log,sz))-80*len(sz)))
        if j<=2:
            d,n=ideals(par)
            assert n*math.prod(sz)==math.factorial(len(sz))
            lam,V=eigh(d)
            print("tree sites",len(sz),"orders",n,"ideals",len(d),
                  "top energy",lam[-1],"empty magnitude",abs(V[0,-1]))
            check("top eigenvector eq",d@V[:,-1]-lam[-1]*V[:,-1])
    H,V,P,lam,a,top=full_blocks()
    for a0 in (H,V):
        check("invariant space, full matrices",a0@P-P@P.T@a0@P)
    h=P.T@H@P
    v=P.T@V@P
    v0=np.zeros((7,7));v0[0,1]=v0[1,0]=1
    check("unique return matrix",v-v0)
    neg=[]
    for r,beta in itertools.product((2,4,6,8),(.75,2.5)):
        s=responses(r,beta,lam)
        for t in [0.,beta*.07,beta*.21,beta*.5,beta*.91,beta]:
            for x in (s['hr'],s['h0']):
                check("spin thermal response",s["exact"](t,x)-s["theory"](t,x))
        for j in (0,1,4,12):
            nu=2*math.pi*j/beta
            resolv=np.linalg.inv(path1(r)+1j*nu*np.eye(r))
            spec=s["eps"]
            pred=2*s["parity"]*resolv[0,-1].real
            testval=2*s["parity"]*np.sum(s["U"][0]*s["U"][-1]*spec/(spec**2+nu**2))
            check("Fourier coefficient",pred-testval)
            check("resolvent cofactor",resolv[0,-1]-(-tau)**(r-1)/np.prod(spec+1j*nu))
            if nu>=10*r: assert (-1)**(r-1+r//2)*pred>0
        for z in [0.,-2.4,2.1,.2+1j,.2+12j]:
            check("rational cancellation",sum(s['b']/(s['big']+z))-s['c']*z**r/np.prod(s['big']+z))
        neg.append(abs(s["exact"](beta*.5,s["hr"])-s["theory"](beta*.5,s['hr'])/s['parity']))
    assert max(neg)>1.e-4
    print("Max discrepancy if parity factor omitted",max(neg))
    # Off-diagonal and diagonal second derivatives of an actual exponential.
    # Take beta modest and the one-vertex tree to prevent underflow.
    # This is a check of the identities, not of their asymptotic sign.
    i7=np.eye(7)
    base=kron(h,i7,np.eye(4))+kron(i7,h,np.eye(4))+kron(i7,i7,path(2))
    delta=kron(v,i7,onsite(2,{0:X}))+kron(i7,v,onsite(2,{1:X}))
    for beta in [1.3,2.8,5.5]:
        s=responses(2,beta,lam)
        l=np.eye(7)[0];u=np.r_[0.,kron(top,s["d"])]
        lo=kron(l,l);hi=kron(u,u);one=kron(u,l)
        def contract(g):
            mat=expm(-beta*(base+g*delta))
            return np.trace(mat.reshape(49,4,49,4),axis1=1,axis2=3)/s["z"]
        # Independent perturbation from toggling only the right end.
        def single(g):
            mat=expm(-beta*(kron(h,np.eye(4))+kron(i7,path(2))+g*kron(v,onsite(2,{1:X}))))
            return l@np.trace(mat.reshape(7,4,7,4),axis1=1,axis2=3)@l/s["z"]
        dt=.005
        def second(fun):
            # Evenness by the two flag parities.
            y=fun(0)
            return (16*(fun(dt/2)-y)-(fun(dt)-y))/(3*dt**2)
        deriv=second(contract)
        ac=a*a*s['B'];aa=a*a*s['A']
        au=second(single)*float(u@expm(-beta*h)@u)
        print("beta",beta,"coherence",hi@deriv@lo,"formula",ac,
              "population",one@deriv@one,"formula",aa+au)
        check("second-order coherence",hi@deriv@lo-ac,5.e-12)
        check("second-order population",one@deriv@one-aa-au,8.e-10)
    return res
if __name__=="__main__":
    r=test()
    for k,v in r.items():print(f"{k:<37s} n={len(v):4d} max={max(v):.4g}")
    print("Total",sum(map(len,r.values())))
