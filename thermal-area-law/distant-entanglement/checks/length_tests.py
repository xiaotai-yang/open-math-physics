"""Numerical consistency tests for the chain cutoff argument.
Small matrices exercise ordered gap restoration, the real-time functional,
and a positive inclusion-exclusion identity. No uniform estimate is inferred.
"""
import numpy as np
from itertools import product
from functools import lru_cache, reduce
from collections import defaultdict

rng=np.random.default_rng(80617)
errors=defaultdict(list)
def check(name,a,b=0,tol=2.e-10):
    diff=float(np.max(abs(a-b)))
    assert diff<tol,(name,diff)
    errors[name].append(diff)
def herm(d,s=1):
    h=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    h+=h.conj().T
    return s*h/np.linalg.norm(h,2)
def spectral(h,f):
    val,u=np.linalg.eigh(h)
    return (u*f(val))@u.conj().T
def thermal(h):
    m=spectral(h,lambda a:np.exp(-a))
    return m/np.trace(m)
def entropy(h):
    x=np.linalg.eigvalsh(h)
    return -np.dot(x,np.log(x))
def split(h,d,first):
    k=len(h)//d
    return np.trace(h.reshape(d,k,d,k),axis1=(1 if first else 0),axis2=(3 if first else 2))
def kron(*args):
    return reduce(np.kron,args)
def put(h,n,i,k):
    return kron(np.eye(2**i),h,np.eye(2**(n-i-k)))
def opnorm(a):
    return np.linalg.norm(a,2)

def entropy_test():
    for _ in range(4):
        # The two marginals do not require any compatibility beyond the middle.
        U=thermal(herm(4))
        W=split(U,2,False)
        V0=thermal(herm(4))
        W0=split(V0,2,True)
        p=kron(spectral(W,np.sqrt)@spectral(W0,lambda x:x**-.5),np.eye(2))
        V=p@V0@p.conj().T
        check('middle agreement',split(V,2,True),W)
        P,Q=herm(4),herm(4)
        K=put(P,3,0,2)+put(Q,3,1,2)
        rho=thermal(K)
        def f(z):
            def pw(v,x):return spectral(v,lambda a:a**x)
            return np.trace(put(pw(W,z-1),3,1,1)@put(pw(U,1-z),3,0,2)
                            @pw(rho,z)@put(pw(V,1-z),3,1,2))
        t=.0002
        value=(f(-2*t)-8*f(-t)+8*f(t)-f(2*t))/(12*t)
        theory=(entropy(U)+entropy(V)-entropy(W)-np.trace(P@U+Q@V)
                -np.log(sum(np.exp(-np.linalg.eigvalsh(K)))))
        check('entropy derivative',value,theory)
        check('functional at zero',f(0),1)
        for x in (0.,.33,1.8):
            R=put(spectral(U,lambda a:a**(.5+1j*x)),3,0,2)
            S=put(spectral(W,lambda a:a**(-.5-1j*x)),3,1,1)
            T=put(spectral(V,lambda a:a**(.5+1j*x)),3,1,2)
            Wrot=R@S@T
            check('rotated root norm',np.linalg.norm(Wrot),1)
            check('rotated root first side',split(Wrot@Wrot.conj().T,4,True),U)
            check('rotated root last side',split(Wrot.conj().T@Wrot,2,False),V)

def actual_chain():
    # Sites A, gap 1, B, B, gap 2, C. Compare the complete marginal to
    # Euclidean factors, to the ordered expansion, and to a base product.
    N=6
    identity=np.eye(2**N)
    for _ in range(3):
        h=[put(herm(2,.13),N,j,1) for j in range(N)]
        v=[put(herm(4,.23),N,j,2) for j in range(N-1)]
        G=h[1]+h[4]
        A=sum(h)+v[2]-G
        K0=A+G
        K1=K0+v[0]+v[1]
        K2=K1+v[3]+v[4]
        def half(H):return spectral(H,lambda a:np.exp(-a/2))
        full=half(-K0)@half(K2)
        E=half(-K0)@half(K1)
        F=half(-K1)@half(K2)
        check('ordered Euclidean factors',E@F,full)
        assert opnorm(F@E-full)>1.e-8
        def partial(z):
            return np.einsum('aibjxcidjy->abxcdy',
                     z.reshape(2,2,4,2,2,2,2,4,2,2)).reshape(16,16)
        norm=np.trace(half(G)@half(G))/16
        def project(z):return partial(half(G)@z@half(G))/norm
        X=project(full@full.conj().T)
        weight=partial(half(-A))/4
        reference=weight@partial(half(K2)@half(K2))@weight/norm
        check('removed thermal weights',X,reference)
        e_list=[]
        for k in (1,2,3,4):
            a=sum(h[:2+k])+sum(v[2:min(3,1+k)])
            e_list.append(half(-a)@half(a+v[0]+v[1]))
        f_list=[]
        for k in (1,2,3,4):
            a=sum(h[4-k:])+sum(v[4-k:3])
            f_list.append(half(-a)@half(a+v[3]+v[4]))
        def act(l,k,x):
            out=l[k]@x@l[k].conj().T
            if k>0: out-=l[k-1]@x@l[k-1].conj().T
            return out
        check("first final restriction",e_list[-1],E)
        check("second final restriction",f_list[-1],F)
        rebuilt=sum(project(act(e_list,i,act(f_list,j,identity))) for i,j in product(range(4),repeat=2))
        check('ordered differences',X,rebuilt)
        e0,f0=e_list[0],f_list[0]
        base=project(e0@f0@f0.conj().T@e0.conj().T)
        check('disjoint gap base',base,project(e0@e0.conj().T)@project(f0@f0.conj().T))
        # Test the factorial commutator argument after cutting a terminal bond.
        for t in (.1,.25,.8):
            D=sum(h[1:])+sum(v[1:])
            Dcut=D-v[4]
            def unit(a):return spectral(a,lambda x:np.exp(1j*t*x))
            u=unit(K2)@unit(-D)
            w=unit(K2-v[4])@unit(-Dcut)
            assert opnorm(u-w)<(2*.6*t)**5/120+2.e-14

def inclusion_test():
    n=6
    full=(1<<n)-1
    unit=np.eye(2**n)
    slots=[]
    z=[]
    y=[]
    for i in range(n):
        for l in range(1,min(n-i,3)+1):
            slots.append(((1<<l)-1)<<i)
            z.append(.002/(2**l))
            y.append(put(herm(2**l,.015),n,i,l))
    assert max(sum(p*2**s.bit_count() for p,s in zip(z,slots) if s>>i&1) for i in range(n))<.5
    def sets(T,start=0):
        yield ()
        for i in range(start,len(slots)):
            s=slots[i]
            if s&T==s:
                for tail in sets(T^s,i+1):yield (i,)+tail
    def factor(ids):
        return np.prod([z[j] for j in ids])
    @lru_cache(None)
    def zz(T):
        return sum((-1)**len(ids)*factor(ids) for ids in sets(T))
    lam=.4
    Q=[put(thermal(herm(2)),n,i,1) for i in range(n)]
    def base(T,scaled):
        return reduce(np.matmul,[Q[i]+(lam*unit if scaled else 0)
                                 for i in range(n) if not (T>>i&1)],unit)
    def selected(ids,tilt):
        return reduce(np.matmul,[(unit+y[j]) if tilt else
              (y[j]*z[j]*lam**slots[j].bit_count()) for j in ids],unit)
    allsets=list(sets(full))
    one=sum(selected(ids,False)@base(sum(slots[j] for j in ids),True) for ids in allsets)
    two=np.zeros_like(one)
    for T in range(full+1):
        weights={ids:factor(ids)*zz(T^sum(slots[j] for j in ids)) for ids in sets(T)}
        assert min(weights.values())>0
        for inc in weights:
            check('inclusion probability',sum(p for ids,p in weights.items() if set(inc)<=set(ids)),factor(inc))
        Xt=sum(w*selected(ids,True) for ids,w in weights.items())
        two+=lam**T.bit_count()*Xt@base(T,False)
    check('positive re-expansion',one,two)
    print('Labels',n,'overlapping intervals',len(slots),'disjoint subcollections',len(allsets))

if __name__=='__main__':
    entropy_test()
    actual_chain()
    inclusion_test()
    for k,v in errors.items():
        print(k,len(v),'max error',format(max(v),'.3g'))
