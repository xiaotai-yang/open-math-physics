"""Finite tests for the independent contours and simultaneous area proof.
Use a five-spin system to check mixed complex derivatives with an external
test on both copies. All tolerances refer to double precision.
"""
from functools import reduce
from collections import defaultdict
import numpy as np

rng=np.random.default_rng(3535)
errors=defaultdict(list)
def check(label,x,tol=2.e-10):
    err=float(np.max(np.abs(x)))
    assert err<tol,(label,err)
    errors[label].append(err)

def kron(*args):
    return reduce(np.kron,args)

def herm(n,norm=.6):
    v=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    m=v+v.conj().T
    return norm*m/np.linalg.norm(m,2)
def matfn(M,f):
    v,U=np.linalg.eigh(M)
    return (U*f(v))@U.conj().T
def put(A,i,k=1):
    return kron(np.eye(2**i),A,np.eye(2**(5-i-k)))
def comm(a,b):
    return a@b-b@a

def derivatives():
    # The two disjoint rotating terms touch sites 0,1 and 3,4 respectively.
    # The center spin 2 couples to both, so the defects do not vanish.
    single=[put(herm(2),i) for i in range(5)]
    H0=sum(single)+put(herm(4),1,2)+put(herm(4),2,2)
    V=[put(herm(4),i,2) for i in (0,3)]
    micro=[single[0]+single[1],single[3]+single[4]]
    norm=np.sum(np.exp(-np.linalg.eigvalsh(H0+sum(V))))
    tests=[herm(2,1.) for _ in range(4)]
    coords=[0,4]
    def data(t):
        U=[matfn(L,lambda a:np.exp(1j*time*a)) for time,L in zip(t,micro)]
        W=[a@v@a.conj().T for a,v in zip(U,V)]
        K=H0+sum(W)
        delta=[1j*comm(L-H0,w) for L,w in zip(micro,W)]
        O=[U[i]@put(tests[i].T,j)@U[i].conj().T for i,j in enumerate(coords)]
        for i in range(2):
            check("Hamiltonian derivative",1j*comm(micro[i],W[i])+1j*comm(W[i],K)-delta[i])
            check("disjoint correction",comm(delta[i],O[1-i]))
        return K,O,delta
    ext=[put(tests[2],2),put(tests[3].T,2)]
    def score(K,O,x,normalizer=norm):
        items=sorted(zip(list(x)+[0.,.5],O+ext),key=lambda a:-a[0])
        e,U=np.linalg.eigh(K)
        prev=.5
        F=np.eye(len(K))
        for pos,Y in items:
            F=(F*np.exp(-(prev-pos)*e))@(U.conj().T@Y@U)
            prev=pos
        return np.sum(F.diagonal()*np.exp(-(prev+.5)*e))/normalizer
    def f(z):
        K,O,_=data(np.imag(z))
        return score(K,O,np.real(z))
    def dx(func,z,i,h=.002):
        d=np.eye(2)[i]*h
        def part(step):
            return (func(z-2*step)-8*func(z-step)+8*func(z+step)-func(z+2*step))/(12*h)
        return part(d)+1j*part(1j*d)
    for x in [(0.24,-.21),(-.03,.17),(.19,.28)]:
        t=np.array([1.2,-.9])
        z=np.array(x)+1j*t
        K,O,d=data(t)
        h=.004
        # Divided differences with respect to independent Hermitian
        # perturbations generate all relative positions of the insertions.
        def dr(i,F,B=K):
            return (F(B-2*h*d[i])-8*F(B-h*d[i])+8*F(B+h*d[i])-F(B+2*h*d[i]))/(12*h)
        g=lambda H:score(H,O,x)
        n=lambda H:np.sum(np.exp(-np.linalg.eigvalsh(H)))
        for i in range(2):
            check("one Cauchy-Riemann error",dx(f,z,i)-1j*dr(i,g),2.e-9)
            fn=lambda v:score(*data(np.imag(v))[:2],np.real(v),normalizer=n(data(np.imag(v))[0]))
            check("normalized correction",dx(fn,z,i)-1j*dr(i,lambda H:g(H)*norm/n(H)),2.e-9)
        mixed=dx(lambda v:dx(f,v,1),z,0)
        val=dr(0,lambda H:dr(1,g,H))
        assert abs(mixed)>1.e-7
        check("joint derivative insertion",mixed+val,3.e-8)
        print('x',x,'twice-derivative product',mixed,'two perturbations',-val)
        for a in (0.,.5,-.5):
            check("periodic junction",score(K,O,[.5,a])-score(K,O,[-.5,a]))
    # Independently check the sign in the restricted evolution used in T.
    K=H0+sum(V)
    x=[.14,-.23]
    def f0(z):
        J=micro[0]+V[0]
        U=matfn(J,lambda a:np.exp(1j*z[0].imag*a))
        O=[U@put(tests[0].T,0)@U.conj().T,put(tests[1].T,4)]
        return score(K,O,np.real(z))
    J=micro[0]+V[0]
    U=matfn(J,lambda a:np.exp(1j*.75*a))
    move=U@put(tests[0].T,0)@U.conj().T
    ref=score(K,[comm(K-J,move),put(tests[1].T,4)],x)
    check("fixed Hamiltonian motion in T",dx(f0,np.array(x)+np.array([.75j,0]),0)-ref,1.e-8)

def hardy_check():
    # With R(z)=B(I+zA), norm(A)<1, the exact minimizer of the
    # boundary norm at fixed constant v is R(z) B^{-1}v of degree one.
    for n in (2,3,6):
        A=herm(n,.2)+1j*herm(n,.15)
        B=np.eye(n)+herm(n,.33)+1j*herm(n,.18)
        poly=np.exp(2j*np.pi*np.arange(192)/192)
        R=B@(np.eye(n)[None]+poly[:,None,None]*A[None])
        W=R@R.conj().transpose(0,2,1)
        iW=np.linalg.inv(W)
        T=np.block([[np.mean(iW*poly[:,None,None]**(j-i),axis=0)
                     for j in range(4)] for i in range(4)])
        central=np.linalg.inv(T)[:n,:n]
        check("central spectral factor",central-B@B.conj().T)
        value=np.linalg.solve(T[n:,n:],-T[n:,:n])
        check("extremal Hardy polynomial",value[:n]-B@A@np.linalg.inv(B))
        check("vanishing higher terms",value[n:])

def simplex_check():
    for n,d in [(8,2),(16,4),(31,5)]:
        P=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        P/=np.linalg.norm(P,axis=1)[:,None]
        H=matfn(herm(d,2),np.exp)
        Q=P@H
        def candidate(v):
            B=Q.conj().T@((.5/n+.5*v)[:,None]*Q)
            val=np.trace(matfn(B,np.sqrt)).real
            deriv=np.linalg.norm(Q@matfn(B,lambda x:x**(-.25)),axis=1)**2
            return val,deriv,B
        v=np.ones(n)/n
        for _ in range(3000):
            val,deriv,B=candidate(v)
            if max(deriv)-deriv@v<1.e-7:break
            v*=deriv/(v@deriv)
        assert max(deriv)<=2*val+1.e-6
        check("sampling derivative normalization",deriv@(.5/n+.5*v)-val,1.e-9)
        e,U=np.linalg.eigh(B)
        check("lifted Hilbert singular values",
              np.linalg.svd(np.sqrt(.5/n+.5*v)[:,None]*Q,compute_uv=False)-np.sqrt(e[::-1]))
        assert np.all(np.max(abs(Q@U),axis=0)<=np.sqrt(2*val)*e**.25+1e-6)
        print("norming tests",n,"dimension",d,"relative row bound",float(max(deriv)/(2*val)))

if __name__=='__main__':
    derivatives()
    hardy_check()
    simplex_check()
    for k,v in errors.items():
        print(k,len(v),'max error',format(max(v),'.3g'))
