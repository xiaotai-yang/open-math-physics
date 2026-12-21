"""Local Gibbs response identities and a finite test of the energy comparison.

The interpolation check uses a commuting tilt for its exact zero remainder.
For a general tilt the finite-size likelihood remainder need not vanish. The
test evaluates the uncentered Duhamel identity and its real-time kernel even
when a distant perturbation is joint. It proves no decay rate.
"""
import numpy as np
from collections import defaultdict
from scipy.linalg import expm,expm_frechet
from scipy.integrate import quad
from thermal import adj,rand_h,norm,kron
from majorana import I,X,Y,Z

def q(x):
    y=np.where(abs(x)<1e-3,1,x)
    return np.where(abs(x)<1e-3,x*(1/12-x*x/720+x**4/30240),
                    .5/np.tanh(.5*y)-1/y)

def gibbs(D):
    M=expm(-D)
    return M/np.trace(M)

def expect(r,M):
    return np.einsum("ij,ji->",r,M)

def check(seed=515):
    r=defaultdict(list)
    def test(name,x,tol=3e-9):
        z=float(np.max(np.abs(x)))
        assert z<tol,(name,z)
        r[name].append(z)
    rng=np.random.default_rng(seed)
    mincorrection=[]
    for x in [0.,1e-7,-.5,.1,1.37,-9.,30.,45.]:
        qq=2*quad(lambda t:np.sin(x*t)/np.expm1(2*np.pi*t),0.,12.,
                  epsabs=3e-14,epsrel=3e-14)[0]
        test("real-time scalar integral",qq-q(x))
    def response(D,A,P):
        d,U=np.linalg.eigh(D)
        sigma=gibbs(D)
        ta=U@(q(d[:,None]-d[None,:])*(adj(U)@A@U))@adj(U)
        E,dE=expm_frechet(-D,-P)
        uncenter=-expect(dE,A)/np.trace(E)
        sym=expect(sigma,(A@P+P@A)/2)
        corr=expect(sigma,ta@P-P@ta)
        test("Duhamel correction",uncenter-sym-corr)
        delta=2.e-5
        num=(expect(gibbs(D+delta*P),A)-expect(gibbs(D-delta*P),A))/(2*delta)
        der=-uncenter+expect(sigma,A)*expect(sigma,P)
        test("centered energy derivative",der-num,9e-8)
        return corr
    for k in (3,4,5,8):
        for j in range(3):
            D=(1.+j)*rand_h(k,rng)
            A=rand_h(k,rng)
            P=rand_h(k,rng)
            mincorrection.append(abs(response(D,A,P)))
    assert min(mincorrection)>1e-6
    # Open six-site path. The distant Hamiltonian acts jointly on both endpoints.
    n=6
    def onsite(a,b):return kron(*[a if i==b else I for i in range(n)])
    z=[onsite(Z,i) for i in range(n)]
    x=[onsite(X,i) for i in range(n)]
    y=[onsite(Y,i) for i in range(n)]
    V=-.98*z[2]@z[3]
    P=-.73*z[0]@z[1]-.23*x[4]@x[5]-.64*z[4]@z[5]
    J=-3.21*x[0]@y[5]+1.56*z[0]@z[5]+2.7*y[0]
    H0=sum(.31*x[i]+.029*z[i] for i in range(n))
    H0-=.73*z[1]@z[2]+.22*y[1]@y[2]+.81*z[3]@z[4]
    for t in [0.,.34,.99]:
        D=H0+t*V
        test("disconnected exterior",expect(gibbs(D+J)-gibbs(D),V))
        for s in (0.,.5,1.):
            for W in (0,J):response(D+W+s*P,V,P)
    # Integrate the exact diagonal likelihood including a distant two-end tilt.
    A=sum(.11*z[i] for i in range(n))-sum(.88*z[i]@z[i+1] for i in range(n-1) if i!=2)
    Q=expm(1.8*z[0]@z[5]+.12*z[0]-.31*z[5])
    qa=Q.diagonal().real
    av=A.diagonal().real
    vv=V.diagonal().real
    def data(t):
        wt=np.exp(-av-t*vv)
        wt/=wt.sum()
        out=qa@wt
        return np.log(out),wt@vv-((qa*wt)@vv)/out
    target=data(1.)[0]-data(0.)[0]
    test("integrated diagonal likelihood",target-quad(lambda t:data(t)[1],0.,1.)[0])
    assert abs(target)>.03
    # Test the compression estimate for Q using a general entangled outer vector.
    slack=[]
    for _ in range(18):
        G=expm(.69*(rand_h(16,rng)+1j*rand_h(16,rng)))
        a=rng.normal(size=4)+1j*rng.normal(size=4)
        a/=np.linalg.norm(a)
        embed=kron(a[:,None],np.eye(4))
        Q=adj(embed)@G@adj(G)@embed
        e,u=np.linalg.eigh(Q)
        T=(u*np.sqrt(e))@adj(u)
        B=rand_h(4,rng)+1j*rand_h(4,rng)
        left=norm(np.linalg.solve(T,B@T))
        right=norm(np.linalg.solve(G,kron(np.eye(4),B)@G))
        slack.append(right-left)
        test("compression conjugation bound",max(0.,left-right))
    return r,min(mincorrection),target,min(slack)

if __name__=="__main__":
    r,m,t,s=check()
    for name,v in r.items():print(f"{name:<37s} n={len(v):4d} max={max(v):.4g}")
    print("Total",sum(len(v) for v in r.values()))
    print("Smallest discrepancy dropping Duhamel correction on dense tests",m)
    print("Change in log likelihood in commuting example",t)
    print("Smallest compression slack",s)
