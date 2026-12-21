"""Check the overlap, purity doubling and uniform-field arguments.

The pressure calculation contracts both orientations of a 2D torus.
The uniform-field and binary-prior calculations use exact enumeration
of small state spaces. These tests are separate from the proofs.
"""
import numpy as np
from numpy.linalg import eigh, matrix_power, svd
from scipy.special import softmax, logsumexp
from check_pressure import allsigns

rng = np.random.default_rng(45112)


def op(n,J1,J2,h):
    s=allsigns(n)
    g=(s*np.roll(s,-1,1)).sum(1)*J2+h*s.sum(1)
    T=np.exp(J1*(s@s.T)+.5*(g[:,None]+g[None,:]))
    w,U=eigh(T)
    return T/w[-1],np.log(w[-1]),w/w[-1]


def data(length,n,J1,J2,h):
    T,k,w=op(n,J1,J2,h)
    A=matrix_power(T,length//2)
    p=A*A
    Z=p.sum()
    p/=Z
    pi=p.sum(axis=1)
    tv=.5*abs(p-pi[:,None]*pi[None,:]).sum()
    fid=np.sqrt(p*pi[:,None]*pi[None,:]).sum()
    assert fid >= 1-tv-1e-12
    assert fid <= 1/np.sqrt(Z)+1e-11
    q=np.sum(w[:-1]**length)
    assert abs(Z-q-1)<1.e-10*(1+q)
    b=2*np.log(Z)-np.log(np.sum(w**(2*length)))
    assert np.log(Z)-1e-10<=b<=2*np.log(Z)+1e-10
    arc=A*matrix_power(T,3*length//2)
    arc/=arc.sum()
    assert abs(p-arc).sum()<=4*np.sqrt(q)+2.e-11
    return length*k+np.log(Z),b,q


def purities():
    err=0.
    for _ in range(4):
        a,b,h=rng.uniform(.001,.36,3)
        Z,E,F={},{},{}
        for i,j in [(4,4),(4,8),(8,4),(8,8)]:
            v,d1,q1=data(i,j,a,b,h)
            w,d2,q2=data(j,i,b,a,h)
            err=max(err,abs(v-w))
            Z[i,j]=v
            E[i,j]=[d1,d2]
            F[i,j]=[q1,q2]
        assert abs(2*E[4,4][0]+E[8,4][1]-4*Z[4,4]+Z[8,8])<1.e-9
        assert abs(2*E[4,4][1]+E[4,8][0]-4*Z[4,4]+Z[8,8])<1.e-9
        assert F[8,4][0]<=F[4,4][0]**2+1.e-10
        assert F[4,8][1]<=F[4,4][1]**2+1.e-10
    assert err<1.e-9
    print("Maximum difference between spatial contractions",err)
    # Uncoupled transverse lines allow a check at very large exact lengths.
    for d in [2,3,4,8]:
        for m in [8,24,40,64]:
            delta=lambda n:n**(d-1)*(2*np.log1p(.36**n)-np.log1p(.36**(2*n)))
            if delta(m)<2.**(-4*d-8):
                assert delta(2*m)<=8*8**d*delta(m)**2


def fields():
    n=12
    s=allsigns(n)
    w=(s[:,1:]*s[:,:-1])@rng.uniform(.2,1.1,n-1)+s@rng.normal(size=n)
    w+=.2*(s[:,2:]*s[:,:-2]).sum(1)
    m=s.sum(1)
    lower=((s[:,0]==-1)&(s[:,-1]==-1))
    outer_sum=s[:,1:-1].sum(1)
    z=s[:,3:9]
    code=((z+1)@2.**(np.arange(z.shape[1])-1)).astype(int)
    restrict=lambda p:np.bincount(code,weights=p,minlength=64)
    def joint(t):
        p=softmax(w+t*m)
        q=softmax(np.where(lower,w+t*outer_sum,-np.inf))
        return p,q
    def ent(t):
        p,q=map(restrict,joint(t))
        return p@np.log(p/q)
    err=0.
    for t in np.linspace(-.73,.51,10):
        p,q=joint(t)
        R=np.log(restrict(p)/restrict(q))[code]
        # R only uses the boundary of the retained six-spin interval
        for j in [5,6]:
            assert abs(R-R[np.arange(1<<n)^(1<<j)]).max()<1e-9
        cov=p@(R*m)-(p@R)*(p@m)
        expect=restrict(q*outer_sum)/restrict(q)
        gap=(restrict(p)-restrict(q))@expect
        assert gap>=(p-q)@z.sum(1)-1e-10
        diff=(ent(t+1e-5)-ent(t-1e-5))/(2e-5)
        err=max(err,abs(cov-gap-diff))
        assert ((p-q)@z).min()>-1.e-11
    assert err<1.e-7
    print("Uniform-field derivative error",err)


def odds():
    for _ in range(32):
        p,q=softmax(rng.normal(size=(2,23)),axis=1)
        W=softmax(2*rng.normal(size=(23,11)),axis=1)
        a=max(svd(np.sqrt(r[:,None]/(r@W)[None,:])*W,
                  compute_uv=False)[1]**2 for r in [p,q])
        assert 0<a<1
        for s in [.001,.04,.39,.7,.999]:
            def ratio(v,w):
                h=s*(1-s)*np.sum((v-w)**2/(s*v+(1-s)*w))
                return h/(1-h)
            assert ratio(p@W,q@W)<=a*ratio(p,q)+1e-10
        div=lambda p,q: p@np.log(p/q)
        assert div(p@W,q@W)<=a*div(p,q)/(a+(1-a)*np.minimum(p,q).sum())+1e-10
    print("Two-prior variance and entropy comparisons passed.")


if __name__=="__main__":
    purities()
    fields()
    odds()
