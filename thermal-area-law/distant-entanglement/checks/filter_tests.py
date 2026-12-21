"""Physical log filter and short counter checks for Part W."""
import numpy as np
from itertools import product
from collections import defaultdict
from functools import reduce

def moves(config):
    out=[]
    k=len(config)
    allowed=[(('c0',),('r1',),range(k))]
    for bit in '01':
        allowed.extend([(('r'+bit,),('c'+bit,),[0]),
                  (('c1',bit),('0','c'+bit),range(k-1)),
                  (('0','r'+bit),('r0',bit),range(k-1))])
    for a,b,sites in allowed:
        for i in sites:
            j=i+len(a)
            if config[i:j]==a:out.append((1,config[:i]+b+config[j:]))
            if config[i:j]==b:out.append((-1,config[:i]+a+config[j:]))
    return out

def check_path(k):
    start=('0',)*(k-1)+('r0',)
    last=None
    at=start
    words=[]
    seen=set()
    while True:
        state=at
        assert state not in seen
        seen.add(state)
        assert sum(len(s)==2 for s in state)==1
        i=next(j for j,s in enumerate(state) if len(s)==2)
        assert all(bit=='0' for bit in state[:i])
        assert (state[-1]=='r0')==(state==start)
        if state[0][0]=='c':
            words.append(sum((1<<j)*int(bit[-1]) for j,bit in enumerate(state)))
        choices=moves(state)
        assert [s for direction,s in choices if direction<0]==([] if last is None else [last])
        nxt=[s for direction,s in choices if direction>0]
        if not nxt:break
        assert len(nxt)==1
        last,at=at,nxt[0]
    assert at==('0',)*(k-1)+('c1',)
    assert words==list(range(1<<k))
    assert len(seen)==4*((1<<k)-1)
    if k<=5:
        for config in product(('0','1','c0','c1','r0','r1'),repeat=k):
            assert all((c in seen)==(config in seen) for _,c in moves(config))
    print("counter bits",k,"path edges",len(seen)-1,"unique start verified")

rng=np.random.default_rng(6314)
errors=defaultdict(list)
def check(label,diff,tol=1.e-9):
    err=float(np.max(abs(diff)))
    assert err<tol,(label,err)
    errors[label].append(err)
def H(n):
    A=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    B=A+A.conj().T
    return B/np.linalg.norm(B,2)

def spectral(Z):
    e,u=np.linalg.eigh(Z)
    loge=np.log(e)
    def power(x):
        return (u*np.exp(loge*x))@u.conj().T
    return power,(u*loge)@u.conj().T

def experiment():
    I=np.eye(2)
    K=sum(np.kron(np.kron(np.eye(2**i),H(4)),np.eye(2**(3-i))) for i in range(4))
    e,u=np.linalg.eigh(K)
    chi=(u*(np.exp(-e)/sum(np.exp(-e))))@u.conj().T
    O=np.kron(np.diag([1,-1]),np.eye(16))
    cp,logc=spectral(chi)
    for scale in (.25,1.,2.):
        d,v=np.linalg.eigh(H(4))
        n=(v*np.exp(scale*d))@v.conj().T
        N=np.kron(np.eye(8),n)
        npow,_=spectral(N)
        omega=npow(.5)@chi@npow(.5)
        opow,logo=spectral(omega)
        U=cp(.5)@npow(.5)@opow(-.5)
        check('polar unitary',U.conj().T@U-np.eye(32))
        def f(z,s):
            return opow(-1j*z)@npow(-s*.5)@cp(1j*z)@O@cp(-1j*z)@npow(s*.5)@opow(1j*z)
        def diff(d):
            return (d(-2*h)-8*d(-h)+8*d(h)-d(2*h))/(12*h)
        comm=-1j*((logo-logc)@O-O@(logo-logc))
        h=.0015
        for s in (-1,1):
            check('log commutator derivative',diff(lambda z:f(z,s))-comm)
            for t in (0.,.11,.59,2.):
                expected=opow(-1j*t)@U.conj().T@cp(1j*t)@O@cp(-1j*t)@U@opow(1j*t)
                check('matched outer value',f(t+.5j*s,s)-expected)
        # Integrate the center-axis jump. Along the upper half-strip the
        # positive boundary orientation runs left to right on this axis.
        pts,wt=np.polynomial.legendre.leggauss(42)
        val=0j
        for j in range(-6,6):
            for p,w in zip(pts,wt):
                t=j+(p+1)/2
                val+=w*.5*np.pi**2/np.sinh(np.pi*t)**2*(f(t,1)-f(t,-1))/(2j*np.pi)
        check('integrated center jump',val-comm,1.e-8)
    for da,dc in [(2,4),(4,2),(3,5)]:
        # Nonpositive witnesses from a partial transpose.
        B=H(da*dc)
        W=(B@B).reshape(da,dc,da,dc).transpose(2,1,0,3).reshape(da*dc,da*dc)
        W/=np.linalg.norm(np.trace(W.reshape(da,dc,da,dc),axis1=0,axis2=2),2)
        Q=np.trace(W.reshape(da,dc,da,dc),axis1=0,axis2=2)
        delta=.002
        N=Q+delta*np.eye(dc)
        n,_=spectral(N)
        z=np.kron(np.eye(da),n(.5))
        y=np.kron(np.eye(da),n(-.5))
        WN=y@W@y
        X=H(da*dc)
        state=X@X/np.trace(X@X)
        check('filter score',np.trace(WN@z@state@z)-np.trace(W@state))
        check('renormalized trace',np.trace(WN.reshape(da,dc,da,dc),axis1=0,axis2=2)-np.eye(dc)+delta*n(-1))
        assert np.linalg.norm(WN,2)<=2*da

if __name__=='__main__':
    for i in range(1,13):check_path(i)
    for i in range(2):experiment()
    for k,v in errors.items():
        print(k,len(v),'max error',format(max(v),'.3g'))
