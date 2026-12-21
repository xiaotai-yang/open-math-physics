"""Check the Cauchy--Riemann defect against noncommuting finite matrices.
Partial transpose is on the first spin group, with complex entries throughout.
"""
from collections import defaultdict
import numpy as np
from functools import reduce

rng=np.random.default_rng(4610)
errors=defaultdict(list)
def check(name,x,tol=2e-9):
    err=float(np.max(np.abs(x)))
    assert err<tol,(name,err)
    errors[name].append(err)
def kron(*ops):
    return reduce(np.kron,ops)
def herm(d):
    v=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    v+=v.conj().T
    return v/np.linalg.norm(v,2)
def spectral(H,f):
    w,u=np.linalg.eigh(H)
    return (u*f(w))@u.conj().T
def comm(L,R):return L@R-R@L

def test(da,db,dc):
    D=db*dc
    Ia,Ib,Ic,Id=(np.eye(i) for i in (da,db,dc,D))
    P=[herm(da) for _ in range(3)]
    Q=[kron(herm(db),Ic) for _ in range(3)]
    KD=1.6*herm(D)
    K=kron(herm(da),Id)+kron(Ia,KD)+sum(kron(p,q) for p,q in zip(P,Q))
    e,U=np.linalg.eigh(K)
    l=e-np.log(sum(np.exp(e)))
    def power(x):return (U*np.exp(x*l))@U.conj().T
    rho=power(1)
    W=herm(da*dc)
    # Undo the AC compression, keeping a possibly entangled test on AC.
    M=np.einsum('iklq,uv->iuklvq',W.reshape(da,dc,da,dc),Ib).reshape(da*D,da*D)
    def Mt(t):
        R=kron(Ia,spectral(KD,lambda z:np.exp(1j*t*z)))
        return R@M@R.conj().T
    def F(x,T,p=Ia):
        a=power(1-x).reshape(da,D,da,D)
        b=power(x).reshape(da,D,da,D)
        # X=|i><j| on the first register, so its transpose is |j><i|.
        return np.einsum(
            'urjs,isvw,vu,iwjr->',a,b,p,T.reshape(da,D,da,D),optimize=True)
    def f(x,t):return F(x,Mt(t))
    check('zero transpose identity',f(0,0)-np.trace(rho@M.reshape(da,D,da,D).transpose(2,1,0,3).reshape(da*D,da*D)))
    step=.0004
    def der(fun):
        return (fun(-2*step)-8*fun(-step)+8*fun(step)-fun(2*step))/(12*step)
    worst=0.
    for t in [-1.1,-.02,0.,.15,.88]:
        check('real center',f(0,t).imag)
        TT=Mt(t)
        vec=power(.5).reshape(da,D,da,D)
        half=np.einsum(
                'ajis,akws,ijwk->',vec.conj(),vec,TT.reshape(da,D,da,D),optimize=True)
        check('half power expectation',f(.5,t)-half)
        for x in (0.,.1,.29,.5):
            num=der(lambda z:f(x+z,t))+1j*der(lambda z:f(x,t+z))
            defect=sum(F(x,comm(kron(Ia,q),TT),p) for p,q in zip(P,Q))
            check('twice the complex derivative',num-defect)
            if not t:check('zero-time commutator',defect)
            worst=max(worst,abs(defect))
    assert worst>1.e-4
    print('dimensions',da,db,dc,'largest absolute defect',format(worst,'.5g'))
if __name__=='__main__':
    for ds in [(2,2,2),(2,3,3),(3,2,2),(3,3,2)]:
        test(*ds)
    for k,v in errors.items():
        print(k,len(v),'max error',format(max(v),'.3g'))
