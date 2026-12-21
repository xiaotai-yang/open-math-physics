"""Check finite identities in the single boundary estimate and ordered factorization."""
import numpy as np
from math import sqrt

rng=np.random.default_rng(67291)
I=np.eye
def normal(d):
    return rng.standard_normal((d,d))+1j*rng.standard_normal((d,d))
def unitary(d):
    return np.linalg.qr(normal(d))[0]
def density(d):
    x=normal(d)
    y=x@x.conj().T+.2*I(d)
    return y/y.trace()
def pw(A,p):
    w,v=np.linalg.eigh(A)
    return (v*np.exp(p*np.log(w)))@v.conj().T
def norm(M,p=np.inf):
    sv=np.linalg.svd(M,compute_uv=False)
    return sv[0]*np.linalg.norm(sv/sv[0],ord=p) if sv[0] else 0.
def k(*args):
    ret=I(1)
    for a in args:
        ret=np.kron(ret,a)
    return ret

def embed(Q,a,b,c):
    return k(Q,I(b)).reshape(a,c,b,a,c,b).transpose(0,2,1,3,5,4).reshape(a*b*c,-1)
def pt(M,a,c):
    return M.reshape(a,c,a,c).transpose(0,3,2,1).reshape(a*c,-1)
def phi(V,M,a,b,c):
    return np.einsum("xkuj,ublydk->xblydj",M.reshape(a,c,a,c),V.reshape(a,b,c,a,b,c)).reshape(a*b*c,-1)

def ch(A,X,C,a,b,c):
    # A on AB, C on BC. The partial-transpose witness is X.
    return norm(k(I(a),C)@embed(X,a,b,c)@k(A,I(c)),2)

def run():
    worst=0
    worst_power=0
    worst_stat=0
    for a,b,c in [(2,3,3),(3,2,2),(3,3,3)]:
        for _ in range(40):
            U=unitary(a*c)
            X=pt(U,a,c)
            A=normal(a*b)
            C=normal(b*c)
            L,R=k(A,I(c)),k(I(a),C)
            worst=max(worst,abs(ch(A,X,C,a,b,c)-norm(R@L,2)))
            M=normal(a*c)
            P=phi(R@L,M,a,b,c)
            assert np.max(abs(P-R@embed(M,a,b,c)@L))<1e-9
            t=rng.uniform(.001,.5)
            power=1/t
            ratio=norm(P,power)/(norm(A,power)*norm(C,power)*norm(M)**(1-2*t)*norm(pt(M,a,c))**(2*t))
            assert ratio<=1+1e-10
            worst_power=max(worst_power,ratio)
            H=pt(density(a*c),a,c)
            absH=pw(H@H,.5)
            sigma=np.trace(absH.reshape(a,c,a,c),axis1=1,axis2=3)/absH.trace()
            xi=density(a)
            stat=norm(H,1)/norm(k(pw(xi,-.5),I(c))@H@k(pw(sigma,.5),I(c)),1)
            assert stat<=1+1e-8
            worst_stat=max(worst_stat,stat)
    print(f"120 ordered Hilbert-Schmidt identities, largest absolute residual {worst:.3g}")
    print(f"120 interpolations, largest ratio {worst_power:.7g}")
    print(f"120 density comparisons, largest ratio {worst_stat:.7g}")
    # Test the obstruction to an erroneous conversion at pure product inputs.
    for d in [2,4,8]:
        F=I(d*d).reshape(d,d,d,d).transpose(1,0,2,3).reshape(d*d,d*d)
        value=np.linalg.norm(pt(F,d,d)[:,0])
        assert abs(value-sqrt(d))<1.e-13
        print(f"transpose of SWAP on a product vector at d={d}, norm {value:.7f}")
if __name__=="__main__":
    run()
