"""Finite checks for the ratio of two Gibbs filters, Part X."""
import numpy as np
from collections import defaultdict
rng=np.random.default_rng(463382)
err=defaultdict(list)
def record(key,x,tol=1.e-8):
    z=float(np.max(np.abs(x)))
    assert z<tol,(key,z)
    err[key].append(z)
def h(n,s=1):
    H=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    H+=H.conj().T
    return H*(s/np.linalg.norm(H,2))
def spec(A):
    a,v=np.linalg.eigh(A)
    return lambda x:(v*np.exp(x*a))@v.conj().T
def powers(A):
    a,v=np.linalg.eigh(A)
    return (lambda x:(v*(a**x))@v.conj().T),(v*np.log(a))@v.conj().T
def norm(A):return np.linalg.norm(A,2)
def run():
    Y=h(4,.95)
    H0=np.kron(h(4),np.eye(4))+np.kron(np.eye(4),h(4))
    H=H0+np.kron(np.eye(2),np.kron(Y,np.eye(2)))
    weights=np.kron(spec(h(2))(.77),np.kron(np.eye(4),spec(h(2))(1.1)))
    npow,_=powers(weights)
    xp,yp=spec(-H),spec(-H0)
    fx,gx=powers(npow(.5)@xp(1)@npow(.5))
    fy,gy=powers(npow(.5)@yp(1)@npow(.5))
    D=gx-gy+H-H0
    def F(z):
        return fx(-1j*z)@npow(-.5)@xp(1j*z)@yp(-1j*z)@npow(.5)@fy(1j*z)
    def d(t):
        return np.log(norm(npow(-.5)@xp(1j*t)@yp(-1j*t)@npow(.5)))
    record("center",F(0)-np.eye(16))
    step=.0004
    derivative=(F(-2j*step)-8*F(-1j*step)+8*F(1j*step)-F(2j*step))/(12*step)
    record("normal derivative",derivative-D)
    for t in (-3.7,-.87,.24,.95,3.1):
        u=F(t+.5j)
        record("unitary top",u.conj().T@u-np.eye(16))
        record("bottom norm",np.log(norm(F(t)))-d(t))
    # Approximate the two directional upper bounds. Positivity margin is
    # checked numerically, not used as a certified bound.
    pts,wt=np.polynomial.legendre.leggauss(48)
    forward=back=0
    def rev(t):
        return np.log(norm(npow(-.5)@yp(1j*t)@xp(-1j*t)@npow(.5)))
    for k in range(-6,6):
        for p,w in zip(pts,wt):
            t=k+(p+1)/2
            coeff=np.pi*w*.5/np.sinh(np.pi*t)**2
            forward+=coeff*d(t)
            back+=coeff*rev(t)
    ev=np.linalg.eigvalsh(D)
    assert ev[-1]<forward and -ev[0]<back
    print("log correction norm",format(norm(D),".6g"),
          "Poisson costs",format(forward,".6g"),format(back,".6g"))
    # A single product branch is recovered by deterministic completion.
    A=h(4,.7)[:2,:]
    B=h(4,.8)[:2,:]
    N=A.conj().T@A+.03*np.eye(4)
    M=B.conj().T@B+.03*np.eye(4)
    U,V=powers(N)[0],powers(M)[0]
    root=np.kron(U(.5),V(.5))
    T=np.kron(A@U(-.5),B@V(-.5))
    chosen=np.kron(A,B)
    record("product filter identity",T@root@xp(1)@root@T.conj().T-chosen@xp(1)@chosen.conj().T)
    assert norm(T)<=1+1.e-10
if __name__=='__main__':
    for _ in range(4): run()
    for k,v in err.items(): print(k,len(v),"max error",format(max(v),".3g"))
