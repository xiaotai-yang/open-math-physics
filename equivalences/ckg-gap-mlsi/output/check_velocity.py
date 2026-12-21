"""Direct finite tests of the two Poisson transports.

The quantum test uses the analytic Gaussian/Metropolis frequency Gram
matrix and the Fourier transform of the complex weight z. The classical
calculation checks the transport on signed trial functions as well as
the oriented-edge cancellation. No large-volume estimates enter.
"""
from itertools import product
import numpy as np
from numpy.linalg import norm
from scipy.linalg import eigh
from scipy.special import ndtr, softmax, xlogy
from check_sector import P, kron, vec, dag

rng = np.random.default_rng(4594)


def classical(n):
    d = 2**n
    x = np.arange(d)
    flip = x[:,None] ^ (1 << np.arange(n))
    z = 2*((x[:,None] >> np.arange(n)) % 2)-1
    basis = np.c_[z, z[:,1:]*z[:,:-1]]
    D, dD = (basis@rng.normal(size=basis.shape[1])*.35 for _ in range(2))
    def data(s):
        mu = softmax(-D-s*dD)
        c = mu[flip]/(mu[:,None]+mu[flip])
        L = -np.diag(c.sum(axis=1))
        L[x[:,None],flip] = c
        return mu,c,L
    mu,c,L = data(0)
    G = lambda f: f[flip]-f[:,None]
    Gamma = lambda f,h: (c*G(f)*G(h)).sum(axis=1)/2
    W = mu@dD-dD
    V = np.linalg.solve(-L+np.outer(np.ones(d),mu),W)
    f = rng.normal(size=d)
    f[0]=0.
    df = -Gamma(f,V)
    def obs(s):
        u,cs,Ls=data(s)
        a=f+s*df
        m=u@(a*a)
        return np.array([m, u@xlogy(a*a,a*a/m), -(u*a)@(Ls@a)])
    ds = 1e-5
    der = (obs(ds)-obs(-ds))/(2*ds)
    dc = (data(ds)[1]-data(-ds)[1])/(2*ds)
    de = mu@(.5*(dc*G(f)**2).sum(axis=1))
    target = de+mu@(Gamma(V,Gamma(f,f))-2*Gamma(f,Gamma(V,f)))
    Gi = xlogy(f*f,f*f)
    Gp = 2*(xlogy(f,f*f)+f)
    target_S = mu@(Gamma(V,Gi)-Gp*Gamma(V,f))
    ri = abs(der-np.array([0,target_S,target])).max()
    a=G(f)
    h=G(V)
    un=0.
    paid=0.
    for i,j in product(range(n),repeat=2):
        fi=flip[:,i]
        dcij=c[fi,j]-c[:,j]
        ff=a[fi,j]-a[:,j]
        vv=h[fi,j]-h[:,j]
        one=c[:,i]*dcij*(h[:,i]*a[fi,j]**2-2*a[:,i]*h[fi,j]*a[fi,j])
        two=-2*c[:,i]*c[:,j]*a[:,i]*vv*a[fi,j]
        three=c[:,i]*c[:,j]*h[:,i]*ff**2
        if abs(i-j)>1:
            un+=abs(mu@three)
        else:
            paid+=mu@three
        paid+=mu@(one+two)
    assert un<1.e-10
    assert abs(.25*paid+de-target)<1.e-10
    assert ri<2.e-7
    return ri


def quantum(n):
    d=2**n
    eye=np.eye(d)
    L=lambda A: np.kron(A,eye)
    R=lambda A: np.kron(eye,A.T)
    ops=[kron(p if j==i else np.eye(2) for j in range(n))
         for i in range(n) for p in P]
    H=sum(rng.normal()*a for a in ops)
    H+=sum(rng.normal()*a@b for a,b in product(ops[:3],ops[3:6]))
    E,U=eigh(3.1*H/norm(H))
    omega = (E[:,None]-E[None,:]).ravel()
    ops=[dag(U)@A@U for A in ops]
    w=np.exp(-E/2)
    w/=norm(w)
    psi=vec(np.diag(w))
    delta=-omega[:,None]+omega[None,:]
    A=-(np.diag(E)-np.dot(w*w,E)*eye)/4
    def K_func(s):
        x=omega*np.exp(s)
        gain=sum(vec(a).conj()[:,None]*vec(a)[None,:] for a in ops)
        m=(x[:,None]+x[None,:])/2
        gram=np.exp(-(x[:,None]-x[None,:])**2/8)*(ndtr(-m-.5)+np.exp(-m)*ndtr(m-.5))
        G=(gain*gram).reshape(d,d,d,d).transpose(1,3,0,2).reshape(d*d,d*d)
        gain0=(G@vec(eye)).reshape(d,d)
        r=np.exp(-E*np.exp(s)/2)
        B=gain0*r[:,None]/(r[:,None]+r[None,:])
        T=G-L(dag(B))-R(B)
        kms=np.sqrt(r[:,None]*r[None,:]).ravel()
        K=-T*kms[:,None]/kms[None,:]
        return K,T,gram
    K,T,gram=K_func(0.)
    ev=eigh(K,eigvals_only=True)
    Tavg=T*np.exp(-delta**2/4)
    F=np.linalg.solve(-Tavg+np.outer(vec(eye),vec(np.diag(w*w))),2*vec(A)).reshape(d,d)
    assert norm(F-dag(F))<1.e-9
    matrix_units = np.eye(d*d).reshape((-1,d,d))
    rows=np.stack([L(V)-np.exp(q/2)*R(V)
                   for V,q in zip(matrix_units,omega)])
    Crows=np.stack([L(V@F-F@V) for V in matrix_units])
    G=sum(vec(a).conj()[:,None]*vec(a)[None,:] for a in ops)*gram
    def cf(b):
        return (1-np.tanh(b/4))*np.exp(-b*b/4)/2
    # vi* vj carries exp(i v (omega_i-omega_j)).
    b=omega[:,None]-omega[None,:]
    def contract(A,m,B):
        return np.einsum('pia,pq,qib->ab',A.conj(),m,B,optimize=True)
    KD=contract(rows,G*.5/np.cosh(b/4),rows)
    Z=contract(rows,G*cf(b),rows)
    Z0=-Tavg*np.tile(w,d)[:,None]/np.tile(w,d)[None,:]
    DL=contract(Crows,G*cf(-b),rows)
    transpose=np.eye(d*d).reshape(d,d,d*d).transpose(1,0,2).reshape(d*d,d*d)
    DR=transpose@DL.conj()@transpose
    S=L(A)+R(A)-DL-DR
    res=[norm(K-KD),norm(Z-Z0),norm(DL+dag(DL)-2*L(A)),
         norm(S+dag(S)),norm(S@psi-2*L(A)@psi)]
    for O in ops[:4]:
        for u,v in [(-.8,.24),(.3,-.9),(2.3,1.2)]:
            def drow(s):
                nu=omega*np.exp(s)
                coeff=np.exp(-(u-nu)**2/4-1j*v*nu)*vec(O)
                return L(coeff.reshape(d,d))-R((coeff*np.exp(nu/2)).reshape(d,d))
            a=1.e-5
            r=drow(0)
            ans=(drow(a)-drow(-a))/(2*a)+r@(L(A)+R(A))-(L(A)+R(A))@r
            coeff=np.exp(-(u-omega)**2/4-1j*v*omega)*vec(O)
            coeff*=omega*((u-omega)/2+.25-1j*v)
            direct=np.einsum('p,pij->ij',coeff,rows)
            res.append(norm(ans-direct))
    ds=6.e-6
    dK=(K_func(ds)[0]-K_func(-ds)[0])/(2*ds)
    res.append(norm((dK+K@S-S@K)@psi))
    assert max(res)<1.e-6, res
    return max(res)


if __name__=="__main__":
    print("Maximum classical differential error",max(classical(n) for n in [3,5,6]*4))
    print("Maximum quantum transport error",max(quantum(n) for n in [1,2,3]*3))
