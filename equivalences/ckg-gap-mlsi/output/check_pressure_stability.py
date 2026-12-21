"""Check the differential pressure argument and the compressed count identity.

The matrix sizes are finite. This tests the coefficient at thermal
frequencies and the extra-register compression, not the growth bound
on a lattice of increasing size.
"""
import numpy as np
from numpy.linalg import eigh, norm, eigvalsh
from scipy.linalg import expm
from scipy.special import ndtr,softmax
from check_encoding import parent
from check_sector import P,I,kron,dag,vec


def rand(rng,n):
    a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return (a+dag(a))/np.sqrt(2*n)


def check_pressure(rng,n):
    d=2**n
    D=rand(rng,d)
    ops=[kron(p if j==i else I for j in range(n)) for i in range(n) for p in P]
    tests=[rand(rng,d) for i in range(n)]
    tests=[h/norm(h,2)*2 for h in tests]
    F=sum(tests)
    G=sum(h@h for h in tests)
    s=rng.uniform(-.6,.6)
    v,U=eigh(D-s*F)
    p=softmax(-v)
    def avg(H):
        return p@np.diag(dag(U)@H@U).real
    def moment(t):
        r=expm(t*F-D)
        return np.trace(r@G).real/np.trace(r).real
    x=dag(U)@F@U-avg(F)*np.eye(d)
    y=dag(U)@G@U-avg(G)*np.eye(d)
    a,b=p[:,None],p[None,:]
    q=np.log(a)-np.log(b)
    km=np.divide(a-b,q,out=np.sqrt(a*b),where=abs(q)>1.e-9)
    slope=np.vdot(x,km*y).real
    h=1.e-5
    diff=abs(slope-(moment(s+h)-moment(s-h))/(2*h))
    cols=[dag(U)@P0@U for P0 in ops]
    K=parent(v,cols)
    gap=eigvalsh(K)[1]
    vx=np.vdot(x,p[:,None]*x).real
    vy=np.vdot(y,p[:,None]*y).real
    def energy(X):
        u=vec(X*np.sqrt(p)[None,:])
        return np.vdot(u,K@u).real
    slack=(energy(x)+energy(y))/(2*gap)-abs(slope)
    assert abs(slope)<=np.sqrt(vx*vy)+1.e-10
    assert diff<1.e-7 and slack>=-1.e-10
    # Compute the integrated commutator row in the Bohr basis.
    w=v[:,None]-v[None,:]
    nu=w[:,:,None,None]
    mu=w[None,None,:,:]
    m=(nu+mu)/2
    gram=np.exp(-(nu-mu)**2/8)*(ndtr(-m-.5)+np.exp(-m)*ndtr(m-.5))
    gram/=2*np.cosh((nu-mu)/4)
    gram=gram.reshape(d*d,d*d)
    units=np.eye(d*d).reshape(-1,d,d)
    errors=[]
    for H in (x,y):
        C=(units@H-H@units)*np.sqrt(p)
        C=C.reshape(d*d,d*d)
        raw=C.conj()@C.T
        ev=sum(np.vdot(vec(V),(gram*raw)@vec(V)).real for V in cols)
        errors.append(abs(ev-energy(H)))
    assert max(errors)<1.e-8
    return diff,max(errors),slack


def check_compression(rng):
    # Purely algebraic test with one auxiliary doubled qubit.
    # The vector is an arbitrary unit vector of the auxiliary space.
    O=vec(I)/np.sqrt(2)
    W0=np.kron(O,O)
    Y=expm(-rand(rng,2)/2)
    Y=vec(Y)/norm(Y)
    a=rng.normal(size=4)+1j*rng.normal(size=4)
    a/=norm(a)
    target=np.kron(Y,a)
    def rotation(x,y):
        z=np.vdot(y,x)
        phase=z/abs(z)
        u=x-y*phase
        return (np.eye(len(x))-2*np.outer(u,u.conj())/np.vdot(u,u))/phase
    W=rotation(W0,target)
    assert norm(W@W0-target)<1.e-10
    A=np.kron(np.eye(4),a[:,None])
    swap=np.eye(64).reshape(4,4,4,64).transpose(1,0,2,3).reshape(64,64)
    Z=np.kron(np.eye(4),dag(W))@swap@np.kron(np.eye(4),W)
    reset=np.eye(16)-np.outer(W0,W0)
    T=Z@np.kron(np.eye(4),reset)@Z
    B=np.kron(np.eye(4),W0[:,None])
    Q=dag(A)@W@reset@dag(W)@A
    err=norm(dag(B)@T@B-Q)
    assert err<1.e-9
    return err


if __name__=="__main__":
    rng=np.random.default_rng(993)
    data=np.array([check_pressure(rng,n) for n in [2,3]*6])
    print("max pressure derivative and integrated row errors",np.max(data[:,:2],axis=0))
    print("min variance comparison slack",np.min(data[:,2]))
    print("max auxiliary compression error",max(check_compression(rng) for _ in range(20)))
