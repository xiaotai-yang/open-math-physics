"""Finite checks of occupied-work identities and of the common-input construction."""
import numpy as np
from identities import adj, check, matrix, vector, polar
from scale_identities import positive_power, exponential_antihermitian


def line(x):
    return np.outer(x,x.conj())


def sandwich():
    # Test both two and three auxiliary levels without prescribing either work letter.
    for q in (2,3):
        n=5
        alpha=1.3
        p=np.diag([1,1,0,0,0])
        z=np.eye(n)-2*p
        # An arbitrary unitary, so its upper block need not be skew-adjoint.
        u=polar(matrix(q*n))[0]
        m=alpha*u[:n,:n]
        k=(m-adj(m))/2
        k=(k-z@k@z)/2
        v=np.eye(q)
        d=np.outer(v[1],v[0])
        j=np.kron(d,u)-np.kron(d.T,adj(u))
        aux=np.kron((v[0]+v[1])/np.sqrt(2),v[0])
        proj=np.kron(line(aux),np.eye(n))
        refl=2*proj-np.eye(len(j))
        zq=np.eye(len(j))+np.kron(line(aux),z-np.eye(n))
        block=(j+refl@j@refl)/2
        isolated=(block-zq@block@zq)*alpha/2
        check(isolated,np.kron(line(aux),k))
        result=np.zeros_like(isolated)
        for a in np.eye(q*q):
            t=aux-a
            h=np.eye(q*q)-2*line(t)/np.vdot(t,t)
            w=np.kron(h,np.eye(n))
            result+=w@isolated@adj(w)
        check(result,np.kron(np.eye(q*q),k))
        check(exponential_antihermitian(result),np.kron(np.eye(q*q),exponential_antihermitian(k)))
    print("Occupied-work generator, including arbitrary off-block entries, verified for q=2 and q=3.")


def rectangular():
    for k in (1,3,5):
        n=6*k
        z=polar(matrix(n))[0]
        c=z[:,:k]
        t=z[:,k:2*k]
        for a in (0.,.05,.249):
            r=a*matrix(k)
            b=c@r+t@positive_power(np.eye(k)-adj(r)@r,.5)
            check(adj(b)@b,np.eye(k))
            d=(np.eye(n)-c@adj(c))@b@positive_power(np.eye(k)-adj(r)@r,-.5)
            u,s,vh=np.linalg.svd(r)
            x=(u*np.arcsin(s))@vh
            first=(d@adj(c)-c@adj(d))*np.pi/2
            second=c@x@adj(d)-d@adj(x)@adj(c)
            refl=np.eye(n)-2*c@adj(c)
            check(refl@first@refl,-first)
            check(refl@second@refl,-second)
            check(exponential_antihermitian(second)@exponential_antihermitian(first)@c,b)
            ce=c@adj(c)
            rr=ce@b@adj(c)
            check((np.eye(n)-ce)@b@adj(c)@positive_power(np.eye(n)-adj(rr)@rr,-.5),d@adj(c))
    print("Two off-diagonal rotations and their data-space embedding verified for nine isometries.")


def transfer(x,y):
    c=abs(np.vdot(y,x))
    if c<.5-1.e-14:
        raise ArithmeticError("Insufficient overlap.")
    z=np.exp(1j*np.arccos(np.clip(1-1/(2*c*c),-1.,1.)))
    w=1-1/(1+(z-1)*c*c)
    u=(np.eye(len(x))+(w-1)*line(x))@(np.eye(len(x))+(z-1)*line(y))
    check(line(u@x),line(y))
    return u


def projected_path():
    n=5
    a,b,d=np.linalg.qr(matrix(n))[0][:,:3].T
    p=line(a)
    q=np.eye(n)-p
    z=np.eye(n)-2*p
    def move(t,f):
        return np.cos(t)*a+np.sin(t)*(np.cos(f)*b+1j*np.sin(f)*d)
    for end in (np.pi/2,1.47,1.55):
        seq=[move(t,.35*t) for t in np.linspace(0,end,50)]
        i=max(i for i,v in enumerate(seq) if abs(np.vdot(a,v))>=.5)
        w=seq[i].copy()
        for j in range(i,len(seq)-1):
            left,right=[q@x/np.linalg.norm(q@x) for x in seq[j:j+2]]
            step=transfer(left,right)
            check(step@a,a)
            w=step@w
        v=seq[-1]
        multiplier=np.vdot(q@w,q@v)/np.vdot(q@w,q@w)
        check(q@v,multiplier*(q@w))
        if abs(multiplier)>2:
            raise ArithmeticError("Incorrect projected-path scale.")
        x=np.outer(q@v,a.conj())
        scale=.37+.72j
        coef=1j*scale*multiplier/np.vdot(w,a)
        kick=np.eye(n)+(np.exp(-1j*np.angle(coef))-1)*p
        h=abs(coef)*kick@(line(w)-z@line(w)@z)@adj(kick)/2
        check(h,1j*(scale*x-scale.conjugate()*adj(x)))
        k=end/np.sin(end)*(x-adj(x))
        check(exponential_antihermitian(k)@a,v)
    print("Projected paths, including an orthogonal pair, and both generator phases checked.")


def matrix_exp(a):
    # Scaling and a Taylor polynomial suffice for the small examples here.
    size=max(0,int(np.ceil(np.log2(max(1e-14,np.linalg.norm(a,2)/.25)))))
    x=a/(2**size)
    r=np.eye(len(a))
    for j in range(22,0,-1):
        r=np.eye(len(a))+x@r/j
    return np.linalg.matrix_power(r,2**size)


def analytic_interpolation():
    n=4
    pieces=[(matrix(n),matrix(n)) for _ in range(3)]
    parts=[(.13*(a-adj(a)),.12*(b+adj(b))) for a,b in pieces]
    def g(z):
        result=np.eye(n)
        for a,b in parts:
            result=matrix_exp(a+1j*z*b)@result
        return result
    for k in (24,32,42):
        r=k/3.
        points=np.pi*(np.arange(k+1)+.5)/(k+1)
        y=np.array([g(r*np.cos(t)) for t in points])
        for u in y:
            check(u@adj(u),np.eye(n))
        v=np.polynomial.chebyshev.chebvander(np.array([-1j/r]),k)[0]
        w=(2*(v@np.cos(np.outer(np.arange(k+1),points)))-1)/(k+1)
        check(w@y.reshape(k+1,-1),g(-1j).reshape(-1),1e-10)
        if np.abs(w).sum()>2*(k+1)*np.exp(k/r):
            raise ArithmeticError("Interpolation scale exceeded.")
    print("Evaluation from real unitary samples checked on three ordered, noncommuting evolutions.")


if __name__=="__main__":
    for f in (sandwich,rectangular,projected_path,analytic_interpolation):
        f()
