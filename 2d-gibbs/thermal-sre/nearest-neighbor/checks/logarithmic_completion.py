"""Numerical checks of the triangular arrays and log-prefix telescope."""
import numpy as np

from identities import adj,check,matrix,polar
from scale_identities import positive_power,hermitian
from circuit_cost import matrix_exp


def complete(t,r,c,g,bound):
    nr,nc=t.shape
    n=nr//r
    assert nr==n*r and nc==n*c
    known=np.block([[np.eye(nr),t/bound],[adj(t)/bound,np.eye(nc)]])
    p=np.zeros_like(known)
    for j in range(n):
        last=min(n,j+g+1)
        both=np.r_[0:r*last,nr+j*c:nr+nc]
        p[np.ix_(both,both)]+=np.linalg.inv(known[np.ix_(both,both)])
        if j+1<n:
            overlap=np.r_[0:r*last,nr+(j+1)*c:nr+nc]
            p[np.ix_(overlap,overlap)]-=np.linalg.inv(known[np.ix_(overlap,overlap)])
    if np.linalg.eigvalsh(hermitian(p))[0]<.5-1.e-10:
        raise ArithmeticError("The precision matrix lost its lower bound.")
    m=np.linalg.inv(p)
    check(m[:nr,:nr],np.eye(nr),2.e-9)
    check(m[nr:,nr:],np.eye(nc),2.e-9)
    out=m[:nr,nr:]*bound
    if np.linalg.norm(out,2)>bound+2.e-9:
        raise ArithmeticError("Completion exceeds its scale.")
    for j in range(n):
        end=r*min(n,j+g+1)
        check(out[:end,j*c:(j+1)*c],t[:end,j*c:(j+1)*c],2.e-9)
    return out


def matrices():
    for n in (3,5,8):
        for g in range(n):
            a=polar(matrix(3*n))[0][:,:2*n]
            masked=a.copy()
            for j in range(n):
                masked[(j+g+1)*3:,j*2:(j+1)*2]=0
            out=complete(masked,3,2,g,1.01)
            if g==n-1:
                check(out,a)
    print("Triangular completions checked on 16 arrays with rectangular blocks.")


def logarithm(b):
    x,u=np.linalg.eigh(hermitian(b))
    if min(x)<=0:
        raise ArithmeticError("Nonpositive input to matrix log.")
    return (u*np.log(x))@adj(u)


def windows(h,a):
    e,u=np.linalg.eigh(h)
    def logistic(x):
        return np.exp(-np.logaddexp(0.,-2*x))
    t=e[None,:]-a[:,None]
    w=(1-np.exp(-2))*logistic(t+.5)*logistic(.5-t)
    w=np.sqrt(w/w.sum(axis=0,keepdims=True))
    return [(u*v)@adj(u) for v in w]


def node(h,logs,g=3):
    d=len(h)
    m=d//2
    x=np.zeros_like(h)
    i=np.eye(d)
    bins=np.arange(-7,8)
    f=windows(h,bins)
    aa=[]
    for l,c in enumerate(logs):
        j=i[:,l*m:(l+1)*m]
        v=windows(c,bins)
        a=matrix_exp(h/2)@j@matrix_exp(-c/2)
        u=np.vstack(f)
        w=np.vstack(v)
        check(adj(u)@u,i)
        check(adj(w)@w,np.eye(m))
        t=u@a@adj(w)
        for y in range(len(bins)):
            t[d*(y+g+1):,y*m:(y+1)*m]=0.
        comp=complete(t,d,m,g,1.006)
        A=adj(u)@comp@w
        aa.append(A)
        b=matrix_exp(-h/2)@A@matrix_exp(c/2)
        error=np.zeros_like(b)
        for m1,a1 in enumerate(bins):
            for m2,a2 in enumerate(bins):
                if a1-a2<=g:
                    continue
                nv=comp[m1*d:(m1+1)*d,m2*m:(m2+1)*m]
                left=matrix_exp((-h+i*a1)/2)@f[m1]
                right=matrix_exp((c-a2*np.eye(m))/2)@v[m2]
                error+=np.exp(-(a1-a2)/2)*left@nv@right-f[m1]@f[m1]@j@v[m2]@v[m2]
        check(error,b-j)
        x+=b@adj(b)
    s=matrix_exp(h/2)
    C=s@positive_power(s@x@s,-.5)
    check(C@adj(C),np.linalg.inv(x))
    ll=[C@a for a in aa]
    check(sum(l@matrix_exp(z)@adj(l) for l,z in zip(ll,logs)),s@s,2.e-9)
    # Logarithmic resolvent integral needs no small eigenvalue division.
    t,w=np.polynomial.legendre.leggauss(12)
    numerical=0.
    for base in range(-58,58):
        for a,b in zip(base+.5*(1+t),w*.5/np.pi):
            lo=positive_power(i+matrix_exp(a*i-h),-.5)
            hi=positive_power(i+matrix_exp(h-a*i),-.5)
            numerical+=b*lo@np.linalg.solve(i+lo@(x-i)@lo,hi)
    check(numerical,C,3.e-10)
    return ll


def tree():
    # Actual middle log matrices disagree with the true ones by O(10^-4).
    # A common choice at parent and child is essential to the exact telescope.
    h=2.3*hermitian(matrix(4))
    b=matrix_exp(h)
    medium=[]
    for i in range(2):
        block=b[2*i:2*i+2,2*i:2*i+2]
        medium.append(logarithm(block)+1.e-4*hermitian(matrix(2)))
    upper=node(h,medium)
    total=0.
    for i in range(2):
        leaves=[logarithm(b[j:j+1,j:j+1]) for j in (2*i,2*i+1)]
        lower=node(medium[i],leaves)
        for j in range(2):
            v=upper[i]@lower[j]
            total+=b[2*i+j,2*i+j].real*v@adj(v)
    check(total,b,2.e-9)
    print("Off-band defect, resolvent order and telescoping after middle-log perturbations checked.")


if __name__=="__main__":
    matrices()
    tree()
