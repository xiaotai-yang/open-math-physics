"""Exact-order and numerical checks of the normalization in Appendix T."""
import numpy as np
from identities import adj, check, matrix, polar
from circuit_cost import matrix_exp
from scale_identities import hermitian, positive_power
from coefficient_grid import conditional_trace, inverse_sqrt_near


def generators(k):
    vals,u=np.linalg.eigh(k)
    t,w=np.polynomial.legendre.leggauss(240)
    t=t*6;w=w*6
    z=1j*t[:,None,None]
    dif=vals[:,None]-vals[None,:]
    f=1+np.einsum("t,tij->ij",w*np.exp(1.-np.cosh(t))/np.pi,
                   np.expm1(z*dif)/(1j*t[:,None,None]))
    p=lambda x:u@((adj(u)@x@u)*f/2)@adj(u)
    g=np.exp(-dif/2)*f
    return p,lambda x:u@((adj(u)@x@u)*g/2)@adj(u)


def transfer(k,w,steps):
    p,h=generators(k)
    i=np.eye(len(k))
    s=matrix_exp(-k/2)
    xs=positive_power(w,1./steps)-i
    y=i
    d=i
    for j in range(steps):
        u=positive_power(w,-j/(2*steps))@d
        check(u@adj(u),i,1.e-9)
        x=adj(u)@xs@u
        for l in range(6):
            a,b=p(x),h(x)
            check(a+adj(a),x,1.e-9)
            check(s@a,b@s,1.e-9)
            di=i+a
            f=np.linalg.solve(di,a)
            next_x=-f@adj(f)
            check(di@(i+next_x)@adj(di),i+x,1.e-9)
            d=d@di
            y=y@(i+b)
            x=next_x
        check(d@adj(d),positive_power(w,(j+1)/steps),1.e-9)
        check(y@s,s@d,1.e-9)
    check(y@s@s@adj(y),s@w@s,1.e-9)
    return d,y


def lifting():
    for n in (3,5,9):
        for rep in range(4):
            k=2*hermitian(matrix(n))
            w=matrix_exp(1.8*hermitian(matrix(n)))
            if np.linalg.norm(w@k-k@w)<.01:
                raise ArithmeticError("Commuting sample generated.")
            d,y=transfer(k,w,20)
            for a in [d,y]:
                check(a@np.linalg.inv(a),np.eye(n))
    print("Positive lift, 240 successive powers and 1440 small factorizations checked.")


def restrict():
    for m,n in ((2,2),(2,3),(3,2),(4,3)):
        d=m*n
        wt=matrix_exp(.6*hermitian(matrix(m)))
        w=np.kron(wt,np.eye(n))
        unit=polar(matrix(m))[0]
        perturb=matrix_exp(.06j*hermitian(matrix(d)))
        dp=positive_power(w,.5)@np.kron(unit,np.eye(n))@perturb
        c=conditional_trace(dp,m,n)
        cp=conditional_trace(np.linalg.inv(dp),m,n)
        check(adj(c),cp@w)
        h=c@cp
        # Left correction is essential since w and h need not commute.
        fixed=inverse_sqrt_near(h)@c
        check(fixed@adj(fixed),w)
        check(np.linalg.inv(fixed),cp@inverse_sqrt_near(h))
        sc=np.kron(matrix_exp(.65*hermitian(matrix(m))),matrix_exp(.4*hermitian(matrix(n))))
        cross=matrix_exp(.11*matrix(d))
        local=np.kron(matrix_exp(.13*matrix(m)),matrix_exp(.13*matrix(n)))
        g=cross@local
        v=g@sc
        vi=np.linalg.inv(v)
        pin=lambda a:cross@conditional_trace(np.linalg.solve(cross,a@cross),m,n)@np.linalg.inv(cross)
        ap=v@dp@vi
        y=pin(ap)
        yp=pin(np.linalg.inv(ap))
        check(y,v@c@vi)
        check(yp,v@cp@vi)
        a=inverse_sqrt_near(y@yp)@y
        check(a@v,v@fixed)
        check(a@v@adj(v)@adj(a),v@w@adj(v))
        xx=np.kron(.007*hermitian(matrix(m)),np.eye(n))
        z=xx/2+1j*.01*hermitian(matrix(d))
        z0=conditional_trace(z,m,n)
        check(z0+adj(z0),xx)
        check(pin(v@z@vi)@v,v@z0)
    print("Normalized restrictions, exterior cancellation and linear lift verified for four patches.")


if __name__=="__main__":
    lifting()
    restrict()
