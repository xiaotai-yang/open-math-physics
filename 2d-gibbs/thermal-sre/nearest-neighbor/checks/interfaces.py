"""Finite identities in the thermal companion and disk assembly.

These deterministic checks cover noncommuting algebra and normalizations.
They are not checks of asymptotic comparison estimates.
"""
import numpy as np
from identities import adj,check,matrix,vector,polar
from scale_identities import positive_power,hermitian


def trace_part(a,dims,traced):
    dims=list(dims)
    b=a.reshape(dims*2)
    for i in sorted(traced,reverse=True):
        b=np.trace(b,axis1=i,axis2=i+len(dims))
        dims.pop(i)
    n=int(np.prod(dims))
    return b.reshape(n,n)


def prob(n):
    a=matrix(n)
    x=a@adj(a)+.04*np.eye(n)
    return x/np.trace(x)


def entropy(a):
    w=np.linalg.eigvalsh(a)
    w=w[w>1.e-14]
    return -sum(w*np.log(w))


def logm(a):
    s,u=np.linalg.eigh(hermitian(a))
    return (u*np.log(s))@adj(u)


def vec(a):
    return a.reshape(-1)


def ket(a):
    return np.outer(a,a.conj())


def petz():
    for d in ((2,3,2),(3,2,2),(2,2,3)):
        a,b,c=d
        q=a*b
        n=a*b*c
        m=matrix(n)+1.3*np.eye(n)
        sigma=m@adj(m)
        sigma=sigma/np.trace(sigma)
        lam=trace_part(sigma,d,[2])
        k=[np.kron(np.eye(q),v) for v in np.eye(c)]
        rb=np.hstack([x@m for x in k])
        j=np.vstack([positive_power(sigma,.5)@adj(x)@positive_power(lam,-.5) for x in k])
        check(adj(j)@j,np.eye(q))
        check(np.kron(np.eye(c),adj(polar(m)[0]))@j,adj(polar(rb)[0]))
        amp=(j@positive_power(lam,.5)).reshape(c,n,q).transpose(1,2,0).reshape(n,n)
        check(amp,positive_power(sigma,.5))
        out=(j@lam@adj(j)).reshape(c,q,c,c,q,c)
        check(np.einsum('cabcdb->ad',out),lam)
        x0=positive_power(sigma,.5)
        full=ket(vec(x0))
        def h(keep):
            return entropy(trace_part(full,list(d)*2,set(range(6))-set(keep)))
        info=h([0,3,1])+h([1,2,5])-h([1])-h([0,1,2,3,5])
        check(info,2*(h([0,3,1])-h([1])))
    print("Rectangular Petz polar, stationary emission, canonical vector and paired entropy checked.")


def rotations():
    for a,b,c in ((2,3,2),(2,2,3)):
        om=prob(a*b*c)
        x=trace_part(om,(a,b,c),[2])
        y=trace_part(om,(a,b,c),[0])
        s=trace_part(om,(a,b,c),[0,2])
        i=np.eye(a)
        k=np.eye(c)
        left=lambda z:np.kron(positive_power(x,z),k)
        right=lambda z:np.kron(i,positive_power(y,z))
        mid=lambda z:np.kron(np.kron(i,positive_power(s,z)),k)
        f=lambda z:np.trace(positive_power(om,1-z)@left(z)@mid(-z)@right(z))
        d=entropy(x)+entropy(y)-entropy(om)-entropy(s)
        check((f(1.e-5)-f(-1.e-5))/(2.e-5),-d,1.e-8)
        for v in (-.82,-.1,0.,.61):
            t=1j*v
            even=positive_power(om,.5+t)-left(.5+t)@mid(-.5-t)@right(.5+t)
            odd=(right(t)@positive_power(om,-t)-mid(t)@left(-t))@positive_power(om,.5)
            check(np.linalg.norm(even)**2,2*(1-np.real(f(.5+t))))
            check(np.linalg.norm(odd)**2,2*(1-np.real(f(t))))
            z=mid(t)@left(.5)@mid(-.5-t)@right(.5)
            kg=(positive_power(x,.5)@np.kron(i,positive_power(s,-.5)))
            lg=(positive_power(y,.5)@np.kron(positive_power(s,-.5),k))
            kg=kg.reshape(a,b,a,b).transpose(0,2,1,3).reshape(a*a,b,b)
            lg=lg.reshape(b,c,b,c).transpose(1,3,0,2).reshape(c*c,b,b)
            kt=lambda u:positive_power(s,u)@kg@positive_power(s,-u)
            block=lambda w:w.reshape(a,b,c,a,b,c).transpose(0,3,2,5,1,4).reshape(a*a,c*c,b,b)
            check(block(z),kt(t)[:,None]@lg[None,:]@positive_power(s,.5))
            check(block(adj(z)),lg[None,:]@kt(t)[:,None]@positive_power(s,.5))
            jd=positive_power(s,.5)@kt(t).conj().transpose(0,2,1)@positive_power(s,-.5)
            upper=jd[:,None]@lg[None,:]@positive_power(s,.5)
            lower=lg[None,:]@jd[:,None]@positive_power(s,.5)
            transpose=np.einsum("ijxy,klxy->ijkl",upper,lower.conj())
            # Check the trace product explicitly to keep the order transparent.
            raw=np.empty_like(transpose)
            for r,h,u,l in np.ndindex(raw.shape):
                raw[r,h,u,l]=np.trace(lg[h]@kt(t+.5)[u]@s@adj(lg[l])@adj(kt(t-.5)[r]))
            check(transpose,raw)
            size=a*a*c*c
            if sum(np.linalg.svd(raw.reshape(size,size),compute_uv=False))>1+1e-11:
                raise ArithmeticError("Trace norm after partial transpose too large.")
    print("Both strip edges, derivative and the lower-edge transpose tested at eight frequencies.")


def norm_weight():
    for d,c in ((2,3),(3,2)):
        n=d*c
        g=np.eye(n)+.32*matrix(n)
        m=matrix(c)
        m=m/np.linalg.norm(m)
        q=trace_part(np.kron(np.eye(d),adj(m)@m)@g@adj(g),(d,c),[1])
        check(q,adj(q))
        s0d=positive_power(prob(d),.5)
        s0c=positive_power(prob(c),.5)
        s0=np.kron(s0d,s0c)
        y=adj(polar(s0@g)[0])
        w=positive_power(q,.5)@s0d@positive_power(s0d@q@s0d,-.5)
        check(adj(w)@w,np.eye(d))
        qinv=np.kron(positive_power(q,-.5),np.eye(c))
        w0=np.kron(w,np.eye(c))
        t0=adj(y)@adj(g)@qinv@w0
        d0=y@adj(w0)
        check(np.linalg.solve(s0,t0@s0),g@d0@qinv)
        check(trace_part(np.kron(np.eye(d),adj(m)@m)@adj(t0)@t0,(d,c),[1]),np.eye(d))
        # Exact positive transport survives a small nonsymmetric copy defect.
        dg=d0+.01*matrix(n)
        sqrtq=np.kron(positive_power(q,.5),np.eye(c))
        r=np.kron(np.eye(d)+.17*matrix(d),m)
        t=r@g@dg@qinv@np.linalg.inv(r)
        x=sqrtq@np.linalg.inv(dg)@adj(np.linalg.inv(dg))@sqrtq
        check(t@r@x@adj(r)@adj(t),r@g@adj(g)@adj(r),1.e-9)
        answer=trace_part(r@g@adj(g)@adj(r),(d,c),[1])
        lo=trace_part(r@np.kron(np.eye(d),np.linalg.inv(m)),(d,c),[1])/c
        check(answer,lo@q@adj(lo))
    print("Thermal boundary order, input weight and exact positive replacement verified.")


def log_derivative():
    from circuit_cost import matrix_exp
    for n in (3,5,8):
        m=np.eye(n)+.44*matrix(n)
        r=m@adj(m)
        j=logm(r)
        a=.16*(matrix(n))
        a=a-adj(a)
        d=matrix(n)
        y=adj(polar(m)[0])
        lam,v=np.linalg.eigh(j)
        dif=lam[:,None]-lam[None,:]
        f=np.ones_like(dif)
        mask=dif!=0
        f[mask]=dif[mask]/(2*np.sinh(dif[mask]/2))
        rhs=-a@j+j@a+v@(f*(adj(v)@adj(y)@(d+adj(d))@y@v))@adj(v)
        def orbit(t):
            u=matrix_exp(-t*a)@m@matrix_exp(t*d)
            return logm(u@adj(u))
        check((orbit(1.e-5)-orbit(-1.e-5))/(2.e-5),rhs,1.e-8)
    print("Derivative of the weighted matrix logarithm verified for three noncommuting sizes.")


if __name__=="__main__":
    for f in (petz,rotations,norm_weight,log_derivative):
        f()
