"""Checks for Appendix R. The first tests isolate the sign interpolation algebra.

The Taylor test uses a tensor-factorizing local analytic family with an explicit
noncommuting unitary in place of the integral unitary. The last tests use the
actual two balanced multipliers on a small matrix and the tilted moment estimate.
"""
from itertools import product
from math import pi
import numpy as np
from identities import adj, check, matrix
from scale_identities import hermitian, tensor, positive_power
from circuit_cost import matrix_exp


def exp_affine(a,b,p):
    """Taylor coefficients of exp(a+z*b), via convolution, on small inputs."""
    d=len(a)
    term=np.zeros((p+1,d,d),complex)
    term[0]=np.eye(d)
    value=term.copy()
    for l in range(1,42):
        term[1:]=(term[1:]@a+term[:-1]@b)/l
        term[0]=term[0]@a/l
        value+=term
    return value


def times(a,b):
    return np.array([sum(a[j]@b[l-j] for j in range(l+1)) for l in range(len(a))])


def field_interpolation():
    letters=[np.eye(2),np.array([[0.,1.],[1.,0.]]),
             np.array([[0.,-1j],[1j,0.]]),np.diag([1.,-1.])]
    words=list(product(range(4),repeat=2))
    basis=np.array([tensor([letters[a],letters[b]]) for a,b in words])
    h=.008*(basis[5]+.43*basis[3]-.24*basis[12]+.73*basis[11])
    t=.13
    ident=np.eye(4)
    degree=6
    cases=[(a,b) for a,b in product(range(-3,4),repeat=2) if a]
    index={v:j for j,v in enumerate(cases)}
    fields=[]
    columns=[]
    m=exp_affine(ident*0,h/2,degree)
    for a,b in cases:
        w=tensor(letters[0]+(np.sign(s)*t)*letters[abs(s)] for s in (a,b))
        val,u=np.linalg.eigh(w)
        f=(u*(-np.log(val)))@adj(u)
        fields.append(f)
        # U(z)=exp(z[H,F]) is unitary at real z, with disconnected sites factoring.
        g=h@f-f@h
        x=times(m,exp_affine(0*ident,g,degree))
        y=times(times(x,exp_affine(-f,-h,degree)),x.conj().transpose(0,2,1))
        check(y[0],w)
        columns.append(y)
    columns=np.array(columns)
    p0=np.zeros(len(cases))
    p0[index[1,0]]=p0[index[-1,0]]=.5
    def building(word,sgn):
        out=0*p0
        for a,b in product((-1,1),repeat=2):
            x,y=word
            weight=(1+sgn*(a if x else 1)*(b if y else 1))/4
            out[index[a*(x or 1),b*y]]+=weight
        return out
    for word,z in zip(words[1:],basis[1:]):
        for s in (1,-1):
            p=building(word,s)
            check(p.sum(),1.)
            check(np.einsum("l,lij->ij",p,columns[:,0]),
                  ident+s*t**np.count_nonzero(word)*z)
    signed=[p0]
    for k in range(1,degree):
        needed=-sum(np.einsum("l,lij->ij",p,columns[:,k-j]) for j,p in enumerate(signed))
        coeffs=np.einsum("kij,ij->k",basis.conj(),needed)/4
        check(coeffs.imag,np.zeros(len(words)))
        new=coeffs[0].real*p0
        for z,word in zip(coeffs[1:].real,words[1:]):
            new+=abs(z)*t**(-int(np.count_nonzero(word)))*(building(word,np.sign(z))-p0)
        check(np.einsum("l,lij->ij",new,columns[:,0]),needed)
        signed.append(new)
    positive=sum(signed)
    if min(positive)<-1.e-15 or not .5<positive.sum()<2.:
        raise ArithmeticError("Sign cancellation exhausted the center reserve.")
    left=sum(p*matrix_exp(h/2)@matrix_exp(h@f-f@h)@matrix_exp(-h-f)@
             matrix_exp(f@h-h@f)@matrix_exp(h/2) for p,f in zip(positive,fields))
    # The retained degree-six sum is nonzero. Compare the observed error with
    # the tail predicted by the signed coefficients, through degree six in H.
    tail=sum(np.einsum("l,lij->ij",p,columns[:,degree-j:].sum(axis=1))
             for j,p in enumerate(signed))
    check(left-ident,tail,2.e-12)
    for scale in (1.,.5,.25):
        law=sum(p*scale**k for k,p in enumerate(signed))
        actual=np.einsum("l,lij->ij",law,
              sum(scale**k*columns[:,k] for k in range(degree+1)))
        check(actual-ident,sum(np.einsum("l,lij->ij",p,
              sum(scale**(l+j)*columns[:,l] for l in range(degree-j,degree+1)))
                  for j,p in enumerate(signed)))
        if np.linalg.norm(actual-ident)>2.e-7*scale**degree:
            raise ArithmeticError("Residual did not have the predicted cancellation order.")
    print("All 30 two-site sign laws and positive cancellations through order five checked.")


def field_correction():
    d=5
    # Use the actual rapid kernel of the draft, at bounded frequencies.
    t,w=np.polynomial.legendre.leggauss(224)
    t=t*6; w=w*6
    en=np.array([-.78,-.61,.06,.9,1.5])
    gap=en[:,None]-en[None,:]
    z=1j*t[:,None,None]
    weight=(w*np.exp(-np.cosh(t)+1.))/(pi)
    p=1+np.einsum("k,kij->ij",weight,np.expm1(z*gap)/z)
    h=np.einsum("k,kij->ij",w*np.exp(-np.cosh(t-.5j)+1.)/pi,
                np.exp(z*gap)/(.5+z))
    eye=np.eye(d)
    root=np.diag(np.exp(-en/2))
    original=[(.51,.01*hermitian(matrix(d))),(.49,.012*hermitian(matrix(d)))]
    data=root@(eye+sum(w*x for w,x in original))@root
    for j in range(2):
        updated=[]
        corrected=0.
        for prob,v in original:
            a=-p*v/2
            b=-h*v/2
            check(a+adj(a),-v)
            check(b@root,root@a)
            corrected+=prob*(eye+b)@data@(eye+adj(b))
            for prob2,x in original:
                y=a@x+x@adj(a)+a@(eye+x)@adj(a)
                check(y,adj(y))
                if np.linalg.norm(y,2)>8*max(np.linalg.norm(v,2),np.linalg.norm(x,2))**2:
                    raise ArithmeticError("Correction should be quadratic.")
                updated.append((prob*prob2,y))
        data=root@(eye+sum(w*v for w,v in updated))@root
        check(data,corrected)
        original=updated
    a=root@positive_power(eye+sum(w*v for w,v in original),-.5)@np.linalg.inv(root)
    check(a@data@adj(a),root@root)
    print("Balanced random correction checked with two generations and the final inverse.")


def moment():
    z=np.diag([1.,-1.])
    x=np.array([[0.,1.],[1.,0.]])
    i=np.eye(2)
    n0=tensor([(z+i)/2,i,i])+tensor([i,i,(i-z)/2])
    free=-.3*tensor([z,i,i])+.43*tensor([i,x,i])+.12*tensor([i,i,z])
    v=.007*tensor([x,z,i])-.009*tensor([i,z,x])
    g=.016
    check(free@n0,n0@free)
    for u in np.linspace(0.,1.,6):
        t=matrix_exp(-u*n0)
        def f(k):
            w=matrix_exp(-k)
            return np.trace(t@w).real/np.trace(w).real
        if f(free+v)>np.exp((1+np.exp(u))*g)*f(free):
            raise ArithmeticError("Moment comparison failed.")
    print("Tilted count and free-energy comparison tested for six noncommuting moments.")


if __name__=="__main__":
    field_interpolation()
    field_correction()
    moment()
