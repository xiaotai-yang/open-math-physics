"""Restriction with a common unchanged factor and physical-frame reconstruction."""
from itertools import product
import numpy as np
from identities import adj, check, matrix, polar
from scale_identities import hermitian, positive_power
from circuit_cost import matrix_exp


def conditional_trace(a,m,n):
    local=np.trace(a.reshape(m,n,m,n),axis1=1,axis2=3)/n
    return np.kron(local,np.eye(n))


def inverse_sqrt_near(a):
    eye=np.eye(len(a))
    d=a-eye
    if np.linalg.norm(d,2)>.2:
        raise ArithmeticError("Test outside the series disk.")
    value=eye.copy()
    x=eye
    for k in range(1,40):
        x=-(1-.5/k)*x@d
        value=value+x
    check(value@a@value,eye)
    return value


def check_pairs():
    for m,n,t in product((2,3,4),(2,3),(.002,.007)):
        d=m*n
        common=matrix_exp(.4*hermitian(matrix(n)))
        left=[matrix_exp(.55*hermitian(matrix(m))) for _ in range(2)]
        s0,s1=[np.kron(a,common) for a in left]
        w0=polar(matrix(m))[0]
        w=np.kron(w0,np.eye(n))@matrix_exp(1j*t*hermitian(matrix(d)))
        x=s1@w@np.linalg.inv(s0)
        inv=np.linalg.inv(x)
        y=conditional_trace(x,m,n)
        yp=conditional_trace(inv,m,n)
        wc=conditional_trace(w,m,n)
        check(y,s1@wc@np.linalg.inv(s0))
        check(yp,s0@adj(wc)@np.linalg.inv(s1))
        f=inverse_sqrt_near(yp@y)
        z=y@f
        zi=f@yp
        check(z@zi,np.eye(d))
        check(z@s0@s0@adj(z),s1@s1)
        check(z,s1@wc@positive_power(adj(wc)@wc,-.5)@np.linalg.inv(s0))
        check(conditional_trace(z,m,n),z)
        # The unnormalized expectation alone must lose the identity in this sample.
        if np.linalg.norm(y@s0@s0@adj(y)-s1@s1)<1e-12:
            raise ArithmeticError("Degenerate compression sample.")
        # Add left frames and check the physical transfer on the density.
        g0=np.eye(d)+.03*matrix(d)
        g1=np.eye(d)+.03*matrix(d)
        c=g1@z@np.linalg.inv(g0)
        check(c@g0@s0@s0@adj(g0)@adj(c),g1@s1@s1@adj(g1))
    print("Both restricted matrices, their inverse series and the physical transfer tested on 12 pairs.")


if __name__=="__main__":
    check_pairs()
