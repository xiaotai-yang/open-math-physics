"""Exact combinatorics and numerical checks on the ordinary expansion."""
from fractions import Fraction
from itertools import product
from math import factorial
from collections import Counter
import numpy as np

from identities import adj,check,matrix


def hc(n):
    a=matrix(n)
    return (a+adj(a))/2


def comm(a,b):
    return a@b-b@a


def unitary(h,t):
    e,v=np.linalg.eigh(h)
    return (v*np.exp(1j*t*e))@adj(v)


def tau(h,t,a):
    u=unitary(h,t)
    return u@a@adj(u)


def integral(f,t):
    x,w=np.polynomial.legendre.leggauss(14)
    return sum((t*b/2)*f(t*(1+a)/2) for a,b in zip(x,w))


def forced_difference():
    # Choose a distant change on site 3. A forced step at the first site
    # has no initial commutator. The second one has none either.
    one=np.eye(2)
    left=np.kron(hc(4),one)
    middle=np.kron(one,hc(4))
    end=np.kron(np.eye(4),hc(2))
    p=np.kron(hc(2),np.eye(4))
    h=left+middle
    hnew=h+end
    for sign in (1,-1):
        t=.52
        a,b,c=sign*left,sign*middle,sign*end
        k=a+b
        v=k+c
        # O has support {1}, and H_Z for the first step is a on {1,2}.
        # K_bar{1}=b and K_bar{1,2}=0.
        def last(s):
            return 1j*integral(lambda x:comm(comm(tau(k,-x,c),a),a)+
                                         comm(comm(tau(k,-x,c),b),a),s)
        check(last(t),comm(tau(k,-t,c),a))
        forced=1j*integral(lambda u:tau(b,u-t,comm(last(u),p)),t)
        check(forced,comm(tau(k,-t,c),p))
        check(tau(k,t,forced),comm(c,tau(k,t,p)))
        outer=1j*integral(lambda s:tau(v,t-s,comm(c,tau(k,s,p))),t)
        check(outer,tau(v,t,p)-tau(k,t,p))
        if np.linalg.norm(outer)<1e-6:
            raise ArithmeticError("Trivial commutator example.")
    print("Two forced steps, the reversed leg and the outer Duhamel sign verified for both signs.")


def ordered_counts():
    # Anchors A, B share the first restoration interval, C uses the second one.
    slots=list(product(range(3),range(2)))
    for n in range(1,7):
        rank=lambda pair:(int(pair[0]==2),pair[1])
        count=Counter(tuple(sorted(raw,key=rank)) for raw in product(slots,repeat=n))
        for item,k in count.items():
            ties=Counter(rank(v) for v in item)
            expected=Fraction(factorial(n))
            integral=Fraction(1,2**n)
            for group in ties.values():
                expected/=factorial(group)
                integral/=factorial(group)
            if expected!=k or integral/Fraction(k,6**n)!=Fraction(3**n,factorial(n)):
                raise ArithmeticError("Incorrect sorted probability for an ordered anchor list.")
    # Unequal step lengths and an explicit final padding slot.
    lengths=[1,2,4,1]
    for n in range(1,6):
        c=Counter()
        options=[j for j,l in enumerate(lengths) for _ in range(l)]
        for raw in product(options,repeat=n):
            if 3 not in raw:
                c[tuple(sorted(raw))]+=1
        for inds,k in c.items():
            integral=Fraction(1)
            for j,v in Counter(inds).items():
                integral*=Fraction(lengths[j]**v,factorial(v))
            if integral/Fraction(k,8**n)!=Fraction(8**n,factorial(n)):
                raise ArithmeticError("Incorrect padded time factor.")
    print("Stable bin ordering checked by exact enumeration through six anchors and five real times.")


def monomial_moments():
    cases=0
    for m in range(1,7):
        for powers in product(range(4),repeat=m):
            direct=Fraction(1)
            coefficient=Fraction(1,factorial(m))
            degree=0
            for i,p in enumerate(powers,1):
                degree+=p+1
                direct/=degree
                a=(i-1).bit_length()
                b=degree.bit_length()-1
                word=Fraction(i,2**a)*Fraction(2**b,degree)*Fraction(2**a,2**b)
                if word!=Fraction(i,degree) or a-b>1:
                    raise ArithmeticError("Failure of the one-index implementation.")
                coefficient*=word
            if coefficient!=direct:
                raise ArithmeticError("Moment mismatch.")
            cases+=1
    print(f"All {cases} ordered monomial integrals and their one-index multipliers checked exactly.")


def gauge_and_gram():
    # The normalization c_* is fixed by real quadrature. Using the shifted
    # density and the primitive of exp(i*t*x) checks the contour sign.
    u,w=np.polynomial.legendre.leggauss(180)
    u*=6.;w*=6.
    c=1/np.dot(w,np.exp(-np.cosh(u)))
    mu=c*np.exp(-np.cosh(u))
    shifted=c*np.exp(-np.cosh(u+.5j))
    for x in (-4.,-1.,-.05,0.,.2,1.3,3.):
        phi=np.dot(w*mu,np.exp(1j*x*u))
        check(np.dot(w*shifted,np.exp(1j*x*u)),np.exp(x/2)*phi)
        f=-1j*np.dot(w*shifted,np.expm1(1j*x*u)/(1j*x) if x else u)
        expected=(1-np.exp(x/2)*phi)/x if x else -.5
        check(f,expected)
        a=(1-phi)/x if x else 0.
        check(-a+np.exp(-x/2)*f,np.expm1(-x/2)/x if x else -.5)
    print("Contour, generator and Gibbs square-root differentiation signs checked at seven gaps.")


if __name__=="__main__":
    for f in (ordered_counts,monomial_moments,gauge_and_gram,forced_difference):
        f()
