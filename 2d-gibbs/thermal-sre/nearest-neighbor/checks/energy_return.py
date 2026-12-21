"""Finite noncommuting checks for the energy test and random congruence."""
from itertools import product
from math import pi
import numpy as np

from identities import adj, check, matrix, polar, vector
from scale_identities import hermitian, positive_power, tensor


def outer(v):
    return np.outer(v, v.conj())


def logistic(x):
    return np.exp(-np.logaddexp(0., -np.asarray(x)))


def window_ensemble():
    # A random orientation of fixed distinct levels. The two measurement
    # bases neither commute with energy nor coincide with each other.
    d=8
    eye=np.eye(d)
    energy=np.array([-3.12,-2.52,-1.22,-.48,.19,1.41,2.81,3.09])
    o=polar(matrix(d))[0]
    at=lambda f:(o*f)@adj(o)
    root=at(np.exp(-energy/2))
    inv=at(np.exp(energy/2))
    target=root@root
    s=np.zeros_like(target)
    twist=s.copy()
    output=s.copy()
    choices=[(.46,polar(matrix(d))[0]),(.54,polar(matrix(d))[0])]
    bound=64.
    trace_cost=0.
    for j in range(-6,7):
        x=energy-j
        r=at(logistic(-2*(x-np.log(bound))))
        q=0.
        twirl=0.
        for p,u in choices:
            q+=p*(u*np.diag(adj(u)@r@u))@adj(u)
            for bits in product((0,1),repeat=3):
                sign=tensor(np.diag([1,(-1)**b]) for b in bits)
                w=u@sign@adj(u)
                twirl+=p*w@r@adj(w)/8
        check(q,twirl)
        trace_cost+=np.exp(-j)*np.trace(q).real
        sharp=at((x<=np.log(bound)).astype(float))
        dephased=sum(p*(u*np.diag(adj(u)@sharp@u))@adj(u) for p,u in choices)
        active=o[:,abs(x)<=3]
        test=adj(active)@dephased@active
        if test.size and min(np.linalg.eigvalsh(hermitian(test)))<1/bound:
            raise ArithmeticError("The finite test requires actual low-energy coverage.")
        u=56.
        omega=(1-np.exp(-u))*logistic(u*(x+.5))*logistic(u*(.5-x))
        f=at(np.sqrt(omega))
        fm=at(np.sqrt(omega)*np.exp(-x/2))
        fp=at(np.sqrt(omega)*np.exp(x/2))
        ff=at(logistic(u*(x+2))-logistic(u*(x-2)))
        # Replace the average in the preconditioner by a slightly different one.
        qbar=.999999*q+.000001*choices[0][1]@r@adj(choices[0][1])
        xj=positive_power(ff@qbar@ff+1.e-6*eye,-.5)
        c=xj@ff@q@ff@xj
        s+=f@c@f
        twist+=fm@c@fp
        for p,u0 in choices:
            for v in u0.T:
                wgt=p*np.exp(-j)*np.vdot(v,r@v).real
                output+=wgt*outer(fm@xj@ff@v)
    check(root@s@inv,twist)
    check(output,root@s@root)
    if trace_cost > 4*bound*np.trace(target).real:
        raise ArithmeticError("Trace cost too large.")
    if np.linalg.norm(s-eye,2)+np.linalg.norm(twist-eye,2)>1.e-3:
        raise ArithmeticError("Initial error too large in the example.")
    print("Two inequivalent energy measurements, phase average and 13 thermal windows checked.")


def correction():
    for d in (2,4,7):
        eye=np.eye(d)
        rot=polar(matrix(d))[0]
        root=(rot*np.exp(np.linspace(-1,1,d)))@adj(rot)
        inverse=np.linalg.inv(root)
        nat=lambda x:root@x@inverse
        samples=[(.25,.001*hermitian(matrix(d))),(.75,.001*hermitian(matrix(d)))]
        s=eye-sum(p*r for p,r in samples)
        step=sum(p*(eye+r/2)@s@(eye+r/2) for p,r in samples)
        corrected=np.zeros_like(root)
        for (pa,a),(pb,b),(pc,c),(pd,e) in product(samples,repeat=4):
            square=lambda w,x,y,z:(w@x+x@w)/2-y@(eye-z)@y/4
            t=square(a,b,c,e)
            check(t,adj(t))
            check(nat(t),square(nat(a),nat(b),nat(c),nat(e)))
            if np.linalg.norm(t,2)>2e-6:
                raise ArithmeticError("Quadratic sample bound failed.")
            corrected+=pa*pb*pc*pd*(eye-t)
        check(corrected,step)
    print("Random congruence correction and similarity verified on 48 ordered tuples.")


def amplification():
    for d in (17,31,63,105,507):
        x=np.linspace(0.,1./64.,512)
        y=np.sin(d*np.arcsin(16*x/d))
        out=np.zeros_like(x)
        coeff=1./16
        mass=0.
        for power in range(1,33,2):
            out+=coeff*y**power
            mass+=coeff
            coeff*=(power**2-d**(-2))/((power+1)*(power+2))
        check(x,out)
        if mass > (d/16)*np.sin(pi/(2*d)) or mass>1/8:
            raise ArithmeticError("Singular plane coefficient bound failed.")
    for p in (.001,.07,.5,.9,.999):
        a=np.sqrt(p)*vector(7)
        b=np.sqrt(1-p)*vector(7)*.005
        b*=1j*np.exp(-1j*np.angle(np.vdot(a,b)))
        check(np.linalg.norm(a+b),np.linalg.norm(a-b))
        check((outer(a+b)+outer(a-b))/2,outer(a)+outer(b))
    print("Singular-plane rescaling at 2560 values and five equal-norm pairings checked.")


if __name__=="__main__":
    window_ensemble()
    correction()
    amplification()
