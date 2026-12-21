"""Finite checks of the two decompositions in ising.tex (NumPy, SciPy).

A seven-qubit chain has noncommuting, complex terms on its two exterior
spins. We evaluate activation conditions by exactly summing all subsets
of four monitored spins. A separate finite Trotter enumeration tests
the time-column and boundary estimates.
"""
from itertools import product
from math import prod
import numpy as np
from scipy.linalg import eigh
from scipy.special import softmax

I = np.eye(2)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1.,-1.])


def kron(mats):
    a = np.ones((1, 1))
    for m in mats:
        a = np.kron(a, m)
    return a


def site(n,i,A):
    return kron(A if j == i else I for j in range(n))


def expneg(D):
    e,U = eigh(D)
    return (U*np.exp(-e))@U.T.conj()


def reduce0(r):
    return np.trace(r.reshape(2,len(r)//2,2,len(r)//2),axis1=1,axis2=3)


def trace_norm(a):
    return sum(np.linalg.svd(a,compute_uv=False))


def monitor(exterior):
    n = 7
    J = [.6,.42,.72,.56,.64,.33]
    b = [.42,.62,.66,.7,.77,.7,.4]
    x = [site(n,i,X) for i in range(n)]
    z = [site(n,i,Z) for i in range(n)]
    h0 = -sum(w*z[i]@z[i+1] for i,w in enumerate(J))-b[0]*x[0]-b[-1]*x[-1]
    h0 += .11*z[0]-.15*z[1]+.27*z[4]
    h0 = h0 + kron([I]*5+[exterior])
    W = set(range(1,5))
    h0 = h0-b[5]*x[5]
    ids = list(range(1<<len(W)))
    sites = {s:{i for i in W if s & (1<<(i-1))} for s in ids}
    full = ids[-1]
    weights = {}
    for s in ids:
        weights[s] = expneg(h0-sum((b[i]*x[i] for i in sites[s]),start=0))
    z0 = np.trace(weights[full]).real
    weights = {s: w/z0 for s,w in weights.items()}
    R = {s:reduce0(weights[s]) for s in ids}
    exact = {s:sum((-1)**(s^t).bit_count()*R[t] for t in ids if not (t & ~s))
             for s in ids}
    assert trace_norm(sum(exact.values())-R[full]) < 1.e-12
    worst = 0.
    for A,F in product(ids, repeat=2):
        if A&F:
            continue
        val = sum(exact[s] for s in ids if s&A == A and s&F == 0)
        bound = prod(np.cosh(b[i])-1 for i in sites[A])
        worst = max(worst,trace_norm(val)/bound)
    assert worst < 1+1.e-8

    # The layer is site 2, and touching either endpoint 1 or 4 is bad.
    def component(s):
        A = sites[s]
        c = {2}&A
        for _ in W:
            c |= {i for i in A if {i-1,i+1}&c}
        return c
    bad_sets = [s for s in ids if component(s)&{1,4}]
    fail = sum(exact[s] for s in bad_sets)
    components = set(tuple(sorted(component(s))) for s in bad_sets)
    rhs = sum(prod(np.cosh(b[i])-1 for i in c) for c in components)
    assert trace_norm(fail) <= rhs + 1.e-11
    # On success, use the empty component, {2}, or {2,3}.
    records = []
    for C in [set(),{2},{2,3}]:
        frozen = ({2}|{j for i in C for j in [i-1,i+1]})-C
        A = sum(1<<(i-1) for i in C)
        F = sum(1<<(i-1) for i in frozen)
        signed = sum((-1)**(A^t).bit_count()*weights[full ^ (F | (A^t))]
                     for t in ids if t & ~A == 0)
        for values in product([-1,1], repeat=len(frozen)):
            pins = dict(zip(sorted(frozen),values))
            diag = np.ones(2**n)
            for i,v in pins.items():
                diag *= (1+v*np.diag(z[i]))/2
            out = reduce0(signed*diag[:,None])
            weight = np.trace(out).real
            assert weight >= -1.e-11
            # Inner component stops just before the first frozen site.
            if 1 in pins:
                inn = expneg(-b[0]*X+(.11-J[0]*pins[1])*Z)
            else:
                inn = reduce0(expneg(kron([-b[0]*X+.11*Z,I])+
                    kron([I,-b[1]*X+(-.15-J[1]*pins[2])*Z])-J[0]*kron([Z,Z])))
            err = trace_norm(out-weight*inn/np.trace(inn))
            assert err < 1.e-10
            records.append(out)
    residual = trace_norm(sum(records)+fail-R[full])
    assert residual < 1.e-10
    print("activation norm/bound %.6g, failure norm %.5g, reconstruction %.3g"
          % (worst, trace_norm(fail), residual))


def time_slices():
    n,d = 4,4
    bonds = np.array([1.02,.33,.27])
    b = np.array([.32,.67,1.1,.92])
    s = (np.arange(1<<(n*d))[:,None] >> np.arange(n*d))%2*2.-1
    paths = s.reshape(-1,d,n)
    vert = np.log(1/np.tanh(b/n))/2
    logw = (paths*np.roll(paths,-1,axis=2)).sum(2)@vert
    logw += (paths[:,:-1]*paths[:,1:]).sum(2)@bonds/n
    corr = s.T@(softmax(logw)[:,None]*s)
    C = corr[::n,::n]
    outer = np.arange(d*n)//n
    dom = np.cosh(max(b))*C[outer[:,None],outer[None,:]]
    assert np.max(corr-dom)<1.e-10
    # Check the spin cut in the three nontrivial half-chains.
    for k in range(d-1):
        assert C[0,-1] <= 1.e-10+np.cosh(max(b))**2*C[0,k]*bonds[k]*C[k+1,-1]
    for v in [np.sin(np.arange(n*d)), -np.linspace(-1.,1.,n*d)]:
        p = softmax(logw+s@v)
        mean = s.T@p
        cov = s.T@(p[:,None]*s)-np.outer(mean,mean)
        assert np.min(cov)>-1.e-10 and np.max(cov-corr)<1.e-10
    # Compare assignments on the first time column under opposite pins.
    ab = []
    code = (((s[:,:n]+1)/2) @ (2**np.arange(n))).astype(int)
    for v in [-1,1]:
        p = softmax(logw+.44*v*paths[:,-1].mean(1))
        ab.append(np.bincount(code, weights=p))
    test = np.max(np.abs(np.log(ab[0]/ab[1])))
    rhs = 4*.44*bonds[0]*np.cosh(max(b))*C[1,-1]
    assert test<=rhs+1.e-10
    print("time-column max absolute log-ratio %.6g, bound %.6g"%(test,rhs))


if __name__=="__main__":
    monitor(np.zeros((4,4)))
    rng = np.random.default_rng(287)
    for _ in range(3):
        bath = rng.normal(size=(4,4))+1j*rng.normal(size=(4,4))
        monitor((bath+bath.T.conj())/2)
    time_slices()
