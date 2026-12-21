"""Finite checks for tuning.tex. Requires SciPy and NumPy.

K65 is a finite symmetry check, not the asymptotic graph family.
For a permutation-invariant attractive heat bath the slowest
nonconstant mode can be taken increasing and symmetric. Indeed,
increasing functions span the space; project one onto the first
nonconstant eigenspace by long-time evolution after centering.
The result is increasing and nonconstant so its symmetrization
still separates the two extreme configurations.
"""
from math import e, exp, log
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq
from scipy.special import expit, gammaln, logsumexp, log_ndtr, ndtr

D = 64
delta = 1.e-8
q = e**3 * D**2 * delta
assert q/(1-q) < 1
pol = exp(-20)/(1-D**2*exp(-20))**2
assert 65*pol < .5
p = 8*e*D*exp(-68)
assert 2*(1+6*p/(1-p)) < 4
assert log(e/delta) < 21
print("Graph union bound",q/(1-q),"polymer coupling cost",65*pol,
      "geometric ratio",p)

n = D+1
k = np.arange(n+1)
logmult = gammaln(n+1)-gammaln(k+1)-gammaln(n-k+1)


def logr(x):
    return log(2) + np.logaddexp(log_ndtr(-x-.5),-x+log_ndtr(x-.5))


def data(field, ckg=False):
    energy = k*(n-k)+field*k
    delta_e = np.diff(energy)
    if ckg:
        birth = (n-k[:-1])*np.exp(logr(delta_e))
        death = k[1:]*np.exp(logr(-delta_e))
    else:
        birth = (n-k[:-1])*expit(-delta_e)
        death = k[1:]*expit(delta_e)
    diagonal = np.r_[birth,0]+np.r_[0,death]
    offdiag = -np.sqrt(birth*death)
    logpi = logmult-energy
    logpi -= logsumexp(logpi)
    err = max(abs(np.diff(logpi)-np.log(birth)+np.log(death)))
    assert err < 2.e-11
    return diagonal,offdiag,logpi,birth,death


def gap(h):
    d,l,*_ = data(h)
    return eigh_tridiagonal(d,l,eigvals_only=True,select="i",select_range=(1,1))[0]


target = 1/256
h = brentq(lambda x:gap(x)-target, 36,80, xtol=2.e-11)
d,l,logpi,*_ = data(h)
w,V = eigh_tridiagonal(d,l,select="i",select_range=(0,1))
rare_mass = sum(V[6:,1]**2)
assert abs(w[1]-target)<1.e-10 and rare_mass>.99
print("K65 field",h,"heat-bath gap",w[1],"squared mass at k>5",rare_mass)
print("stationary log probability k>5",logsumexp(logpi[6:]))
# Specify a trial density by the drop in log density at each step
# away from the all-minus state. These rounded numbers supply an
# explicit test. We make no optimality claim.
_,_,_,a,b = data(h,ckg=True)
slopes = np.r_[.25,1.32,3.1,4.39,5.64,9.75,np.full(n-6,135.)]
logu = np.r_[0,-np.cumsum(slopes)][::-1]
logq = logpi + logu - logsumexp(logpi+logu)
state = np.exp(logq)
div = state@(logq-logpi)
production = slopes[::-1]@(state[1:]*b-state[:-1]*a)
print("CKG trial entropy",div,"production",production,"quotient",production/div)
gap_lower = 2*ndtr(-.5)*w[1]
print("Full CKG gap lower bound by comparison",gap_lower)
assert production/div < gap_lower/200
