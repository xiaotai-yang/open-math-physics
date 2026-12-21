"""Checks for the two-stage pressure argument.

Dense small experiments verify interaction-picture identities in the order
needed for the ordered norm, additive representation of the failed weight,
and stable scalar retry with the same list of changes.
"""
from fractions import Fraction as F
from itertools import product
import numpy as np
from scipy.linalg import expm
from numpy.linalg import norm, eigvalsh
from numpy.polynomial.legendre import leggauss
from pressure_strip import rand, herm, fc, power, sub


def embed(x, sites, n):
    order = np.argsort(list(sites)+[j for j in range(n) if j not in sites])
    m = np.kron(x, np.eye(2**(n-len(sites))))
    return m.reshape([2]*(2*n)).transpose(list(order)+list(order+n)).reshape(2**n,2**n)


def propagator(k):
    a, u = np.linalg.eigh(k)
    return lambda t: (u*np.exp(-1j*t*a)[None,:]) @ u.conj().T


def bridges():
    worst = 0.
    # Layout A, two left parts, two right parts, C.
    n = 6
    zero = np.zeros((2**n,2**n),dtype=complex)
    left = embed(herm(2),[0],n)
    right = embed(herm(2),[5],n)
    local, coupl, terms = [], [], []
    for j in (0,1):
        l, r = j+1, j+3
        local.append(embed(herm(2),[l],n))
        coupl.append(embed(herm(4),[0,l],n))
        left += local[-1]+coupl[-1]
        right += embed(herm(4),[r,5],n)
        terms.append((embed(herm(2),[l],n),embed(herm(2),[r],n)))
    k = left+right+sum(x@y for x,y in terms)
    reduced = sum(local)+right+sum(x@y for x,y in terms)
    u, ul, ur, u0, ui = map(propagator,[k,left,right,reduced,sum(local)])
    t = .96
    z = ul(t).conj().T@u(t)@ur(t).conj().T
    zr = ui(t).conj().T@u0(t)@ur(t).conj().T
    integrand = zero.copy()
    xs, ws = leggauss(16)
    for s, w in zip((xs+1)*t/2,ws*t/2):
        prefix = ui(s).conj().T@ur(t-s)@u0(s)@ur(t).conj().T
        v = u(t-s)
        for j,(x,y) in enumerate(terms):
            diff = x@ul(s)-ul(s)@ui(s).conj().T@x@ui(s)
            integral = zero.copy()
            for tt, ww in zip((xs+1)*s/2,ws*s/2):
                evolved = ui(s-tt).conj().T @ x @ ui(s-tt)
                integral += (1j*ww*ul(s-tt)@(coupl[j]@evolved-evolved@coupl[j])@ul(tt))
            worst = max(worst,norm(diff-integral))
            # Right factor of ordered Duhamel expression. All times act on BC.
            right_remainder = y@ur(t-s).conj().T@prefix
            integrand += -1j*w*ul(t).conj().T@v@diff@right_remainder
    worst = max(worst, norm(z-zr-integrand))
    assert worst < 2.e-10
    print(f"Two parallel strips, ordered Duhamel and single-strip pulse residual {worst:.3g}")


def first_disk():
    worst, least, largest = 0., 1., 0.
    for _ in range(16):
        # Exterior I (sites 0,1), interior D (2,3), common crossing on 1,2.
        g = embed(expm(.2*rand(4)),[1,2],4)
        k = herm(4)
        def weight(inner):
            return sub(np.kron(np.eye(4),expm(-inner))@g@g.conj().T,[0,1])
        q = weight(k)
        suc = (weight(k+.01*herm(4))+weight(k+.02*herm(4)))/2
        ri = power(q,-.5)
        assert norm(ri@suc@ri-np.eye(4),2) < 1/20
        failure = q-suc/2
        bounds = eigvalsh(ri@failure@ri)
        assert bounds[0]>=19/40 and bounds[-1]<=21/40
        norm_in = np.trace(expm(-k)).real
        for sign in [-1,1]:
            out = 1.2*herm(4)+sign*embed(herm(2),[0],2)
            so = expm(-out/2)
            b = fc(so@(failure/norm_in)@so, np.log)+out
            original = np.trace(so@q@so).real
            a = .5*np.trace(so@suc@so).real
            f = norm_in*np.trace(expm(-out+b)).real
            worst = max(worst, abs(a+f-original)/original)
            least,largest = min(least,a/original),max(largest,a/original)
    assert worst < 1.e-11 and least > 1/3
    print(f"Failed-weight log and recovered partition relative residual {worst:.3g}")
    print(f"Observed success fractions {least:.6f} through {largest:.6f}")


def retries():
    # Positive unnormalized conditional masses, two signs sharing the branch tree.
    q = F(1,10**7)
    rounds, marks = 5,4
    worst = F(0)
    for s in [0,1]:
        def f(i,j):
            if i==marks:
                return F(1)
            if j==rounds:
                return F(0)
            pert = 1+q*(-1)**(i+s+j)
            a = F(2+(i+s+j)%3,6)
            return pert*(a*f(i+1,0)+(1-a)*f(i,j+1))
        mass = f(0,0)
        low = (1-q)**(rounds*marks)*(1-marks*F(2,3)**rounds)
        high = (1+q)**(rounds*marks)
        assert low<=mass<=high
        worst=max(worst,abs(mass-1))
    print(f"Two-sign retry inequalities passed exactly. Short-list mass loss at most {float(worst):.6f}")


def scale_slack():
    # Check fixed powers and the balance of the exponents, not hidden constants.
    for d in [4,7,11,100]:
        t,h,H,k = d**5,d**8,d**20,d**32
        assert h>d*t and H>d*h*t and k>d*H*t
        assert d**60//d**4>100*k
        assert d**12>d*(d**4)**2
    print("Scale inequalities for chamber count, two time cutoffs and the first sweep passed.")


if __name__=="__main__":
    bridges()
    first_disk()
    retries()
    scale_slack()
