"""Finite checks for finite repair, exact inverse blocks, and the local Choi expansion."""
import numpy as np
from numpy.linalg import norm, inv
from scipy.linalg import expm, solve_sylvester
from scipy.integrate import solve_ivp
from itertools import product
from pressure_strip import rand, herm, density, power

i2 = np.eye(2)
x = np.array([[0., 1.], [1., 0.]])
y = np.array([[0., -1j], [1j, 0.]])
z = np.diag([1., -1.])
pauli = [i2, x, y, z]


def adj(a):
    return a.conj().T


def project(v):
    return np.outer(v, v.conj())


def trace(a):
    return np.trace(a).real


def ray_and_directions():
    worst = 0.
    maximum = 0.
    w = [np.kron(a, b) for a, b in product(pauli, repeat=2)]
    for _ in range(30):
        psi = rand(4, 1).ravel()
        psi /= norm(psi)
        for p, t in product(w, (-.24, -.01, .19)):
            n = norm(psi + t*p@psi)
            mu = np.vdot(psi, p@psi).real
            angle = np.arcsin(t/n)
            amp = (np.cos(angle) + 1j*mu*np.sin(angle))
            phase = 1j*(1+t*mu)/(n*amp)
            a = (np.eye(4)+(phase-1)*project(psi))@expm(1j*angle*p)@psi
            worst = max(worst, norm(a-1j*(psi+t*p@psi)/n), abs(abs(phase)-1))
        sig = density(4)
        r = power(sig, .5)
        ir = inv(r)
        delta = 1/(8*4**2*np.linalg.cond(sig))
        h = herm(4)
        h -= np.eye(4)*trace(h@sig)
        d = delta*r@h@r/norm(h, 2)
        total = np.zeros_like(d)
        weight = 0.
        remainder = d.copy()
        for _ in range(8):
            a = solve_sylvester(sig, sig, remainder)
            t = 1/(4*4*np.linalg.cond(sig))
            correction = np.zeros_like(sig)
            for p in w:
                c = trace(a@p)/4
                mat = np.eye(4)+t*np.sign(c)*p
                weight += abs(c)/t
                total += abs(c)/t * (mat@sig@mat-sig)
                correction -= t*abs(c)*p@sig@p
            maximum = max(maximum, norm(ir@correction@ir, 2)/norm(ir@remainder@ir, 2))
            remainder = correction
        assert weight < 1
        worst = max(worst, norm(total+remainder-d))
    assert maximum < 1/8 and worst < 3.e-12
    print(f"Phase correction and exact positive identity residual {worst:.3g}")
    print(f"Largest quadratic contraction {maximum:.5g} (bound 1/8)")


def weighted_frame():
    worst = 0.
    minentry = 100.
    for r in [2, 3, 6, 9]:
        for n in [r, r*r, 4*r*r]:
            a = rand(r, n) @ np.diag(np.geomspace(1, .004, n))
            a /= norm(a)
            b = power(a@adj(a), -.5)@a
            h = herm(r)/(1+4*np.sqrt(r))
            c = adj(b)@h@b
            weights = np.linalg.norm(b, axis=0)
            pn = np.linalg.norm(a, axis=0)
            sl = np.diag(c).real+1
            total = np.zeros((r, r), dtype=complex)
            for i in range(n):
                for j in range(i+1, n):
                    if abs(c[i, j]) == 0:
                        continue
                    f = 4 if pn[i]*weights[j] >= pn[j]*weights[i] else 1/4
                    ai = np.sqrt(abs(c[i,j])*weights[j]*f/weights[i])
                    aj = c[i,j].conj()/ai
                    ratio = pn[i]*abs(ai)/(pn[j]*abs(aj))
                    assert min(ratio, 1/ratio) < .25000001
                    sl[i] -= abs(ai)**2
                    sl[j] -= abs(aj)**2
                    total += project(ai*a[:,i]+aj*a[:,j])
            minentry = min(minentry, min(sl))
            total += a@np.diag(sl)@adj(a)
            worst = max(worst, norm(total-a@(np.eye(n)+c)@adj(a)))
    assert minentry >= -1.e-12 and worst < 1.e-11
    print(f"Rank-dependent frame reconstruction residual {worst:.3g}, diagonal slack {minentry:.6f}")


def de_la_vallee():
    worst = 0.
    tmax = 0.
    for l in [1, 3, 12, 20, 51]:
        mesh = np.arange(8*l)*2*np.pi/(8*l)
        for t in np.linspace(0., np.pi, 13):
            def fejer(k):
                d = np.outer(t-mesh, np.arange(k))
                return abs(np.exp(1j*d).sum(axis=1))**2/k
            w = (2*fejer(2*l)-fejer(l))/(8*l)
            tmax = max(tmax, sum(abs(w)))
            worst = max(worst, max(abs(w@np.cos(np.outer(mesh, np.arange(l+1)))
                                       - np.cos(t*np.arange(l+1)))))
    assert worst < 1.e-11 and tmax <= 3.0000001
    print(f"Reproducing trigonometric modes residual {worst:.3g}, absolute sum {tmax:.6f}")


def paired_sweep():
    # Nonunitary, noncommuting and right ordered.
    def coeff(t):
        return .27+.19j*t, -.09+.31*t*t, .24j-.04*t
    ops = [x, y, z]
    def rhs(t, v):
        return (v.reshape(2,2)@sum(c*p for c, p in zip(coeff(t), ops))).ravel()
    actual = solve_ivp(rhs, [0, 1], i2.ravel().astype(complex),
                       rtol=2.e-13, atol=3.e-14, method="DOP853").y[:, -1].reshape(2,2)
    def sweep(h):
        a = i2.astype(complex)
        start = 0.
        for j in range(1, int(np.ceil(30/h))+2):
            end = 1-np.exp(-j*h)
            if 1-end <= 1.e-13:
                end = 1.
            vals = coeff((start+end)/2)
            ordered = list(zip(vals,ops))
            for c, p in ordered+ordered[::-1]:
                u = c*(end-start)/2
                a = a@(np.cosh(u)*i2+np.sinh(u)*p)
            start = end
            if end == 1:
                break
        return a
    observed = []
    residual = 0.
    for p in range(1, 6):
        h = .25
        qs = [sweep(h*np.sin(j*np.pi/(2*p))) for j in range(1, 2*p)]
        f = i2.astype(complex)
        g = i2.astype(complex)
        for a, b in zip(qs[::2], qs[1::2]):
            f = f@(i2+(a-b)@inv(b))
            g = (i2+(b-a)@inv(a))@g
        f = f@qs[-1]
        g = inv(qs[-1])@g
        residual = max(residual, norm(g@f-i2))
        observed.append(max(norm(f-actual),norm(g-inv(actual))))
    assert residual < 2.e-12 and observed[-1] < observed[0]*1.e-6
    print("Paired sweep errors for p=1 through 5", *(f"{a:.3g}" for a in observed))
    print(f"Same finite product and exact inverse residual {residual:.3g}")


def choi():
    vec = lambda a: a.ravel()/2
    tau = np.zeros((16,16), complex)
    t = .21
    c = 1/(1+.75*t*t)
    ops = []
    for j, a in enumerate(pauli):
        for k, b in enumerate(pauli):
            op = c*(1 if j == 0 else t/2)*(1 if k == 0 else t/2)*np.kron(a,b)
            ops.append(op)
            tau += project(vec(op))
    assert norm(sum(a@adj(a) for a in ops)-np.eye(4)) < 1.e-13
    worst = 0.
    for _ in range(18):
        g = expm(.12*rand(4))
        gp = g@expm(.002*rand(4))
        a = inv(gp)@g
        total = np.zeros_like(g)
        for index in range(4):
            v = g[:, index]
            d = expm(.001*rand(4))
            v0 = d@v
            dp = inv(gp)@d@gp
            b = inv(a)@inv(dp)
            alt = [a@k@b for k in ops]
            prod = np.kron(a,b.T)
            worst = max(worst, norm(prod@tau@adj(prod)-sum(project(vec(k)) for k in alt)))
            total += sum(project(gp@k@inv(gp)@v0) for k in alt)
        worst = max(worst, norm(total-g@adj(g)))
    assert worst < 1.e-11
    print(f"Choi order, branch-dependent compensation and ensemble residual {worst:.3g}")


def polymers():
    # Sites i, i+1 with overlapping terms. Enumerate all retained subsets
    # and the signed activity left after positive-component selection.
    n = 5
    eye = np.eye(2**n)
    b = [np.kron(np.kron(np.eye(2**i), .001*rand(4)), np.eye(2**(n-2-i))) for i in range(n-1)]
    def ordered(items):
        v = eye.astype(complex)
        for i in sorted(items):
            v = v@(eye+b[i])
        return v
    rngs = {(a,b) for a in range(n-1) for b in range(a,n-1)}
    subsets = lambda n: [{i for i in range(n) if (mask>>i)&1} for mask in range(2**n)]
    exact = ordered(range(n-1))
    activities = {}
    lam = .05
    for i,j in rngs:
        value = np.zeros_like(exact)
        for s in subsets(j-i+1):
            prod = ordered({i+k for k in s})
            value += (-1)**(j-i+1-len(s))*(prod@adj(prod))
        activities[i,j] = value
    approx = np.zeros_like(exact)
    smallest = 1.
    for s in subsets(n-1):
        term = eye.copy()
        rest = {i for i in range(n-1) if not ({i-1,i,i+1}&s)}
        # Each absent site with no neighbor can occur with coefficient -lam.
        z0 = 0.
        for h in subsets(n-1):
            if h.issubset(rest):
                z0 += (-1)**sum(i-1 not in h for i in h) * lam**len(h)
        smallest = min(smallest, z0)
        for i in sorted(s):
            if i-1 in s:
                continue
            j = i
            while j+1 in s:
                j += 1
            term = term@(lam**(j-i+1)*eye+activities[i,j])
        approx += term*z0
    err = norm(approx-exact@adj(exact))
    assert err < 1.e-10 and smallest > 0.
    print(f"Overlapping noncommuting product reconstruction residual {err:.3g}, smallest scalar {smallest:.6f}")


if __name__ == "__main__":
    ray_and_directions()
    weighted_frame()
    de_la_vallee()
    paired_sweep()
    choi()
    polymers()
