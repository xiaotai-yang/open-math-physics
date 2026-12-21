"""Check visibility and two-size inequalities on small attractive chains.

Uses the microscopic time variable. The two rings are independent exact
diagonalizations with identical periodic updates locally. The last checks
exercise selection along geometric lists and the error budget analytically.
"""
from math import factorial, log
import numpy as np
from scipy.linalg import eigh
from scipy.special import softmax, xlogy
from scipy.stats import poisson

rng = np.random.default_rng(7121)


def model(n, J, h):
    x = np.arange(1 << n)
    z = 2 * ((x[:, None] >> np.arange(n)) & 1) - 1
    mu = softmax(z @ np.resize(h, n) +
                 (z * np.roll(z, -1, axis=1)) @ np.resize(J, n))
    f = x[:, None] ^ (1 << np.arange(n))
    rates = mu[f] / (mu[f] + mu[:, None])
    K = np.diag(rates.sum(1))
    K[x[:, None], f] = -rates * np.sqrt(mu[:, None] / mu[f])
    assert np.allclose(K, K.T)
    w, U = eigh(K)
    assert abs(w[0]) < 1e-11 and w[1] > 0
    q = U[:, 1] / np.sqrt(mu)
    if q[-1] < q[0]:
        q = -q
    assert np.min((q[f]-q[:, None])[z == -1]) > -1e-7
    ent = float(mu @ xlogy(q**2, q**2))
    proj = (mu * q) @ z
    assert proj.min() > -1e-8 and proj.sum() >= mu @ abs(q) - 1e-9
    assert mu @ abs(q) >= np.exp(-ent/2) - 1e-9
    A = U.T @ (np.sqrt(mu[:, None]) * (z - mu @ z))
    for t in [0., .05, 2., 10.]:
        cov = np.exp(-w*t) @ (A*A)
        assert max(cov) + 1e-10 >= np.exp(-ent-w[1]*t)/(n*n)
    def means(t):
        M = U[[0, -1], :] @ (np.exp(-w*t)[:, None] * A)
        return M / np.sqrt(mu[[0,-1], None]) + mu @ z
    return w[1], ent, means


for k in range(6):
    J = rng.uniform(.25, 1.1, size=2)
    h = rng.uniform(-.9, .9, size=2)
    a, ea, A = model(8, J, h)
    b, eb, B = model(6, J, h)
    r = 2
    for t in [.001, .006, .1, .45, 1.]:
        big = A(t)
        small = B(t)
        tail = np.exp(3*t) * poisson.sf(r-1, 3*t)
        assert np.max(abs(big[:, :6] - small)) <= 2*tail + 1e-10
        assert np.exp(-b*t) <= (small[1]-small[0]).sum()/2 + 1e-10
    print(f"pair {k+1}   gaps {a:.6f}, {b:.6f}   entropies {ea:.6f}, {eb:.6f}")

for k in range(150):
    j = rng.integers(4, 2000)
    logs = log(3) + np.arange(j)*log(1.5)
    drops = rng.normal(0, .5/j, size=j)
    drops += (.3-sum(drops))/j
    assert (drops*logs**1.5).max() > .2999/(1+2/log(1.5))
    c = rng.uniform(.01, .5)
    for r in [1, 2, 5, 10, 15]:
        t = c*r/20
        assert 2*(3*t)**r/factorial(r) <= np.exp(-2*t)
print("Visibility, clock paths, oscillation and geometric selection checks passed.")
