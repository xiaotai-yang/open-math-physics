"""Check the normalization and the no-jump bound in patches.tex.

Each instance uses two or three qubits and all three onsite seed types.
The frequency Gram matrix is evaluated analytically. No time or frequency
grid is used. Requires NumPy and SciPy.
"""
from itertools import product
import numpy as np
from numpy.linalg import eigh, eigvalsh, norm
from scipy.linalg import expm
from scipy.special import ndtr

I = np.eye(2)
P = (np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]))


def vec(a):
    return a.reshape(-1)


def dag(a):
    return a.T.conj()


def kron(xs):
    a = np.ones((1, 1))
    for x in xs:
        a = np.kron(a, x)
    return a


def smallest(a):
    return eigvalsh((a + dag(a)) / 2)[0]


def test(n, strength, centers, rng):
    d = 2**n
    seeds = [[kron(p if j == x else I for j in range(n)) for p in P] for x in range(n)]
    D = sum(rng.normal() * p for row in seeds for p in row)
    D += sum(rng.normal() * a @ b
             for x in range(n-1) for a,b in product(seeds[x], seeds[x+1]))
    D *= strength / norm(D, 2)
    e, u = eigh(D)
    w = np.exp(-e/2)
    rho = w*w/(w@w)
    w = np.sqrt(rho)
    freq = e[:,None] - e[None,:]
    nu = freq[:, :, None, None]
    mu = freq[None, None, :, :]
    h = (nu+mu)/2
    gram = np.exp(-(nu-mu)**2/8)*(ndtr(-h-.5)+np.exp(-h)*ndtr(h-.5))
    gain = sum(((dag(u) @ a @ u).conj()[:,:,None,None]
                * (dag(u) @ a @ u)[None,None,:,:] * gram)
                for x in centers for a in seeds[x])
    gain = gain.transpose(1,3,0,2).reshape(d*d,d*d)
    eye = np.eye(d)
    G = (gain @ vec(eye)).reshape(d,d)
    B = G * w[:,None] / (w[:,None]+w[None,:])
    L = gain - np.kron(dag(B),eye) - np.kron(eye,B.T)
    z = -vec(freq)[:,None] + vec(freq)[None,:]
    kh = 1/np.cosh(z/2)
    kp = kh/np.cosh(z/4)
    sandwich = vec(np.sqrt(w[:,None]*w[None,:]))
    right = np.tile(w,d)
    K = -L*sandwich[:,None]/sandwich[None,:]
    Z = -L*kp*right[:,None]/right[None,:]
    H = K*kh
    skew = (Z-dag(Z))/(2j)
    residual = max(norm(L@vec(eye)), norm(dag(L)@vec(np.diag(rho))),
                   norm(K-dag(K)), norm(H-(Z+dag(Z))/2))
    floor = min(smallest(H+skew),smallest(H-skew),smallest(K))
    assert residual < 2.e-9 and floor > -2.e-9, (residual, floor)
    worst = 0.
    for k in range(5):
        X = rng.normal(size=(d,d)) + 1j*rng.normal(size=(d,d))
        Y = np.diag(w)+X*10.**(-k)
        Y /= norm(Y)
        a = Y@dag(Y)
        energy = np.vdot(vec(Y),H@vec(Y)).real
        for t in [.0003,.02,.3,2.]:
            Yt = (expm(-t*dag(Z))@vec(Y)).reshape(d,d)
            at = (expm(t*dag(L*kp))@vec(a)).reshape(d,d)
            assert smallest(at-Yt@dag(Yt)) > -2.e-9
            loss = 1-np.vdot(Y,Yt).real
            assert loss <= 2*t*energy + 2.e-10
            delta = sum(abs(eigvalsh(at-a)))
            ratio = delta/(4*np.sqrt(t*energy))
            assert ratio < 1 + 1.e-8
            worst = max(worst,ratio)
    print(f"n={n}, norm={strength}, centers={centers}, "
          f"residual={residual:.2g}, lower slack={floor:.2g}, max ratio={worst:.4f}")


if __name__ == "__main__":
    rng = np.random.default_rng(87)
    for n, strength in product([2,3],[.2, 2., 8.]):
        test(n,strength,[0],rng)
        test(n,strength,list(range(n)),rng)
