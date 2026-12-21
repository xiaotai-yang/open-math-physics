"""Finite checks for the research note. Requires Python 3.10+ and NumPy.
The dense checks test identities and constants. They do not certify asymptotic claims.
"""
from functools import cache, reduce
from itertools import combinations, product
from math import comb, exp, log, sqrt
import numpy as np

I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]], complex)
Z = np.diag([1, -1]).astype(complex)
kron = lambda factors: reduce(np.kron, factors)
op = lambda a: np.linalg.norm(a, 2)
def expm(a):
    w, v = np.linalg.eigh(a)
    return (v * np.exp(w)) @ v.conj().T

def sh(a, p):
    w = np.linalg.svd(a, compute_uv=False)
    return np.linalg.norm(w, ord=p)

# The tree divides the four sites 01 | 23 in column-major order.
D = (0, 1, 2, 3)
terms = [(.17, {0:X, 1:Z}), (-.16, {2:Z, 3:Y}), (.09, {0:Z, 2:X}),
         (.12, {1:X, 3:Z}), (-.11, {1:Y}), (.08, {0:Z}), (.07, {2:X}), (.1, {3:X})]
@cache
def K(vertices):
    return sum(w*kron([h.get(v, I) for v in vertices]) for w,h in terms
               if set(h).issubset(vertices))

m = 12
p = 2*m
t = 1/p
assert max(sum(abs(w) for w,h in terms if i in h) for i in D) <= .4
# k=2, b=.4, c0=.2, C=1.6, a=1
assert 2*1.6*t <= .25
@cache
def layers(vertices):
    A, B = vertices[:len(vertices)//2], vertices[len(vertices)//2:]
    d = 2**len(A)
    k0 = np.kron(K(A),np.eye(d))+np.kron(np.eye(d),K(B))
    v = K(vertices)-k0
    assert op(v) <= .2*len(A)
    assert op(v@k0-k0@v) > 1e-6
    return A, B, k0, v

def coeff(vertices, count):
    A, B, k0, v = layers(vertices)
    x = np.eye(len(v), dtype=complex)
    for j in range(count):
        assert op(x) <= 2**len(A) * 4.**(-j)
        yield x
        x = t*(x@k0-k0@x-v@x)/(j+1)

for nodes in [D, (0,1), (2,3)]:
    _,_,k0,v = layers(nodes)
    difference = op(sum(coeff(nodes,18))-expm(-t*K(nodes))@expm(t*k0))
    assert difference < 1e-12
print("Cut expansion on all three noncommuting splits agrees within 1e-12.")

@cache
def F(vertices,u):
    if len(vertices)==1:
        a = -t*K(vertices)
        x = result = I
        for j in range(1,u+1):
            x = x@a/j
            result = result + x
    else:
        A, B, _, _ = layers(vertices)
        limit = u+2*len(A)+4
        result = sum(x@np.kron(F(A,limit-j),F(B,limit-j))
                     for j,x in enumerate(coeff(vertices,limit)))
    target = expm(-t*K(vertices))
    assert sh(result-target,p) <= (2.**(-u)+1e-13)*sh(target,p)
    return result

u = 11
g = np.linalg.matrix_power(F(D,u),m)
rho = g@g.conj().T
rho /= np.trace(rho)
exact = expm(-K(D))
exact /= np.trace(exact)
err = sh(rho-exact,1)/2
assert err <= 4*m*2.**(-u)
print(f"Four-spin trace distance {err:.3g} at m={m}, u={u}. {F.cache_info().currsize} node/precision pairs.")
for h in range(1,40):
    for j in range(101):
        assert comb(h+j-1,j) <= 2**(h+j)
    for a in (0,1,3):
        for u0 in (1,2,7,17,100):
            limit = u0+(a+1)*h+4
            # Multiply the induction bound by 3*4**limit.
            assert (1<<((a+1)*h))*(18*((1<<limit)-1)+4) <= 3*(1<<(2*limit-u0))
print("Scalar coefficient count and induction inequalities pass integer checks.")

# Exact enumeration of a 3x3 noisy parity graph after quotienting by global flip.
n = 9
edges = [(i,j) for i,j in combinations(range(n),2)
         if abs(i//3-j//3)+abs(i%3-j%3)==1]
labels = np.array(list(product([0,1], repeat=n-1)))
labels = np.column_stack((np.zeros(len(labels),int), labels))
parity = np.array([labels[:,i]^labels[:,j] for i,j in edges]).T
masks = 1 << np.arange(len(edges))
ideal = parity@masks
words = np.arange(1<<len(edges))
popcounts = np.array([int(i).bit_count() for i in words])
dist = popcounts[words[:,None]^ideal[None,:]]
p0 = 0.04
joint = (p0**dist)*((1-p0)**(len(edges)-dist))/len(labels)
out = np.stack([joint[:,labels[:,-1]==z].sum(1) for z in range(2)],axis=1)
assert np.isclose(out.sum(),1)
err = out.min(axis=1).sum()
info = log(2)+(out*np.log(out/out.sum(1)[:,None])).sum()
assert 0 < err < .10 and info > .36
print(f"3x3 opposite corners, p={p0}. Relative-sign Bayes error {err:.6g}, "
      f"information after revealing edges and first corner {info:.6g} nats.")

# Check the dual graph statement used in both Peierls arguments on small rectangles.
for r,c in [(2,2),(2,3),(3,3),(3,4)]:
    n = r*c
    edges = [(i,j) for i,j in combinations(range(n),2)
             if abs(i//c-j//c)+abs(i%c-j%c)==1]
    cuts = {sum((((x>>i)^(x>>j))&1)<<k for k,(i,j) in enumerate(edges))
            for x in range(1<<(n-1))}
    faces = []
    for i in range(n):
        if i//c<r-1 and i%c<c-1:
            sq = {i,i+1,i+c,i+c+1}
            faces.append(sum(1<<k for k,(v,w) in enumerate(edges) if {v,w}<=sq))
    assert cuts == {z for z in range(1<<len(edges)) if
                    all((z&f).bit_count()%2==0 for f in faces)}
print("Dual subgraphs with even interior degrees equal primal cuts through 3x4.")

for n in range(2,6):
    for x in product([-1,1],repeat=n):
        pairs = list(combinations(range(n),2))
        vals = np.array([x[i]-x[j] for i,j in pairs])
        yy = np.array(list(product([-1,1],repeat=len(vals))))
        assert max(yy@vals)==2*np.count_nonzero(vals)
assert (2*.01-16*.01/32)*1000-3*log(2) > 12
print("Independent column optimization and exponential margin pass.")
