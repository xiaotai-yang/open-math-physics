"""Finite checks for the pair-interaction lower bound. Python 3.10+ with numpy.
All comparisons are additionally proved analytically in temperature-depth.tex.
The local 4096-state test includes all eight data halves at a single vertex.
"""
from collections import Counter
from itertools import product
from math import sqrt
import numpy as np


def bit(w, j):
    return (w >> j) & 1


def clock_and_gauge():
    mu = sqrt(2)
    g = 2 - mu
    diag = [mu * w.bit_count() for w in range(16)]
    for flux in (1, -1):
        h = np.diag(diag)
        for w, j in product(range(16), range(4)):
            k = (j+1) % 4
            if bit(w, j) != bit(w, k):
                h[w ^ (1 << j) ^ (1 << k), w] -= flux if j == 3 else 1
        assert np.array_equal(h, h.T)
        eigs = []
        for m in range(5):
            indices = [w for w in range(16) if w.bit_count() == m]
            vals = np.linalg.eigvalsh(h[np.ix_(indices, indices)])
            eigs.extend(vals)
            print(f"flux {flux:+d}  occupation {m}  minimum {vals[0]+0.:.8f}"
                  f"  maximum {vals[-1]:.8f}  count {len(vals)}")
        if flux == 1:
            chi = np.array([float(w.bit_count() == 1) / 2 for w in range(16)])
            assert np.max(np.abs(h @ chi + g * chi)) < 1e-12
            assert sorted(eigs)[1] > -1e-12
        else:
            assert min(eigs) > -1e-12
    assert 2 * mu + 8 + 5*g/2 + 1 < 14
    assert g/28 > 1/48
    # Data bits (2j,2j+1) of corner j border the incoming and outgoing edges.
    # Enumerate U, each bond and its inverse image on computational basis words.
    def controlled(c, d):
        for k in range(4):
            if bit(c, k):
                for j in range(k):
                    d ^= 3 << (2*j)
        return d

    moves = 0
    for c, d in product(range(16), range(256)):
        ud = controlled(c, d)
        assert controlled(c, ud) == d
        for j in range(4):
            k = (j+1) % 4
            assert (bit(d, 2*j) ^ bit(d, 2*j+1)) == (bit(ud, 2*j) ^ bit(ud, 2*j+1))
            raw = bit(ud, 2*j + 1) ^ bit(ud, 2*k)
            sign = bit(c, k) ^ (j == 3)
            corrected = bit(d, 2*j + 1) ^ bit(d, 2*k)
            if j == 3:
                corrected ^= (1 + c.bit_count()) % 2
            assert raw ^ sign == corrected
            if bit(c, j) != bit(c, k):
                c2 = c ^ (1 << j) ^ (1 << k)
                d2 = controlled(c2, ud ^ (3 << (2*j)))
                assert d2 == (d ^ (255 if j == 3 else 0))
                moves += 1
    print(f"Verified U on all 4096 local words, {moves} directed hops, 16384 edge signs.")
    print(f"Strength bound {2*mu + 8 + 5*g/2 + 1:.8f}, exponent {g/28:.10f}")


def gf2rank(rows):
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    return len(basis)


def torus(L):
    N = L*L
    def index(x, y):
        return x % L + (y % L)*L

    def data(x, y, j):
        return 1 << (4 * index(x, y) + (j % 4))

    # Side indices bottom, right, top, left. Retain bottom and left.
    sites = list(product(range(L), repeat=2))
    pairs = []
    stars, faces, torstars, torfaces = [], [], [], []
    incidence = Counter()
    for x, y in sites:
        pairs.extend([(data(x, y, 0), data(x, y-1, 2)),
                      (data(x, y, 3), data(x-1, y, 1))])
        fs = [(x, y), (x-1, y), (x-1, y-1), (x, y-1)]
        a = 0
        for j, (f, k) in enumerate(fs):
            a ^= data(f, k, j-1) ^ data(f, k, j)
            nbr = fs[(j+1) % 4]
            assert abs(f-nbr[0]) + abs(k-nbr[1]) == 1
            incidence[index(f, k)] += 1
            incidence[index(*nbr)] += 1
        stars.append(a)
        faces.append(sum(data(x, y, j) for j in range(4)))
        torstars.append(data(x, y, 0) ^ data(x-1, y, 0)
                        ^ data(x, y, 3) ^ data(x, y-1, 3))
        torfaces.append(data(x, y, 0) ^ data(x, y+1, 0)
                        ^ data(x, y, 3) ^ data(x+1, y, 3))
    assert all(v == 8 for v in incidence.values())
    copies = [a ^ b for a, b in pairs]
    for a, b in product(stars, faces + copies):
        assert (a & b).bit_count() % 2 == 0
    assert gf2rank(stars) == N-1
    assert gf2rank(faces + copies) == 3*N-1
    for a, b in zip(stars, torstars):
        for r, s in pairs:
            if r & a:
                a ^= s
        assert a == b
    for a, b in zip(faces, torfaces):
        for r, s in pairs:
            if s & a:
                a ^= s ^ r
        assert a == b
    print(f"L={L:2d}   data={4*N:4d}   joint rank={4*N-2:4d}   decoding verified")


def loops(r):
    # Labels are the lower-left corner of the retained face, plus edge type.
    up = {(x, 4*r, 0) for x in range(8*r)}
    down = {(x, -4*r, 0) for x in range(8*r)}
    for x in (0, 8*r):
        up |= {(x, y, 1) for y in range(4*r)}
        down |= {(x, y, 1) for y in range(-4*r, 0)}
    boundary, dual = set(), set()
    for x, y in product(range(8*r), range(-4*r,4*r)):
        boundary ^= {(x, y, 0), (x, y+1, 0), (x, y, 1), (x+1, y, 1)}
    for x, y in product(range(-2*r, 2*r+1), repeat=2):
        dual ^= {(x, y, 0), (x-1, y, 0), (x, y, 1), (x, y-1, 1)}
    assert boundary == up ^ down
    assert len(dual & up) == len(dual & down) == 1

    def cone(edges):
        d = r//4
        return {(x+i, y+j) for x, y, _ in edges for i in range(-d,d+1)
                for j in range(-d,d+1)}

    assert not (cone(up) & cone(down) & cone(dual))


if __name__ == "__main__":
    clock_and_gauge()
    for size in (3, 4, 5, 6, 7, 8, 12, 17):
        torus(size)
    for radius in range(4, 49):
        loops(radius)
    print("Paths, crossing parities and square light cones verified for r=4,...,48.")
