"""CT finite coefficient identity and TR timing and occupancy arithmetic."""
import numpy as np
from retained_labels import rand, l2


def coeff():
    n=4
    for trial in range(32):
        q=np.diag([1.,1.,0,0])
        u,v,w=[.09*rand(n) for _ in range(3)]
        I=np.eye(n)
        # C(z)=(1+zu)(1+z^2 v)(1+zw), with two inverse and forward indices.
        def p(z):
            return (I+z*u)@(I+z*z*v)@(I+z*w)
        def t(a,z):
            return sum(np.linalg.matrix_power(-z*a,k) for k in range(4))
        def pinv(z):
            return t(w,z)@t(v,z*z)@t(u,z)
        d=16
        zs=2*np.exp(2j*np.pi*np.arange(d)/d)
        def table(f):
            return np.fft.fft(np.array([f(z) for z in zs]),axis=0)/d/(2.**np.arange(d)[:,None,None])
        c=table(p); r=table(pinv)
        for i in range(4):
            assert l2(sum(r[k]@c[i-k] for k in range(i+1))-(I if i==0 else 0*I))<1.e-12
        low=sum(r[i]@q@c[j] for i in range(4) for j in range(5) if i+j<4)
        tail=sum(r[i]@q@c[j] for i in range(4) for j in range(5) if i+j>=4)
        assert l2(low+tail-sum(r[:4])@q@p(1))<1.e-12
        assert l2(low+tail-q)>1.e-7
    print("CT two independent Fourier indices and low plus tail identity, 32 trials")


def skew():
    rng=np.random.default_rng(3020)
    pairs=0
    for side in (16,32,64):
        a=64*side
        last={}
        for turn in range(8):
            occ=set()
            for _ in range(10):
                i,j=rng.integers(0,a-side,2)
                cells={(r,c) for r in range(i,i+side) for c in range(j,j+side)}
                if cells & occ:continue
                occ|=cells
                # A reserved interval of 12Y with offsets r+c on every site.
                center=12*side*turn+i+j+7*side-1
                rounded=side*((center+side//2)//side)
                for r,c in cells:
                    start=12*side*turn+r+c
                    assert start+side<rounded<start+11*side
                    if (r,c) in last:
                        assert rounded-last[r,c]>=side
                    last[r,c]=rounded
                pairs+=1
    print("TR skewed windows and common rounded execution times for",pairs,"squares")


def capacity():
    # Exponent arithmetic uses units of 1/100 in the power of Y.
    # Use K,S overheads jointly bounded by Y^(1/100) in each final estimate.
    side=75
    center=90
    regions=2*(100-side)
    assert 100+1<2*side
    assert 100+1+regions<2*center
    assert center+1<100 and side+1<100
    # Total number of positions for one bit of work per dyadic tile, per color.
    for k in range(2,40):
        assert 3*sum(4**(k-i) for i in range(1,k+1))<4**k
    print("CT exponents for replicated sparse answers and dyadic return counts verified")


if __name__=="__main__":
    coeff()
    skew()
    capacity()
