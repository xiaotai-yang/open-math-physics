"""Check the purification, relative entropy truncation, and short range modes.

All tests finite and deterministic. Requires numpy and the two accompanying files
certificate.py and spin_reduction.py.
"""
from math import sqrt,log,pi
import numpy as np
from certificate import X, Y, Z, I, tensor, gammas, label, mv
from spin_reduction import hermitian_function as ff, pfaff

rng=np.random.default_rng(3295)
def trace_norm(T):
    return np.linalg.svd(T,compute_uv=False).sum()
def h2(x):
    x=np.clip(np.array(x),1.e-16,1-1.e-16)
    return -x*np.log(x)-(1-x)*np.log(1-x)
def gaussian(V):
    m=len(V)
    gen=gammas(m)
    d=len(gen[0])
    rho=np.zeros((d,d),complex)
    for i in range(1<<m):
        if i.bit_count()%2:
            continue
        x=label(i,m)
        y=np.flatnonzero(x)
        r=(-1j)**len(y[::2])*pfaff(V[np.ix_(y,y)])
        rho+=np.conj(r)*mv(x,gen)/d
    return rho
def entropy_and_purification():
    largest=[0.]*5
    for m in [4,6,8]:
        G=gammas(m)
        for _ in range(8):
            J=rng.normal(size=(m,m))
            H=J-J.T
            V=(1j*ff(1j*H,lambda x:np.tanh(x/2))).real
            rho=gaussian(V)
            root=ff(rho,np.sqrt)
            d=len(root)
            amp=np.array([np.vdot(mv(label(n,m),G),root)/sqrt(d) for n in range(1<<m)])
            A=ff(np.eye(m)+V@V,np.sqrt).real
            expected=np.block([[V,A],[-A,-V]])
            # Jordan-Wigner matrices on amplitudes with least significant bit as first site.
            ops=[]
            for mat in (X,-Y):
                for j in range(m):
                    ops.append(tensor(np.eye(2**(m-j-1)),mat,*([Z]*j))@amp)
            ops=np.array(ops)
            measured=-(ops.conj()@ops.T).imag
            largest[0]=max(largest[0],abs(expected-measured).max())
            for cut in range(1,m):
                a=list(range(cut))+list(range(m,m+cut))
                c=list(range(cut,m))+list(range(m+cut,2*m))
                lognorm=.5*np.log1p(np.linalg.svd(expected[np.ix_(a,c)],compute_uv=False)).sum()
                real=2*np.log(trace_norm(amp.reshape((-1,1<<cut))))
                largest[1]=max(largest[1],abs(lognorm-real))
                R=V[:cut,cut:]
                targ=np.sqrt(np.linalg.svd(R,compute_uv=False)).sum()
                assert lognorm <= (1+sqrt(2))*targ+1.e-9
                largest[2]=max(largest[2],lognorm/targ)
            D=(np.eye(m)+1j*V)/2
            cut=2
            def low(P):
                w,U=np.linalg.eigh(P)
                return ((U*((w<.12)|(w>.88)))@U.conj().T).real
            PL=np.eye(cut)-low(D[:cut,:cut])
            PR=np.eye(m-cut)-low(D[cut:,cut:])
            V1=V.copy()
            V1[:cut,cut:]=PL@V[:cut,cut:]@PR
            V1[cut:,:cut]=-V1[:cut,cut:].T
            D1=(np.eye(m)+1j*V1)/2
            Y1=gaussian(V1)
            cost=.5*(h2(np.linalg.eigvalsh(D1)).sum()-h2(np.linalg.eigvalsh(D)).sum())
            realD=np.trace(rho@(ff(rho,np.log)-ff(Y1,np.log))).real
            largest[3]=max(largest[3],abs(cost-realD))
            largest[4]=max(largest[4],cost)
    assert max(largest[0],largest[1],largest[3])<1.e-8
    print("24 Gaussian states and all their contiguous full cuts")
    print(f"  largest coefficient-vector covariance discrepancy {largest[0]:.3g}")
    print(f"  largest order-1/2 entropy discrepancy {largest[1]:.3g}")
    print(f"  largest ratio to sum of square roots of cross singular values {largest[2]:.6g}")
    print(f"  largest pinching identity residual {largest[3]:.3g}, largest cost {largest[4]:.6g}")

def kernel_check():
    # Midpoint sampling on the circle avoids the two zeros.
    n=65536
    theta=2*pi*(np.arange(n)+.5)/n
    for beta in [20.,80.,300.,1000.]:
        delta=0
        for k,l in [(1,2),(4,5),(7,12),(10,36)]:
            wave=1j*np.exp(-1j*theta*(2*k+2*l+1))
            got=(np.sign(np.sin(theta))*wave).mean()
            assert abs(got-1/(pi*(k+l+.5)))<1.e-7
            finite=(np.tanh(beta*np.sin(theta)/2)*wave).mean()
            delta=max(delta,beta*abs(finite-got))
        print(f"  path at beta {beta:g}, maximum sampled b times kernel difference {delta:.6g}")
    T=np.linspace(-62.,62.,30001)
    for v in [20,60,300,1500]:
        kernel=np.maximum(1.-abs(T)/v,0)/(2*pi*np.cosh(T/2))
        f=kernel.sum()*(T[1]-T[0])
        print(f"  continuum interval log F = {v}, limiting overlap {f:.7f}")
    assert f>.998

def rank_test():
    for n in [26,43,60]:
        J=np.diag(rng.normal(size=n-1),1)
        h=1j*(J-J.T)
        h/=np.linalg.norm(h,ord=2)
        cut=n//2
        for omega in [0.05,.42,2.,6.]:
            A=np.linalg.inv(h+1.5j*omega*np.eye(n))
            for k in [1,2,4,7]:
                approx=sum((.5j*omega)**(i-1)*np.linalg.matrix_power(A,i) for i in range(1,k+1))
                assert np.linalg.matrix_rank(approx[:cut,cut:],tol=1.e-8)<=k
                actual=np.linalg.inv(h+1j*omega*np.eye(n))
                assert np.linalg.norm(approx-actual,ord=2)*omega<=3.**(-k)+1e-8
    print("48 resolvent rank and residual checks passed.")

if __name__=="__main__":
    entropy_and_purification()
    kernel_check()
    rank_test()
