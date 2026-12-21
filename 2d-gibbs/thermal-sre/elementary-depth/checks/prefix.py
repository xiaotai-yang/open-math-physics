"""Small tests of the oblique prefix estimates and polar algorithm."""
import numpy as np
from scipy.linalg import expm
from thermal import kron,norm,adj,rand_h
from ports import rand_u,embed,hermfun
from collections import defaultdict

def checks(seed=1723):
    rng=np.random.default_rng(seed)
    out=defaultdict(list)
    def check(k,e,tol=1e-9):
        z=float(np.max(abs(e)))
        out[k].append(z)
        assert z<tol,(k,z)
    maxratio=0
    for n in (2,3,5):
        for _ in range(4):
            vs=[rand_u(2,rng)[:,0] for j in range(n)]
            v=kron(*vs)
            I=np.eye(2**n,dtype=complex)
            G=I.copy()
            factors=[]
            for parity in (0,1):
                for j in range(parity,n-1,2):
                    u=expm(.45*rand_h(4,rng))@rand_u(4,rng)
                    factors.append((j,u))
                    G=embed(u,[j,j+1],n)@G
            M=adj(G)@G
            inv=np.linalg.inv(G)
            row=v.conj()@M/(v.conj()@M@v)
            H=I*0
            last=I
            for j in range(1,n+1):
                suffix=kron(*vs[j:]) if j<n else np.ones(1,dtype=complex)
                f=row.reshape(2**j,2**(n-j))@suffix
                A=kron(np.outer(kron(*vs[:j]),f),np.eye(2**(n-j)))
                pi=embed(np.outer(vs[j-1],vs[j-1].conj()),[j-1],n)
                q=G@(I-pi)@inv
                H+=adj(q)@q
                check("prefix equality",(last-A)@pi)
                check("projection",A@A-A)
                # Explicit crossing closure.
                K=1.
                active=set()
                for u,gate in factors:
                    if u==j-1 or active.intersection((u,u+1)):
                        K*=np.linalg.cond(gate)
                        active.update((u,u+1))
                maxratio=max(maxratio,norm(G@A@inv)/K**2)
                last=A
            check("orthogonal last projector",G@last@inv-np.outer(G@v,(G@v).conj())/norm(G@v)**2)
            gap=np.linalg.eigvalsh(H)[1]
            assert gap>=1/(4*n*np.linalg.cond(G)**4)-1e-12
    assert maxratio<1+1e-10
    # Small discrete strip equation with noncommuting complex Hermitian inputs.
    residuals=[]
    for _ in range(5):
        d=4
        I=np.eye(d,dtype=complex)
        K=rand_h(d,rng)
        X=rand_h(d,rng)
        T=.78*I+.18*X
        S=expm(-K/2)
        mu=S@T@T@S
        U=hermfun(mu,-.5)@S@T
        check("polar unitary",U@adj(U)-I)
        check("polar orientation",U@T@S@S@T@adj(U)-mu)
        t=.3
        d0,q=np.linalg.eigh(mu)
        def Z(t):
            return (q*np.exp(-1j*t*np.log(d0)))@adj(q)@expm(-1j*t*K)
        def W(t):
            return expm(1j*t*K)@T@T@expm(-1j*t*K)
        check("jump on strip",Z(t+.5j)-Z(t-.5j)@W(t))
        period=24.
        N=481
        ks=np.arange(-(N//2),N//2+1)
        xs=ks*period/N
        freq=ks*2*np.pi/period
        M=np.array([I-W(t) for t in xs])
        g=(np.exp(1j*xs[:,None]*freq[None,:])@(1/np.cosh(freq/2)))/period
        def fourier(y):
            return np.fft.fftshift(np.fft.fft(np.fft.ifftshift(y,axes=0),axis=0),axes=0)
        def inv_fourier(y):
            return np.fft.fftshift(np.fft.ifft(np.fft.ifftshift(y,axes=0),axis=0),axes=0)
        Y=g[:,None,None]*I
        G=Y.copy()
        for j in range(100):
            Y=G+inv_fourier(fourier(Y@M)/(1+np.exp(-freq[:,None,None])))
        check("discrete polar inverse",Y[N//2]@T-U,3e-10)
        # Deliberately wrong sign on the frequency multiplier.
        Y=G.copy()
        for j in range(100):
            Y=G+inv_fourier(fourier(Y@M)/(1+np.exp(freq[:,None,None])))
        wrong=norm(Y[N//2]@T-U)
        residuals.append(wrong)
        assert wrong>1e-4
    return out,maxratio,min(residuals)

if __name__=="__main__":
    results,r,w=checks()
    print("Maximum projection bound ratio",r,"minimum reversed multiplier discrepancy",w)
    for k,v in results.items():print(f"{k:<35s} n={len(v):2d} max={max(v):.3g}")
    print("Total",sum(len(v) for v in results.values()))
