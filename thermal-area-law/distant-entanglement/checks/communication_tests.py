"""Finite checks of product-transcript interpolation, Part Z."""
from collections import defaultdict
import numpy as np

rng=np.random.default_rng(430244)
I=np.eye(2)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1.,-1.])
paulis=(I,X,Y,Z)
errors=defaultdict(list)
def check(name,err,tol=1.e-9):
    size=float(np.max(np.abs(err)))
    assert size<tol,(name,size)
    errors[name].append(size)
def rand(r,c):return rng.normal(size=(r,c))+1j*rng.normal(size=(r,c))
def branches(count):
    U=np.linalg.qr(rand(count*2,2))[0]
    return list(U.reshape(count,2,2))
def herm():
    h=rand(4,4)
    return .25*(h+h.conj().T)
def pt(m):return m.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)

def test():
    K=np.kron(herm(),I)+np.kron(I,herm())
    e,V=np.linalg.eigh(K)
    logp=-e-np.log(sum(np.exp(-e)))
    def rho(z):return (V*np.exp(z*logp))@V.conj().T
    def matrix(a,b):return np.kron(a,b)
    M0=sum(np.kron(a,a.conj()) for a in paulis)/4
    E=[];M=[];pairs=[]
    # Alice, Bob, Alice again. The second local choices depend on the transcript.
    for A in branches(3):
        for B in branches(2):
            for C in branches(2):
                U=C@A
                G=np.kron(U,B)
                E.append((U.conj().T@U,B.conj().T@B))
                M.append(G.conj().T@M0@G)
                pairs.append([(np.kron(U.conj().T@P@U,np.eye(4)),np.kron(np.eye(4),B.conj().T@P.conj()@B)) for P in paulis])
    check("public completeness",sum(matrix(a,b) for a,b in E)-np.eye(4))
    w=rho(1).reshape([2]*6)
    marg=np.einsum("aibcid->abcd",w).reshape(4,4)
    score=lambda a,b:np.trace(marg@matrix(a,b)).real
    p=np.array([score(a,b) for a,b in E])
    p0=np.array([score(a,I)*score(I,b) for a,b in E])
    w0=np.array([np.sqrt(q*np.linalg.norm(a,2)*np.linalg.norm(b,2)) for q,(a,b) in zip(p0,E)])
    check('actual and product laws',np.array([sum(p)-1,sum(p0)-1]))
    assert min(w0-p)>-1e-12 and max(w0-np.sqrt(p0))<1e-12
    c=p@np.log(w0/p)
    h=-p@np.log(p)
    assert 0<=c<=h/2+1e-13
    def values(z):
        R=rho(1-z);T=rho(z)
        return np.array([sum(np.trace(R@a@T@b) for a,b in row)/4 for row in pairs])
    check("zero scores",values(0)-np.array([np.trace(marg@m) for m in M]))
    step=.0007
    deriv=(values(-2*step)-8*values(-step)+8*values(step)-values(2*step))/(12*step)
    check("real derivative",deriv.real)
    for t in (-2.2,-.21,.04,.41,2.9):
        u=rng.uniform(0,1,len(p))*np.exp(2j*np.pi*rng.random(len(p)))
        A=sum(y*m for y,m in zip(u,M))
        assert np.linalg.norm(A,2)<=1+1e-12
        assert np.linalg.norm(pt(A),2)<=.5+1e-12
        assert abs(u@values(.5+1j*t))<=.5+1e-12
        actual=abs(values(1j*t))
        assert np.all(actual<=w0+1e-12)
        assert actual@(p/w0)<=1+1e-12
    # Check the Poisson weight by integrating the two tails numerically.
    nodes,weights=np.polynomial.legendre.leggauss(144)
    for T in (.13,.7,1.2):
        x=.000002
        t=T+(nodes+1)*5
        ww=5*weights@ (np.sin(2*np.pi*x)/(np.cosh(2*np.pi*t)-np.cos(2*np.pi*x)))
        check("weight derivative",ww/x-2/np.expm1(2*np.pi*T),2e-8)
    print("entropy rate, weighted refinement",format(h,".5f"),format(c,".5f"))

if __name__=='__main__':
    for _ in range(4):test()
    for k,v in errors.items():
        print(k,len(v),"max error",format(max(v),".3g"))
