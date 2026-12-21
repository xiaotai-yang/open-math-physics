"""Tests for ordinary distillation with a single receiving spin.

The spin traces and finite-difference checks use double precision. The rate
certificate uses Arb intervals for a one-vertex tree, so the top vector and
energy are available explicitly. It bounds the actual (unconditioned) signal
using the analytic Taylor remainders in Part Q, without a large-system limit.
"""
from collections import defaultdict
from functools import reduce
import math
import numpy as np
from flint import arb, arb_mat, ctx

I = np.eye(2)
Z = np.diag([1., -1.])
sm = np.array([[0., 1.], [0., 0.]])
tau = .125

def kron(*terms):
    return reduce(np.kron, terms)

def local(n, terms):
    return kron(*(terms.get(i,I) for i in range(n)))

def onebody(r):
    h = np.eye(r)
    h[-1,-1] = 4
    return h + tau*(np.eye(r,k=1)+np.eye(r,k=-1))

def wire(r):
    c = [local(2*r,{j:sm,**{i:Z for i in range(j)}}) for j in range(2*r)]
    pair = [c[j+1]@c[j] for j in range(0,2*r,2)]
    h = onebody(r)
    H = sum(h[i,j]*(c[2*i+s].T@c[2*j+s]) for s in (0,1)
            for i in range(r) for j in range(r) if h[i,j])
    return H,pair

def h_exp(H,t):
    e,U = np.linalg.eigh(H)
    return (U*np.exp(-t*e))@U.T

def spin_checks():
    errors = defaultdict(list)
    def check(name,diff,tol=1.e-11):
        error = float(np.max(np.abs(diff)))
        assert error<tol,(name,error)
        errors[name].append(error)
    for r in range(1,5):
        H,P = wire(r)
        for j,p in enumerate(P):
            check('pair string cancellation', p-local(2*r,{2*j:sm,2*j+1:sm}))
        eps,Q = np.linalg.eigh(onebody(r))
        e,V = np.linalg.eigh(H)
        A = V.T@P[0].T@V
        for k in (0,r-1):
            W = V.T@P[k]@V
            for beta in (.4,2.1,6.):
                weights = Q[0]*Q[k]/(1+np.exp(-beta*eps))
                for v in (0.,beta*.24,beta*.51,beta):
                    pred = (weights@np.exp(-v*eps))**2
                    val = np.exp(-(beta-v)*e)@(W*A.T)@np.exp(-v*e)/sum(np.exp(-beta*e))
                    check('two-species spin trace',val-pred)
    # One vertex. Test the unique-return sector and the perturbative
    # coefficients on a two-site wire for small auxiliary degrees.
    for m in (1,2):
        r=2
        dim=m+1
        tree=np.array([[0.,tau],[tau,1.]])
        lam,phi=np.linalg.eigh(tree)
        top=lam[-1]
        a=phi[0,-1]
        aux=2*np.eye(dim)+tau*(np.eye(dim,k=1)+np.eye(dim,k=-1))
        D=(1+top)*np.eye(dim)+aux
        d=np.linalg.matrix_power(D,m)[:,-1]
        c=tau**m/np.linalg.norm(d)
        d=d/np.linalg.norm(d)
        big,U=np.linalg.eigh(D)
        coeff=(d@U)*U[0]
        for z in (0.,.4,1.25,5.,9.8):
            check('rational filter',sum(coeff/(big+z))-c*z**m/np.prod(big+z))
        # Full end qubit matrices on flag, tree and auxiliary path.
        nq=2+dim
        num=sm.T@sm
        HA=local(nq,{0:num})+local(nq,{1:num})+tau*local(nq,{0:num,1:sm+sm.T})
        HA+=sum(2*local(nq,{j:num}) for j in range(2,nq))
        HA+=tau*sum(local(nq,{j:op,j+1:op.T}) for j in range(2,nq-1) for op in (sm,sm.T))
        TT=local(nq,{0:sm.T,1:I-num,2:sm.T})
        sz=1+2*dim
        active=[0]+[2**(dim+1)+k*2**dim+2**(dim-j-1)
                    for k in (0,1) for j in range(dim)]
        V=np.eye(2**nq)[:,active]
        for op in (HA,TT,TT.T):
            check('reducing subspace',op@V-V@V.T@op@V)
        h=V.T@HA@V
        T=V.T@TT@V
        check('unique return', T-np.outer(np.eye(sz)[1],np.eye(sz)[0]))
        ell=np.eye(sz)[0]
        u=np.r_[0.,kron(phi[:,-1],d)]
        H,P=wire(r)
        eps,Q=np.linalg.eigh(onebody(r))
        h0=kron(h,np.eye(4**r))+kron(np.eye(sz),H)
        v=kron(T,P[0].T)+kron(T.T,P[0])
        for t in (.8,2.25):
            z0=np.trace(h_exp(H,t))
            def outputs(g):
                mat=h_exp(h0+g*v,t)/z0
                block=np.einsum('i,iajb->ajb',u,mat.reshape(sz,4**r,sz,4**r))
                return np.array([np.trace(P[-1]@np.einsum('ajb,j->ab',block,ell)),
                                  np.trace(np.einsum('ajb,j->ab',block,u))])
            def integrate(x):
                return -math.expm1(-t*x)/x
            def triangle(x,y):
                if abs(x-y)<1e-8:
                    return (1-(1+t*x)*np.exp(-t*x))/x**2
                return (integrate(x)-integrate(y))/(y-x)
            w=Q[0]*Q[-1]/(1+np.exp(-t*eps))
            vv=Q[0]**2/(1+np.exp(-t*eps))
            coh=pop=0.
            for i in range(r):
                for j in range(r):
                    es=big+eps[i]+eps[j]
                    coh-=a*w[i]*w[j]*sum(b*integrate(x) for x,b in zip(es,coeff))
                    pop+=a*a*vv[i]*vv[j]*sum(b*bb*triangle(x,y)
                         for x,b in zip(es,coeff) for y,bb in zip(es,coeff))
            # Fourth-order central differences with all thermal wire sectors.
            hstep=.009
            left2,left1,zero,right1,right2=(outputs(k*hstep) for k in range(-2,3))
            c1=(left2-8*left1+8*right1-right2)/(12*hstep)
            c2=(-left2+16*left1-30*zero+16*right1-right2)/(24*hstep**2)
            check('Gibbs coherence coefficient',c1[0]-coh,1.e-10)
            check('Gibbs population coefficient',c2[1]-pop,2.e-10)
    for k,v in errors.items():
        print(k,len(v),'max error',format(max(v),'.3g'))

def certificate(r,m,t,logdelta,zeros=False):
    """Rational transform from a positive tridiagonal endpoint.

    If zeros=True use d proportional to prod_z(D+z)e_last for all
    unwanted pair energies. This optional short filter changes only the
    measurement, and the resolvent cofactor gives prod_z(x-z) at argument x.
    """
    ctx.prec=320
    q=arb(1)/8
    roots,V=arb_mat(onebody(r).tolist()).eig(right=True,algorithm='rump')
    eps=[x.real for x in roots]
    jmax=max(range(r),key=lambda j:float(eps[j]))
    assert all((j==jmax or eps[j]<arb(5)/4) for j in range(r))
    assert eps[jmax]>=4
    weights=[]
    cross=[]
    for j in range(r):
        # Real symmetric matrix with simple eigenvalues. Take the real
        # part of the enclosed eigenvector, then normalize in real norm.
        den=sum(V[i,j].real**2 for i in range(r))
        assert den>0
        empty=1/(1+(-t*eps[j]).exp())
        weights.append(V[0,j].real**2/den*empty)
        cross.append(V[0,j].real*V[r-1,j].real/den*empty)
    top=(1+(1+4*q*q).sqrt())/2
    alpha=q/(q*q+top*top).sqrt()
    center=3+top
    minenergy=center-2*q
    omit=[eps[i]+eps[j] for i in range(r) for j in range(i,r) if (i,j)!=(jmax,jmax)]
    poly=omit if zeros else [arb(0)]*m
    assert m==len(poly)
    col=[arb(1)]
    for shift in poly:
        x=[arb(0)]+col+[arb(0),arb(0)]
        col=[q*x[k]+(center+shift)*x[k+1]+q*x[k+2] for k in range(len(col)+1)]
    const=q**m/sum(a*a for a in col).sqrt()
    def transform(z):
        prev,current=arb(1),center+z
        for _ in range(m):
            prev,current=current,(center+z)*current-q*q*prev
        return const*math.prod(z-shift for shift in poly)/current
    A=B=arb(0)
    for i in range(r):
        for j in range(r):
            f=transform(eps[i]+eps[j])
            A+=weights[i]*weights[j]*f*f
            B+=cross[i]*cross[j]*f
    U=weights[jmax]*transform(2*eps[jmax])
    delta=arb(-logdelta).exp()
    g=delta/t
    x=g*alpha*U
    # Use the actual lower spectral bound on the chosen endpoint sector.
    tail=(-t*minenergy).exp()
    coh=g*alpha*(B-tail/minenergy)-2*delta**3
    pop=tail+g*g*alpha**2*(A+tail*(t/minenergy+1/minenergy**2))+2*delta**4
    other=(-arb(3)*t/2).exp()+2*delta**2
    assert 0<x<arb(1)/4 and other<arb(1)/100
    assert coh>arb(4)/5*x and pop<2*x*x and 1+2*delta**2<2
    zbound=delta.exp()*2**(m+3)
    success=4*x*x/zbound
    print('r',r,'m',m,'t',t,'log(t*g)',-logdelta,
          'B/U >=', (B/U).lower().str(9),
          'A/U^2 <=',(A/U**2).upper().str(9),
          'success bound',success.str(8))
    return success

if __name__=='__main__':
    spin_checks()
    print('Arb. For each listed parameter the analytic fidelity bound is 1/2 + 2/35.')
    for r in (2,3,4,6):
        m=r*(r+1)//2-1
        certificate(r,m,80*r,40*r,zeros=True)
    for r in (2,3,4,6):
        certificate(r,100*r,10000*r,1600*r)
