"""Thermal 2-row strips, with explicit primal product decompositions and dual witnesses.

Each port holds one end column. The reported upper bound uses a candidate
positive product sum, and the lower bound uses a partial-transpose witness.
The calculations are floating point. Use --save DIR for the fitted vectors.
"""
from pathlib import Path
import argparse
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize
from itertools import product
from thermal import kron,norm,adj
from majorana import X,Y,Z,I
from ports import hermfun

def thermal_marginals(n,model,temperatures):
    nsites=2*n
    def site(a,P):
        return kron(np.eye(2**a),P,np.eye(2**(nsites-a-1))).real
    def edge(a,b,P):
        return kron(np.eye(2**a),P,np.eye(2**(b-a-1)),P,np.eye(2**(nsites-b-1))).real
    H=np.zeros((2**nsites,)*2)
    for i in range(nsites):
        for j in [i+1,i+2]:
            if j>=nsites or (j==i+1 and i%2):continue
            if model=="ising":
                H-=edge(i,j,Z)
            elif model=="xyz":
                H+=.82*edge(i,j,X)+.91*edge(i,j,Y)+edge(i,j,Z)
            else:raise ValueError(model)
        if model=="ising":
            H-=.78*site(i,X)
        else:
            H+=.23*(-1)**i*site(i,X)-.31*site(i,Z)
    eig,vec=eigh(H,check_finite=False)
    v=vec.reshape(4,2**(nsites-4),4,len(eig)).transpose(0,2,1,3).reshape(16,-1,len(eig))
    for beta in temperatures:
        p=np.exp(-beta*(eig-eig[0]));p/=p.sum()
        w=(v*np.sqrt(p)).reshape(16,-1)
        out=w@w.T
        assert np.linalg.eigvalsh(out)[0]>0 and abs(np.trace(out)-1)<2.e-11
        yield beta,out

def trans(x):
    return x.reshape(4,4,4,4).transpose(0,3,2,1).reshape(16,16)

def lower_bound(w):
    s,b=np.linalg.eigh(trans(w))
    if s[0]>=0:return 0.
    # A negative test is induced by the partial transpose of a PSD projector.
    t=b[:,s<0]
    test=trans(t@adj(t))
    root=hermfun(w,.5)
    return -np.trace(test@w).real/abs(np.linalg.eigvalsh(root@test@root)).sum()

def pair(w):
    state=w.reshape(4,4,4,4)
    x=np.trace(state,axis1=1,axis2=3)
    y=np.trace(state,axis1=0,axis2=2)
    return x,y

def fit(w,rng,m=128,iterations=450):
    # Whitening by a tensor product improves conditioning without assuming PPT implies SEP.
    x,y=pair(w)
    S=kron(hermfun(x,.5),hermfun(y,.5))
    Si=np.linalg.inv(S)
    target=Si@w@Si*.5
    target=(target+adj(target))*.5
    inv=hermfun(target,-.5)
    floor=.025*np.linalg.eigvalsh(target)[0]
    a=(rng.standard_normal((m,2,4))+1j*rng.standard_normal((m,2,4)))
    a=a/np.linalg.norm(a,axis=2,keepdims=True)*(np.trace(target).real/m)**.25
    def decode(flat):
        params=flat.view(complex).reshape(m,2,4)
        aa=params[:,0];bb=params[:,1]
        cols=(aa[:,:,None]*bb[:,None,:]).reshape(m,16).T
        return aa,bb,cols
    def obj(flat):
        aa,bb,cols=decode(flat)
        diff=inv@(cols@adj(cols)+floor*np.eye(16)-target)@inv
        grad=(4*inv@diff@inv@cols).T.reshape(m,4,4)
        ga=np.einsum('kij,kj->ki',grad,bb.conj())
        gb=np.einsum('kij,ki->kj',grad,aa.conj())
        return np.vdot(diff,diff).real,np.stack((ga,gb),axis=1).reshape(-1).view(float)
    r=minimize(obj,np.ascontiguousarray(a).view(float).ravel(),jac=True,method='L-BFGS-B',
               options=dict(maxiter=iterations,ftol=2e-19,gtol=1.e-11,maxcor=8,maxls=60))
    if r.fun>1.e-17 and r.fun<.01:
        r=minimize(obj,r.x,jac=True,method='L-BFGS-B',
                   options=dict(maxiter=1800,ftol=1.e-22,gtol=1.e-12,maxcor=16,maxls=64))
    aa,bb,v=decode(r.x)
    recon=v@adj(v)+floor*np.eye(16)
    # Recheck in the original coordinates. Both the product sum and S^2 are separable.
    ref=2*S@recon@S
    top=hermfun(w,-.5)
    den=top@ref@top
    vals=np.linalg.eigvalsh((den+adj(den))*.5)
    rel=(vals[-1]-vals[0])/(vals[-1]+vals[0])
    # A strictly positive Pauli-ball slack gives a simple, sufficient sep check.
    # If each coefficient except the identity costs its absolute value in identity,
    # the correction is a positive sum of I +/- local Pauli products.
    a0=target-v@adj(v)
    pauli=[np.trace(P@a0).real/16 for P in [kron(*lst) for lst in product((I,X,Y,Z),repeat=4)]]
    slack=pauli[0]-sum(abs(a) for a in pauli[1:])
    return rel,slack,(aa,bb,S,floor),r.nit

def main(seed=87196,save=None):
    if save:Path(save).mkdir(parents=True,exist_ok=True)
    rng=np.random.default_rng(seed)
    print("model  columns beta   product-T   min-PT      lower-d     fit-d       Pauli-slack  steps")
    rows=[]
    for model,n in product(("ising","xyz"),range(2,6)):
        for beta,w in thermal_marginals(n,model,[.65,1.25,2.]):
            x,y=pair(w)
            t=.5*abs(np.linalg.eigvalsh(w-kron(x,y))).sum()
            pmin=np.linalg.eigvalsh(trans(w))[0]
            lb=lower_bound(w)
            ub,slack,data,nit=fit(w,rng)
            assert lb<=ub+1.e-7 and (slack<0 or pmin>=-1.e-8)
            if save:
                aa,bb,S,floor=data
                np.savez_compressed(Path(save)/f"{model}-{n}-{beta:.2f}.npz",W=w,a=aa,b=bb,S=S,floor=floor)
            print(f"{model:<6} {n:3d}   {beta:4.2f}  {t:.5e}  {pmin:+.3e}  {lb:.3e}  {ub:.3e}  {slack:+.4e}  {nit:3d}",flush=True)
            rows.append((model,n,beta,t,pmin,lb,ub,slack))
    print("Negative partial transpose",sum(int(x[4]<-1e-9) for x in rows))
    print("Positive Pauli slack",sum(int(x[-1]>1e-8) for x in rows))
    print("Total",len(rows))
    return rows
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",help="optional output folder for fitted product vectors")
    main(save=parser.parse_args().save)
