"""Finite-dimensional cross-checks for the recursive channel. Requires numpy."""
import numpy as np
from numpy.linalg import eigh, norm, eigvalsh, solve
rng = np.random.default_rng(1508)
def adj(a):
    return a.conj().T
def herm(a):
    return (a+adj(a))/2
def powm(a,b):
    val,vec=eigh(herm(a))
    return (vec*val**b)@adj(vec)
def random(n):
    return rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
def state(n):
    z=random(n)
    a=z@adj(z)+.05*np.eye(n)
    return a/np.trace(a)
def lin(u):
    return np.kron(u,u.conj())
def lift(w,k):
    d=len(w)//k
    r=np.einsum('iaib->ab',w.reshape(k,d,k,d))
    return np.stack([ (powm(w,.25)@np.kron(np.eye(k),powm(r,-.25)@x@powm(r,-.25))@powm(w,.25)).ravel()
             for x in np.eye(d*d).reshape(d*d,d,d)],axis=1)
def invtest(t,a,b):
    n=len(a)
    un=norm(t@powm(b,.5).ravel()-powm(a,.5).ravel())
    exact=norm(adj(t)@powm(a,.5).ravel()-powm(b,.5).ravel())
    # Change weighted coordinates to the ordinary adjoint channel and test its Choi matrix.
    f=lin(powm(a,-.25))@t@lin(powm(b,.25))
    c=f.reshape(n,n,n,n).transpose(0,2,1,3).reshape(n*n,n*n)
    cp=max(0,-eigvalsh(herm(c)).min(),norm(c-adj(c)))
    return un,exact,cp
def check(k,m,eta):
    n=k*m
    w=state(n)
    left=np.einsum("iaja->ij",w.reshape(k,m,k,m))
    r=np.einsum("iaib->ab",w.reshape(k,m,k,m))
    z=np.kron(left,r)
    w=z*(1-eta)+eta*w
    delta=abs(eigvalsh(w-z)).sum()
    c=w+z
    h=powm(c,-.25)
    j=np.vstack([lin(powm(x,.25)@h) for x in [w,z]])
    p=j@adj(j)
    a,u,b=p[:n*n,:n*n],p[:n*n,n*n:],p[n*n:,n*n:]
    assert norm(u,2)<.500001
    fa,fb=lift(w,k),lift(z,k)
    t=fa@adj(fb)
    eye=np.eye(n*n)
    deficit=np.eye(m*m)-adj(fa)@fa
    errs=np.zeros(5)
    # For each n the block inequality is exactly the arbitrary-vector form.
    for step in range(1,21):
        t=u+a@t@solve(eye-adj(u)@t,b)
        if step in [1,2,5,10,20]:
            rest=fa-t@fb
            M=np.block([[eye-t@adj(t),rest],[adj(rest),step*deficit]])
            worst=max(0,-eigvalsh(herm(M)).min())
            full=lin(powm(w,.25))-t@lin(powm(z,.25))
            est=1/np.sqrt(step)+10*np.sqrt(step)*delta**.25
            err2=0
            for _ in range(4):
                v=herm(random(n))
                err2=max(err2,norm(full@v.ravel()/norm(v,2))-est)
            errs=np.maximum(errs,[*invtest(t,w,z),worst,err2])
    return errs
if __name__=='__main__':
    errors=[]
    for k,m in [(2,2),(2,3),(3,2),(4,2),(2,4)]:
        for weight in [0,1e-9,1e-5,.1,1]:
            errors.append(check(k,m,weight))
    print("25 random state pairs, 125 maps. Worst errors by test")
    for s,e in zip(['unitality','exact image','complete positivity','loss bound','own test'],np.max(errors,axis=0)):
        print(f'  {s:23s} {e:8.2e}')
    assert np.max(errors)<1e-8
