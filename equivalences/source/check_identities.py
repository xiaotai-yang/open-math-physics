"""Small-matrix checks of identities in the proof edition, with fixed seeds.

Run with Python 3.10+, NumPy and SciPy. No size-uniform statement follows
from these finite computations. Matrices use row-major vectorization.
"""
import numpy as np
from numpy.linalg import eigh, norm
from numpy.polynomial.legendre import leggauss
from scipy.special import ndtr

rng = np.random.default_rng(73501)
I = np.eye(2, dtype=complex)
X = np.array([[0.,1.],[1.,0.]])
Y = np.array([[0.,-1j],[1j,0.]])
Z = np.diag([1.,-1.])
kron, tr = np.kron, np.trace
errors = {}

def close(name, u, v=0., tol=2e-10):
    err = norm(u-v)/max(1.,norm(u),norm(v))
    errors[name] = max(err,errors.get(name,0.))
    assert err < tol, (name,err)

def adj(a):
    return a.conj().T

def comm(a,b):
    return a@b-b@a

def random(n,m=None):
    shape=n,n if m is None else m
    return (rng.normal(size=shape)+1j*rng.normal(size=shape))/np.sqrt(n)

def herm(x):
    return (x+adj(x))/2.

def state(n):
    x=random(n)
    p=x@adj(x)+0.04*np.eye(n)
    return p/tr(p)

def fn(p,f):
    d,u=eigh(herm(p))
    return (u*f(d))@adj(u)

def mpow(p,a=.5):
    return fn(p,lambda d:d**a)

def mlog(p):
    return fn(p,np.log)

def lr(a,b):
    return kron(a,b.T)

def covariance_kernel(left,right,g):
    d,u=eigh(herm(left))
    e,v=eigh(herm(right))
    return lambda x: u@(g(d[:,None],e[None,:])*(adj(u)@x@v))@adj(v)

def sech(t):
    return 1./np.cosh(t)

def first_kernel(t):
    y=np.ones_like(t)
    return np.divide(t,2*np.sinh(t/2),out=y,where=t!=0)

def log_mean_inverse(d,e):
    return np.divide(np.log(d)-np.log(e),d-e,out=np.broadcast_to(1./d,(d+e).shape).copy(),where=d!=e)

def check_sampler(scale):
    # A two-spin noncommuting Hamiltonian, all six single-spin Pauli inputs.
    physical = scale*(.56*kron(X,Z)+.27*kron(Y,I)-.42*kron(Z,Z)+.31*kron(I,X))
    d,u=eigh(physical)
    assert norm(comm(physical,kron(X,I)))>.01
    rho=np.diag(np.exp(-d))
    rho=rho/tr(rho)
    p=np.sqrt(rho.diagonal())
    psi=np.diag(p)
    one=np.eye(4)
    sim=lr(mpow(rho,.25),mpow(rho,.25))
    obs=herm(random(4))
    s=state(4)
    # Same physical inputs with an idle qubit memory at the row and column.
    sm=state(8)
    ym=mpow(sm)
    eta=np.einsum("iaib->ab",sm.reshape(4,2,4,2))
    ep=0.
    e0=0.
    for bare in [kron(a,b) for a,b in [(X,I),(Y,I),(Z,I),(I,X),(I,Y),(I,Z)]]:
        mat=adj(u)@bare@u
        letters=[(d[i]-d[j],mat[i,j]*np.outer(one[i],one[j]))
                 for i,j in np.ndindex((4,4))]
        nu=np.array([v for v,_ in letters])
        diff=nu[:,None]-nu[None,:]
        middle=(nu[:,None]+nu[None,:])/2.
        b=np.exp(-diff**2/8)*(ndtr(-.5-middle)+np.exp(-middle)*ndtr(middle-.5))
        c=b/(1+np.exp(-diff/2))
        # Two real Gaussian averages in the pointwise row estimate.
        # Integrate the frequency and real time variables independently.
        ts,ws=leggauss(160)
        vs=20*ts
        z,wt=6*ts,6*ws
        pref=(2*np.pi)**(-.25)
        ker=lambda x:pref*np.exp(-x*x/4)
        for freq,time in [(-3.1,-.7),(0.,0.),(1.17,.34),(5.2,1.4)]:
            freqpart=(20*ws*ker(vs-freq)) @ ker(vs[:,None]-nu)
            timepart=(wt*np.sqrt(2/np.pi)*np.exp(-2*z*z-1j*freq*z)) @ np.exp(1j*(z[:,None]+time)*nu)
            close("Two Gaussian averages",pref*freqpart*timepart,ker(freq-nu)*np.exp(1j*time*nu))
            h=np.sign(freq)*.17
            close("Real Gaussian shift",np.exp(h*nu-h*freq+h*h)*ker(freq-2*h-nu),ker(freq-nu))
        # Check shifted-frequency coefficients by independent quadrature in u.
        nodes,weights=leggauss(100)
        nodes=np.r_[9.75*nodes-10.25,10.25*nodes+9.75]
        weights=np.r_[9.75*weights,10.25*weights]
        gamma=np.exp(-np.maximum(nodes+.5,0))
        phi=lambda t:(2*np.pi)**(-.25)*np.exp(-(nodes[:,None]+t-nu)**2/4)
        c1=np.exp(1/8)*phi(.5).T@((weights*gamma)[:,None]*phi(-.5))
        c2=np.exp(1/8)*phi(.5).T@((weights*gamma*np.exp(nodes+.5))[:,None]*phi(1.5))
        close("Current, first coefficient",.5*c1*sech(diff/4),c)
        close("Current, second coefficient",.5*c2*sech(diff/4),c*np.exp(nu[None,:]))
        reflected=np.exp(nu/2)
        V=[q for _,q in letters]
        R=[lr(q,one)-lr(one,h*q) for q,h in zip(V,reflected)]
        gram=sum(b[i,j]*adj(V[j])@V[i] for i,j in np.ndindex(b.shape))
        drift=gram*p[:,None]/(p[:,None]+p[None,:])
        close("Drift equations",drift@psi,psi@adj(drift))
        k=.5*b*sech(diff/4)
        close("Drift in frequency pairs",drift,sum(k[i,j]*np.exp(diff[i,j]/4)*adj(V[i])@V[j]
                for i,j in np.ndindex(b.shape)))
        gain=sum(b[i,j]*lr(V[i],adj(V[j])) for i,j in np.ndindex(b.shape))
        gen=gain-lr(drift,one)-lr(one,adj(drift))
        apply=lambda x:(gen@x.ravel()).reshape(x.shape)
        close("Stationarity per seed",apply(rho))
        direct=sum(c[i,j]*comm(V[i],s@adj(V[j])-np.exp(nu[j])*adj(V[j])@s)
                   for i,j in np.ndindex(b.shape))
        close("Commutator divergence",apply(s),direct)
        parent=-sim@adj(gen)@np.linalg.inv(sim)
        form=sum(b[i,j]*.5*sech(diff[i,j]/4)*adj(R[j])@R[i] for i,j in np.ndindex(b.shape))
        close("Parent square identity",parent,form)
        close("KMS symmetry",parent,adj(parent))
        close("Parent minimum eigenvalue",np.linalg.eigvalsh(herm(parent))[0])
        z=lr(adj(drift),one)+lr(one,adj(drift))-sum(
            b[i,j]*lr(adj(V[j]),reflected[i]*V[i]) for i,j in np.ndindex(b.shape))
        close("Lifted drift at the vacuum",z@psi.ravel())
        close("Lifted trace preservation",z+adj(z),sum(
            b[i,j]*adj(R[j])@R[i] for i,j in np.ndindex(b.shape)))
        left=lr(obs,one)
        lifted=sum(b[i,j]*adj(R[j])@left@R[i] for i,j in np.ndindex(b.shape))-z@left-left@adj(z)
        close("Lifted row evolution",lifted,lr((adj(gen)@obs.ravel()).reshape(4,4),one))
        # Page 73. Test both sides after tracing out the copy. The factors of
        # the frequency Gram matrix realize the full continuous gain.
        lam,rot=eigh(b)
        factors=(rot*np.sqrt(np.maximum(lam,0))).T
        jumps=np.einsum('ki,iab->kab',factors,R)
        amp=mpow(s).ravel()
        mu=np.outer(amp,amp.conj())
        dmu=sum(jj@mu@adj(jj) for jj in jumps)-adj(z)@mu-mu@z
        unit=np.eye(16)
        def read(pair,left,right):
            return np.einsum('ikjk->ij',(left@pair@adj(right)).reshape(4,4,4,4))
        part=lambda a:-comm(a,adj(z))
        B=sum(h*rr for h,rr in zip(ker(.31-nu),R))
        for row in [B,part(B),jumps[0]]:
            for col in [unit,row]:
                lhs=read(dmu,row,col)-apply(read(mu,row,col))
                rhs=read(mu,part(row),col)+read(mu,row,part(col))
                for jj in jumps:
                    rhs+=read(mu,comm(row,jj),col@jj)+read(mu,jj@row,comm(col,jj))
                close("Local derivative after discarding copy",lhs,rhs)
        # Check the endpoint bound I(S)>=pi * e(S^1/2) in the presence of memory.
        vm=[kron(q,I) for q in V]
        dm=kron(drift,I)
        ds=sum(b[i,j]*vm[i]@sm@adj(vm[j]) for i,j in np.ndindex(b.shape))-dm@sm-sm@adj(dm)
        ep-=tr(ds@(mlog(sm)-mlog(kron(rho,eta)))).real
        residual=np.array([(q@ym-h*ym@q).ravel() for q,h in zip(vm,reflected)])
        e0+=(b*.5*sech(diff/4)*(residual@adj(residual))).sum().real
    assert ep>=np.pi*e0-1e-10
    return ep/e0

def check_modular():
    d=4
    omega=state(d)
    root=mpow(omega)
    a=herm(random(d))
    b=state(d)+.05*np.eye(d)
    s=root@b@root
    u=mpow(s,-.5)@root
    x,y=mlog(s),mlog(omega)
    # Sum the exact pair of ordered frequency projections in the conditioning formula.
    eig,unit=eigh(y)
    count=0.
    for i,j in np.ndindex((d,d)):
        elem=(adj(unit)@a@unit)[i,j]*np.outer(unit[:,i],unit[:,j].conj())
        count+=covariance_kernel(x,x,lambda p,q:first_kernel(p-q-eig[i]+eig[j]))(
            u@comm(b,elem)@adj(u))
    close("Conditioned log commutator",comm(x-y,a),count)
    kernel=covariance_kernel(y,y,lambda p,q:sech((p-q)/2))
    w=kernel(b)
    close("Physical test of a doubled observable",tr(root@a@root@b),tr(omega@(a@w+w@a))/2)
    c=state(d)
    tau=(omega+c)/2
    delta=(omega-c)/2
    f=covariance_kernel(tau,tau,lambda p,q:2/(p+q))(delta)
    close("Score equation",(tau@f+f@tau)/2,delta)
    assert norm(f,2)<=1+1e-12
    signs=fn(f,np.sign)
    close("Score trace bound",tr(tau@fn(f,np.abs)),tr(delta@signs))

def check_metric():
    n=4
    y=random(n,6)
    y/=norm(y)
    s=y@adj(y)
    r=state(n)*.12
    l=s+r
    v=random(n)
    b=random(6)
    z=v@y-y@b
    def metric(d,s,a):
        return np.vdot(a,covariance_kernel(d,s,log_mean_inverse)(a)).real
    m=metric(l,s,z@adj(y))
    # Use singular vectors so that rectangular zero columns are explicit.
    t,w=eigh(adj(y)@y)
    t=np.maximum(t,0)
    t[:2]=0
    levels,unit=eigh(l)
    t=t/levels[:,None]
    k=np.where(t==0.,0.,t*np.log(np.maximum(t,1e-200))/(t-1.))
    close("Mixed logarithmic metric",m,np.sum(abs(adj(unit)@z@w)**2*k))
    assert np.all(k >= np.log1p(t) - 1e-11)
    assert np.all(k <= np.log1p(t) + 1 + 1e-11)
    # Pages 72 and 75. Use unrelated positive corrections for the
    # logarithms and for the differentiated metric, in rectangular shape.
    z0=z/4
    p0=z0@adj(z0)
    h=p0+0.07*s
    xi=s+h
    col=adj(y)@y
    corr=col+.01*np.eye(col.shape[0])
    identity=np.eye(n)
    iq=np.eye(col.shape[0])
    plus=lambda left,right:lr(left,iq)+lr(identity,right)
    delta=(mlog(plus(l,corr))-mlog(plus(s,col)))@z0.ravel()/2
    n2=norm(z0)**2+.5*np.vdot(z0.ravel(),
        (mlog(plus(l,corr))-lr(mlog(l),iq))@z0.ravel()).real
    transported=metric(xi,s,z0@adj(y))
    cover=norm(mpow(l,-.5)@z0,2)**2
    assert transported<=2*n2+tr(r).real+1e-10
    assert 2*n2<=transported+3*norm(z0)**2+norm(delta)**2+cover*tr(h).real+1e-10
    assert tr(p0@(mlog(l)-mlog(xi))).real<=tr(r).real+1e-10
    close("Moving and static log decomposition",2*n2,2*norm(z0)**2+
        2*np.vdot(z0.ravel(),delta).real+np.vdot(z0.ravel(),
        (mlog(plus(s,col))-lr(mlog(xi),iq))@z0.ravel()).real+
        tr(p0@(mlog(xi)-mlog(l))).real)
    a=s-l
    # The optimized quadratic form with weights 1 and 1-t on the same grid.
    points,weights=leggauss(128)
    times=(points+1)/2
    p,frame=eigh(s)
    numer=np.abs(adj(unit)@a@frame)**2
    denom=levels[:,None,None]*(1-times)+p[None,:,None]*times
    opt=(numer[:,:,None]/denom).sum(axis=(0,1))
    div=tr(s@(mlog(s)-mlog(l))-a).real
    close("Variational metric",opt@weights/2,metric(l,s,a))
    close("Weighted divergence",(opt*(1-times))@weights/2,div)
    assert -1e-11<=div<=metric(l,l,a)+1e-11
    dif=covariance_kernel(l,l,log_mean_inverse)(r)
    h=adj(v)@v
    drift=lambda x:v@x@adj(v)-(h@x+x@h)/2
    j=-tr(drift(s)@(mlog(s)-mlog(l)))-tr(drift(l)@dif)
    assert j.real>=-1e-10
    surplus=tr(v@s@adj(v)@(mlog(l)-mlog(s)))
    loss=lambda x:(h@x+x@h)/2
    anti=tr(loss(s)@(mlog(s)-mlog(l)))+tr(loss(l)@dif)
    assert anti.real>=-1e-10
    bound=j.real+(norm(v,2)**2+2*norm(b,2)**2)*tr(r).real+2*norm(z)**2
    assert surplus.real<=bound+1e-10

def check_recovery_blocks():
    # Q is the two-dimensional copy of A. T and C also have dimension two.
    omega=state(8)
    sigma=np.einsum("iaja->ij",omega.reshape(4,2,4,2))
    p,u=eigh(omega)
    d,w=eigh(sigma)
    def strip(z):
        left=(u*(p**z))@adj(u)
        right=(u*(p**(1.-z)))@adj(u)
        a=(w*(d**(.5-z)))@adj(w)
        b=(w*(d**(z-.5)))@adj(w)
        # Sum over C in the outer matrix indices, leave A' as the block index.
        lt=left.reshape(4,2,2,4)
        rt=right.reshape(2,4,4,2)
        middle=np.einsum("ucih,jhvc->iujv",lt,rt).reshape(8,8)
        return kron(I,a)@middle@kron(I,b)
    vector=mpow(omega).reshape((2,)*6).transpose(3,0,1,2,4,5).reshape(8,8)
    target=mpow(sigma).reshape((2,)*4).transpose(2,0,1,3).reshape(8,2)
    close("Canonical reduction at strip midpoint",strip(.5),vector@adj(vector))
    close("Canonical reduction at strip endpoint",strip(0.),target@adj(target))
    close("Matching endpoints",strip(0.),strip(1.))
    close("Hermitian reflected edges",strip(1.+.4j),adj(strip(.4j)))
    nodes,weights=leggauss(90)
    ts=3.5*(nodes+1)
    integral=0.
    for t,c in zip(ts,3.5*weights):
        g=strip(1.+1j*t)-strip(1j*t)
        gm=strip(1.-1j*t)-strip(-1j*t)
        integral+=c*(g-gm)/np.sinh(2*np.pi*t)
    close("Strip integral with endpoint half residues",integral,1j*(strip(0.)-strip(.5)),tol=1e-9)

def check_frequency_pair():
    # Use noncommuting modular bases before and after the compression in Appendix K.
    y=random(4)
    y/=norm(y)
    sigma=y@adj(y)
    tau=kron(I/2,np.einsum("iaib->ab",sigma.reshape(2,2,2,2)))
    eps=.03
    q=(1-eps)*sigma+eps*tau
    r=mpow(q)
    v=mpow(q,-.5)@np.column_stack([np.sqrt(1-eps)*y,np.sqrt(eps)*mpow(tau)])
    close("Coisometry after regularization",v@adj(v),np.eye(4))
    x,g=eigh(mlog(q))
    h,u=eigh(herm(random(4)))
    a=random(4)
    for i,j in np.ndindex((4,4)):
        f=(adj(u)@a@u)[i,j]*np.outer(u[:,i],u[:,j].conj())
        f0=v@kron(I,f)@adj(v)
        freq=h[i]-h[j]
        diff=x[:,None]-x[None,:]-freq
        scale=np.exp(-freq/2)
        def rotate(z):
            return adj(g)@z@g
        c,e=rotate(f@r),rotate(f0@r)
        s1=rotate(f@r-scale*r@f0)
        s2=rotate(scale*r@f-f0@r)
        mult=1/(1+np.exp(diff/2))
        close("First ordered multiplier",c-e,mult*(s1+s2))
        close("Second ordered multiplier",diff*(c-mult*s1),first_kernel(diff)*(s2-s1))

def check_gradient_multiplier():
    # Compare the original matrix expression against the two-kernel formula.
    # Left and right copies have different multiplicities. Zero columns are
    # present in the right singular basis, which need not diagonalize D.
    window=lambda x: .5/np.cosh(x/4)
    f=lambda x: 1/(1+np.exp(x/2))
    for n in [2,3]:
        for p,q in [(1,1),(1,3),(2,3)]:
            for trial in range(5):
                l,r=n*p,n*q
                d=rng.normal(size=n)
                C=random(n)
                u=np.linalg.qr(random(l))[0]
                v=np.linalg.qr(random(r))[0]
                s=np.exp(rng.normal(size=l)*1.5)
                if not trial: s[:]=1. # coincident levels and u = 0
                t=np.r_[s,np.zeros(r-l)]
                Y=(u*np.sqrt(s))@adj(v[:,:l])
                hS=(u*np.log(s))@adj(u)/2
                m=-kron(np.diag(d),np.eye(p))/2
                back=lambda Z: adj(u)@Z@v
                y=d[:,None]-d[None,:]
                row=lambda C,Y: kron(C,np.eye(p))@Y-Y@kron(C*np.exp(y/2),np.eye(q))
                R=back(row(C,Y))
                err=2*back(row(C,(hS-m)@Y)+m@row(C,Y))-np.log(s[:,None]+t[None,:])*R
                close("Zero column contribution",err[:,l:])
                x=np.log(s[:,None])-np.log(s[None,:])
                value=np.zeros_like(x,dtype=complex)
                pol=u@adj(v[:,:l])
                for i,j in np.ndindex(n,n):
                    A=np.zeros_like(C)
                    A[i,j]=C[i,j]
                    Y0=kron(A,np.eye(q))@adj(Y)-adj(Y)@kron(A*np.exp(y/2),np.eye(p))
                    close("Adjoint residual",Y0,-adj(row(adj(A*np.exp(y/2)),Y)))
                    z=back(row(A,Y))[:,:l]
                    w=back(pol@Y0@pol)[:,:l]
                    b=y[i,j]
                    a=x+b
                    value+=first_kernel(a)*(z+w)-f(a)*b*z-(x*f(x)+np.logaddexp(0,-x))*z
                    value+=x*window(x)*window(a)*(np.exp(b/4)-np.exp(-b/4))*z
                close("Rectangular gradient factorization",err[:,:l],value)

def check_three_layers():
    """Check the path, the fixed marginal and the entropy derivative on a mixed input."""
    rho=state(2)
    bell=(I/np.sqrt(2)).reshape(-1)
    psi=mpow(rho).reshape(-1)
    v=bell-psi
    W=np.eye(4)-2*np.outer(v,v.conj())/(v.conj()@v)
    close("Preparation of doubled reference",W@bell,psi)
    swap=np.eye(16).reshape(4,4,16).transpose(1,0,2).reshape(16,16)
    WB=kron(np.eye(4),W)
    Z0=kron(adj(WB)@swap@WB,np.eye(4))
    S0=kron(np.eye(4),swap)
    T0=Z0@(1j*(np.eye(64)-S0))@Z0
    ref=kron(kron(psi,bell),bell)
    close("Skew generator kills reference",T0@ref)
    close("Skew generator is anti-Hermitian",adj(T0),-T0)
    def path(t):
        return Z0@((np.eye(64)+S0)/2+np.exp(2j*t)*(np.eye(64)-S0)/2)@Z0
    def augmented(Y0):
        return np.einsum("akl,b,c->abckl",Y0,bell,bell).reshape(64,-1)
    def rows(M):
        m=M.reshape(2,2,2,2,2,2,2,-1).transpose(0,2,4,6,1,3,5,7).reshape(16,-1)
        return m
    def physical(M):
        P=rows(M)
        return P@adj(P)
    Y0=random(8,3)
    Y0=(Y0/norm(Y0)).reshape(4,2,3)
    O0=augmented(Y0)
    X0=(adj(W)@Y0.reshape(4,-1)).reshape(4,2,3)
    target=np.einsum("a,b,ckl->abckl",psi,bell,X0).reshape(64,-1)
    close("Final exchange on a mixed amplitude",path(np.pi/2)@O0,target)
    def memory(U0):
        return np.einsum("akaq->kq",U0.reshape(-1,2,8,2))
    D0=np.einsum("a,kl->akl",ref,I/np.sqrt(2))
    for delta in [.05,.21]:
        mix=np.concatenate((np.sqrt(1-delta)*O0.reshape(64,2,-1),np.sqrt(delta)*D0),axis=2).reshape(64,-1)
        eta=memory(physical(mix))
        omega=kron(kron(rho,np.eye(4)/4),eta)
        def F(t):
            U0=physical(path(t)@mix)
            return tr(U0@(mlog(U0)-mlog(omega))).real
        for t in [.13,.69,1.47]:
            Q=path(t)@mix
            U0=physical(Q)
            close("Preservation of idle memory",memory(U0),eta)
            J=(mlog(U0)-mlog(kron(kron(rho,np.eye(4)/4),I)))/2
            G=rows(T0@Q)
            P=rows(Q)
            deriv=4*np.vdot(G,J@P).real
            sd=G@adj(P)+P@adj(G)
            close("Row derivative with tracial smoothing",tr(sd@(mlog(U0)-mlog(omega))),deriv)
            h=2e-4
            fd=(F(t-2*h)-8*F(t-h)+8*F(t+h)-F(t+2*h))/(12*h)
            close("Derivative against fourth-order difference",fd,deriv,3e-8)

if __name__=="__main__":
    ratios=[check_sampler(s) for s in [.07,.5,1.,1.9,3.]]
    for _ in range(32):
        check_modular()
        check_metric()
        check_frequency_pair()
    for _ in range(4):
        check_recovery_blocks()
    check_gradient_multiplier()
    for _ in range(5):
        check_three_layers()
    for name,error in errors.items():
        print(f"{name:45s} {error:.2e}")
    print(f"Lowest entropy-to-energy ratio on the five memory examples {min(ratios):.6f}")
    print("These checks concern finite identities and provide no uniform bounds.")
