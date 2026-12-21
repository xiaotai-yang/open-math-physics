"""Integer verification of 24 finite Gibbs marginal classifications.

Core calculation and verification use only Python integers and Fraction.
Use the optional --prepare flag on the .npz output of ladder.py to round
fresh search data. Rounded data are never trusted by the verifier.
"""
from pathlib import Path
from fractions import Fraction
from itertools import product, permutations
import json
import argparse
import sys

P=220
Q=1<<P
TOL=1<<72
DEN=1<<44
TEMPS=[13,25,40]  # In units of 1/20.
HERE=Path(__file__).resolve().parent

def sparse_rows(n,model):
    """Rows of B=-100H, reordered as (left column, right column, middle).

    Order inside each column is the row index 0 then 1 in big-endian order.
    Pauli Y has matrix element -i z_i when flipping a row's bit.
    """
    assert model in ("ising","xyz")
    nsites=2*n
    size=1<<nsites
    middle=size//16
    def perm(s):
        return ((s>>(nsites-2))*4+(s%4))*middle+((s>>2)%middle)
    rows=[None]*size
    for s in range(size):
        mask=[1<<(nsites-1-i) for i in range(nsites)]
        sign=[-1 if s&q else 1 for q in mask]
        row={}
        def add(j,val):row[perm(j)]=row.get(perm(j),0)+val
        for i in range(nsites):
            if model=="ising":add(s^mask[i],78)
            else:
                add(s^mask[i],(-23 if i%2==0 else 23))
                add(s,31*sign[i])
            for j in (i+1,i+2):
                if j>=nsites or (j==i+1 and i%2):continue
                zz=sign[i]*sign[j]
                if model=="ising":add(s,100*zz)
                else:
                    add(s,-100*zz)
                    add(s^mask[i]^mask[j],-82+91*zz)
        rows[perm(s)]=list(row.items())
    assert all(dict(rows[j])[i]==v for i,row in enumerate(rows) for j,v in row)
    return rows

def coefficients(radius):
    c={t:[] for t in TEMPS}
    x={t:Fraction(t*radius,2000) for t in TEMPS}
    a={t:Fraction(1) for t in TEMPS}
    # Stopping uses only rational arithmetic.
    k=0
    while True:
        for t in TEMPS:
            c[t].append(int(Q*a[t]))
            a[t]=a[t]*x[t]/(k+1)
        if k+2>2*x[40] and 2*TOL*a[40]<=1:break
        k+=1
    return c,k

def moments(rows,kmax):
    """Compute partial traces of integer matrices U_k with U_0=Q I,
    U_{k+1}=floor(B U_k/R). Here R=2^r dominates every absolute row sum.

    One row of U_k is represented as SUM_j U_k[i,j] 2^(lane*j),
    with signed coefficients. A uniform positive bias before the division
    allows all floors to be evaluated at once. No floating point is used.
    """
    n=len(rows)
    r=(max(sum(abs(v) for j,v in row) for row in rows)-1).bit_length()
    m=n//16
    assert kmax<Q
    lane=P+r+n.bit_length()+7
    radix=1<<lane
    ones=((1<<(lane*n))-1)//(radix-1)
    bias=1<<(lane-1-r)
    assert bias>4*m*Q
    lowmask=((1<<(lane-r))-1)*ones
    offset=bias*ones
    highoffset=offset<<r
    data=[Q<<(lane*i) for i in range(n)]
    tracebias=bias*((1<<(lane*(n+m)))-1)//(radix-1)
    for k in range(kmax+1):
        # Each true integer row has L1 norm <= Q+n*k before packing.
        # Use an even simpler entrywise bound <= Q+k from the row sum of B/R.
        tr=[]
        for i in range(16):
            y=tracebias+sum(data[i*m+j]<<(lane*(m-1-j)) for j in range(m))
            tr.append([((y>>(lane*((l+1)*m-1)))&(radix-1))-bias for l in range(16)])
        if n==16 and k<=4:
            gold=[[int(i==j)*Q for j in range(n)] for i in range(n)]
            for _ in range(k):
                gold=[[sum(val*gold[l][j] for l,val in rows[i])>>r for j in range(n)]
                      for i in range(n)]
            assert tr==gold
        yield tr
        if k==kmax:break
        new=[]
        for row in rows:
            y=highoffset
            for j,v in row:y+=v*data[j]
            new.append(((y>>r)&lowmask)-offset)
        data=new

def enclosures(n,model):
    rows=sparse_rows(n,model)
    R=1<<(max(sum(abs(v) for j,v in row) for row in rows)-1).bit_length()
    c,kmax=coefficients(R)
    A={t:[[0]*16 for _ in range(16)] for t in TEMPS}
    for k,tr in enumerate(moments(rows,kmax)):
        for t in TEMPS:
            v=c[t][k]
            if v:
                for a,b in zip(A[t],tr):
                    for j,x in enumerate(b):a[j]+=v*x
    for t in TEMPS:
        m=len(rows)//16
        # Error of each entry after multiplying by Q^2 and tracing m terms.
        err=m*((Q*Q)//TOL+(kmax+1)*Q+sum(k*y for k,y in enumerate(c[t])))
        a=A[t]
        z=sum(a[i][i] for i in range(16))
        assert z>16*err
        # Normalize using the *computed* trace z.
        maxi=max(abs(x) for row in a for x in row)
        tau=Fraction(err*(z+16*maxi),z*(z-16*err))
        yield t,a,z,tau,kmax

def real_kron(X,Y):
    return [[u*v for u in x for v in y] for x in X for y in Y]

def mul(X,Y):
    ys=list(zip(*Y))
    return [[sum(u*v for u,v in zip(row,col)) for col in ys] for row in X]

def det_nosignzero(a):
    d=0
    for perm in permutations(range(4)):
        s=1
        for i,j in enumerate(perm):
            s*=a[i][j]
            for t in perm[:i]:
                if t>j:s=-s
        d+=s
    return d!=0

def outer_products(vectors):
    x=[[0]*16 for _ in range(16)]
    y=[[0]*16 for _ in range(16)]
    for pair in vectors:
        v=[(a*c-b*d,a*d+b*c) for a,b in pair[0] for c,d in pair[1]]
        assert len(v)==16 and all(isinstance(j,int) for z in v for j in z)
        for i,(a,b) in enumerate(v):
            for j,(c,d) in enumerate(v):
                x[i][j]+=a*c+b*d
                y[i][j]+=b*c-a*d
    return x,y

def test(n,model,t,A,z,tau,entry):
    assert entry["key"]==[model,n,t]
    if "negative" in entry:
        w=entry["negative"]
        assert len(w)==16 and all(isinstance(x,int) for x in w)
        # <w| (A/z)^Gamma_R |w> plus entrywise error.
        val=sum(w[i]*w[j]*A[(i//4)*4+j%4][(j//4)*4+i%4]
                for i in range(16) for j in range(16))
        margin=-(Fraction(val,z)+tau*sum(map(abs,w))**2)/DEN**2
        assert margin>0,(entry["key"],margin)
        return "NPT",margin
    x,y=entry["inverse"]
    for M in (x,y):
        assert len(M)==4 and all(len(row)==4 and all(isinstance(j,int) for j in row) for row in M)
        assert det_nosignzero(M)
    d=real_kron(x,y)
    b=mul(mul(d,A),list(zip(*d)))
    xx,yy=outer_products(entry["vectors"])
    # Residual has denominator 2*z*DEN^4. The real, generally nonsymmetric
    # approximation is replaced by its symmetric part at double denominator.
    real=[[b[i][j]+b[j][i]-4*z*xx[i][j] for j in range(16)] for i in range(16)]
    imag=[[-4*z*yy[i][j] for j in range(16)] for i in range(16)]
    assert all(real[i][j]==real[j][i] and imag[i][j]==-imag[j][i]
               for i in range(16) for j in range(16))
    # A Pauli word is i^numY X^flip Z^sign.
    coeff=[]
    for flip,sign in product(range(16),repeat=2):
        a0=a1=0
        for j in range(16):
            i=j^flip
            eps=(-1)**bin(j&sign).count("1")
            a0+=eps*real[j][i]
            a1+=eps*imag[j][i]
        ph=bin(flip&sign).count("1")%4
        re,im=[(a0,a1),(-a1,a0),(-a0,-a1),(a1,-a0)][ph]
        assert im==0
        coeff.append(re)
    # The perturbation of one Pauli coefficient is bounded by the largest
    # absolute entry error because the Pauli is a signed permutation.
    rho_error=tau*max(sum(map(abs,row)) for row in d)**2/(2*DEN**4)
    margin=Fraction(coeff[0]-sum(abs(v) for v in coeff[1:]),64*z*DEN**4)-256*rho_error
    assert margin>0,(entry["key"],float(margin))
    return "SEP",margin

def prepare(folder,output):
    # Candidate generation only. This optional procedure is not used for verification.
    import numpy as np
    from ladder import trans,pair
    from ports import hermfun
    def q(x):return int(round(float(x)*DEN))
    rows=[]
    for model,n,t in product(("ising","xyz"),range(2,6),TEMPS):
        key=[model,n,t]
        with np.load(Path(folder)/f"{model}-{n}-{t/20:.2f}.npz",allow_pickle=False) as data:
            w=data["W"]
            s,v=np.linalg.eigh(trans(w))
            if s[0]<0:
                rows.append(dict(key=key,negative=[q(j.real) for j in v[:,0]]))
            else:
                inv=[[[q(x.real) for x in row] for row in hermfun(k,-.5)] for k in pair(w)]
                vs=[[[[q(j.real),q(j.imag)] for j in a] for a in pairab] for pairab in zip(data["a"],data["b"])]
                rows.append(dict(key=key,inverse=inv,vectors=vs))
    Path(output).write_text(json.dumps(rows,separators=(",",":"))+"\n")

def main(path,limit):
    rows=json.loads(Path(path).read_text())
    assert len(rows)==24
    tab={tuple(row["key"]):row for row in rows}
    assert len(tab)==len(rows)
    npt=sep=0
    for n,model in product(range(2,limit+1),("ising","xyz")):
        for t,a,z,tau,k in enclosures(n,model):
            item,margin=test(n,model,t,a,z,tau,tab[(model,n,t)])
            npt+=int(item=="NPT")
            sep+=int(item=="SEP")
            # Decimal output is rounded down for a strictly positive reported lower bound.
            assert margin*10**10>1 and tau*10**12<1
            print(f"{model:5s} {n} {t:2d}/20   {item}  margin > {int(margin*10**10)-1}/10^10  "
                  f"degree {k}  entry error < 1e-12",flush=True)
    print("Integer verifications",sep+npt,"separable",sep,"NPT",npt)
    if limit==5:assert (sep,npt)==(16,8)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    parser=argparse.ArgumentParser()
    parser.add_argument("--prepare",metavar="SEARCH_DIRECTORY")
    parser.add_argument("--data",default=str(HERE/"ladder_data.json"))
    parser.add_argument("--limit",type=int,choices=(2,3,4,5),default=5)
    args=parser.parse_args()
    if args.prepare:prepare(args.prepare,args.data)
    else:main(args.data,args.limit)
