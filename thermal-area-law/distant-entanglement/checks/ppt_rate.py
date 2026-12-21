"""Ball-arithmetic checks of the symmetric polynomial effect.
Use python-flint. The full spectrum is evaluated via the centered sign count,
without constructing an exponentially large Hilbert space.
"""
from flint import arb, ctx
import math

def coefficients(m,k,q):
    # g_k(t)=int exp(-u^(2k)) cos(ut) du, H=int g^2/(2 pi).
    L=(m-2)//4
    g=[(-1)**i*(arb(2*i+1)/(2*k)).gamma()/(arb(k)*math.factorial(2*i))
       for i in range(L+1)]
    return {4*j+2:sum(g[i]*g[j-i] for i in range(j+1))/(2*arb.pi()*(2*j+1)*q**(4*j+2))
            for j in range(L+1)}

def test(m,inverse):
    q=arb(1)/inverse
    k=max(2,math.ceil(math.log(2*inverse)))
    coeff=coefficients(m,k,q)
    C=[coeff.get(i,arb(0))/math.comb(m,i) for i in range(m+1)]
    # Odd powers of the squared bias all reverse under partial transpose.
    assert all(j%4==2 for j in coeff)
    values=[]
    for neg in range(m//2+1):
        r=m-2*neg
        x=1
        y=r
        b=arb(0)
        for j in range(1,m):
            x,y=y,(r*y-(m-j+1)*x)//(j+1)
            if (j+1)%4==2:
                b+=C[j+1]*y
        values.append(b)
    values=values+list(reversed(values[:-1]))
    prob=(1+q)/2
    expectation=sum(w*math.comb(m,j)*prob**(m-j)*(1-prob)**j
                    for j,w in enumerate(values))
    theoretical=sum(c*q**j for j,c in coeff.items())
    assert (expectation-theoretical).contains(0)
    assert all(v.rad()<1e-15 for v in values)
    ymin=min(v.lower() for v in values)
    ymax=max(v.upper() for v in values)
    if m==1024 and inverse==8:
        assert ymin < -1.e9 and ymax > 1.e9
        print(f"{m:4}   1/{inverse:<2}   {k:2}    degree too small for this parameter, range "
              f"[{float(ymin):.4g}, {float(ymax):.4g}], no rate")
        return
    assert ymin > -1 and ymax < 2
    assert expectation > -ymin
    success=.5+expectation/4
    bound=.5-ymin/4
    exponent=success*(success/bound).log()+(1-success)*((1-success)/(1-bound)).log()
    print(f"{m:4}   1/{inverse:<2}   {k:2}    {float(ymin):.8f}  {float(ymax):.8f}"
          f"    {float(success):.7f}      {float(bound):.7f}     {float(exponent):.7f}")
if __name__=='__main__':
    ctx.prec=2560
    print("m      q     k      min W       max W         success      max PT        rate lower")
    for m,t in [(64,2),(144,3),(256,4),(400,5),(576,6),(1024,8),(1536,8),(3072,10)]:
        test(m,t)
