"""Upper certificate: regular k-gon of obligatory radius-27 rim centers plus a side-2 triangular lattice.

Runs under stock Python 3. All geometric comparisons are integer or Fraction arithmetic;
the trig estimates are proved by rational alternating-series bounds at runtime.
One run checks 1728 boxes at each k from 43 through 47 and 5832 boxes at k=84. Parameter symmetry is unnecessary.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt
import sys

Q = 10**6
R = 27
M = 12

def atan_interval(a):
    # Alternating series bounds the value at 1/a between successive partial sums.
    s = sum((F((-1)**j,(2*j+1)*a**(2*j+1)) for j in range(17)),F(0))
    t = s - F(1,35*a**35)
    return t,s

alo,ahi=atan_interval(5)
blo,bhi=atan_interval(239)
# Machin's identity pi = 16 atan(1/5) - 4 atan(1/239).
pi_lo,pi_hi = 16*alo-4*bhi,16*ahi-4*blo
pi_mid = (pi_lo+pi_hi)/2
assert F(3)<pi_lo<pi_hi<F(22,7) and pi_hi-pi_lo < F(1,10**19)
root_scale=10**12
root_num=isqrt(3*root_scale**2)
root_lower=F(root_num,root_scale)
assert root_num**2 <= 3*root_scale**2 < (root_num+1)**2
assert F(1733,1000)**2 > 3

def ceiling(x):
    return -((-x.numerator)//x.denominator)

@lru_cache(None)
def unit_direction(turn):
    # Reduce turn to its quadrant and use pi's midpoint to evaluate in [0,pi/2].
    quarter=4*(turn%1)
    quad=quarter.numerator//quarter.denominator
    frac=quarter-quad
    x=frac*pi_mid/2
    # Both sine and cosine are 1-Lipschitz. Bound perturbation of pi,
    # and bound the alternating Taylor remainders after ten terms.
    xd=frac*(pi_hi-pi_lo)/2
    # x < 11/7, so terms after degree one decrease in modulus.
    sin_err = xd + x**21/factorial(21)
    cos_err = xd + x**20/factorial(20)
    assert R*Q*max(sin_err,cos_err)<F(1,100)
    sinx=sum(((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(10)),F(0))
    cosx=sum(((-1)**j*x**(2*j)/factorial(2*j) for j in range(10)),F(0))
    x1,y1=((cosx,sinx),(-sinx,cosx),(-cosx,-sinx),(sinx,-cosx))[quad]
    # Each error in a coordinate is <= 1/2+1/100 in our integer units.
    return round(R*Q*x1),round(R*Q*y1)

def lattice_points(A,B,m):
    """Possible sites for the whole axial-phase box; provide midpoint surrogates."""
    # Displacement inside the box is <= sqrt(3)/m in physical units.
    # Another 3/Q covers rounding and our rational approximation to sqrt(3).
    wall_error=ceiling(F(1733*Q,1000*m))+3
    outer2=(R*Q+wall_error)**2
    inner2=((R-2)*Q-wall_error)**2
    u,v=F(2*A+1,2*m),F(2*B+1,2*m)
    sure=0
    close=[]
    # For any site in the disk, 4(a²+ab+b²) >= 3 max(a²,b²);
    # a=i-u, b=j-v, 0<=u,v<=1. R² < 3*16², so this range contains it.
    assert R**2<3*16**2
    for i in range(-16,18):
        for j in range(-16,18):
            a,b=i-u,j-v
            assert Q*abs(b)/root_scale<F(1,100)
            x=round(Q*(2*a+b))
            y=round(Q*root_lower*b)
            rr=x*x+y*y
            if rr>outer2: continue
            if rr<inner2: sure+=1  # Counting a site as possible only enlarges the bound.
            else: close.append((x,y))
    return sure,close,wall_error

def verify(k,m):
    rings=[[unit_direction(F(2*m*j+2*c+1,2*m*k)) for j in range(k)] for c in range(m)]
    # arc length R*pi/(m*k) bounds the full-box deviation from a rim midpoint.
    # 3/Q also covers trigonometric truncation and rounding.
    ring_error=ceiling(F(R*22*Q,7*k*m))+3
    hist=Counter()
    argmax=None
    maxcount=-1
    for a in range(m):
        for b in range(m):
            sure,close,lattice_error=lattice_points(a,b,m)
            cut=2*Q-ring_error-lattice_error
            assert cut>0
            cut2=cut*cut
            for c,ring in enumerate(rings):
                # A strict conflict excludes the site everywhere in the entire box.
                # Equality is always retained as possible.
                count=k+sure+sum(all((px-bx)**2+(py-by)**2>=cut2 for bx,by in ring)
                                 for px,py in close)
                hist[count]+=1
                if count>maxcount: maxcount,argmax=count,(a,b,c)
    assert sum(hist.values())==m**3
    print(f"k={k}: upper={maxcount}, first maximizing box={argmax}, boxes={m**3}",flush=True)
    print("  histogram (upper bound: number of boxes):",dict(sorted(hist.items())),flush=True)
    return maxcount

if __name__=="__main__":
    for k in range(43,48):
        assert verify(k,M)<=667

    assert verify(84,18)<=667
