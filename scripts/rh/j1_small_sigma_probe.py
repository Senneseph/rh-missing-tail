from mpmath import mp, mpf, sqrt, sin, cos, exp, log
from math import comb
from fractions import Fraction
mp.dps = 60
cj_fr = [sum(Fraction(comb(k,j), 2**(k+1)) for k in range(j,50)) for j in range(50)]
cj = [mpf(f.numerator)/mpf(f.denominator) for f in cj_fr]
L = [log(j+1) for j in range(50)]
R = (sqrt(502349)+1)/100
eta = mpf(3)/100
Cim = mpf(707)/100
def tau_in(s): return Cim + sqrt((R-eta)**2 - (mpf(s)-mpf(1)/2)**2)
def tau_out(s): return Cim + sqrt(R**2 - (mpf(s)-mpf(1)/2)**2)
def S(m,s):
    s=mpf(s); return sum(cj[j]*L[j]**m*exp(-s*L[j]) for j in range(50))
def re(s,t):
    s=mpf(s);t=mpf(t); return sum((-1)**j*cj[j]*exp(-s*L[j])*cos(t*L[j]) for j in range(50))
def im(s,t):
    s=mpf(s);t=mpf(t); return sum((-1)**(j+1)*cj[j]*exp(-s*L[j])*sin(t*L[j]) for j in range(50))
def dt_re(s,t):
    s=mpf(s);t=mpf(t); return sum((-1)**(j+1)*cj[j]*L[j]*exp(-s*L[j])*sin(t*L[j]) for j in range(50))
def dt_im(s,t):
    s=mpf(s);t=mpf(t); return sum((-1)**(j+1)*cj[j]*L[j]*exp(-s*L[j])*cos(t*L[j]) for j in range(50))
print("sigma  re_edge    re_arc     dt_re     im_edge    dt_im     S2*0.03")
for s in ["0.02","0.05","0.08","0.10","0.12","0.15","0.20","0.25","0.30","0.40","0.45","0.50"]:
    tc=(tau_in(s)+tau_out(s))/2
    print("%-6s %-10s %-10s %-9s %-10s %-9s %-9s" % (s,
        mp.nstr(re(s,tau_in(s)),6), mp.nstr(re(s,tau_out(s)),6),
        mp.nstr(dt_re(s,tc),6), mp.nstr(im(s,tau_in(s)),6),
        mp.nstr(dt_im(s,tc),6), mp.nstr(S(2,s)*mpf('0.03'),6)))
