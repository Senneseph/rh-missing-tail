from mpmath import mp, mpf, sqrt, sin, cos, exp, log
from math import comb
from fractions import Fraction
mp.dps = 60

cj_fr = []
for j in range(50):
    fr = sum(Fraction(comb(k, j), 2**(k+1)) for k in range(j, 50))
    cj_fr.append(fr)
cj = [mpf(fr.numerator) / mpf(fr.denominator) for fr in cj_fr]
L = [log(j + 1) for j in range(50)]

def S(m, sig):
    sig = mpf(sig)
    return sum(cj[j] * L[j]**m * exp(-sig * L[j]) for j in range(50))

R = (sqrt(502349) + 1) / 100
eta = mpf(3) / 100
Cim = mpf(707) / 100

def tau_in(sig):
    return Cim + sqrt((R - eta)**2 - (mpf(sig) - mpf(1)/2)**2)
def tau_out(sig):
    return Cim + sqrt(R**2 - (mpf(sig) - mpf(1)/2)**2)

def im(sig, t):
    sig = mpf(sig); t = mpf(t)
    return sum(((-1)**(j+1)) * cj[j] * exp(-sig * L[j]) * sin(t * L[j]) for j in range(50))

def dt_im(sig, t):  # simDerivSum = d/dt im
    sig = mpf(sig); t = mpf(t)
    return sum(((-1)**(j+1)) * cj[j] * L[j] * exp(-sig * L[j]) * cos(t * L[j]) for j in range(50))

def dt_re(sig, t):  # sreDerivSum = d/dt re
    sig = mpf(sig); t = mpf(t)
    return sum(((-1)**(j+1)) * cj[j] * L[j] * exp(-sig * L[j]) * sin(t * L[j]) for j in range(50))

print("S_0(0.5) =", mp.nstr(S(0, "0.5"), 8), " S_1 =", mp.nstr(S(1, "0.5"), 6),
      " S_2 =", mp.nstr(S(2, "0.5"), 6), " S_3 =", mp.nstr(S(3, "0.5"), 6))
print()
print("im_edge(sigma) = im(sigma, tau_in(sigma)):")
for sig in ["0.05","0.15","0.25","0.35","0.40","0.45","0.48","0.50","0.505","0.51","0.515","0.52","0.53","0.535","0.54","0.55"]:
    print("  sigma=%-6s im_edge=%s" % (sig, mp.nstr(im(sig, tau_in(sig)), 6)))
print()
print("dt_im at band center vs termwise width S_2*0.03:")
for sig in ["0.05","0.25","0.45","0.50","0.505","0.51","0.52"]:
    tc = (tau_in(sig) + tau_out(sig)) / 2
    print("  sigma=%-6s dt_im=%s  width=%s" % (sig, mp.nstr(dt_im(sig, tc), 6), mp.nstr(S(2,sig)*mpf('0.03'),6)))
print()
print("re_edge(sigma)=re(sigma,tau_in), re_arc=re(sigma,tau_out), dt_re:")
for sig in ["0.45","0.50","0.505","0.51","0.52","0.535","0.55","0.60","0.80","1.0"]:
    print("  sigma=%-5s re_edge=%s re_arc=%s dt_re=%s" % (sig,
        mp.nstr(im(sig, tau_in(sig))*0 + sum(((-1)**j)*cj[j]*exp(-mpf(sig)*L[j])*cos(tau_in(sig)*L[j]) for j in range(50)), 6),
        mp.nstr(sum(((-1)**j)*cj[j]*exp(-mpf(sig)*L[j])*cos(tau_out(sig)*L[j]) for j in range(50)), 6),
        mp.nstr(dt_re(sig, (tau_in(sig)+tau_out(sig))/2), 6)))
