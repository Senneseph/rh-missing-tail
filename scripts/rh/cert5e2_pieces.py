#!/usr/bin/env python3
"""cert5e2_pieces.py — AUTHORITATIVE exact-rational per-piece certificate simulator
for increment 5e part 2 (the 39x49 per-piece/per-term layer).

Every emitted certificate constant is an exact Fraction.  The Lean modules
generated from this file only replay norm_num/linarith/nlinarith over these
exact rationals; nothing is proved by float arithmetic.  NO RH CLAIM.

Final Lean formulas (mirrored exactly by `term_data`):
  centers   : chat_j = k/113 (nearest 1/113-grid point to tau(1/2)*Lbar_j);
              Ccos_j, Csin_j, EC_j from cert5e2_centers.center_data (exact).
              cos(chat_j) in [Ccos_j-EC_j, Ccos_j+EC_j], same for sin.
  logs      : log m in [llo_m, lhi_m] from cert5e2_gen.LB (exact Fractions).
  tau       : t in [tlo, thi], 40-digit outward rational bracket of tau([sa,sb]).
  angle     : x = t*L in [xlo, xhi] = [tlo*llo, thi*lhi]; y = x - chat_j;
              M = max(|ylo|,|yhi|) < 1/4;  mlo = 0 if ylo<=0<=yhi else min(|ylo|,|yhi|).
              cos y in [1 - M^2/2 - 5M^4/96, 1 - mlo^2/2 + 5*mlo^4/96]   (cos_bound)
              sin y in [ylo - ylo^3/6 - M^5/100, yhi - yhi^3/6 + M^5/100] (sin_bound,
              M-symmetric remainder: the Lean proof uses |y|<=M plus monotonicity of
              y - y^3/6 on [-1/4,1/4], which is strictly easier than the endpoint form).
              cos x = Ccos*cos y - Csin*sin y, sin x = Csin*cos y + Ccos*sin y,
              corners over [Ccos+-EC] x [Csin+-EC] x cos-y x sin-y intervals.
  exp       : q = sigma*L in [qlo, qhi] = [sa*llo, sb*lhi]; qmid = (qlo+qhi)/2;
              h = (qhi-qlo)/2 < 1/5;  z = -qmid/4;  zr = round(z*10^4)/10^4;
              d = z - zr (|d| <= 1/(2*10^4));  Zf = 1/(1-4|d|) >= exp(4|d|);
              P = sum_{m<=12} zr^m/m!;  Rb = |zr|^13 * 14/(13!*13);
              exp(zr) in [P-Rb, P+Rb]   (Real.exp_bound at n=13, range 13 = m<=12);
              -q = 4*zr + 4*d + (qmid - q),  |qmid - q| <= h;
              e^{-q} >= (P-Rb)^4 * (1/Zf) * (1-h) =: elo
              e^{-q} <= (P+Rb)^4 * Zf * (1/(1-h)) =: ehi
              (factors: exp(4d) in [1/Zf, Zf] via exp_le_one_div;
               exp(qmid-q) in [1-h, 1/(1-h)] via add_one_le_exp + exp_le_one_div).
  term      : sgn_j * CJ_j * e * trig,  sgn = (-1)^j (re) / (-1)^(j+1) (im);
              corners of e-interval x trig-interval, scaled by CJ_j > 0, sign-flipped.
  piece     : sum over j of term intervals; role from which component clears
              THR + SAFETY (re-: hi <= -T, re+/im+: lo >= +T).

Greedy cover runs on the integer 10^6 grid (sigma = ai/10^6), 16 seed pieces,
bisect the widest uncertified piece.  NO RH CLAIM: numerical certificate
machinery for the local program only.
"""
import sys, os, math, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from mpmath import mp, mpf, floor as mfloor, sin as msin, cos as mcos, exp as mexp, log as mlog

import cert5e2_gen as G
from cert5e2_gen import K, THR, SAFETY, tau_mp, LB, LBmp
from cert5e2_centers import center_data

mp.dps = 60
DEN = 10 ** 6          # sigma grid: sigma = ai/DEN
ZGRID = 10 ** 4        # exp evaluation point grid: zr = kz/ZGRID
TDIG = 40              # tau bracket digits (outward)
TB_SLACK = F(1, 10 ** 15)  # exact outward slack on the tau bracket

THRf = F(THR.numerator, THR.denominator) if hasattr(THR, 'numerator') else None
# THR/SAFETY are mpf; convert exactly via decimal strings
THRf = F(1, 100)
SAFETYf = F(1, 2000)
TARG = THRf + SAFETYf   # 0.0105

# ---------------------------------------------------------------- exact CJ
def c_j_exact(j):
    return sum((F(math.comb(k, j), 2 ** (k + 1)) for k in range(j, K)), F(0))

CJ = [c_j_exact(j) for j in range(K)]
assert CJ[0] == F(2 ** 50 - 1, 2 ** 50)  # c_0 = sum_{k<50} 2^{-(k+1)} = 1 - 2^-50

# ---------------------------------------------------------------- centers (exact, from landed layer)
CD = {j: center_data(j) for j in range(1, K)}
CHAT = {j: CD[j]['chat'] for j in range(1, K)}
CCOS = {j: CD[j]['Ccos'] for j in range(1, K)}
CSIN = {j: CD[j]['Csin'] for j in range(1, K)}
EC = {j: CD[j]['EC'] for j in range(1, K)}
assert all(EC[j] <= F(6, 10 ** 6) for j in range(1, K))

# ---------------------------------------------------------------- tau bracket (exact Fractions)
def _frac_from_mpf_out(x, up):
    """exact rational floor/ceil of mpf x at TDIG decimal places"""
    scale = mpf(10) ** TDIG
    y = x * scale
    n = int(mfloor(y) if not up else -mfloor(-y))
    return F(n, 10 ** TDIG)

def tau_bracket(ai, bi):
    """[tlo, thi] exact outward bracket of tau([ai/DEN, bi/DEN]).

    Endpoint taus are evaluated at the *exact* rational endpoints (mpf,
    60-digit internal precision) and rounded outward at TDIG decimals,
    then widened by SLACK = 1e-15 so the bracket strictly contains the
    true tau range with a margin far above the internal error.  The
    Lean-side tau-membership lemas re-verify the consequence exactly
    (norm_num over Fractions), so soundness does not rest on this
    docstring story."""
    if (ai, bi) in _TB_CACHE:
        return _TB_CACHE[(ai, bi)]
    sa = F(ai, DEN); sb = F(bi, DEN)
    pts = [sa, sb]
    if sa <= F(1, 2) <= sb:
        pts.append(F(1, 2))
    vals = [tau_mp(mpf(p.numerator) / mpf(p.denominator)) for p in pts]
    tlo = _frac_from_mpf_out(min(vals), False) - TB_SLACK
    thi = _frac_from_mpf_out(max(vals), True) + TB_SLACK
    # sanity: true tau at piece midpoint inside bracket
    mid = (sa + sb) / 2
    tm = tau_mp(mpf(mid.numerator) / mpf(mid.denominator))
    assert tlo <= tm <= thi
    _TB_CACHE[(ai, bi)] = (tlo, thi)
    return tlo, thi

# ---------------------------------------------------------------- per-term exact data
_TD_CACHE = {}
_TB_CACHE = {}

def term_data(ai, bi, j):
    """all exact-rational certificate data for term j on piece [ai/DEN, bi/DEN].
    Returns dict with re/im term intervals and every intermediate constant."""
    key = (ai, bi, j)
    if key in _TD_CACHE:
        return _TD_CACHE[key]
    assert 1 <= j < K
    out = _term_data_raw(ai, bi, j)
    _TD_CACHE[key] = out
    return out

def _term_data_raw(ai, bi, j):
    sa = F(ai, DEN); sb = F(bi, DEN)
    tlo, thi = tau_bracket(ai, bi)
    llo, lhi = LB[j + 1]
    cj = CJ[j]
    xlo, xhi = tlo * llo, thi * lhi
    qlo, qhi = sa * llo, sb * lhi
    qmid = (qlo + qhi) / 2
    h = (qhi - qlo) / 2
    assert h < F(1, 5)
    z = -qmid / 4
    kz = math.floor(z * ZGRID + F(1, 2))
    zr = F(kz, ZGRID)
    d = z - zr
    ad = abs(d)
    assert ad <= F(1, 2 * ZGRID)
    Zf = 1 / (1 - 4 * ad)
    assert Zf > 1
    P = sum((zr ** m / F(math.factorial(m)) for m in range(13)), F(0))
    Rb = abs(zr) ** 13 * F(14, math.factorial(13) * 13)
    assert abs(zr) <= 1 and P - Rb > 0
    elo = (P - Rb) ** 4 * (1 - h) / Zf
    ehi = (P + Rb) ** 4 / (1 - h) * Zf
    chat = CHAT[j]
    ylo, yhi = xlo - chat, xhi - chat
    M = max(abs(ylo), abs(yhi))
    assert M < F(1, 4)
    mlo = F(0) if ylo <= 0 <= yhi else min(abs(ylo), abs(yhi))
    cy_lo = 1 - M ** 2 / 2 - 5 * M ** 4 / 96
    cy_hi = 1 - mlo ** 2 / 2 + 5 * mlo ** 4 / 96
    sy_lo = ylo - ylo ** 3 / 6 - M ** 5 / 100
    sy_hi = yhi - yhi ** 3 / 6 + M ** 5 / 100
    a1, a2 = CCOS[j] - EC[j], CCOS[j] + EC[j]
    b1, b2 = CSIN[j] - EC[j], CSIN[j] + EC[j]
    def pmm(p1, p2, q1, q2):
        v = [p1 * q1, p1 * q2, p2 * q1, p2 * q2]
        return min(v), max(v)
    A1, A2 = pmm(a1, a2, cy_lo, cy_hi)
    B1, B2 = pmm(b1, b2, sy_lo, sy_hi)
    cx_lo, cx_hi = A1 - B2, A2 - B1
    v = [r * q + p * s for p in (a1, a2) for q in (cy_lo, cy_hi)
         for r in (b1, b2) for s in (sy_lo, sy_hi)]
    sx_lo, sx_hi = min(v), max(v)
    out = dict(j=j, ai=ai, bi=bi, sa=sa, sb=sb, tlo=tlo, thi=thi, llo=llo, lhi=lhi,
               cj=cj, xlo=xlo, xhi=xhi, qlo=qlo, qhi=qhi, qmid=qmid, h=h, z=z, zr=zr,
               d=d, ad=ad, Zf=Zf, P=P, Rb=Rb, elo=elo, ehi=ehi, chat=chat,
               ylo=ylo, yhi=yhi, M=M, mlo=mlo, cy_lo=cy_lo, cy_hi=cy_hi,
               sy_lo=sy_lo, sy_hi=sy_hi, a1=a1, a2=a2, b1=b1, b2=b2,
               A1=A1, A2=A2, B1=B1, B2=B2, cx_lo=cx_lo, cx_hi=cx_hi,
               sx_lo=sx_lo, sx_hi=sx_hi)
    for comp in ('re', 'im'):
        t1, t2 = (cx_lo, cx_hi) if comp == 're' else (sx_lo, sx_hi)
        prods = [elo * t1, elo * t2, ehi * t1, ehi * t2]
        plo, phi = min(prods) * cj, max(prods) * cj
        sign = (-1) ** j if comp == 're' else (-1) ** (j + 1)
        if sign < 0:
            plo, phi = -phi, -plo
        out[comp] = (plo, phi)
        out[comp + '_t1'], out[comp + '_t2'] = t1, t2
        out[comp + '_sign'] = sign
    return out

def j0_term(comp):
    """j=0 term: re contributes exactly CJ[0]; im exactly 0 (sin 0 = 0)."""
    return (CJ[0], CJ[0]) if comp == 're' else (F(0), F(0))

# ---------------------------------------------------------------- piece certificate
def sub_cert_exact(ai, bi, comp):
    lo, hi = F(0), F(0)
    p0 = j0_term(comp)
    lo += p0[0]; hi += p0[1]
    for j in range(1, K):
        td = term_data(ai, bi, j)
        plo, phi = td[comp]
        lo += plo; hi += phi
    return lo, hi

def piece_status_exact(ai, bi):
    lo_re, hi_re = sub_cert_exact(ai, bi, 're')
    lo_im, hi_im = sub_cert_exact(ai, bi, 'im')
    cands = []
    if hi_re <= -TARG:
        cands.append(('re-', -TARG - hi_re))
    if lo_im >= TARG:
        cands.append(('im+', lo_im - TARG))
    if lo_re >= TARG:
        cands.append(('re+', lo_re - TARG))
    if not cands:
        return None, F(-1), lo_re, hi_re, lo_im, hi_im
    best = max(cands, key=lambda t: t[1])
    return best[0], best[1], lo_re, hi_re, lo_im, hi_im

# ---------------------------------------------------------------- greedy on the integer grid
def unified_greedy(n_init=16, max_pieces=800):
    pieces = [(i * DEN // n_init, (i + 1) * DEN // n_init) for i in range(n_init)]
    assert pieces[-1][1] == DEN
    cache = {}
    def status(p):
        if p not in cache:
            cache[p] = piece_status_exact(*p)
        return cache[p]
    for p in pieces:
        status(p)
    it = 0
    while it < max_pieces:
        it += 1
        bad = [p for p in pieces if status(p)[0] is None]
        if not bad:
            return pieces, cache, True
        p = max(bad, key=lambda p: p[1] - p[0])
        m = (p[0] + p[1]) // 2
        i = pieces.index(p)
        pieces[i:i + 1] = [(p[0], m), (m, p[1])]
        status((p[0], m)); status((m, p[1]))
    return pieces, cache, False

# ---------------------------------------------------------------- true components (containment check)
def comp_true(ai, bi, comp):
    """true component value at the piece midpoint (mpmath, containment sanity only)."""
    sigma = mpf(ai + bi) / (2 * DEN)
    t = tau_mp(sigma)
    tot = mpf(0)
    for j in range(K):
        L = mlog(j + 1)
        e = mexp(-sigma * L)
        if j == 0:
            if comp == 're':
                tot += mpf(CJ[0].numerator) / mpf(CJ[0].denominator)
            continue
        cj = mpf(CJ[j].numerator) / mpf(CJ[j].denominator)
        if comp == 're':
            tot += (-1) ** j * cj * e * mcos(t * L)
        else:
            tot += (-1) ** (j + 1) * cj * e * msin(t * L)
    return tot

# ---------------------------------------------------------------- report
def report():
    pieces, cache, ok = unified_greedy()
    roles = {}
    for p in pieces:
        r = cache[p][0]
        roles[r] = roles.get(r, 0) + 1
    min_clr = min(cache[p][1] for p in pieces if cache[p][0] is not None)
    widths = [(p[1] - p[0]) / DEN for p in pieces]
    print(f"exact greedy: ok={ok} N={len(pieces)} roles={roles}")
    print(f"  min clearance = {float(min_clr):.6f}   width: min={min(widths):.6f} max={max(widths):.6f}")
    worst_w = F(0)
    for p in pieces:
        role, clr, lo_re, hi_re, lo_im, hi_im = cache[p]
        assert role is not None
        for comp, lo, hi in (('re', lo_re, hi_re), ('im', lo_im, hi_im)):
            true = comp_true(p[0], p[1], comp)
            assert mpf(lo.numerator) / mpf(lo.denominator) - mpf(1) / 10 ** 25 <= true \
                <= mpf(hi.numerator) / mpf(hi.denominator) + mpf(1) / 10 ** 25, \
                (p, comp, float(lo), float(true), float(hi))
        worst_w = max(worst_w, hi_im - lo_im, hi_re - lo_re)
        print(f"  piece [{p[0]},{p[1]}] role={role} clr={float(clr):.6f} "
              f"width={float(hi_re - lo_re):.4f}/{float(hi_im - lo_im):.4f}")
    print(f"  containment OK; max certified width = {float(worst_w):.6f}")
    return pieces, cache, ok

if __name__ == '__main__':
    report()