#!/usr/bin/env python3
"""gen5e2.py — SIMULATION mode: certificate widths + greedy subdivision for
‖etaEuler s 50‖ ≥ 1/100 on the disk-circle upper arc.

Component of etaEuler s 50 (binomial collapsed form, K=50):
  Re = Σ_j (-1)^j c_j e^{-σL} cos(τL),  Im = Σ_j (-1)^{j+1} c_j e^{-σL} sin(τL),
  L = log(j+1), c_j = Σ_{k=j}^{49} C(k,j) 2^{-(k+1)},  τ = τ(σ) = 707/100+√(R²-(σ-1/2)²).

Per-subinterval certificate width (mirrors the planned Lean proof):
  trig: angle addition around rational center c (per region+j):
        cos x = Ccos·cos y − Csin·sin y, y = x−c, |y| ≤ M;
        cos y ∈ [1−M²/2−M⁴·5/96, 1]  (Real.cos_bound)
        sin y ∈ [−M−M⁵/100, M+M⁵/100] (Real.sin_bound)
        Ccos/Csin certified to ±eps (range-reduced exp_bound partial sums).
  exp:  q = σL ∈ [qlo,qhi], qmid, h; P = Σ_{m≤12}(−qmid/4)^m/m!, Rb = (qmid/4)^12·13/(12!·12);
        e^{-q} ∈ [(P−Rb)⁴(1−h), (P+Rb)⁴/(1−h)]   (Real.exp_bound at −qmid/4, 4th power).

NO RH CLAIM: numerical certificate machinery for the local program only.
"""
from mpmath import (mp, mpf, sqrt as msqrt, log as mlog, sin as msin, cos as mcos,
                    exp as mexp, floor as mfloor, ceil as mceil)
import math, sys, itertools

mp.dps = 60
K = 50
THR = mpf(1)/100       # 0.01 component threshold (separation RHS ≤ 0.0084)
SAFETY = mpf(1)/2000   # 0.0005 margin (covers 40-digit outward rounding only)
EPS_C = mpf(3)/10**9   # center-eval error allowance
C_IM = mpf(707) / 100
R_mp = (msqrt(502349) + 1) / 100
R2_mp = R_mp ** 2
LZ = 12                 # exp_bound partial-sum length

def c_j(j):
    from fractions import Fraction as F
    return sum((F(math.comb(k, j), 2 ** (k + 1)) for k in range(j, K)), F(0))

CJ = [mpf(c_j(j).numerator) / mpf(c_j(j).denominator) for j in range(K)]

# ---------------------------------------------------------------- log bounds (mirror of Lean layer)
from fractions import Fraction as F

def smooth_m0(p):
    best = None
    for a in range(7):
        for b in range(5):
            for c in range(4):
                for d in range(3):
                    m = 2**a * 3**b * 5**c * 7**d
                    if m < 2 or m > 60 or m == p:
                        continue
                    err = abs(F(p - m, m))
                    if err <= F(1, 3) and (best is None or err < best[0]):
                        best = (err, m)
    return best[1]

def factorize(m):
    fac = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        e = 0
        while m % p == 0:
            m //= p; e += 1
        if e:
            fac[p] = e
    assert m == 1
    return fac

def log_bounds():
    lb = {}
    lb[2] = (F(287209, 414355) - F(1, 10**10), F(287209, 414355) + F(1, 10**10))
    lb[3] = (F(109861228867, 10**11) - F(1, 10**10), F(109861228867, 10**11) + F(1, 10**10))
    lb[5] = (F(160943791243, 10**11) - F(1, 10**10), F(160943791243, 10**11) + F(1, 10**10))
    for p in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        m0 = smooth_m0(p)
        xp = F(m0 - p, m0)
        ax = abs(xp)
        n = 1
        while ax ** (n + 1) / (1 - ax) > F(1, 10**11):
            n += 1
        S = sum((xp ** (i + 1) / (i + 1) for i in range(n)), F(0))
        Rb = ax ** (n + 1) / (1 - ax)
        fac = factorize(m0)
        lo0 = sum(e * lb[q][0] for q, e in fac.items())
        hi0 = sum(e * lb[q][1] for q, e in fac.items())
        lb[p] = (lo0 - S - Rb, hi0 - S + Rb)
    for m in range(4, 52):
        if m in lb:
            continue
        fac = factorize(m)
        lb[m] = (sum(e * lb[q][0] for q, e in fac.items()),
                 sum(e * lb[q][1] for q, e in fac.items()))
    return lb

LB = log_bounds()
LBmp = {m: (mpf(v[0].numerator) / mpf(v[0].denominator),
            mpf(v[1].numerator) / mpf(v[1].denominator)) for m, v in LB.items()}
for m in range(2, 52):
    lo, hi = LBmp[m]
    assert lo - mpf(1)/10**9 <= mlog(m) <= hi + mpf(1)/10**9, m

# ---------------------------------------------------------------- geometry
def tau_mp(sigma):
    d = sigma - mpf(1) / 2
    v = R2_mp - d * d
    assert v > 0, v
    return C_IM + msqrt(v)

def outward(x, up, digits=40):
    """rational mpf bound: floor (down) or ceil (up) at `digits` decimal places."""
    scale = mpf(10) ** digits
    y = x * scale
    return (mfloor(y) if not up else mceil(y)) / scale

def tau_interval(sa, sb):
    """[τlo, τhi] ⊇ τ([sa,sb]), outward at 40 digits."""
    pts = [sa, sb]
    if sa <= mpf(1)/2 <= sb:
        pts.append(mpf(1)/2)
    vals = [tau_mp(p) for p in pts]
    return outward(min(vals), False), outward(max(vals), True)

# ---------------------------------------------------------------- true components
def comp_true(sigma, comp):
    t = tau_mp(sigma)
    tot = mpf(0)
    for j in range(K):
        L = mlog(j + 1)
        e = mexp(-sigma * L)
        if j == 0:
            if comp == 're':
                tot += CJ[0]
            continue
        if comp == 're':
            tot += (-1)**j * CJ[j] * e * mcos(t * L)
        else:
            tot += (-1)**(j+1) * CJ[j] * e * msin(t * L)
    return tot

# ---------------------------------------------------------------- center values (per region+j)
def center_values(region_lo, region_hi):
    """Ccos[j], Csin[j] at c_j = τ(region mid)·L̄_j (exact mpmath stand-in for the
    Lean-certified rational center values; the Lean layer adds EPS_C)."""
    t0 = tau_mp((mpf(region_lo) + mpf(region_hi)) / 2)
    cc, cs = {}, {}
    for j in range(1, K):
        llo, lhi = LBmp[j + 1]
        Lbar = (llo + lhi) / 2
        c = t0 * Lbar
        cc[j] = mcos(c)
        cs[j] = msin(c)
    return cc, cs

# ---------------------------------------------------------------- per-subinterval certified width
def sub_cert(sa, sb, comp, cc, cs):
    """certified [lo,hi] for the component over σ∈[sa,sb]; mpmath, outward-ish."""
    sa = mpf(sa); sb = mpf(sb)
    tlo, thi = tau_interval(sa, sb)
    lo = mpf(0); hi = mpf(0)
    for j in range(K):
        if j == 0:
            if comp == 're':
                lo += CJ[0]; hi += CJ[0]
            continue
        llo, lhi = LBmp[j + 1]
        cj = CJ[j]
        xlo, xhi = tlo * llo, thi * lhi           # τ·L range
        qlo, qhi = sa * llo, sb * lhi             # σ·L range
        qmid = (qlo + qhi) / 2
        h = (qhi - qlo) / 2
        assert h < mpf(1)/5
        # exp: e^{-q} ∈ [(P−Rb)^4 (1−h), (P+Rb)^4/(1−h)]
        z = -qmid / 4
        P = sum((z**m / mpf(math.factorial(m)) for m in range(LZ + 1)), mpf(0))
        Rb = abs(z)**LZ * (mpf(LZ + 1) / (mpf(math.factorial(LZ)) * LZ))
        elo = (P - Rb)**4 * (1 - h)
        ehi = (P + Rb)**4 / (1 - h)
        # trig: y = x − c, M = max|y|
        Ccos, Csin = cc[j], cs[j]
        cval = CENTER_C[j]
        ylo, yhi = xlo - cval, xhi - cval
        M = max(abs(ylo), abs(yhi))
        assert M < mpf(1)/4
        # cos y ∈ [1 − mhi²/2 − mhi⁴·5/96, 1 − mlo²/2 + mlo⁴·5/96]  (cos_bound + parity)
        mhi = M
        mlo = mpf(0) if ylo <= 0 <= yhi else min(abs(ylo), abs(yhi))
        cy_lo = 1 - mhi**2 / 2 - mhi**4 * mpf(5)/96
        cy_hi = 1 - mlo**2 / 2 + mlo**4 * mpf(5)/96
        # sin y ∈ [ylo−ylo³/6−|ylo|⁵/100, yhi−yhi³/6+|yhi|⁵/100]  (sin_bound + monotone)
        sy_lo = ylo - ylo**3 / 6 - abs(ylo)**5 / 100
        sy_hi = yhi - yhi**3 / 6 + abs(yhi)**5 / 100
        a1, a2 = Ccos - EPS_C, Ccos + EPS_C
        b1, b2 = Csin - EPS_C, Csin + EPS_C
        def pminmax(p1, p2, q1, q2):
            v = [p1*q1, p1*q2, p2*q1, p2*q2]
            return min(v), max(v)
        A1, A2 = pminmax(a1, a2, cy_lo, cy_hi)     # cosc·cos y
        B1, B2 = pminmax(b1, b2, sy_lo, sy_hi)     # sinc·sin y
        cx_lo, cx_hi = A1 - B2, A2 - B1            # cos x = A − B
        # sin x = sinc·cos y + cosc·sin y (8 corners: r*q + p*s)
        v = [r*q + p*s for p in (a1, a2) for q in (cy_lo, cy_hi)
             for r in (b1, b2) for s in (sy_lo, sy_hi)]
        sx_lo, sx_hi = min(v), max(v)
        t1, t2 = (cx_lo, cx_hi) if comp == 're' else (sx_lo, sx_hi)
        # term = sign·cj·e·trig, e > 0
        prods = [elo*t1, elo*t2, ehi*t1, ehi*t2]
        p_lo, p_hi = min(prods)*cj, max(prods)*cj
        sign = (-1)**j if comp == 're' else (-1)**(j+1)
        if sign < 0:
            p_lo, p_hi = -p_hi, -p_lo
        lo += p_lo; hi += p_hi
    return lo, hi

CENTER_C = {}  # j -> center value (mpf), filled by simulate()

def make_centers(region_lo, region_hi):
    t0 = tau_mp((mpf(region_lo) + mpf(region_hi)) / 2)
    cc, cs, cvals = {}, {}, {}
    for j in range(1, K):
        llo, lhi = LBmp[j + 1]
        Lbar = (llo + lhi) / 2
        c = t0 * Lbar
        cvals[j] = c
        cc[j] = mcos(c)
        cs[j] = msin(c)
    return cc, cs, cvals

# ---------------------------------------------------------------- unified greedy (global centers)
def global_centers():
    """One center per j for the whole cover: c_j = τ(1/2)·L̄_j."""
    t0 = tau_mp(mpf(1) / 2)
    cc, cs, cvals = {}, {}, {}
    for j in range(1, K):
        llo, lhi = LBmp[j + 1]
        Lbar = (llo + lhi) / 2
        c = t0 * Lbar
        cvals[j] = c
        cc[j] = mcos(c)
        cs[j] = msin(c)
    return cc, cs, cvals

def piece_status(sa, sb, cc, cs):
    """(best_role, clearance, lo_re, hi_re, lo_im, hi_im) for one σ-piece.
    best_role ∈ {'re-','im+','re+'} or None if no component clears."""
    lo_re, hi_re = sub_cert(sa, sb, 're', cc, cs)
    lo_im, hi_im = sub_cert(sa, sb, 'im', cc, cs)
    cands = []
    if hi_re <= -(THR + SAFETY):
        cands.append(('re-', -(THR + SAFETY) - hi_re))
    if lo_im >= THR + SAFETY:
        cands.append(('im+', lo_im - (THR + SAFETY)))
    if lo_re >= THR + SAFETY:
        cands.append(('re+', lo_re - (THR + SAFETY)))
    if not cands:
        return None, mpf(-1), lo_re, hi_re, lo_im, hi_im
    best = max(cands, key=lambda t: t[1])
    return best[0], best[1], lo_re, hi_re, lo_im, hi_im

def unified_greedy(n_init=16, max_pieces=800):
    cc, cs, cvals = global_centers()
    CENTER_C.update(cvals)
    pieces = [(mpf(i) / n_init, mpf(i + 1) / n_init) for i in range(n_init)]
    cache = {}
    def status(p):
        if p not in cache:
            cache[p] = piece_status(p[0], p[1], cc, cs)
        return cache[p]
    for p in pieces:
        status(p)
    it = 0
    while it < max_pieces:
        it += 1
        bad = [p for p in pieces if status(p)[0] is None]
        if not bad:
            return pieces, cache, cc, cs, True
        p = max(bad, key=lambda p: p[1] - p[0])
        m = (p[0] + p[1]) / 2
        i = pieces.index(p)
        pieces[i:i + 1] = [(p[0], m), (m, p[1])]
        status((p[0], m)); status((m, p[1]))
    return pieces, cache, cc, cs, False

def report_unified():
    pieces, cache, cc, cs, ok = unified_greedy()
    roles = {}
    for p in pieces:
        role = cache[p][0]
        roles[role] = roles.get(role, 0) + 1
    min_clr = min(cache[p][1] for p in pieces if cache[p][0] is not None)
    widths = [float(p[1] - p[0]) for p in pieces]
    print(f"unified greedy: ok={ok} N={len(pieces)} roles={roles} min_clearance={float(min_clr):.6f}")
    print(f"  piece width: min={min(widths):.6f} max={max(widths):.6f}")
    worst = mpf(0)
    for p in pieces:
        role, clr, lo_re, hi_re, lo_im, hi_im = cache[p]
        mid = (p[0] + p[1]) / 2
        tre = comp_true(mid, 're'); tim = comp_true(mid, 'im')
        assert lo_re - mpf(1)/10**25 <= tre <= hi_re + mpf(1)/10**25, (p, 're', float(lo_re), float(tre), float(hi_re))
        assert lo_im - mpf(1)/10**25 <= tim <= hi_im + mpf(1)/10**25, (p, 'im', float(lo_im), float(tim), float(hi_im))
        worst = max(worst, hi_im - lo_im, hi_re - lo_re)
    print(f"  containment OK; max certified width = {float(worst):.6f}")
    return pieces, cache, ok

def region_ok(sa, sb, role, cc, cs):
    comp = 're' if role in ('re+', 're-') else 'im'
    lo, hi = sub_cert(sa, sb, comp, cc, cs)
    true = comp_true((mpf(sa) + mpf(sb)) / 2, comp)
    # containment sanity
    assert lo - mpf(1)/30 <= true <= hi + mpf(1)/30, (sa, sb, float(lo), float(true), float(hi))
    if role in ('im', 're+'):
        ok = lo >= THR + SAFETY
        clearance = lo - (THR + SAFETY)
    else:
        ok = hi <= -(THR + SAFETY)
        clearance = -(THR + SAFETY) - hi
    return ok, clearance, float(lo), float(hi)

def greedy(a, b, comp, sa, sb, cc, cs, max_n=400):
    """greedy midpoint subdivision of [sa,sb] until every piece clears."""
    parts = [(mpf(sa), mpf(sb))]
    worst = None
    for _ in range(max_n):
        results = [region_ok(p, q, comp, cc, cs) for p, q in parts]
        fails = [i for i, (ok, _, _, _) in enumerate(results) if not ok]
        if not fails:
            return parts, results, True
        # split the failing piece with worst clearance (most negative)
        i = min(fails, key=lambda i: results[i][1])
        p, q = parts[i]
        m = (p + q) / 2
        parts[i:i+1] = [(p, m), (m, q)]
    return parts, None, False

def report(a, b, comp, sa, sb):
    cc, cs, cvals = make_centers(a, b)
    CENTER_C.update(cvals)
    parts, results, ok = greedy(a, b, comp, sa, sb, cc, cs)
    n = len(parts)
    clr = min(r[1] for r in results) if results else None
    print(f"  region [{sa},{sb}] comp={comp}: N={n} ok={ok} min_clearance={clr}")
    return n, ok, clr

if __name__ == '__main__':
    print(f"R ≈ {mp.nstr(R_mp, 12)}  τ(0) ≈ {mp.nstr(tau_mp(mpf(0)), 12)}"
          f"  τ(1/2) ≈ {mp.nstr(tau_mp(mpf(1)/2), 12)}  τ(1) ≈ {mp.nstr(tau_mp(mpf(1)), 12)}")
    print("component profile:")
    for s in range(0, 101, 5):
        sm = mpf(s) / 100
        print(f"  σ={s/100:5.2f}  re={mp.nstr(comp_true(sm, 're'), 7):>10}  im={mp.nstr(comp_true(sm, 'im'), 7):>10}")
    if len(sys.argv) > 1 and sys.argv[1] == 'sub':
        # single-subinterval width probe
        a, b = mpf(44)/100, mpf(46)/100
        cc, cs, cvals = make_centers(mpf(0), mpf(46)/100)
        CENTER_C.update(cvals)
        lo, hi = sub_cert(mpf(44)/100, mpf(45)/100, 'im', cc, cs)
        true = comp_true(mpf(445)/1000, 'im')
        print(f"probe im [0.44,0.45]: cert=[{mp.nstr(lo,8)},{mp.nstr(hi,8)}] true={mp.nstr(true,8)} width={mp.nstr(hi-lo,8)}")
    if len(sys.argv) > 1 and sys.argv[1] == 'unified':
        report_unified()
