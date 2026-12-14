#!/usr/bin/env python3
"""cert5e4_imcells.py — exact-rational simulator for the J1-in band IM mechanism
(region-plan v2, mechanism 1).  NO RH CLAIM.

For a sigma-cell [sa,sb] (sigma = ai/DEN on the integer 10^6 grid) inside the
J1-in band {R-ETA <= |z-C| <= R} (upper half), with ETA = 3/100 and
C = 1/2 + 707/100 i, this certifies TWO exact-rational facts per cell:

  (D) derivative bound:  for all sigma in [sa,sb] and all t in the band
      t-range [TLO, THI] (TLO = min tau_in over the cell, THI = max tau_out
      over the cell — an over-approximation of the sigma-dependent band),
      the t-derivative of the imaginary part satisfies
        simDerivSum sigma t = sum_{j<50} (-1)^(j+1) c_j L_j e^{-sigma L_j}
                              cos(t L_j)  >=  dlo  > 0.
      (j = 0 contributes exactly 0 since L_0 = log 1 = 0.)

  (E) edge bound:  for all sigma in [sa,sb],
        im( sigma, tau_in(sigma) ) = sum_{j<50} (-1)^(j+1) c_j e^{-sigma L_j}
                              sin(tau_in(sigma) L_j)  >=  elo  > 0.

Together with the Lean one-sided MVT lemma `etaEuler_im_sub_ge` this gives
im(σ,t) >= im_edge(σ) + dlo*(t - tau_in(σ)) >= elo > 0 on the whole band
piece, hence ||etaEuler|| >= elo and (via the engine bound + ||1-2^{1-s}||<=3)
zeta != 0, ffun != 0.

Interval arithmetic mirrors cert5e2_pieces.term_data exactly:
  * logs      L_j in [llo,lhi]  (cert5e2_gen.LB, exact Fractions)
  * centers   chat_j, Ccos_j, Csin_j, EC_j from the landed center layer;
              the band angle offset from the circle center is <= 0.03*L_j
              < 1/4, so the SAME centers are reused (asserted below).
  * exp       e^{-q}, q = sigma*L_j, via the 4th-power exp_bound replay
              (identical to cert5e2_pieces).
  * trig      cos/sin of x = t*L_j via the chat-centered cos_bound/sin_bound.
  * term      sign * c_j * (L bracket) * (exp bracket) * (trig bracket),
              corners taken outward; the derivative term carries an extra
              L_j prefactor (bracketed independently — sound, wide enough).

Every emitted constant is an exact Fraction; the generated Lean modules will
only replay norm_num/linarith/nlinarith over these rationals.  Nothing here
is proved by float arithmetic.
"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from mpmath import mp, mpf, sqrt as msqrt, floor as mfloor

import cert5e2_gen as G
from cert5e2_gen import K, C_IM, R_mp, LB
import cert5e2_pieces as P

mp.dps = 60
DEN = P.DEN               # 10^6 sigma grid
ZGRID = P.ZGRID           # 10^4 exp evaluation grid
ETA = F(3, 100)           # band radial width
ETAmp = mpf(3) / 100
Rin_mp = R_mp - ETAmp     # inner radius R - ETA

CJ = P.CJ
CHAT = P.CHAT
CCOS = P.CCOS
CSIN = P.CSIN
EC = P.EC
assert len(CJ) == K

# exact rational R - ETA is not needed; tau_in uses mpf internally and is
# rounded outward to exact Fractions by tau_in_bracket.
Rin_frac_check = mpf(R_mp) - ETAmp


def tau_in_mp(sigma):
    """inner-arc tau: t = 707/100 + sqrt((R-ETA)^2 - (sigma-1/2)^2)."""
    val = Rin_mp ** 2 - (sigma - mpf(1) / 2) ** 2
    assert val > 0
    return C_IM + msqrt(val)


def _frac_from_mpf_out(x, up):
    scale = mpf(10) ** P.TDIG
    y = x * scale
    n = int(mfloor(y) if not up else -mfloor(-y))
    return F(n, 10 ** P.TDIG)


_TB_CACHE = {}


def _tau_range(radius_mp, ai, bi):
    """exact outward [lo,hi] bracket of radius-arc tau over sigma in [sa,sb]."""
    key = (id(radius_mp), ai, bi)
    if key in _TB_CACHE:
        return _TB_CACHE[key]
    sa = F(ai, DEN); sb = F(bi, DEN)
    pts = [sa, sb]
    if sa <= F(1, 2) <= sb:
        pts.append(F(1, 2))
    vals = [C_IM + msqrt(radius_mp ** 2 - (mpf(p.numerator) / mpf(p.denominator)
                                           - mpf(1) / 2) ** 2) for p in pts]
    lo = _frac_from_mpf_out(min(vals), False) - P.TB_SLACK
    hi = _frac_from_mpf_out(max(vals), True) + P.TB_SLACK
    mid = (sa + sb) / 2
    tm = C_IM + msqrt(radius_mp ** 2 - (mpf(mid.numerator) / mpf(mid.denominator)
                                        - mpf(1) / 2) ** 2)
    assert lo <= tm <= hi
    _TB_CACHE[key] = (lo, hi)
    return lo, hi


def tau_in_range(ai, bi):
    return _tau_range(Rin_mp, ai, bi)


def tau_out_range(ai, bi):
    return _tau_range(R_mp, ai, bi)


def band_t_range(ai, bi):
    """[TLO, THI]: over-approximation of the band t-range over the cell.
    TLO = min tau_in over cell, THI = max tau_out over cell."""
    ilo, ihi = tau_in_range(ai, bi)
    olo, ohi = tau_out_range(ai, bi)
    return ilo, ohi


# ---------------------------------------------------------------- exp bracket
def exp_interval(sa, sb, j):
    """exact (elo, ehi) for e^{-sigma*L_j}, sigma in [sa,sb] (mirrors cert5e2)."""
    llo, lhi = LB[j + 1]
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
    Pm = sum((zr ** m / F(math.factorial(m)) for m in range(13)), F(0))
    Rb = abs(zr) ** 13 * F(14, math.factorial(13) * 13)
    assert abs(zr) <= 1 and Pm - Rb > 0
    elo = (Pm - Rb) ** 4 * (1 - h) / Zf
    ehi = (Pm + Rb) ** 4 / (1 - h) * Zf
    return elo, ehi


# ---------------------------------------------------------------- trig bracket
def _pmm(p1, p2, q1, q2):
    v = [p1 * q1, p1 * q2, p2 * q1, p2 * q2]
    return min(v), max(v)


def trig_interval(xlo, xhi, j):
    """exact (cos_lo, cos_hi, sin_lo, sin_hi) for cos/sin of x in [xlo,xhi].
    Reuses the landed circle centers; asserts the band offset stays < 1/4."""
    chat = CHAT[j]
    ylo, yhi = xlo - chat, xhi - chat
    M = max(abs(ylo), abs(yhi))
    assert M < F(1, 4), (j, float(xlo), float(xhi), float(M))
    mlo = F(0) if ylo <= 0 <= yhi else min(abs(ylo), abs(yhi))
    cy_lo = 1 - M ** 2 / 2 - 5 * M ** 4 / 96
    cy_hi = 1 - mlo ** 2 / 2 + 5 * mlo ** 4 / 96
    sy_lo = ylo - ylo ** 3 / 6 - M ** 5 / 100
    sy_hi = yhi - yhi ** 3 / 6 + M ** 5 / 100
    a1, a2 = CCOS[j] - EC[j], CCOS[j] + EC[j]
    b1, b2 = CSIN[j] - EC[j], CSIN[j] + EC[j]
    A1, A2 = _pmm(a1, a2, cy_lo, cy_hi)
    B1, B2 = _pmm(b1, b2, sy_lo, sy_hi)
    cx_lo, cx_hi = A1 - B2, A2 - B1
    v = [r * q + p * s for p in (a1, a2) for q in (cy_lo, cy_hi)
         for r in (b1, b2) for s in (sy_lo, sy_hi)]
    sx_lo, sx_hi = min(v), max(v)
    return cx_lo, cx_hi, sx_lo, sx_hi


# ---------------------------------------------------------------- (D) derivative cell
def deriv_cell(ai, bi):
    """exact lower bound dlo with simDerivSum sigma t >= dlo on the band box."""
    sa = F(ai, DEN); sb = F(bi, DEN)
    TLO, THI = band_t_range(ai, bi)
    lo = F(0); hi = F(0)
    # j = 0 term is exactly 0 (L_0 = 0)
    for j in range(1, K):
        llo, lhi = LB[j + 1]
        elo, ehi = exp_interval(sa, sb, j)
        cx_lo, cx_hi, _sx_lo, _sx_hi = trig_interval(TLO * llo, THI * lhi, j)
        # term = (-1)^(j+1) * c_j * L * e^{-sigma L} * cos(t L)
        sign = (-1) ** (j + 1)
        cj = CJ[j]
        prods = [p * q * r for p in (llo, lhi) for q in (elo, ehi)
                 for r in (cx_lo, cx_hi)]
        plo, phi = min(prods) * cj, max(prods) * cj
        if sign < 0:
            plo, phi = -phi, -plo
        lo += plo; hi += phi
    return lo, hi, (sa, sb, TLO, THI)


# ---------------------------------------------------------------- (E) edge cell
def edge_cell(ai, bi):
    """exact lower bound elo_e with im(sigma, tau_in(sigma)) >= elo_e."""
    sa = F(ai, DEN); sb = F(bi, DEN)
    ilo, ihi = tau_in_range(ai, bi)   # tau_in over the cell
    lo = F(0); hi = F(0)
    for j in range(1, K):
        llo, lhi = LB[j + 1]
        elo, ehi = exp_interval(sa, sb, j)
        _cx_lo, _cx_hi, sx_lo, sx_hi = trig_interval(ilo * llo, ihi * lhi, j)
        # term = (-1)^(j+1) * c_j * e^{-sigma L} * sin(tau_in(sigma) L)
        sign = (-1) ** (j + 1)
        cj = CJ[j]
        prods = [q * r for q in (elo, ehi) for r in (sx_lo, sx_hi)]
        plo, phi = min(prods) * cj, max(prods) * cj
        if sign < 0:
            plo, phi = -phi, -plo
        lo += plo; hi += phi
    return lo, hi


# ---------------------------------------------------------------- true values (sanity)
def im_true(sigma_mp, t_mp):
    tot = mpf(0)
    for j in range(1, K):
        L = G.mlog(j + 1)
        e = G.mexp(-sigma_mp * L)
        cj = mpf(CJ[j].numerator) / mpf(CJ[j].denominator)
        tot += (-1) ** (j + 1) * cj * e * G.msin(t_mp * L)
    return tot


def deriv_true(sigma_mp, t_mp):
    tot = mpf(0)
    for j in range(1, K):
        L = G.mlog(j + 1)
        e = G.mexp(-sigma_mp * L)
        cj = mpf(CJ[j].numerator) / mpf(CJ[j].denominator)
        tot += (-1) ** (j + 1) * cj * L * e * G.mcos(t_mp * L)
    return tot


# ---------------------------------------------------------------- adaptive cover
def cell_ok(ai, bi):
    dlo, dhi, _ = deriv_cell(ai, bi)
    elo_e, ehi_e = edge_cell(ai, bi)
    return dlo > 0 and elo_e > 0, dlo, elo_e


def cover(lo_ai, hi_ai, max_pieces=3000):
    """adaptive bisection cover of [lo_ai, hi_ai] (integer grid)."""
    n_init = max(4, (hi_ai - lo_ai) // (DEN // 400))
    pieces = [(lo_ai + (hi_ai - lo_ai) * i // n_init,
               lo_ai + (hi_ai - lo_ai) * (i + 1) // n_init)
              for i in range(n_init)]
    pieces[-1] = (pieces[-1][0], hi_ai)
    cache = {}

    def status(p):
        if p not in cache:
            cache[p] = cell_ok(*p)
        return cache[p]

    for p in pieces:
        status(p)
    it = 0
    while it < max_pieces:
        it += 1
        bad = [p for p in pieces if not status(p)[0]]
        if not bad:
            return pieces, cache, True
        p = max(bad, key=lambda p: p[1] - p[0])
        m = (p[0] + p[1]) // 2
        i = pieces.index(p)
        pieces[i:i + 1] = [(p[0], m), (m, p[1])]
        status((p[0], m)); status((m, p[1]))
    return pieces, cache, False


def report(lo_frac, hi_frac):
    lo_ai = int(lo_frac * DEN); hi_ai = int(hi_frac * DEN)
    pieces, cache, ok = cover(lo_ai, hi_ai)
    widths = [(p[1] - p[0]) / DEN for p in pieces]
    min_d = min(cache[p][1] for p in pieces)
    min_e = min(cache[p][2] for p in pieces)
    print(f"im-cell cover [{float(lo_frac)},{float(hi_frac)}]: ok={ok} "
          f"N={len(pieces)}")
    print(f"  min derivative lower bound dlo = {float(min_d):.6f}")
    print(f"  min edge lower bound     elo   = {float(min_e):.6f}")
    print(f"  width: min={min(widths):.6f} max={max(widths):.6f}")
    # containment sanity on a few cells
    import random
    random.seed(7)
    for p in random.sample(pieces, min(8, len(pieces))):
        sa = F(p[0], DEN); sb = F(p[1], DEN)
        mid = (sa + sb) / 2
        sig_mp = mpf(mid.numerator) / mpf(mid.denominator)
        TLO, THI = band_t_range(*p)
        t_mp = mpf(TLO.numerator) / mpf(TLO.denominator)
        dt = deriv_true(sig_mp, t_mp)
        dlo = cache[p][1]
        ie = im_true(sig_mp, tau_in_mp(sig_mp))
        elo_e = cache[p][2]
        assert mpf(dlo.numerator) / mpf(dlo.denominator) - mpf(1) / 10 ** 20 <= dt, \
            (p, float(dlo), float(dt))
        assert mpf(elo_e.numerator) / mpf(elo_e.denominator) - mpf(1) / 10 ** 20 <= ie, \
            (p, float(elo_e), float(ie))
    print("  containment sanity OK")
    return pieces, cache, ok


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('--lo', type=float, default=0.45)
    ap.add_argument('--hi', type=float, default=0.52)
    a = ap.parse_args()
    report(F(a.lo).limit_denominator(10 ** 6), F(a.hi).limit_denominator(10 ** 6))
