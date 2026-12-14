#!/usr/bin/env python3
"""cert5e5_dercells.py — per-term certificate data layer for the J1-in band IM
mechanism (region-plan v3).  NO RH CLAIM.

Extends cert5e4_imcells with the PER-TERM bracket data that the Lean emitter
(written separately) will replay with norm_num/linarith over exact rationals.

For the derivative bound (D) each summand

    simDerivTerm j sigma t = (-1)^(j+1) c_j L_j e^{-sigma L_j} cos(t L_j)

is enclosed in [plo_j, phi_j] from the log / exp / cos sub-brackets, and for
the edge bound (E) each summand

    simTerm j sigma t = (-1)^(j+1) c_j e^{-sigma L_j} sin(t L_j)

is enclosed analogously from the log / exp / sin sub-brackets on the cell
tau_in range.  Summing plo_j over j = 1..49 reproduces EXACTLY the cell
derivative lower bound dlo (resp. edge lower bound elo) from cert5e4 — the
j = 0 term contributes 0 since L_0 = log 1 = 0.

Two API levels:
  * deriv_term_data / edge_term_data — the assembled product bracket plus the
    t-ranges (what validate_cell sums to the cell bound).
  * deriv_term_data_full / edge_term_data_full — EVERY intermediate constant
    (exp window zr/d/P/Rb/Zf/qmid/h, trig center chat/cy/sy/a1/a2/b1/b2, the
    cx/sx brackets) mirroring cert5e2_pieces._term_data_raw, so the Lean
    emitter can replay the full interval-arithmetic chain.

validate_full_cell checks the full data reproduces the simple brackets (hence
the cell bounds).  Nothing here is proved by float arithmetic.
"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F

import cert5e4_imcells as C4
from cert5e4_imcells import (K, CJ, LB, DEN, ZGRID, CHAT, CCOS, CSIN, EC,
                             _pmm, exp_interval, trig_interval,
                             tau_in_range, band_t_range, deriv_cell, edge_cell)


# ---------------------------------------------------------------- exp internals
def _exp_internals(sa, sb, j):
    """exp window for e^{-sigma L_j}, sigma in [sa,sb] — mirrors cert5e2."""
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
    P = sum((zr ** m / F(math.factorial(m)) for m in range(13)), F(0))
    Rb = abs(zr) ** 13 * F(14, math.factorial(13) * 13)
    assert abs(zr) <= 1 and P - Rb > 0
    elo = (P - Rb) ** 4 * (1 - h) / Zf
    ehi = (P + Rb) ** 4 / (1 - h) * Zf
    return dict(llo=llo, lhi=lhi, qlo=qlo, qhi=qhi, qmid=qmid, h=h, z=z, zr=zr,
                d=d, ad=ad, Zf=Zf, P=P, Rb=Rb, elo=elo, ehi=ehi)


# ---------------------------------------------------------------- trig internals
def _trig_internals(xlo, xhi, j):
    """cos/sin brackets of x in [xlo,xhi] around the landed center — cert5e2."""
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
    return dict(xlo=xlo, xhi=xhi, chat=chat, ylo=ylo, yhi=yhi, M=M, mlo=mlo,
                cy_lo=cy_lo, cy_hi=cy_hi, sy_lo=sy_lo, sy_hi=sy_hi,
                a1=a1, a2=a2, b1=b1, b2=b2, A1=A1, A2=A2, B1=B1, B2=B2,
                cx_lo=cx_lo, cx_hi=cx_hi, sx_lo=sx_lo, sx_hi=sx_hi)


# ---------------------------------------------------------------- simple brackets
def deriv_term_data(ai, bi, j):
    """Assembled product bracket for simDerivTerm j on the cell band box."""
    sa = F(ai, DEN); sb = F(bi, DEN)
    TLO, THI = band_t_range(ai, bi)
    llo, lhi = LB[j + 1]
    elo, ehi = exp_interval(sa, sb, j)
    cx_lo, cx_hi, _sx_lo, _sx_hi = trig_interval(TLO * llo, THI * lhi, j)
    sign = (-1) ** (j + 1)
    cj = CJ[j]
    prods = [p * q * r for p in (llo, lhi) for q in (elo, ehi)
             for r in (cx_lo, cx_hi)]
    plo, phi = min(prods) * cj, max(prods) * cj
    if sign < 0:
        plo, phi = -phi, -plo
    return {'sa': sa, 'sb': sb, 'TLO': TLO, 'THI': THI,
            'llo': llo, 'lhi': lhi, 'elo': elo, 'ehi': ehi,
            'cx_lo': cx_lo, 'cx_hi': cx_hi, 'cj': cj, 'sign': sign,
            'plo': plo, 'phi': phi}


def edge_term_data(ai, bi, j):
    """Assembled product bracket for simTerm j on the cell tau_in range."""
    sa = F(ai, DEN); sb = F(bi, DEN)
    ilo, ihi = tau_in_range(ai, bi)
    llo, lhi = LB[j + 1]
    elo, ehi = exp_interval(sa, sb, j)
    _cx_lo, _cx_hi, sx_lo, sx_hi = trig_interval(ilo * llo, ihi * lhi, j)
    sign = (-1) ** (j + 1)
    cj = CJ[j]
    prods = [q * r for q in (elo, ehi) for r in (sx_lo, sx_hi)]
    plo, phi = min(prods) * cj, max(prods) * cj
    if sign < 0:
        plo, phi = -phi, -plo
    return {'sa': sa, 'sb': sb, 'ilo': ilo, 'ihi': ihi,
            'llo': llo, 'lhi': lhi, 'elo': elo, 'ehi': ehi,
            'sx_lo': sx_lo, 'sx_hi': sx_hi, 'cj': cj, 'sign': sign,
            'plo': plo, 'phi': phi}


# ---------------------------------------------------------------- full data
def deriv_term_data_full(ai, bi, j):
    """ALL intermediate constants for the simDerivTerm replay (cos shape with
    an L_j prefactor).  'deriv' = (plo, phi) is the assembled bracket."""
    sa = F(ai, DEN); sb = F(bi, DEN)
    TLO, THI = band_t_range(ai, bi)
    ex = _exp_internals(sa, sb, j)
    tr = _trig_internals(TLO * ex['llo'], THI * ex['lhi'], j)
    cj = CJ[j]
    sign = (-1) ** (j + 1)
    prods = [p * q * r for p in (ex['llo'], ex['lhi'])
             for q in (ex['elo'], ex['ehi']) for r in (tr['cx_lo'], tr['cx_hi'])]
    plo, phi = min(prods) * cj, max(prods) * cj
    if sign < 0:
        plo, phi = -phi, -plo
    out = dict(j=j, ai=ai, bi=bi, sa=sa, sb=sb, TLO=TLO, THI=THI, cj=cj,
               sign=sign, deriv=(plo, phi))
    out.update(ex); out.update(tr)
    return out


def edge_term_data_full(ai, bi, j):
    """ALL intermediate constants for the simTerm edge replay (sin shape, no L
    prefactor) on the tau_in range.  'im' = (plo, phi) is the assembled bracket."""
    sa = F(ai, DEN); sb = F(bi, DEN)
    ilo, ihi = tau_in_range(ai, bi)
    ex = _exp_internals(sa, sb, j)
    tr = _trig_internals(ilo * ex['llo'], ihi * ex['lhi'], j)
    cj = CJ[j]
    sign = (-1) ** (j + 1)
    prods = [q * r for q in (ex['elo'], ex['ehi']) for r in (tr['sx_lo'], tr['sx_hi'])]
    plo, phi = min(prods) * cj, max(prods) * cj
    if sign < 0:
        plo, phi = -phi, -plo
    out = dict(j=j, ai=ai, bi=bi, sa=sa, sb=sb, ilo=ilo, ihi=ihi, cj=cj,
               sign=sign, im=(plo, phi))
    out.update(ex); out.update(tr)
    return out


# ---------------------------------------------------------------- validation
def validate_cell(ai, bi):
    """Sum the simple per-term brackets; must reproduce the cert5e4 bounds."""
    dlo, dhi, _ = deriv_cell(ai, bi)
    dlo_sum = sum((deriv_term_data(ai, bi, j)['plo'] for j in range(1, K)), F(0))
    dhi_sum = sum((deriv_term_data(ai, bi, j)['phi'] for j in range(1, K)), F(0))
    assert dlo_sum == dlo, (float(dlo_sum), float(dlo))
    assert dhi_sum == dhi, (float(dhi_sum), float(dhi))
    elo_e, _ehi_e = edge_cell(ai, bi)
    elo_sum = sum((edge_term_data(ai, bi, j)['plo'] for j in range(1, K)), F(0))
    assert elo_sum == elo_e, (float(elo_sum), float(elo_e))
    return dlo, elo_e


def validate_full_cell(ai, bi):
    """The full-internals data must reproduce the simple brackets termwise."""
    for j in range(1, K):
        fd = deriv_term_data_full(ai, bi, j)
        sd = deriv_term_data(ai, bi, j)
        assert fd['deriv'][0] == sd['plo'] and fd['deriv'][1] == sd['phi'], j
        fe = edge_term_data_full(ai, bi, j)
        se = edge_term_data(ai, bi, j)
        assert fe['im'][0] == se['plo'] and fe['im'][1] == se['phi'], j
    return validate_cell(ai, bi)


if __name__ == '__main__':
    lo_ai = int(F(45, 100) * DEN)
    hi_ai = int(F(52, 100) * DEN)
    pieces, cache, ok = C4.cover(lo_ai, hi_ai)
    assert ok, "region-B cover did not certify"
    min_d = min(cache[p][1] for p in pieces)
    min_e = min(cache[p][2] for p in pieces)
    for p in pieces:
        validate_full_cell(*p)
    print(f"validated full per-term data on {len(pieces)} region-B cells")
    print(f"  min dlo = {float(min_d):.6f}  min elo = {float(min_e):.6f}")
    print("  full-internals brackets == simple brackets == cell bounds (exact)")
