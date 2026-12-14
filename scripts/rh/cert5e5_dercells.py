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

is enclosed analogously from the log / exp / sin sub-brackets.  Summing
plo_j over j = 1..49 reproduces EXACTLY the cell derivative lower bound dlo
(resp. edge lower bound elo) computed by cert5e4.deriv_cell / edge_cell — the
j = 0 term contributes 0 since L_0 = log 1 = 0.  This equality is validated
here by exact Fraction arithmetic (validate_cell), so the emitter can replay
the same per-term brackets and recover the cell bound by a norm_num sum.

Nothing here is proved by float arithmetic; every bracket is an exact Fraction
derived from the landed cert5e2 layer (cert5e2_gen.LB logs, cert5e2_centers
centers via cert5e2_pieces).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F

import cert5e4_imcells as C4
from cert5e4_imcells import (K, CJ, LB, DEN, exp_interval, trig_interval,
                             tau_in_range, band_t_range, deriv_cell, edge_cell)


def deriv_term_data(ai, bi, j):
    """Per-term bracket for simDerivTerm j on the cell band box [sa,sb]x[TLO,THI].

    Returns the sub-brackets (log, exp, cos), the binomial coefficient, the
    sign, and the assembled product bracket [plo, phi].
    """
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
    """Per-term bracket for simTerm j on the cell tau_in range [ilo, ihi].

    The edge bound im(sigma, tau_in(sigma)) >= elo is obtained by enclosing
    the im sum on the tau_in range (tau_in(sigma) lies in [ilo, ihi]).
    """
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


def validate_cell(ai, bi):
    """Sum the per-term brackets; must reproduce the cert5e4 cell bounds exactly."""
    dlo, dhi, _ = deriv_cell(ai, bi)
    dlo_sum = sum((deriv_term_data(ai, bi, j)['plo'] for j in range(1, K)), F(0))
    dhi_sum = sum((deriv_term_data(ai, bi, j)['phi'] for j in range(1, K)), F(0))
    assert dlo_sum == dlo, (float(dlo_sum), float(dlo))
    assert dhi_sum == dhi, (float(dhi_sum), float(dhi))
    elo_e, _ehi_e = edge_cell(ai, bi)
    elo_sum = sum((edge_term_data(ai, bi, j)['plo'] for j in range(1, K)), F(0))
    assert elo_sum == elo_e, (float(elo_sum), float(elo_e))
    return dlo, elo_e


if __name__ == '__main__':
    lo_ai = int(F(45, 100) * DEN)
    hi_ai = int(F(52, 100) * DEN)
    pieces, cache, ok = C4.cover(lo_ai, hi_ai)
    assert ok, "region-B cover did not certify"
    min_d = min(cache[p][1] for p in pieces)
    min_e = min(cache[p][2] for p in pieces)
    for p in pieces:
        validate_cell(*p)
    print(f"validated per-term brackets on {len(pieces)} region-B cells")
    print(f"  min dlo = {float(min_d):.6f}  min elo = {float(min_e):.6f}")
    print("  per-term sum == cell bound (exact Fractions) for every cell")
