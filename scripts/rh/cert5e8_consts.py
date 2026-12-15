#!/usr/bin/env python3
"""D8b constants + strip feasibility.  NO RH CLAIM.

Computes:
  - min_elo, DLO exactly (same sources as cert5e6_imge).
  - C_GAP = min_elo + DLO * 7/10^4   (the unified gap lower bound).
  - strip feasibility: im-sum bracket over 3 columns x [TLO_DB, T2]
    with T2 = 141384/10^4, certified >= C_GAP.

The tauIn rational bounds (TLO_DB <= tauIn sigma <= 141377/10^4) are NOT
computed here: in Lean they go through the landed qd25_le/qd25_ge +
Rin_sq_expand machinery (see OnlineZetaJ1EdgeW000.tau_in_mem), because the
margin between TLO_DB and the true min tauIn is below any clean rational
sqrt-bound (~1e-9 in square terms).
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F

import cert5e4_imcells as C4
from cert5e4_imcells import DEN, K, CJ, LB

GAP_A, GAP_B = 460937, 531250
T2 = F(141384, 10**4)            # strip top
TAU_MAX = F(141377, 10**4)       # clean upper bound for tauIn on gap
TLO_DB = F(141375503359036660410943326434629830028531, 10**40)
THI_DB = F(141676582874740804038491749255832888396947, 10**40)

# ------------------------------------------------ exact min_elo and DLO
cells = json.load(open('/tmp/imcells_gap.json'))
elos = [C4.edge_cell(ai, bi)[0] for (ai, bi) in cells]
min_elo = min(elos)
DLO = C4.deriv_cell(GAP_A, GAP_B)[0]
C_GAP = min_elo + DLO * F(7, 10**4)   # elo + dlo*7e-4
print(f"min_elo = {float(min_elo):.12g}")
print(f"DLO     = {float(DLO):.12g}")
print(f"C_GAP   = {float(C_GAP):.12g}  (num {len(str(C_GAP.numerator))}d)")
print(f"margin vs engine err: {float(C_GAP)*3.775988e-12/3.445061e-16:.3g}x")

# ------------------------------------------------ strip feasibility
def im_term(ai, bi, ilo, ihi, j):
    sa = F(ai, DEN); sb = F(bi, DEN)
    llo, lhi = LB[j + 1]
    cj = CJ[j]
    xlo, xhi = ilo * llo, ihi * lhi
    elo, ehi = C4.exp_interval(sa, sb, j)
    _cl, _ch, sx_lo, sx_hi = C4.trig_interval(xlo, xhi, j)
    prods = [elo * sx_lo, elo * sx_hi, ehi * sx_lo, ehi * sx_hi]
    plo, phi = min(prods) * cj, max(prods) * cj
    sign = (-1) ** (j + 1)
    if sign < 0:
        plo, phi = -phi, -plo
    return plo, phi

def im_sum(ai, bi, ilo, ihi):
    lo = F(0); hi = F(0)
    for j in range(1, K):
        plo, phi = im_term(ai, bi, ilo, ihi, j)
        lo += plo; hi += phi
    return lo, hi

cols = [(460937, 485937), (485937, 510937), (510937, 531250)]
worst = None
for (ai, bi) in cols:
    lo, hi = im_sum(ai, bi, TLO_DB, T2)
    slack = lo - C_GAP
    print(f"col [{ai},{bi}] x [{float(TLO_DB):.9f},{float(T2):.9f}]: "
          f"lo={float(lo):.9g} hi={float(hi):.9g} slack={float(slack):.6g}")
    if worst is None or slack < worst[0]:
        worst = (slack, ai, bi)
print(f"min slack = {float(worst[0]):.6g} at col {worst[1:]}")

json.dump({'min_elo': [min_elo.numerator, min_elo.denominator],
           'dlo': [DLO.numerator, DLO.denominator],
           'c_gap': [C_GAP.numerator, C_GAP.denominator],
           't2': [T2.numerator, T2.denominator],
           'tau_max': [TAU_MAX.numerator, TAU_MAX.denominator],
           'tlo_db': [TLO_DB.numerator, TLO_DB.denominator],
           'thi_db': [THI_DB.numerator, THI_DB.denominator],
           'worst_slack': float(worst[0])},
          open('/tmp/d8b_consts.json', 'w'))
print("saved /tmp/d8b_consts.json")