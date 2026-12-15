#!/usr/bin/env python3
"""cert5e6_recells.py — exact-rational RECTANGLE cell certificates for the
J1-in band RE mechanisms on the two side segments outside the N2 neither-re
gap.  NO RH CLAIM.

The N2 circle pieces leave the neither-re band sigma in [460937, 531250]/10^6
to the im mechanism (landed: cert5e5 imemit/gapwire, `im_pos_gap`).  The two
side segments are covered here by DIRECT 2-D re certificates: no derivative,
no MVT, no endpoint bridge — each cell is a rectangle (sigma x t) inside the
band t-range of its sigma-cell, and the re sum

    sreSum sigma t = sum_{j<50} (-1)^j c_j e^{-sigma L_j} cos(t L_j)

is enclosed in [relo, rehi] by summing per-term product brackets.  The
interval arithmetic is IDENTICAL to the 're' component of
cert5e2_pieces._term_data_raw (same log/exp/trig chains, same landed
centers, j = 0 contributing exactly CJ[0]); only the t-range comes from the
cell rectangle instead of the circle bracket.

  left  segment sigma in [0, 460937]:  certify rehi <= -TARG  (re <= -TARG)
  right segment sigma in [531250, 10^6]: certify relo >= +TARG (re >= +TARG)

with TARG = 21/2000 (cert5e2_pieces.TARG), far above the eta-engine absolute
error (~9.2e-12 at K = 50), so the downstream wiring (engine bound +
||1 - 2^{1-s}|| <= 3) gives zeta != 0 / ffun != 0 on each band piece.

Cover search: per sigma-cell, tile its band t-range [TLO, THI] into nt equal
exact-rational pieces (nt = 1, 2, 3, ...); the first nt whose tiles all
certify wins; if none up to NT_MAX works, bisect the sigma-cell.  Everything
is exact Fractions; floats are never used for a certificate.
"""
import sys, os, math, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F

import cert5e4_imcells as C4
from cert5e4_imcells import (K, CJ, LB, DEN, CHAT, CCOS, CSIN, EC,
                             _pmm, exp_interval, trig_interval,
                             tau_in_range, tau_out_range, band_t_range)
from cert5e5_dercells import _exp_internals, _trig_internals
import cert5e2_pieces as P

TARG = P.TARG                 # 21/2000 = 0.0105
TB_SLACK = P.TB_SLACK

LEFT_HI = 460937              # grid units; gap starts here
RIGHT_LO = 531250             # grid units; gap ends here
FULL = 10 ** 6

NT_MAX = 12                   # max t-tilings tried before bisecting sigma
MIN_SIG = 256                 # min sigma-cell width in grid units


# ---------------------------------------------------------------- term data
_TD_CACHE = {}


def re_term_data(ai, bi, ilo, ihi, j):
    """Full per-term certificate data for sreTerm j on the rectangle
    sigma in [ai/DEN, bi/DEN] x t in [ilo, ihi] (exact Fractions).
    Mirrors the 're' component of cert5e2_pieces._term_data_raw."""
    assert 1 <= j < K
    key = (ai, bi, ilo, ihi, j)
    hit = _TD_CACHE.get(key)
    if hit is not None:
        return hit
    sa = F(ai, DEN); sb = F(bi, DEN)
    llo, lhi = LB[j + 1]
    cj = CJ[j]
    xlo, xhi = ilo * llo, ihi * lhi
    elo, ehi = exp_interval(sa, sb, j)
    cx_lo, cx_hi, _sx_lo, _sx_hi = trig_interval(xlo, xhi, j)
    prods = [elo * cx_lo, elo * cx_hi, ehi * cx_lo, ehi * cx_hi]
    plo, phi = min(prods) * cj, max(prods) * cj
    sign = (-1) ** j
    if sign < 0:
        plo, phi = -phi, -plo
    out = {'j': j, 'ai': ai, 'bi': bi, 'sa': sa, 'sb': sb,
           'ilo': ilo, 'ihi': ihi, 'llo': llo, 'lhi': lhi, 'cj': cj,
           'elo': elo, 'ehi': ehi, 'cx_lo': cx_lo, 'cx_hi': cx_hi,
           'sign': sign, 'plo': plo, 'phi': phi}
    _TD_CACHE[key] = out
    return out


def re_sum_cert(ai, bi, ilo, ihi):
    """Exact enclosure [relo, rehi] of sreSum over the rectangle.
    j = 0 contributes exactly CJ[0] (L_0 = 0, cos 0 = 1)."""
    lo = CJ[0]; hi = CJ[0]
    terms = []
    for j in range(1, K):
        td = re_term_data(ai, bi, ilo, ihi, j)
        lo += td['plo']; hi += td['phi']
        terms.append(td)
    return lo, hi, terms


def re_term_data_full(ai, bi, ilo, ihi, j):
    """ALL intermediate constants for the sreTerm replay (cos shape, sign
    (-1)^j, NO L_j prefactor) on the rectangle.  're' = (plo, phi) is the
    assembled bracket; mirrors cert5e5_dercells.deriv_term_data_full."""
    assert 1 <= j < K
    sa = F(ai, DEN); sb = F(bi, DEN)
    llo, lhi = LB[j + 1]
    cj = CJ[j]
    ex = _exp_internals(sa, sb, j)
    tr = _trig_internals(ilo * ex['llo'], ihi * ex['lhi'], j)
    sign = (-1) ** j
    prods = [ex['elo'] * tr['cx_lo'], ex['elo'] * tr['cx_hi'],
             ex['ehi'] * tr['cx_lo'], ex['ehi'] * tr['cx_hi']]
    plo, phi = min(prods) * cj, max(prods) * cj
    if sign < 0:
        plo, phi = -phi, -plo
    out = dict(j=j, ai=ai, bi=bi, sa=sa, sb=sb, ilo=ilo, ihi=ihi, cj=cj,
               sign=sign, re=(plo, phi))
    out.update(ex); out.update(tr)
    return out


def cell_ok(side, ai, bi, ilo, ihi):
    try:
        lo, hi, _ = re_sum_cert(ai, bi, ilo, ihi)
    except AssertionError:
        return False, None, None
    if side == 'left':
        return hi <= -TARG, lo, hi
    if side == 'right':
        return lo >= TARG, lo, hi
    raise ValueError(side)


# ---------------------------------------------------------------- cover search
def _tile(TLO, THI, nt):
    return [TLO + (THI - TLO) * k / nt for k in range(nt + 1)]


def cover_segment(side, lo_ai, hi_ai, init_width=25000, verbose=True):
    """Greedy rectangle cover of the side segment.  Seeded with sigma columns
    of width <= init_width (so the exp window h < 1/5 always resolves);
    per column the band t-range is tiled into nt equal pieces (nt = 1, 2, ...);
    failing columns are bisected in sigma.  Returns (ai, bi, ilo, ihi) cells
    with ilo/ihi exact Fractions."""
    cells = []
    stack = []
    a0 = lo_ai
    while a0 < hi_ai:
        b0 = min(a0 + init_width, hi_ai)
        stack.append((a0, b0))
        a0 = b0
    n_split = 0
    while stack:
        ai, bi = stack.pop()
        TLO, THI = band_t_range(ai, bi)
        placed = False
        for nt in range(1, NT_MAX + 1):
            ts = _tile(TLO, THI, nt)
            oks = [cell_ok(side, ai, bi, ts[k], ts[k + 1]) for k in range(nt)]
            if all(o[0] for o in oks):
                for k in range(nt):
                    cells.append((ai, bi, ts[k], ts[k + 1]))
                placed = True
                break
        if not placed:
            if bi - ai <= MIN_SIG:
                raise RuntimeError(
                    f"cell [{ai},{bi}] unresolvable even at min sigma width")
            mid = (ai + bi) // 2
            stack.append((ai, mid))
            stack.append((mid, bi))
            n_split += 1
    if verbose:
        print(f"cover {side} [{lo_ai},{hi_ai}]: {len(cells)} cells "
              f"({n_split} sigma splits)", flush=True)
    return cells


def report(cells, side):
    worst = None
    for (ai, bi, ilo, ihi) in cells:
        lo, hi, _ = re_sum_cert(ai, bi, ilo, ihi)
        slack = (-TARG - hi) if side == 'left' else (lo - TARG)
        assert slack >= 0
        if worst is None or slack < worst[0]:
            worst = (slack, ai, bi, float(ilo), float(ihi), float(lo),
                     float(hi))
    print(f"  {side}: {len(cells)} cells, min slack {float(worst[0]):.6g} "
          f"at sigma=[{worst[1]},{worst[2]}] t=[{worst[3]:.7f},{worst[4]:.7f}] "
          f"re=[{worst[5]:.6f},{worst[6]:.6f}]")
    return worst


def dump(cells, side, path):
    out = {'side': side, 'targ': [TARG.numerator, TARG.denominator],
           'cells': [[ai, bi, ilo.numerator, ilo.denominator,
                      ihi.numerator, ihi.denominator] for (ai, bi, ilo, ihi)
                     in cells]}
    with open(path, 'w') as f:
        json.dump(out, f)
    print(f"  dumped {len(cells)} cells -> {path}")


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default='/tmp/recells.json')
    ap.add_argument('--side', default='both', choices=['left', 'right',
                                                       'both'])
    args = ap.parse_args()
    result = {}
    if args.side in ('left', 'both'):
        cells = cover_segment('left', 0, LEFT_HI)
        report(cells, 'left')
        dump(cells, 'left', args.out + '.left')
        result['left'] = len(cells)
    if args.side in ('right', 'both'):
        cells = cover_segment('right', RIGHT_LO, FULL)
        report(cells, 'right')
        dump(cells, 'right', args.out + '.right')
        result['right'] = len(cells)
    print(json.dumps(result))
