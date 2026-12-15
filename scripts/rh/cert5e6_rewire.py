#!/usr/bin/env python3
"""cert5e6_rewire.py — J1-D7c wiring emitter: per-COLUMN `tauIn_ge` /
`tauOut_le` bridges + `re_bound` (t-case chain over the column's t-cells
feeding each cell's `re_cell`), and the two segment assemblies.  NO RH CLAIM.

Inputs (all exact Fractions):
  * the validated 62+50-cell rectangle cover of the side segments
    (cert5e6_recells JSON dumps),
  * the per-column band t-range [TLO, THI] = [min tau_in, max tau_out],
  * the tau brackets from cert5e4_imcells.

Emitted Lean families (default --out = formal/RhAttack):
  * `OnlineZetaJ1RelW{L|R}CC.lean`  per-column wiring: tauIn_ge (Rin^2 via
    qd25_le), tauOut_le (R^2 via ArcMain qd_ge + R_sq_expand), re_bound
    (t-chain over the column's t-cells; leaf: etaEuler_re bridge + re_cell).
  * `OnlineZetaJ1RelSeg{L|R}.lean`  sigma-case-tree assembly over the columns:
    re_neg_seg / re_pos_seg.

Bridge constants (validated exactly here before emitting):
  q1  = 502353/10000 - (TLO - 707/100)^2 - xhi     (tauIN lower, Rin^2)
        checks: 0 <= q1,  502349/10000 <= (25 q1)^2
  q2  = (THI - 707/100)^2 - 502349/10000 - 1/10000 + xlo   (tauOUT upper, R^2)
        checks: 0 <= q2,  502349/25000000 <= q2^2
with xhi/xlo the outward brackets of (sigma-1/2)^2 on the column
(cell_case: 'below' for the left segment, 'above' for the right).

NO RH CLAIM: this file only generates replay certificates.
"""

import sys, os, json, argparse
from fractions import Fraction as F
from collections import OrderedDict

import cert5e4_imcells as C4
from cert5e5_dercells import K, DEN
from cert5e5_imemit import lit, HEADER_OPTS
from cert5e5_gapwire import cell_case, _hxhi_block, _hxlo_block
from cert5e6_recells import re_sum_cert, TARG

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.normpath(os.path.join(HERE, '..', '..', 'formal', 'RhAttack'))

HALF = F(1, 2)
T02F = F(707, 100)
RIN2_CONST = F(502353, 10000)          # Rin^2 = RIN2_CONST - sqrt(502349/10000)/25
SQ_CONST = F(502349, 10000)            # (sqrt(502349/10000))^2
R2_CONST = SQ_CONST                    # R^2 = 502349/10000 + sqrt(...)/50 + 1/10000
R2_TAIL = F(1, 10000)


# ---------------------------------------------------------------- column data
def load_columns(path, side):
    """Group the JSON cells into sigma columns (ordered), each with its
    contiguous t-tiling and per-cell certificate bounds."""
    d = json.load(open(path))
    assert d['side'] == side
    cols = OrderedDict()
    for idx, c in enumerate(d['cells']):
        ai, bi = c[0], c[1]
        ilo = F(c[2], c[3]); ihi = F(c[4], c[5])
        lo, hi, _ = re_sum_cert(ai, bi, ilo, ihi)
        if side == 'left':
            assert hi <= -TARG, (idx, float(hi))
            assert hi < 0
        else:
            assert lo >= TARG, (idx, float(lo))
            assert 0 < lo
        cols.setdefault((ai, bi), []).append((idx, ilo, ihi, lo, hi))
    out = []
    for (ai, bi) in sorted(cols):
        cells = cols[(ai, bi)]
        cells.sort(key=lambda z: z[1])
        TLO = min(c[1] for c in cells)
        THI = max(c[2] for c in cells)
        for x, y in zip(cells, cells[1:]):
            assert x[2] == y[1], f"column [{ai},{bi}]: t-tiling not contiguous"
        assert cells[0][1] == TLO and cells[-1][2] == THI
        out.append({'ai': ai, 'bi': bi, 'TLO': TLO, 'THI': THI, 'cells': cells})
    for x, y in zip(out, out[1:]):
        assert x['bi'] == y['ai'], "sigma columns not contiguous"
    return out


def bridge_checks(col):
    """Exact validation of the two bridge witnesses for one column."""
    sa, sb = F(col['ai'], DEN), F(col['bi'], DEN)
    case, rmax, xhi, rmin, xlo = cell_case(col['ai'], col['bi'])
    assert case in ('below', 'above'), case
    TLO, THI = col['TLO'], col['THI']
    q1 = RIN2_CONST - (TLO - T02F) ** 2 - xhi
    q2 = (THI - T02F) ** 2 - R2_CONST - R2_TAIL + xlo
    checks = [
        ('q1 >= 0', q1 >= 0),
        ('502349/10000 <= (25*q1)^2', SQ_CONST <= (25 * q1) ** 2),
        ('q2 >= 0', q2 >= 0),
        ('502349/25000000 <= q2^2', SQ_CONST / 2500 <= q2 ** 2),
    ]
    for name, ok in checks:
        assert ok, f"column [{col['ai']},{col['bi']}]: {name}"
    return case, rmax, xhi, rmin, xlo, q1, q2


# ---------------------------------------------------------------- wiring module
def _leaf_lines(cells, k, ind, celltag, side):
    """leaf-k body at indent `ind` (two spaces already included)."""
    n = len(cells)
    cidx, ilo, ihi, lo, hi = cells[k]
    if n == 1:
        mem = "⟨htlo, hthi⟩"
    elif k == 0:
        mem = "⟨htlo, le_of_lt hc0⟩"
    elif k == n - 1:
        mem = f"⟨hc{k - 1}, hthi⟩"
    else:
        mem = f"⟨hc{k - 1}, le_of_lt hc{k}⟩"
    L = []
    a = L.append
    a(f"{ind}have hmem : t ∈ Set.Icc {lit(ilo)} {lit(ihi)} := {mem}")
    proj = '.2' if side == 'left' else '.1'
    a(f"{ind}have hcell := (OnlineZetaJ1{celltag}{cidx:03d}.re_cell σ t hσ hmem){proj}")
    if side == 'left':
        a(f"{ind}have hfin : ({lit(hi)}:ℝ) ≤ -{lit(TARG)} := by norm_num")
    else:
        a(f"{ind}have hfin : {lit(TARG)} ≤ ({lit(lo)}:ℝ) := by norm_num")
    a(f"{ind}linarith")
    return L


def _tchain(cells, k, ind, celltag, side, L):
    """recursive t-case chain from cell k; accumulates Lean lines in L."""
    n = len(cells)
    a = L.append
    if k == n - 1:
        if n == 1:
            # no bullet above: leaf tactics must sit at the by-block column
            a(f"{ind}-- single cell")
            L.extend(_leaf_lines(cells, k, ind, celltag, side))
        else:
            a(f"{ind}-- final segment: t > junction {n - 2}")
            L.extend(_leaf_lines(cells, k, ind + "  ", celltag, side))
        return
    a(f"{ind}rcases lt_or_ge t {lit(cells[k + 1][1])} with hc{k} | hc{k}")
    a(f"{ind}· -- t < junction {k}: cell {cells[k][0]:03d}")
    L.extend(_leaf_lines(cells, k, ind + "  ", celltag, side))
    a(f"{ind}·")
    _tchain(cells, k + 1, ind + "  ", celltag, side, L)


def emit_wire_module(side, cidx, col):
    tag = 'L' if side == 'left' else 'R'
    celltag = 'REL' if side == 'left' else 'RER'
    ns = f"OnlineZetaJ1RelW{tag}{cidx:02d}"
    sa, sb = F(col['ai'], DEN), F(col['bi'], DEN)
    TLO, THI = col['TLO'], col['THI']
    case, rmax, xhi, rmin, xlo, q1, q2 = bridge_checks(col)
    cells = col['cells']
    concl = ('≤ -' + lit(TARG)) if side == 'left' else ('≥ ' + lit(TARG))
    concl_raw = '< 0' if side == 'left' else '0 <'
    targ_lit = lit(TARG)
    A = []
    a = A.append
    a("/- NO RH CLAIM. J1-in band re mechanism: COLUMN WIRING for the sigma-piece")
    a(f"   [{col['ai']}/{DEN}, {col['bi']}/{DEN}] of the {side} side segment.")
    a("")
    a("   `tauIn_ge` / `tauOut_le` place the band t-range inside the column's")
    a("   literal t-bracket [TLO, THI] (exact squared checks over")
    a("   Rin^2 = 502353/10000 - sqrt(502349/10000)/25 and")
    a("   R^2 = 502349/10000 + sqrt(502349/10000)/50 + 1/10000);")
    a(f"   `re_bound` chains over the column's t-cells and concludes the re of")
    a(f"   `etaEuler (σ + t*I) 50` {concl} via `OnlineZetaArcMain.etaEuler_re`")
    a("   and the cell `re_cell` certificates.")
    a("")
    a("   Generated by scripts/rh/cert5e6_rewire.py; Lean only replays")
    a("   norm_num/linarith over exact rationals.")
    a("   -/")
    a("import Mathlib")
    a("import RhAttack.OnlineZetaJ1GapBase")
    a("import RhAttack.OnlineZetaArcMain")
    a("import RhAttack.OnlineZetaJ1Band")
    for (cidx2, _ilo, _ihi, _lo, _hi) in cells:
        a(f"import RhAttack.OnlineZetaJ1{celltag}{cidx2:03d}")
    a("")
    for o in HEADER_OPTS:
        a(o)
    a("")
    a("open Real Complex OnlineZetaDiskGeom OnlineZetaJ1Band")
    a("")
    a("noncomputable section")
    a(f"namespace {ns}")
    a("")
    # tauIn_ge
    a(f"theorem tauIn_ge {{σ : ℝ}} (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)}) :")
    a(f"    {lit(TLO)} ≤ tauIn σ := by")
    A.extend(_hxhi_block(case, sa, sb, rmax, xhi))
    a("  dsimp only [tauIn]")
    a(f"  have hq0 : (0:ℝ) ≤ {lit(q1)} := by norm_num")
    a(f"  have hq2 : 502349/10000 ≤ (25 * {lit(q1)})^2 := by norm_num")
    a(f"  have hsqrt : Real.sqrt (502349/10000) * (1/25) ≤ {lit(q1)} :=")
    a("    OnlineZetaJ1GapBase.qd25_le hq0 hq2")
    a(f"  have h2 : {lit(TLO)} - T02 ≤ Real.sqrt (Rin ^ 2 - (σ - 1/2)^2) := by")
    a("    apply OnlineZetaArcMain.le_sqrt_of_sq_le")
    a("    rw [OnlineZetaJ1GapBase.Rin_sq_expand]")
    a("    simp only [T02, T0]")
    a("    linarith")
    a("  linarith")
    a("")
    # tauOut_le
    a(f"theorem tauOut_le {{σ : ℝ}} (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)}) :")
    a(f"    tauOut σ ≤ {lit(THI)} := by")
    A.extend(_hxlo_block(case, sa, sb, rmin, xlo))
    a("  dsimp only [tauOut]")
    a(f"  have hq0 : (0:ℝ) ≤ {lit(q2)} := by norm_num")
    a(f"  have hq2 : 502349/25000000 ≤ {lit(q2)}^2 := by norm_num")
    a(f"  have hsqrt : Real.sqrt (502349/10000) * (1/50) ≤ {lit(q2)} :=")
    a("    OnlineZetaArcMain.qd_ge hq0 hq2")
    a(f"  have h2 : Real.sqrt (R ^ 2 - (σ - 1/2)^2) ≤ {lit(THI)} - T02 := by")
    a("    apply OnlineZetaArcMain.sqrt_le_of_le_sq")
    a("    · simp only [T02, T0]; norm_num")
    a("    · rw [OnlineZetaArcMain.R_sq_expand]")
    a("      simp only [T02, T0]")
    a("      linarith")
    a("  linarith")
    a("")
    # re_bound: t-chain over the column's t-cells
    a(f"theorem re_bound {{σ t : ℝ}} (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)})")
    a("    (ht : tauIn σ ≤ t) (htU : t ≤ tauOut σ) :")
    if side == 'left':
        a(f"    (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I) 50).re ≤ -{targ_lit} := by")
    else:
        a(f"    {targ_lit} ≤ (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I) 50).re := by")
    a(f"  have htlo : {lit(TLO)} ≤ t := le_trans (tauIn_ge hσ) ht")
    a(f"  have hthi : t ≤ {lit(THI)} := le_trans htU (tauOut_le hσ)")
    a("  have hre : ((σ:ℂ) + (t:ℂ) * Complex.I).re = σ := by simp")
    a("  have him : ((σ:ℂ) + (t:ℂ) * Complex.I).im = t := by simp")
    a("  rw [OnlineZetaArcMain.etaEuler_re, hre, him]")
    _tchain(cells, 0, "  ", celltag, side, A)
    a("")
    a(f"end {ns}")
    return "\n".join(A) + "\n"


# ---------------------------------------------------------------- segment assembly
def _seg_tree_lines(cols, lo, hi, ind, wprefix, concl_lemma, side):
    """binary sigma-case tree over column indices [lo, hi]; split points are
    the right endpoints of the mid column."""
    if lo == hi:
        return [f"{ind}exact {wprefix}{lo:02d}.{concl_lemma} "
                f"⟨by linarith, by linarith⟩ ht htU"]
    mid = (lo + hi) // 2
    out = [f"{ind}by_cases hc{lo}_{hi} : σ ≤ {lit(F(cols[mid]['bi'], DEN))}"]
    out.append(f"{ind}·")
    out.extend(_seg_tree_lines(cols, lo, mid, ind + "  ", wprefix,
                               concl_lemma, side))
    out.append(f"{ind}·")
    out.extend(_seg_tree_lines(cols, mid + 1, hi, ind + "  ", wprefix,
                               concl_lemma, side))
    return out


def emit_seg_module(side, cols, segA, segB):
    tag = 'L' if side == 'left' else 'R'
    ns = f"OnlineZetaJ1RelSeg{tag}"
    wprefix = f"OnlineZetaJ1RelW{tag}"
    concl = '≤ -21/2000' if side == 'left' else '≥ 21/2000'
    lemma = 're_le_neg_targ_seg' if side == 'left' else 're_ge_targ_seg'
    sa, sb = F(segA, DEN), F(segB, DEN)
    A = []
    a = A.append
    a("/- NO RH CLAIM. J1-in band re mechanism: SEGMENT ASSEMBLY.")
    a("")
    a(f"   Sigma-case tree over the {len(cols)} column-wiring modules of the {side}")
    a(f"   side segment [{segA}/{DEN}, {segB}/{DEN}]: every band point")
    a("   (tauIn σ ≤ t ≤ tauOut σ) lands in one column, whose `re_bound`")
    a(f"   concludes the re of `etaEuler (σ + t*I) 50` {concl}.")
    a("")
    a("   Generated by scripts/rh/cert5e6_rewire.py; Lean only replays")
    a("   linarith over the column witnesses.")
    a("   -/")
    a("import Mathlib")
    a("import RhAttack.OnlineZetaJ1Band")
    for c in range(len(cols)):
        a(f"import RhAttack.OnlineZetaJ1RelW{tag}{c:02d}")
    a("")
    for o in HEADER_OPTS:
        a(o)
    a("")
    a("open Real Complex OnlineZetaDiskGeom OnlineZetaJ1Band")
    a("")
    a("noncomputable section")
    a(f"namespace {ns}")
    a("")
    a(f"theorem {lemma} {{σ t : ℝ}} (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)})")
    a("    (ht : tauIn σ ≤ t) (htU : t ≤ tauOut σ) :")
    if side == 'left':
        a("    (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I) 50).re ≤ -(21/2000:ℝ) := by")
    else:
        a("    (21/2000:ℝ) ≤ (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I) 50).re := by")
    A.extend(["  rcases hσ with ⟨hσa, hσb⟩"])
    A.extend(_seg_tree_lines(cols, 0, len(cols) - 1, "  ", wprefix, 're_bound',
                             side))
    a("")
    a(f"end {ns}")
    return "\n".join(A) + "\n"


# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cover-left', default='/tmp/recells.json.left')
    ap.add_argument('--cover-right', default='/tmp/recells.json.right')
    ap.add_argument('--side', choices=['left', 'right', 'both'], default='both')
    ap.add_argument('--col', type=int, default=None,
                    help='emit a single column wiring module (scratch)')
    ap.add_argument('--out', default=OUT)
    ap.add_argument('--suffix', default='')
    args = ap.parse_args()
    sides = ['left', 'right'] if args.side == 'both' else [args.side]
    for side in sides:
        path = args.cover_left if side == 'left' else args.cover_right
        cols = load_columns(path, side)
        tag = 'L' if side == 'left' else 'R'
        segA, segB = (0, 460937) if side == 'left' else (531250, 10 ** 6)
        if args.col is not None:
            text = emit_wire_module(side, args.col, cols[args.col])
            p = os.path.join(args.out,
                             f"OnlineZetaJ1RelW{tag}{args.col:02d}{args.suffix}.lean")
            with open(p, 'w') as f:
                f.write(text)
            print(f"wrote {p} ({len(text.splitlines())} lines)")
            continue
        for cidx, col in enumerate(cols):
            text = emit_wire_module(side, cidx, col)
            p = os.path.join(args.out,
                             f"OnlineZetaJ1RelW{tag}{cidx:02d}{args.suffix}.lean")
            with open(p, 'w') as f:
                f.write(text)
            print(f"wrote {p} ({len(text.splitlines())} lines, "
                  f"{len(col['cells'])} t-cells)")
        text = emit_seg_module(side, cols, segA, segB)
        p = os.path.join(args.out, f"OnlineZetaJ1RelSeg{tag}{args.suffix}.lean")
        with open(p, 'w') as f:
            f.write(text)
        print(f"wrote {p} ({len(text.splitlines())} lines)")


if __name__ == '__main__':
    main()
