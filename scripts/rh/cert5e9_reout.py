#!/usr/bin/env python3
"""Emit the J1-out re-cell family (outer band tauOut <= t <= tauP):
  * /tmp/recells_out.json.{left,right}   outer covers (patched t-range)
  * OnlineZetaJ1RE{L|R}{200+idx:03d}.lean  rectangle re-cell certificates
  * OnlineZetaJ1RelWO{L|R}{cidx:02d}.lean  column wiring
        (tauOut_ge / tauP_le bridges + re_bound t-chain)
  * OnlineZetaJ1RelSegOut{L|R}.lean      sigma-case-tree segment assembly

Additive discipline: cert5e6_reemit.emit_re_module, cert5e5_gapwire
(cell_case/_hxhi_block/_hxlo_block) and cert5e6_rewire (_tchain/_leaf_lines)
are REUSED unmodified; the outer wire/seg emitters live here.  The outer
bridges differ from the J1-in ones:
  * tauOut_ge : (TLO-T02)^2 <= R2_CONST + R2_TAIL - xhi   (rational only —
    the sqrt(502349/10000)/50 term of R^2 is DROPPED, it only helps)
  * tauP_le   : witness q2pp = (THI-T02)^2 - R2_CONST - 16/10000 + xlo with
    (2/25)*sqrt(502349/10000) <= q2pp, since (R+3/100)^2 expands to
    R2_CONST + (2/25)*sqrt(502349/10000) + 16/10000 exactly.
"""
import sys, os, json, argparse
from collections import OrderedDict
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert5e4_imcells as C4
import cert5e5_dercells as C5
import cert5e6_recells as C6
import cert5e6_reemit as R6
import cert5e6_rewire as W6
from cert5e4_imcells import _tau_range, R_mp, ETAmp, DEN
from cert5e5_dercells import K
from cert5e5_imemit import lit, HEADER_OPTS
from cert5e5_gapwire import cell_case, _hxhi_block, _hxlo_block
from cert5e6_recells import re_sum_cert, TARG

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.normpath(os.path.join(HERE, '..', '..', 'formal', 'RhAttack'))

IDX0 = 200                    # outer RE-cell index offset (no collision)
LEFT_HI, RIGHT_LO = 460937, 531250
FULL = 10 ** 6

T02F = F(707, 100)
R2_CONST = F(502349, 10000)
R2_TAIL = F(1, 10000)
SQ_CONST = F(502349, 10000)
SQ_LO = F(7087658287474079, 10 ** 15)   # <= sqrt(502349/10000), gap 4e-17
assert SQ_LO ** 2 <= SQ_CONST

Rp_mp = R_mp + ETAmp

# ---------------------------------------------------------------- outer cover
def band_t_range_out(ai, bi):
    ilo, _ = _tau_range(R_mp, ai, bi)
    _, ohi = _tau_range(Rp_mp, ai, bi)
    return ilo, ohi

def run_covers():
    C6.band_t_range = band_t_range_out
    res = {}
    for side, lo_ai, hi_ai in (('left', 0, LEFT_HI), ('right', RIGHT_LO, FULL)):
        cells = C6.cover_segment(side, lo_ai, hi_ai, verbose=True)
        js = {'side': side, 'targ': [TARG.numerator, TARG.denominator],
              'cells': [[ai, bi, ilo.numerator, ilo.denominator,
                         ihi.numerator, ihi.denominator] for (ai, bi, ilo, ihi) in cells]}
        path = f'/tmp/recells_out.json.{side}'
        with open(path, 'w') as f:
            json.dump(js, f)
        print(f"wrote {path} ({len(cells)} cells)")
        res[side] = len(cells)
    return res

# ---------------------------------------------------------------- column data
def load_columns_out(path, side):
    d = json.load(open(path))
    assert d['side'] == side
    cols = OrderedDict()
    for pos, c in enumerate(d['cells']):
        idx = IDX0 + pos
        ai, bi = c[0], c[1]
        ilo = F(c[2], c[3]); ihi = F(c[4], c[5])
        lo, hi, _ = re_sum_cert(ai, bi, ilo, ihi)
        if side == 'left':
            assert hi <= -TARG, (idx, float(hi))
        else:
            assert lo >= TARG, (idx, float(lo))
        cols.setdefault((ai, bi), []).append((idx, ilo, ihi, lo, hi))
    out = []
    for (ai, bi) in sorted(cols):
        cells = cols[(ai, bi)]
        cells.sort(key=lambda z: z[1])
        TLO = min(c[1] for c in cells)
        THI = max(c[2] for c in cells)
        for x, y in zip(cells, cells[1:]):
            assert x[2] == y[1], f"column [{ai},{bi}]: t-tiling not contiguous"
        out.append({'ai': ai, 'bi': bi, 'TLO': TLO, 'THI': THI, 'cells': cells})
    for x, y in zip(out, out[1:]):
        assert x['bi'] == y['ai'], "sigma columns not contiguous"
    return out

def bridge_checks_out(col):
    """Outer bridges: q1' rational check (tauOut_ge) + q2pp witness (tauP_le)."""
    sa, sb = F(col['ai'], DEN), F(col['bi'], DEN)
    case, rmax, xhi, rmin, xlo = cell_case(col['ai'], col['bi'])
    assert case in ('below', 'above', 'split'), case
    TLO, THI = col['TLO'], col['THI']
    # tauOut_ge bridge: (TLO-T02)^2 <= R2_CONST + c*(1/50) + R2_TAIL - xhi
    # with c a high-precision rational LOWER bound of sqrt(502349/10000)
    # (the sqrt term of R^2 is ADDED, so we need it from below).
    q1 = R2_CONST + SQ_LO * F(1, 50) + R2_TAIL - (TLO - T02F) ** 2 - xhi
    q2pp = (THI - T02F) ** 2 - R2_CONST - F(16, 10000) + xlo
    checks = [
        ('q1 >= 0', q1 >= 0),
        ('q2pp >= 0', q2pp >= 0),
        ('q2pp^2 >= (2/25)^2*SQ', q2pp ** 2 >= F(4, 625) * SQ_CONST),
    ]
    for name, ok in checks:
        assert ok, f"column [{col['ai']},{col['bi']}]: {name} " \
                   f"(q1={float(q1):.3e}, q2pp={float(q2pp):.10f})"
    return case, rmax, xhi, rmin, xlo, q1, q2pp

# ---------------------------------------------------------------- wire module
def emit_wire_module_out(side, cidx, col):
    tag = 'L' if side == 'left' else 'R'
    celltag = 'REL' if side == 'left' else 'RER'
    ns = f"OnlineZetaJ1RelWO{tag}{cidx:02d}"
    sa, sb = F(col['ai'], DEN), F(col['bi'], DEN)
    TLO, THI = col['TLO'], col['THI']
    case, rmax, xhi, rmin, xlo, q1, q2pp = bridge_checks_out(col)
    cells = col['cells']
    targ_lit = lit(TARG)
    A = []
    a = A.append
    a("/- NO RH CLAIM. J1-out band re mechanism: COLUMN WIRING for the")
    a(f"   sigma-piece [{col['ai']}/{DEN}, {col['bi']}/{DEN}] of the {side}")
    a("   side segment (outer band tauOut sigma <= t <= tauP sigma).")
    a("")
    a("   `tauOut_ge` / `tauP_le` place the band t-range inside the column's")
    a("   literal t-bracket [TLO, THI]; `re_bound` chains over the column's")
    a("   t-cells and concludes the re of `etaEuler (σ + t*I) 50`.")
    a("")
    a("   Generated by scripts/rh/cert5e9_reout.py; Lean only replays")
    a("   norm_num/linarith over exact rationals.")
    a("   -/")
    a("import Mathlib")
    a("import RhAttack.OnlineZetaJ1GapBase")
    a("import RhAttack.OnlineZetaArcMain")
    a("import RhAttack.OnlineZetaJ1Band")
    a("import RhAttack.OnlineZetaJ1BandOut")
    for (cidx2, _ilo, _ihi, _lo, _hi) in cells:
        a(f"import RhAttack.OnlineZetaJ1{celltag}{cidx2:03d}")
    a("")
    for o in HEADER_OPTS:
        a(o)
    a("set_option linter.style.cdot false")
    a("")
    a("open Real Complex OnlineZetaDiskGeom OnlineZetaJ1Band OnlineZetaJ1BandOut")
    a("")
    a("noncomputable section")
    a(f"namespace {ns}")
    a("")
    # tauOut_ge
    a(f"theorem tauOut_ge {{σ : ℝ}} (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)}) :")
    a(f"    {lit(TLO)} ≤ tauOut σ := by")
    A.extend(_hxhi_block(case, sa, sb, rmax, xhi))
    a("  dsimp [tauOut]")
    a("  have h2 : (" + lit(TLO) + f" - T02) ^ 2 ≤ R ^ 2 - (σ - 1/2)^2 := by")
    a("    have hR2 : R ^ 2 = 502349 / 10000")
    a("        + Real.sqrt (502349 / 10000) * (1 / 50) + 1 / 10000 :=")
    a("      OnlineZetaArcMain.R_sq_expand")
    a("    have hT : T02 = (707:ℝ) / 100 := by norm_num [T02, T0]")
    a("    have hsqrt : (7087658287474079/10^15:ℝ)"
      " ≤ Real.sqrt (502349 / 10000) := by")
    a("      apply Real.le_sqrt_of_sq_le")
    a("      norm_num")
    a("    nlinarith")
    a("  have h3 := OnlineZetaArcMain.le_sqrt_of_sq_le h2")
    a("  have hT : T02 = (707:ℝ) / 100 := by norm_num [T02, T0]")
    a("  linarith")
    a("")
    # tauP_le
    a(f"theorem tauP_le {{σ : ℝ}} (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)}) :")
    a(f"    tauP σ ≤ {lit(THI)} := by")
    A.extend(_hxlo_block(case, sa, sb, rmin, xlo))
    a("  dsimp [tauP]")
    a("  have h3 : Real.sqrt ((R + 3 / 100) ^ 2 - (σ - 1 / 2) ^ 2)"
      f" ≤ {lit(THI)} - T02 := by")
    a("    apply OnlineZetaArcMain.sqrt_le_of_le_sq")
    a("    · have hT : T02 = (707:ℝ) / 100 := by norm_num [T02, T0]")
    a("      linarith")
    a("    · have hRdef : R = Real.sqrt (502349 / 10000) + 1 / 100 := by")
    a("        simp only [R, T02, T0, Δ]")
    a("        norm_num")
    a("      have hw : (2/25:ℝ) * Real.sqrt (502349 / 10000)"
      f" ≤ {lit(q2pp)} := by")
    a(f"        have h1 : (0:ℝ) ≤ {lit(q2pp)} := by norm_num")
    a("        have h2 : ((2/25:ℝ) * Real.sqrt (502349 / 10000))^2"
      f" ≤ ({lit(q2pp)}:ℝ)^2 := by")
    a("          rw [mul_pow, Real.sq_sqrt (by norm_num)]")
    a("          norm_num")
    a("        have h4 := sq_le_sq.mp h2")
    a("        rwa [abs_of_nonneg (by positivity), abs_of_nonneg h1] at h4")
    a("      have hs : Real.sqrt (502349 / 10000) ^ 2 = 502349 / 10000 :=")
    a("        Real.sq_sqrt (by norm_num)")
    a("      have hexp : (R + 3 / 100) ^ 2 =")
    a("          Real.sqrt (502349 / 10000) ^ 2")
    a("            + (2 / 25) * Real.sqrt (502349 / 10000) + 16 / 10000 := by")
    a("        rw [hRdef]")
    a("        ring")
    a("      have hT : T02 = (707:ℝ) / 100 := by norm_num [T02, T0]")
    a("      rw [hexp, hs, hT]")
    a("      have hgoal : (502349:ℝ) / 10000 + 16 / 10000 + "
      f"{lit(q2pp)} ≤ ({lit(THI)} - 707 / 100) ^ 2 + {lit(xlo)} := by")
    a("        norm_num")
    a("      linarith [hw, hxlo, hgoal]")
    a("  linarith")
    a("")
    # re_bound
    a(f"theorem re_bound {{σ t : ℝ}} (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)})")
    a("    (ht : tauOut σ ≤ t) (htU : t ≤ tauP σ) :")
    if side == 'left':
        a("    (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I) 50).re"
          f" ≤ -{targ_lit} := by")
    else:
        a(f"    {targ_lit} ≤ (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I)"
          " 50).re := by")
    a(f"  have htlo : {lit(TLO)} ≤ t := le_trans (tauOut_ge hσ) ht")
    a(f"  have hthi : t ≤ {lit(THI)} := le_trans htU (tauP_le hσ)")
    a("  have hre : ((σ:ℂ) + (t:ℂ) * Complex.I).re = σ := by simp")
    a("  have him : ((σ:ℂ) + (t:ℂ) * Complex.I).im = t := by simp")
    a("  rw [OnlineZetaArcMain.etaEuler_re, hre, him]")
    W6._tchain(cells, 0, "  ", celltag, side, A)
    a("")
    a(f"end {ns}")
    return "\n".join(A) + "\n"

# ---------------------------------------------------------------- seg module
def emit_seg_module_out(side, cols, segA, segB):
    tag = 'L' if side == 'left' else 'R'
    ns = f"OnlineZetaJ1RelSegOut{tag}"
    wprefix = f"OnlineZetaJ1RelWO{tag}"
    lemma = 're_le_neg_targ_seg_out' if side == 'left' else 're_ge_targ_seg_out'
    sa, sb = F(segA, DEN), F(segB, DEN)
    A = []
    a = A.append
    a("/- NO RH CLAIM. J1-out band re mechanism: SEGMENT ASSEMBLY.")
    a("")
    a(f"   Sigma-case tree over the {len(cols)} column-wiring modules of the")
    a(f"   {side} side segment [{segA}/{DEN}, {segB}/{DEN}]: every outer-band")
    a("   point (tauOut σ ≤ t ≤ tauP σ) lands in one column, whose")
    a("   `re_bound` concludes the re of `etaEuler (σ + t*I) 50`.")
    a("")
    a("   Generated by scripts/rh/cert5e9_reout.py.")
    a("   -/")
    a("import Mathlib")
    a("import RhAttack.OnlineZetaJ1Band")
    a("import RhAttack.OnlineZetaJ1BandOut")
    for c in range(len(cols)):
        a(f"import RhAttack.OnlineZetaJ1RelWO{tag}{c:02d}")
    a("")
    for o in HEADER_OPTS:
        a(o)
    a("set_option linter.style.cdot false")
    a("")
    a("open Real Complex OnlineZetaDiskGeom OnlineZetaJ1Band OnlineZetaJ1BandOut")
    a("")
    a("noncomputable section")
    a(f"namespace {ns}")
    a("")
    a(f"theorem {lemma} {{σ t : ℝ}} (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)})")
    a("    (ht : tauOut σ ≤ t) (htU : t ≤ tauP σ) :")
    if side == 'left':
        a("    (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I) 50).re ≤ -(21/2000:ℝ) := by")
    else:
        a("    (21/2000:ℝ) ≤ (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I) 50).re := by")
    A.extend(["  rcases hσ with ⟨hσa, hσb⟩"])
    A.extend(W6._seg_tree_lines(cols, 0, len(cols) - 1, "  ", wprefix,
                                're_bound', side))
    a("")
    a(f"end {ns}")
    return "\n".join(A) + "\n"

# ---------------------------------------------------------------- RE cells
def emit_cells(side, outdir):
    path = f'/tmp/recells_out.json.{side}'
    cells = json.load(open(path))['cells']
    tag = 'L' if side == 'left' else 'R'
    n = 0
    for pos, c in enumerate(cells):
        idx = IDX0 + pos
        ai, bi = c[0], c[1]
        ilo = F(c[2], c[3]); ihi = F(c[4], c[5])
        with_sum = re_sum_cert(ai, bi, ilo, ihi)[:2]
        text = R6.emit_re_module(side, idx, ai, bi, ilo, ihi, K - 1, with_sum)
        text = text.replace("J1-in band re mechanism: DIRECT rectangle certificate",
                            "J1-out band re mechanism: DIRECT rectangle certificate")
        out_path = os.path.join(outdir, f"OnlineZetaJ1RE{tag}{idx:03d}.lean")
        with open(out_path, 'w') as f:
            f.write(text)
        n += 1
    print(f"{side}: wrote {n} RE cells (idx {IDX0}..{IDX0+n-1})")

# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--phase', choices=['cover', 'cells', 'wire', 'seg', 'all'],
                    default='all')
    ap.add_argument('--side', choices=['left', 'right', 'both'], default='both')
    ap.add_argument('--out', default=OUTDIR)
    args = ap.parse_args()
    sides = ['left', 'right'] if args.side == 'both' else [args.side]
    if args.phase in ('cover', 'all'):
        run_covers()
    if args.phase in ('cells', 'all'):
        for side in sides:
            emit_cells(side, args.out)
    if args.phase in ('wire', 'all'):
        for side in sides:
            cols = load_columns_out(f'/tmp/recells_out.json.{side}', side)
            tag = 'L' if side == 'left' else 'R'
            for cidx, col in enumerate(cols):
                text = emit_wire_module_out(side, cidx, col)
                p = os.path.join(args.out,
                                 f"OnlineZetaJ1RelWO{tag}{cidx:02d}.lean")
                with open(p, 'w') as f:
                    f.write(text)
                print(f"wrote {p} ({len(text.splitlines())} lines, "
                      f"{len(col['cells'])} t-cells)")
    if args.phase in ('seg', 'all'):
        for side in sides:
            cols = load_columns_out(f'/tmp/recells_out.json.{side}', side)
            tag = 'L' if side == 'left' else 'R'
            segA, segB = (0, LEFT_HI) if side == 'left' else (RIGHT_LO, FULL)
            text = emit_seg_module_out(side, cols, segA, segB)
            p = os.path.join(args.out, f"OnlineZetaJ1RelSegOut{tag}.lean")
            with open(p, 'w') as f:
                f.write(text)
            print(f"wrote {p} ({len(text.splitlines())} lines)")

if __name__ == '__main__':
    main()
