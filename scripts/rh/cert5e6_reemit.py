#!/usr/bin/env python3
"""cert5e6_reemit.py — emit the J1-in band re-mechanism Lean modules for the
two side segments outside the N2 neither-re gap (112 validated rectangle
cells from cert5e6_recells).  NO RH CLAIM.

Per cell (ai, bi, ilo, ihi) one module

    OnlineZetaJ1RE{L|R}{idx:03d}.lean

with 49 `sterm_j` theorems enclosing each summand

    sreTerm j sigma t = (-1)^j c_j e^{-sigma L_j} cos(t L_j)

in an exact-rational Icc on the rectangle  sigma in [ai/DEN, bi/DEN],
t in [ilo, ihi], plus the `re_cell` sum theorem

    sum_{j<50} sreTerm j sigma t  in  Icc relo rehi

with rehi <= -TARG (left segment, re <= -TARG) or relo >= +TARG (right
segment, re >= +TARG).  The replays mirror cert5e5_imemit's etterm/dterm
chains (log / exp window / trig center / cos_add); the j = 0 summand is
exactly CJ[0].  Lean only replays norm_num/linarith over exact Fractions.

Usage:
  python3 scripts/rh/cert5e6_reemit.py                     # all 112 cells
  python3 scripts/rh/cert5e6_reemit.py --side left --cell 0 --suffix _test \
      --out /tmp                                                  # scratch
"""
import sys, os, json, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F

from cert5e5_imemit import (K, DEN, OUT, lit, icc_mul, _trig_center_chain,
                            _match_fns, HEADER_OPTS)
from cert5e4_imcells import CJ
from cert5e6_recells import re_term_data_full, re_sum_cert, TARG


def emit_sterm(ai, bi, ilo, ihi, j):
    """theorem sterm_j : sreTerm j sigma t in Icc plo phi on the rectangle."""
    td = re_term_data_full(ai, bi, ilo, ihi, j)
    cj = td['cj']
    kcj = (-1) ** j * cj
    elo, ehi = td['elo'], td['ehi']
    cx_lo, cx_hi = td['cx_lo'], td['cx_hi']
    plo, phi = td['re']
    we = icc_mul(kcj, kcj, elo, ehi)
    fin = icc_mul(we[0], we[1], cx_lo, cx_hi)
    assert fin[0] == plo and fin[1] == phi, (float(fin), float(plo), float(phi))
    L = f"Real.log ((↑({j}:ℕ):ℝ) + 1)"
    LL = f"({L})"
    X = f"t * {LL}"
    Y = f"{X} - {lit(td['chat'])}"
    Yp = f"({Y})"
    Xp = f"({X})"
    A = []
    a = A.append
    a(f"theorem sterm_{j} (σ t : ℝ) (hσ : σ ∈ Set.Icc {lit(td['sa'])} {lit(td['sb'])})")
    a(f"    (ht : t ∈ Set.Icc {lit(ilo)} {lit(ihi)}) :")
    a(f"    OnlineZetaArcPiece.sreTerm {j} σ t ∈ Set.Icc {lit(plo)} {lit(phi)} := by")
    a(f"  have hL : {LL} ∈ Set.Icc {lit(td['llo'])} {lit(td['lhi'])} := by")
    a(f"    rw [show ((↑({j}:ℕ):ℝ) + 1) = ({j + 1}:ℝ) by norm_num]")
    a(f"    exact OnlineZetaArcCert.log_bound_{j + 1}")
    a(f"  have hq : σ * {LL} ∈ Set.Icc {lit(td['qlo'])} {lit(td['qhi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(td['sa'])} {lit(td['sb'])}"
      f" {lit(td['llo'])} {lit(td['lhi'])} σ {LL} hσ hL)")
    a(f"  have hP : (∑ m ∈ Finset.range 13, ({lit(td['zr'])})^m"
      f" / (Nat.factorial m : ℝ)) = {lit(td['P'])} := by")
    a("    norm_num [Finset.sum_range_succ, Nat.factorial]")
    a(f"  have hR : |{lit(td['zr'])}|^13"
      " * ((Nat.succ 13 : ℝ) / ((Nat.factorial 13 : ℝ) * ((13:ℕ):ℝ)))"
      f" = {lit(td['Rb'])} := by")
    a("    norm_num [Nat.factorial]")
    a(f"  have hexp : Real.exp {lit(td['zr'])}"
      f" ∈ Set.Icc ({lit(td['P'])} - {lit(td['Rb'])}) ({lit(td['P'])} + {lit(td['Rb'])}) :=")
    a(f"    OnlineZetaArcPiece.exp_range_bound {lit(td['zr'])} {lit(td['P'])}"
      f" {lit(td['Rb'])} (by norm_num) hP hR")
    a(f"  have hd : Real.exp (4*{lit(td['d'])})"
      f" ∈ Set.Icc (1/{lit(td['Zf'])}) {lit(td['Zf'])} :=")
    a(f"    OnlineZetaArcPiece.exp_four_d_mem {lit(td['d'])} {lit(td['ad'])}"
      f" {lit(td['Zf'])} (by norm_num) (by norm_num) (by norm_num)")
    a(f"  have habs : |{lit(td['qmid'])} - σ * {LL}| ≤ {lit(td['h'])} := by")
    a("    rw [abs_le]")
    a("    constructor <;> linarith [hq.1, hq.2]")
    a(f"  have hdec : -(σ * {LL}) =")
    a(f"      4*{lit(td['zr'])} + 4*{lit(td['d'])}"
      f" + ({lit(td['qmid'])} - σ * {LL}) := by")
    a(f"    have h4 : 4*({lit(td['zr'])} + {lit(td['d'])}) = -{lit(td['qmid'])} := by norm_num")
    a("    linarith")
    a(f"  have hex : Real.exp (-(σ * {LL})) ∈ Set.Icc {lit(elo)} {lit(ehi)} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.exp_window_mem_Icc (-(σ * {LL})) {lit(td['zr'])}"
      f" {lit(td['d'])} ({lit(td['qmid'])} - σ * {LL})")
    a(f"        {lit(td['P'])} {lit(td['Rb'])} {lit(td['Zf'])}"
      f" {lit(td['h'])}")
    a("        hdec habs (by norm_num) (by norm_num) hexp hd (by norm_num))")
    a(f"  have hx : {X} ∈ Set.Icc {lit(td['xlo'])} {lit(td['xhi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(ilo)} {lit(ihi)}"
      f" {lit(td['llo'])} {lit(td['lhi'])} t {LL} ht hL)")
    _trig_center_chain(A, a, td, Yp)
    a(f"  have hcosx : Real.cos {Xp} ∈ Set.Icc {lit(cx_lo)} {lit(cx_hi)} := by")
    a(f"    have hxy : {X} = {lit(td['chat'])} + {Yp} := by linarith")
    a("    rw [hxy, Real.cos_add]")
    a(f"    have hA := OnlineZetaArcPiece.mul_mem_Icc {lit(td['a1'])} {lit(td['a2'])}"
      f" {lit(td['cy_lo'])} {lit(td['cy_hi'])}")
    a(f"      (Real.cos {lit(td['chat'])}) (Real.cos {Yp}) hca hcy")
    a(f"    have hB := OnlineZetaArcPiece.mul_mem_Icc {lit(td['b1'])} {lit(td['b2'])}"
      f" {lit(td['sy_lo'])} {lit(td['sy_hi'])}")
    a(f"      (Real.sin {lit(td['chat'])}) (Real.sin {Yp}) hsa hsy")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a("      (OnlineZetaArcPiece.sub_mem_Icc _ _ _ _ _ _ hA hB)")
    a(f"  have hcim : (-1:ℝ)^({j}:ℕ) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50"
      f" = {lit(kcj)} := by")
    a("    norm_num [OnlineZetaEtaUpperBand.etaBinomCoeff, Finset.sum_Ico_eq_sum_range,")
    a("      Finset.sum_range_succ, Nat.choose]")
    a(f"  have hwim : (-1:ℝ)^({j}:ℕ) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50 *")
    a(f"      Real.exp (-(σ * {LL})) ∈ Set.Icc {lit(we[0])} {lit(we[1])} := by")
    a("    rw [hcim]")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(kcj)} {lit(kcj)} {lit(elo)} {lit(ehi)}"
      " _ _ ⟨le_rfl, le_rfl⟩ hex)")
    a("  simp only [OnlineZetaArcPiece.sreTerm]")
    a("  exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(we[0])} {lit(we[1])}"
      f" {lit(cx_lo)} {lit(cx_hi)} _ _ hwim hcosx)")
    return "\n".join(A)


def emit_re_module(side, idx, ai, bi, ilo, ihi, jmax, with_sum=None):
    """re-cell module: sterm theorems (+ re_cell sum theorem)."""
    tag = 'L' if side == 'left' else 'R'
    ns = f"OnlineZetaJ1RE{tag}{idx:03d}"
    sa, sb = F(ai, DEN), F(bi, DEN)
    brackets = {0: (CJ[0], CJ[0])}
    cj0 = CJ[0]
    brackets[0] = (cj0, cj0)
    s_lo, s_hi = cj0, cj0
    for j in range(1, jmax + 1):
        plo, phi = re_term_data_full(ai, bi, ilo, ihi, j)['re']
        brackets[j] = (plo, phi)
        s_lo += plo
        s_hi += phi
    if with_sum is not None:
        lo_c, hi_c = with_sum
        assert jmax == K - 1, "sum theorem requires jmax = K-1"
        assert s_lo == lo_c and s_hi == hi_c, \
            (float(s_lo), float(lo_c), float(s_hi), float(hi_c))
        assert hi_c <= -TARG or lo_c >= TARG, (float(lo_c), float(hi_c))
    A = []
    a = A.append
    a("/- NO RH CLAIM. J1-in band re mechanism: DIRECT rectangle certificate")
    a(f"   for the sigma-piece [{ai}/{DEN}, {bi}/{DEN}] of the {side} side")
    a("   segment, on the t-rectangle [ilo, ihi] inside the band t-range.")
    a("")
    a("   The re sum is enclosed in [relo, rehi] with rehi <= -TARG (left:")
    a("   re <= -TARG) / relo >= +TARG (right: re >= +TARG), TARG = 21/2000,")
    a("   far above the eta-engine absolute error, so the downstream wiring")
    a("   gives zeta != 0 / ffun != 0 on each band piece.")
    a("")
    a("   Generated by scripts/rh/cert5e6_reemit.py from the exact Fractions in")
    a("   scripts/rh/cert5e6_recells.py / cert5e5_dercells.py; Lean only replays")
    a("   norm_num/linarith.")
    a("   -/")
    a("import Mathlib")
    a("import RhAttack.OnlineZetaArcPieceBase")
    a("import RhAttack.OnlineZetaArcCertBase")
    a("import RhAttack.OnlineZetaArcCenters")
    a("")
    for o in HEADER_OPTS:
        a(o)
    a("")
    a("open Real")
    a("")
    a("noncomputable section")
    a(f"namespace {ns}")
    a("")
    for j in range(1, jmax + 1):
        a(emit_sterm(ai, bi, ilo, ihi, j))
        a("")
    if with_sum is not None:
        lo_c, hi_c = with_sum
        _match_fns(A, a, [('ploG', 0), ('phiG', 1)], brackets, jmax)
        a(f"theorem re_cell (σ t : ℝ) (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)})")
        a(f"    (ht : t ∈ Set.Icc {lit(ilo)} {lit(ihi)}) :")
        a(f"    (∑ j ∈ Finset.range 50, OnlineZetaArcPiece.sreTerm j σ t)")
        a(f"      ∈ Set.Icc {lit(lo_c)} {lit(hi_c)} := by")
        a("  have hterm : ∀ j ∈ Finset.range 50,")
        a("      OnlineZetaArcPiece.sreTerm j σ t ∈ Set.Icc (ploG j) (phiG j) := by")
        a("    intro j hj")
        a("    fin_cases hj")
        a("    · simp only [ploG, phiG]")
        a("      simp only [OnlineZetaArcPiece.sreTerm]")
        a("      have h1 : Real.log ((↑(0:ℕ):ℝ) + 1) = 0 := by simp")
        a("      rw [h1]")
        a("      simp only [mul_zero, neg_zero, Real.exp_zero, Real.cos_zero,")
        a("        pow_zero, one_mul, mul_one]")
        a(f"      have h0 : OnlineZetaEtaUpperBand.etaBinomCoeff 0 50 = {lit(cj0)} := by")
        a("        norm_num [OnlineZetaEtaUpperBand.etaBinomCoeff,")
        a("          Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]")
        a("      rw [h0]")
        a("      exact ⟨le_rfl, le_rfl⟩")
        for j in range(1, jmax + 1):
            a(f"    · simp only [ploG, phiG]")
            a(f"      exact sterm_{j} σ t hσ ht")
        a(f"  have hsum3 : (∑ j ∈ Finset.range 50, ploG j) = {lit(lo_c)} := by")
        a("    norm_num [ploG, Finset.sum_range_succ]")
        a(f"  have hsum4 : (∑ j ∈ Finset.range 50, phiG j) = {lit(hi_c)} := by")
        a("    norm_num [phiG, Finset.sum_range_succ]")
        a("  refine Set.Icc_subset_Icc ?_ ?_")
        a("    (OnlineZetaArcPiece.sum_mem_Icc (Finset.range 50)")
        a("      (fun j => OnlineZetaArcPiece.sreTerm j σ t) ploG phiG")
        a("      (fun j hj => hterm j hj))")
        a("  · exact le_of_eq hsum3.symm")
        a("  · exact le_of_eq hsum4")
        a("")
    a(f"end {ns}")
    return "\n".join(A) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cover-left', default='/tmp/recells.json.left')
    ap.add_argument('--cover-right', default='/tmp/recells.json.right')
    ap.add_argument('--side', choices=['left', 'right', 'both'], default='both')
    ap.add_argument('--cell', type=int, default=None)
    ap.add_argument('--jmax', type=int, default=K - 1)
    ap.add_argument('--out', default=OUT)
    ap.add_argument('--suffix', default='')
    ap.add_argument('--no-sum', action='store_true',
                    help='emit term theorems only (smoke tests)')
    args = ap.parse_args()
    from fractions import Fraction as F
    sides = ['left', 'right'] if args.side == 'both' else [args.side]
    for side in sides:
        path = args.cover_left if side == 'left' else args.cover_right
        cells = json.load(open(path))['cells']
        idxs = [args.cell] if args.cell is not None else list(range(len(cells)))
        tag = 'L' if side == 'left' else 'R'
        for idx in idxs:
            c = cells[idx]
            ai, bi = c[0], c[1]
            ilo = F(c[2], c[3]); ihi = F(c[4], c[5])
            with_sum = None
            if not args.no_sum and args.jmax == K - 1:
                with_sum = re_sum_cert(ai, bi, ilo, ihi)[:2]
            text = emit_re_module(side, idx, ai, bi, ilo, ihi, args.jmax,
                                  with_sum)
            out_path = os.path.join(
                args.out, f"OnlineZetaJ1RE{tag}{idx:03d}{args.suffix}.lean")
            with open(out_path, 'w') as f:
                f.write(text)
            print(f"wrote {out_path} ({len(text.splitlines())} lines)")


if __name__ == '__main__':
    main()
