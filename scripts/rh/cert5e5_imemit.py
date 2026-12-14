#!/usr/bin/env python3
"""cert5e5_imemit.py — emit the J1-in band im-cell Lean modules (region-plan v3,
region B [0.45,0.52]).  NO RH CLAIM.

Per sigma-cell the module certifies TWO exact-rational facts, replayed by
norm_num/linarith over the exact Fractions from cert5e5_dercells (which mirrors
cert5e2_pieces):

  (D) derivative:  simDerivSum sigma t in Icc dlo dhi  on the band box
      sigma in [sa,sb], t in [TLO,THI]  (TLO = min tau_in, THI = max tau_out),
      assembled termwise from simDerivTerm brackets.
  (E) edge:        the im summand sum (simTerm) in Icc eloE eloHi on
      sigma in [sa,sb], t in the tau_in range [ilo,ihi].

The derivative replay mirrors cert5e2_emit_pieces.emit_term (log bracket, exp
window via the 4th-power exp_bound, cos/sin quadratics around the landed
center, cos_add expansion) with ONE extra mul_mem_Icc for the L_j prefactor;
simDerivTerm has the sreTerm (cos) shape, sign (-1)^(j+1).  Symbolic types are
kept (the literal kcjim appears only inside `rw [hcim]`), exactly as cert5e2.

Usage:  python3 scripts/rh/cert5e5_imemit.py [--cell N] [--jmax M] [--out DIR]
"""
import sys, os, json, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F

import cert5e4_imcells as C4
import cert5e5_dercells as C5
from cert5e5_dercells import K, DEN, deriv_term_data_full, edge_term_data_full

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.normpath(os.path.join(HERE, '..', '..', 'formal', 'RhAttack'))


def lit(x):
    assert isinstance(x, F), x
    return f"({x.numerator}/{x.denominator}:ℝ)"


def icc_mul(c1, c2, d1, d2):
    """literal (lo,hi) of the product of Icc c1 c2 and Icc d1 d2."""
    v = [c1 * d1, c1 * d2, c2 * d1, c2 * d2]
    return min(v), max(v)


def hmlo_tactic(td):
    """(term_mode, tactic_lines) proving mlo <= |y| from the straddle/sign case."""
    ylo, yhi = td['ylo'], td['yhi']
    if ylo <= 0 <= yhi:
        return (False, ["simp"])
    if ylo > 0:
        return (False, ["rw [abs_of_nonneg (by linarith [hy.1])]",
                        "linarith [hy.1]"])
    assert yhi < 0
    return (False, ["rw [abs_of_nonpos (by linarith [hy.2])]",
                    "linarith [hy.2]"])


def emit_dterm(ai, bi, j):
    """theorem dterm_j : simDerivTerm j sigma t in Icc plo phi on the band box."""
    td = deriv_term_data_full(ai, bi, j)
    cj = td['cj']
    kcjim = (-1) ** (j + 1) * cj
    llo, lhi = td['llo'], td['lhi']
    elo, ehi = td['elo'], td['ehi']
    cx_lo, cx_hi = td['cx_lo'], td['cx_hi']
    TLO, THI = td['TLO'], td['THI']
    plo, phi = td['deriv']
    wL = icc_mul(kcjim, kcjim, llo, lhi)
    we = icc_mul(wL[0], wL[1], elo, ehi)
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
    a(f"theorem dterm_{j} (σ t : ℝ) (hσ : σ ∈ Set.Icc {lit(td['sa'])} {lit(td['sb'])})")
    a(f"    (ht : t ∈ Set.Icc {lit(TLO)} {lit(THI)}) :")
    a(f"    OnlineZetaJ1Deriv.simDerivTerm {j} σ t ∈ Set.Icc {lit(plo)} {lit(phi)} := by")
    a(f"  have hL : {LL} ∈ Set.Icc {lit(llo)} {lit(lhi)} := by")
    a(f"    rw [show ((↑({j}:ℕ):ℝ) + 1) = ({j + 1}:ℝ) by norm_num]")
    a(f"    exact OnlineZetaArcCert.log_bound_{j + 1}")
    a(f"  have hq : σ * {LL} ∈ Set.Icc {lit(td['qlo'])} {lit(td['qhi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(td['sa'])} {lit(td['sb'])}"
      f" {lit(llo)} {lit(lhi)} σ {LL} hσ hL)")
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
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(TLO)} {lit(THI)}"
      f" {lit(llo)} {lit(lhi)} t {LL} ht hL)")
    a(f"  have hy : {Yp} ∈ Set.Icc {lit(td['ylo'])} {lit(td['yhi'])} := by")
    a("    constructor <;> linarith [hx.1, hx.2]")
    a(f"  have hM : |{Yp}| ≤ {lit(td['M'])} := by")
    a("    rw [abs_le]")
    a("    constructor <;> linarith [hy.1, hy.2]")
    _tm, _tls = hmlo_tactic(td)
    if _tm:
        a(f"  have hmlo : {lit(td['mlo'])} ≤ |{Yp}| := {_tls[0]}")
    else:
        a(f"  have hmlo : {lit(td['mlo'])} ≤ |{Yp}| := by")
        for _tl in _tls:
            a(f"    {_tl}")
    a(f"  have hcy : Real.cos {Yp} ∈ Set.Icc {lit(td['cy_lo'])} {lit(td['cy_hi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.cos_quad_mem_Icc {Yp} {lit(td['mlo'])}"
      f" {lit(td['M'])}")
    a("        hM hmlo (by norm_num) (by norm_num))")
    a(f"  have hsy : Real.sin {Yp} ∈ Set.Icc {lit(td['sy_lo'])} {lit(td['sy_hi'])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.sin_quad_mem_Icc {Yp} {lit(td['ylo'])}"
      f" {lit(td['yhi'])} {lit(td['M'])}")
    a("        hy.1 hy.2 hM (by norm_num) (by norm_num) (by norm_num))")
    a(f"  have hcen := OnlineZetaArcCert.center_eval_{j}")
    a(f"  have hca : Real.cos {lit(td['chat'])} ∈ Set.Icc {lit(td['a1'])} {lit(td['a2'])} := by")
    a("    have := abs_le.mp hcen.1")
    a("    constructor <;> linarith")
    a(f"  have hsa : Real.sin {lit(td['chat'])} ∈ Set.Icc {lit(td['b1'])} {lit(td['b2'])} := by")
    a("    have := abs_le.mp hcen.2")
    a("    constructor <;> linarith")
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
    a(f"  have hcim : (-1:ℝ)^(({j}:ℕ)+1) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50"
      f" = {lit(kcjim)} := by")
    a("    norm_num [OnlineZetaEtaUpperBand.etaBinomCoeff, Finset.sum_Ico_eq_sum_range,")
    a("      Finset.sum_range_succ, Nat.choose]")
    a(f"  have hwL : (-1:ℝ)^(({j}:ℕ)+1) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50"
      f" * {LL} ∈ Set.Icc {lit(wL[0])} {lit(wL[1])} := by")
    a("    rw [hcim]")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(kcjim)} {lit(kcjim)} {lit(llo)} {lit(lhi)}"
      " _ _ ⟨le_rfl, le_rfl⟩ hL)")
    a(f"  have hw : (-1:ℝ)^(({j}:ℕ)+1) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50"
      f" * {LL} * Real.exp (-(σ * {LL})) ∈ Set.Icc {lit(we[0])} {lit(we[1])} :=")
    a("    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(wL[0])} {lit(wL[1])}"
      f" {lit(elo)} {lit(ehi)} _ _ hwL hex)")
    a("  simp only [OnlineZetaJ1Deriv.simDerivTerm]")
    a("  exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(we[0])} {lit(we[1])}"
      f" {lit(cx_lo)} {lit(cx_hi)} _ _ hw hcosx)")
    return "\n".join(A)


def emit_deriv_module(idx, ai, bi, jmax):
    ns = f"OnlineZetaJ1ImCell{idx:02d}"
    A = []
    a = A.append
    a("/- NO RH CLAIM. J1-in band im mechanism (region-plan v3, region B):")
    a(f"   derivative-bound terms for the sigma-piece [{ai}/{DEN}, {bi}/{DEN}].")
    a("")
    a("   Generated by scripts/rh/cert5e5_imemit.py from the exact Fractions in")
    a("   scripts/rh/cert5e5_dercells.py; Lean only replays norm_num/linarith.")
    a("   -/")
    a("import Mathlib")
    a("import RhAttack.OnlineZetaArcPieceBase")
    a("import RhAttack.OnlineZetaArcCertBase")
    a("import RhAttack.OnlineZetaArcCenters")
    a("import RhAttack.OnlineZetaJ1Deriv")
    a("")
    a("set_option linter.style.longLine false")
    a("set_option linter.style.whitespace false")
    a("set_option linter.unusedSimpArgs false")
    a("set_option linter.style.setOption false")
    a("set_option maxHeartbeats 3200000")
    a("")
    a("open Real")
    a("")
    a("noncomputable section")
    a(f"namespace {ns}")
    a("")
    for j in range(1, jmax + 1):
        a(emit_dterm(ai, bi, j))
        a("")
    a(f"end {ns}")
    return "\n".join(A) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cell', type=int, default=0)
    ap.add_argument('--jmax', type=int, default=K - 1)
    ap.add_argument('--out', default=OUT)
    args = ap.parse_args()
    cover = json.load(open('/tmp/imcells_cover.json'))
    ai, bi = cover[args.cell][0], cover[args.cell][1]
    text = emit_deriv_module(args.cell, ai, bi, args.jmax)
    path = os.path.join(args.out, f"OnlineZetaJ1ImCell{args.cell:02d}.lean")
    with open(path, 'w') as f:
        f.write(text)
    print(f"wrote {path} ({len(text.splitlines())} lines, jmax={args.jmax})")


if __name__ == '__main__':
    main()
