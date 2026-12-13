#!/usr/bin/env python3
"""cert5e2_emit_pieces.py — emit the 39 certified per-piece modules
`formal/RhAttack/OnlineZetaArcPieceNN.lean` (NN = 00..38) for increment 5e
part 2.  NO RH CLAIM: numerical certificate machinery for the local program.

Every emitted constant is an exact Fraction taken from cert5e2_pieces.py
(which re-derives everything from cert5e2_gen.LB / cert5e2_centers.center_data).
The generated Lean only replays `norm_num`/`linarith` over these exact
rationals; nothing is proved by float arithmetic.

Per-piece module layout:
  term_J  (J = 1..49): component enclosures for summand J, assembled from
          log bracket (OnlineZetaArcCertBase), exp window (PieceBase
          exp_window_mem_Icc at the 1e-4 grid point zr), trig quadratics
          (cos/sin_quad_mem_Icc around the 1/113 center) and the certified
          center evaluations (OnlineZetaArcCenters.center_eval_J).
  ploF/phiF/ploG/phiG : 50-branch match functions collecting per-term brackets.
  piece  : sum_mem_Icc over range 50 + norm_num sum evaluation, giving the
          certified component brackets [LoRe,HiRe] / [LoIm,HiIm] of the
          binomially-collapsed etaEuler partial sum on the sigma-piece.

Reproduce with:  python3 scripts/rh/cert5e2_emit_pieces.py
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F

import cert5e2_pieces as P

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.normpath(os.path.join(HERE, '..', '..', 'formal', 'RhAttack'))


def lit(x):
    assert isinstance(x, F), x
    return f"({x.numerator}/{x.denominator}:ℝ)"


def hmlo_tactic(td):
    """(term_mode, tactic_lines) proving mlo <= |y| from the straddle/sign case."""
    ylo, yhi = td['ylo'], td['yhi']
    if ylo <= 0 <= yhi:
        # mlo = 0 here; the literal (0/1:ℝ) does not unify with the 0 in
        # `abs_nonneg _ : 0 ≤ |y|`, so close the bracket goal with simp.
        return (False, ["simp"])
    if ylo > 0:
        return (False, ["rw [abs_of_nonneg (by linarith [hy.1])]",
                        "linarith [hy.1]"])
    assert yhi < 0
    return (False, ["rw [abs_of_nonpos (by linarith [hy.2])]",
                    "linarith [hy.2]"])


def emit_term(ai, bi, j):
    td = P.term_data(ai, bi, j)
    cj = td['cj']
    kcj = (-1) ** j * cj
    kcjim = (-1) ** (j + 1) * cj
    elo, ehi = td['elo'], td['ehi']
    wlo_r, whi_r = min(kcj * elo, kcj * ehi), max(kcj * elo, kcj * ehi)
    wlo_i, whi_i = min(kcjim * elo, kcjim * ehi), max(kcjim * elo, kcjim * ehi)
    plo_r, phi_r = td['re']
    plo_i, phi_i = td['im']
    L = f"Real.log ((↑({j}:ℕ):ℝ) + 1)"
    LL = f"({L})"
    X = f"t * {LL}"
    Y = f"{X} - {lit(td['chat'])}"
    Yp = f"({Y})"
    Xp = f"({X})"
    A = []
    a = A.append
    a(f"theorem term_{j} (σ t : ℝ) (hσ : σ ∈ Set.Icc {lit(td['sa'])} {lit(td['sb'])})")
    a(f"    (ht : t ∈ Set.Icc {lit(td['tlo'])} {lit(td['thi'])}) :")
    a(f"    OnlineZetaArcPiece.sreTerm {j} σ t ∈ Set.Icc {lit(plo_r)} {lit(phi_r)} ∧")
    a(f"    OnlineZetaArcPiece.simTerm {j} σ t ∈ Set.Icc {lit(plo_i)} {lit(phi_i)} := by")
    a(f"  have hL : {LL} ∈ Set.Icc {lit(td['llo'])} {lit(td['lhi'])} := by")
    a(f"    rw [show ((↑({j}:ℕ):ℝ) + 1) = ({j + 1}:ℝ) by norm_num]")
    a(f"    exact OnlineZetaArcCert.log_bound_{j + 1}")
    a(f"  have hq : σ * {LL} ∈ Set.Icc {lit(td['qlo'])} {lit(td['qhi'])} :=")
    a(f"    Set.Icc_subset_Icc (by norm_num) (by norm_num)")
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
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(td['tlo'])} {lit(td['thi'])}"
      f" {lit(td['llo'])} {lit(td['lhi'])} t {LL} ht hL)")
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
    a(f"  have hcosx : Real.cos {Xp} ∈ Set.Icc {lit(td['cx_lo'])} {lit(td['cx_hi'])} := by")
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
    a(f"  have hsinx : Real.sin {Xp} ∈ Set.Icc {lit(td['sx_lo'])} {lit(td['sx_hi'])} := by")
    a(f"    have hxy : {X} = {lit(td['chat'])} + {Yp} := by linarith")
    a("    rw [hxy, Real.sin_add]")
    a(f"    have hA := OnlineZetaArcPiece.mul_mem_Icc {lit(td['b1'])} {lit(td['b2'])}"
      f" {lit(td['cy_lo'])} {lit(td['cy_hi'])}")
    a(f"      (Real.sin {lit(td['chat'])}) (Real.cos {Yp}) hsa hcy")
    a(f"    have hB := OnlineZetaArcPiece.mul_mem_Icc {lit(td['a1'])} {lit(td['a2'])}"
      f" {lit(td['sy_lo'])} {lit(td['sy_hi'])}")
    a(f"      (Real.cos {lit(td['chat'])}) (Real.sin {Yp}) hca hsy")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a("      (OnlineZetaArcPiece.add_mem_Icc _ _ _ _ _ _ hA hB)")
    a(f"  have hc : (-1:ℝ)^({j}:ℕ) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50"
      f" = {lit(kcj)} := by")
    a("    norm_num [OnlineZetaEtaUpperBand.etaBinomCoeff, Finset.sum_Ico_eq_sum_range,")
    a("      Finset.sum_range_succ, Nat.choose]")
    a(f"  have hcim : (-1:ℝ)^(({j}:ℕ)+1) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50"
      f" = {lit(kcjim)} := by")
    a("    norm_num [OnlineZetaEtaUpperBand.etaBinomCoeff, Finset.sum_Ico_eq_sum_range,")
    a("      Finset.sum_range_succ, Nat.choose]")
    a(f"  have hw : (-1:ℝ)^({j}:ℕ) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50 *")
    a(f"      Real.exp (-(σ * {LL})) ∈ Set.Icc {lit(wlo_r)} {lit(whi_r)} := by")
    a("    rw [hc]")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(kcj)} {lit(kcj)} {lit(elo)} {lit(ehi)}"
      " _ _ ⟨le_rfl, le_rfl⟩ hex)")
    a(f"  have hwim : (-1:ℝ)^(({j}:ℕ)+1) * OnlineZetaEtaUpperBand.etaBinomCoeff {j} 50 *")
    a(f"      Real.exp (-(σ * {LL})) ∈ Set.Icc {lit(wlo_i)} {lit(whi_i)} := by")
    a("    rw [hcim]")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(kcjim)} {lit(kcjim)} {lit(elo)} {lit(ehi)}"
      " _ _ ⟨le_rfl, le_rfl⟩ hex)")
    a("  refine ⟨?_, ?_⟩")
    a("  · simp only [OnlineZetaArcPiece.sreTerm]")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(wlo_r)} {lit(whi_r)}"
      f" {lit(td['cx_lo'])} {lit(td['cx_hi'])} _ _ hw hcosx)")
    a("  · simp only [OnlineZetaArcPiece.simTerm]")
    a("    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)")
    a(f"      (OnlineZetaArcPiece.mul_mem_Icc {lit(wlo_i)} {lit(whi_i)}"
      f" {lit(td['sx_lo'])} {lit(td['sx_hi'])} _ _ hwim hsinx)")
    return "\n".join(A)


def emit_piece_module(idx, ai, bi, cache):
    role, clr, lo_re, hi_re, lo_im, hi_im = cache[(ai, bi)]
    ns = f"OnlineZetaArcPiece{idx:02d}"
    sa, sb = P.F(ai, P.DEN), P.F(bi, P.DEN)
    A = []
    a = A.append
    a("/- NO RH CLAIM. Phase 1 increment 5e (part 2): certified component enclosure")
    a(f"   for the binomially-collapsed eta-Euler partial sum on the sigma-piece")
    a(f"   [{ai}/{P.DEN}, {bi}/{P.DEN}] (role `{role}`, clearance {float(clr):.6f}).")
    a("")
    a("   Generated by scripts/rh/cert5e2_emit_pieces.py from the exact Fractions in")
    a("   scripts/rh/cert5e2_pieces.py; Lean only replays norm_num/linarith over these")
    a("   exact rationals.  The brackets below certify |component| >= 1/100 + 1/2000")
    a("   on the piece x arc slice, which is what the eta-separation lemma consumes.")
    a("   -/")
    a("import Mathlib")
    a("import RhAttack.OnlineZetaArcPieceBase")
    a("import RhAttack.OnlineZetaArcCertBase")
    a("import RhAttack.OnlineZetaArcCenters")
    a("")
    a("set_option linter.style.longLine false")
    a("set_option linter.style.whitespace false")
    a("-- generated code: defensive simp args and a file-wide heartbeat budget")
    a("set_option linter.unusedSimpArgs false")
    a("set_option linter.style.setOption false")
    a("set_option maxHeartbeats 3200000")
    a("")
    a("open Real")
    a("")
    a("noncomputable section")
    a(f"namespace {ns}")
    a("")
    for j in range(1, 50):
        a(emit_term(ai, bi, j))
        a("")
    # match functions collecting per-term brackets
    j0r = P.j0_term('re')
    j0i = P.j0_term('im')
    for name, comp in (('ploF', 're'), ('phiF', 're'), ('ploG', 'im'), ('phiG', 'im')):
        j0 = j0r if comp == 're' else j0i
        idxk = 0 if name.startswith('plo') else 1
        a(f"def {name} : ℕ → ℝ")
        a(f"  | 0 => {lit(j0[idxk])}")
        for j in range(1, 50):
            td = P.term_data(ai, bi, j)
            plo, phi = td[comp]
            v = plo if name.startswith('plo') else phi
            a(f"  | {j} => {lit(v)}")
        a("  | _ => 0")
        a("")
    # piece theorem
    a(f"theorem piece (σ t : ℝ) (hσ : σ ∈ Set.Icc {lit(sa)} {lit(sb)})")
    a(f"    (ht : t ∈ Set.Icc {lit(P.tau_bracket(ai, bi)[0])}"
      f" {lit(P.tau_bracket(ai, bi)[1])}) :")
    a(f"    (∑ j ∈ Finset.range 50, OnlineZetaArcPiece.sreTerm j σ t)"
      f" ∈ Set.Icc {lit(lo_re)} {lit(hi_re)} ∧")
    a(f"    (∑ j ∈ Finset.range 50, OnlineZetaArcPiece.simTerm j σ t)"
      f" ∈ Set.Icc {lit(lo_im)} {lit(hi_im)} := by")
    a("  have hterm : ∀ j ∈ Finset.range 50,")
    a("      OnlineZetaArcPiece.sreTerm j σ t ∈ Set.Icc (ploF j) (phiF j) ∧")
    a("      OnlineZetaArcPiece.simTerm j σ t ∈ Set.Icc (ploG j) (phiG j) := by")
    a("    intro j hj")
    a("    fin_cases hj")
    a("    · simp only [ploF, phiF, ploG, phiG]")
    a("      constructor")
    a("      · simp only [OnlineZetaArcPiece.sreTerm]")
    a("        have h1 : Real.log ((↑(0:ℕ):ℝ) + 1) = 0 := by simp")
    a("        rw [h1]")
    a("        simp only [mul_zero, Real.exp_zero, Real.cos_zero, mul_one, pow_zero, one_mul]")
    a("        refine ⟨?_, ?_⟩ <;> norm_num [OnlineZetaEtaUpperBand.etaBinomCoeff,")
    a("          Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]")
    a("      · simp only [OnlineZetaArcPiece.simTerm]")
    a("        have h1 : Real.log ((↑(0:ℕ):ℝ) + 1) = 0 := by simp")
    a("        rw [h1]")
    a("        simp only [mul_zero, Real.exp_zero, Real.sin_zero, mul_one, pow_one]")
    a("        refine ⟨?_, ?_⟩ <;> norm_num")
    for j in range(1, 50):
        a(f"    · simp only [ploF, phiF, ploG, phiG]")
        a(f"      exact term_{j} σ t hσ ht")
    a("  have hsum1 : (∑ j ∈ Finset.range 50, ploF j)"
      f" = {lit(lo_re)} := by")
    a("    norm_num [ploF, Finset.sum_range_succ]")
    a("  have hsum2 : (∑ j ∈ Finset.range 50, phiF j)"
      f" = {lit(hi_re)} := by")
    a("    norm_num [phiF, Finset.sum_range_succ]")
    a("  have hsum3 : (∑ j ∈ Finset.range 50, ploG j)"
      f" = {lit(lo_im)} := by")
    a("    norm_num [ploG, Finset.sum_range_succ]")
    a("  have hsum4 : (∑ j ∈ Finset.range 50, phiG j)"
      f" = {lit(hi_im)} := by")
    a("    norm_num [phiG, Finset.sum_range_succ]")
    a("  refine ⟨?_, ?_⟩")
    a("  · refine Set.Icc_subset_Icc (by linarith [hsum1]) (by linarith [hsum2])")
    a("      (OnlineZetaArcPiece.sum_mem_Icc (Finset.range 50)")
    a("        (fun j => OnlineZetaArcPiece.sreTerm j σ t) ploF phiF")
    a("        (fun j hj => (hterm j hj).1))")
    a("  · refine Set.Icc_subset_Icc (by linarith [hsum3]) (by linarith [hsum4])")
    a("      (OnlineZetaArcPiece.sum_mem_Icc (Finset.range 50)")
    a("        (fun j => OnlineZetaArcPiece.simTerm j σ t) ploG phiG")
    a("        (fun j hj => (hterm j hj).2))")
    a("")
    a(f"end {ns}")
    return "\n".join(A) + "\n"


def main():
    only = None
    if len(sys.argv) > 1:
        only = int(sys.argv[1])
    pieces, cache, ok = P.report()
    assert ok, "greedy cover did not certify all pieces"
    for idx, (ai, bi) in enumerate(pieces):
        if only is not None and idx != only:
            continue
        text = emit_piece_module(idx, ai, bi, cache)
        path = os.path.join(OUT, f"OnlineZetaArcPiece{idx:02d}.lean")
        with open(path, 'w') as f:
            f.write(text)
        print(f"wrote {path} ({len(text.splitlines())} lines)")


if __name__ == '__main__':
    main()
