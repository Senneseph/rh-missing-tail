#!/usr/bin/env python3
"""Emit /tmp/mainmech.lean — mechanism tests for the 5e-part-3 main module (v2)."""

tlo0 = "70750124705200362326334980666574141650791/5000000000000000000000000000000000000000"
thi0 = "141541616946361043367562888077743181238881/10000000000000000000000000000000000000000"

worst = open('/tmp/worst_hi.txt').read().strip()
p0rehi = open('/tmp/p0_rehi.txt').read().strip()

src = f"""import Mathlib
import RhAttack.OnlineZetaDiskGeom
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaEtaUpperBand
import RhAttack.OnlineZetaEtaSeparation
import RhAttack.OnlineZetaGammaUpperBand
import RhAttack.OnlineZetaArcPieceBase

open Real Complex OnlineZetaDiskGeom

noncomputable section
namespace MechTest

set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option linter.style.whitespace false
set_option linter.style.show false

/-! ## 1. sqrt helpers (numeric form: no Δ/T02 atoms inside products) -/

lemma le_sqrt_of_sq_le {{a b : ℝ}} (h : a^2 ≤ b) : a ≤ Real.sqrt b := by
  by_cases ha : 0 ≤ a
  · rw [← Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt h
  · exact le_trans (le_of_lt (lt_of_not_ge ha)) (Real.sqrt_nonneg _)

lemma sqrt_le_of_le_sq {{b c : ℝ}} (hc : 0 ≤ c) (h : b ≤ c^2) :
    Real.sqrt b ≤ c := by
  rw [← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt h

lemma R_sq_expand :
    R^2 = 502349/10000 + Real.sqrt (502349/10000) * (1/50) + 1/10000 := by
  have e1 : (1/4 + T02^2 : ℝ) = 502349/10000 := by norm_num [T02, T0]
  have e2 : Δ = (1/100 : ℝ) := by norm_num [Δ]
  have h : R = Real.sqrt (502349/10000) + 1/100 := by
    rw [show R = Real.sqrt (1/4 + T02^2) + Δ from rfl, e1, e2]
  rw [h, add_sq, Real.sq_sqrt (by positivity)]
  ring

/-- `q ≤ √(502349/10000)/50` from the exact squared check `q² ≤ 502349/25000000`. -/
lemma qd_le {{q : ℝ}} (hq : q^2 ≤ 502349/25000000) :
    q ≤ Real.sqrt (502349/10000) * (1/50) := by
  by_cases hq0 : 0 ≤ q
  · have h2 : (0:ℝ) ≤ Real.sqrt (502349/10000) * (1/50) := by positivity
    calc q = Real.sqrt (q^2) := (Real.sqrt_sq hq0).symm
      _ ≤ Real.sqrt ((Real.sqrt (502349/10000) * (1/50))^2) := by
            apply Real.sqrt_le_sqrt
            have e : (502349/10000 : ℝ) * (1/50)^2 = 502349/25000000 := by norm_num
            rw [mul_pow, Real.sq_sqrt (by positivity), e]
            exact hq
      _ = Real.sqrt (502349/10000) * (1/50) := Real.sqrt_sq h2
  · exact le_trans (le_of_lt (lt_of_not_ge hq0)) (by positivity)

/-- `√(502349/10000)/50 ≤ q` from `q ≥ 0` and the exact squared check (other direction). -/
lemma qd_ge {{q : ℝ}} (hq0 : 0 ≤ q) (hq : 502349/25000000 ≤ q^2) :
    Real.sqrt (502349/10000) * (1/50) ≤ q := by
  have h1 : Real.sqrt (502349/25000000) ≤ Real.sqrt (q^2) := Real.sqrt_le_sqrt hq
  have h2 : Real.sqrt (502349/25000000) = Real.sqrt (502349/10000) * (1/50) := by
    have e : (502349/25000000 : ℝ) = (502349/10000) * (1/50)^2 := by norm_num
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [h2, Real.sqrt_sq hq0] at h1
  exact h1

/-! ## 2. sphere consequences -/

example {{s : ℂ}} (hs : s ∈ Metric.sphere C R) :
    (s.re - 1/2)^2 + (s.im - T02)^2 = R^2 := by
  have hd : ‖s - C‖ = R := by
    rw [← Complex.dist_eq]
    exact Metric.mem_sphere.mp hs
  have hsq : ‖s - C‖^2 = R^2 := by rw [hd]
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
  have hre : (s - C).re = s.re - 1/2 := by
    simp [C, T02, T0]
  have him2 : (s - C).im = s.im - T02 := by
    simp [C, T02, T0]
  rw [hre, him2] at hsq
  exact hsq

example {{s : ℂ}} (hs : s ∈ Metric.sphere C R) (him : T0 ≤ s.im) :
    s.im = T02 + Real.sqrt (R^2 - (s.re - 1/2)^2) := by
  have hsq : (s.re - 1/2)^2 + (s.im - T02)^2 = R^2 := by
    have hd : ‖s - C‖ = R := by
      rw [← Complex.dist_eq]
      exact Metric.mem_sphere.mp hs
    have h2 : ‖s - C‖^2 = R^2 := by rw [hd]
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h2
    have hre : (s - C).re = s.re - 1/2 := by simp [C, T02, T0]
    have him2 : (s - C).im = s.im - T02 := by simp [C, T02, T0]
    rw [hre, him2] at h2
    exact h2
  have hnonneg : 0 ≤ s.im - T02 := by
    have hT : T0 = 2 * T02 := T02_mul2.symm
    linarith [him, T02_pos]
  have hsq2 : (s.im - T02)^2 = R^2 - (s.re - 1/2)^2 := by linarith
  have e1 : s.im = T02 + (s.im - T02) := by ring
  have e2 : s.im - T02 = Real.sqrt ((s.im - T02)^2) := (Real.sqrt_sq hnonneg).symm
  rw [e1, e2, hsq2]

example {{s : ℂ}} (hs : s ∈ Metric.sphere C R) (him : T0 ≤ s.im) :
    s.im ≤ 709/50 ∧ s.im < 1417/100 := by
  have hd : ‖s - C‖ = R := by
    rw [← Complex.dist_eq]
    exact Metric.mem_sphere.mp hs
  have hsq : ‖s - C‖^2 = R^2 := by rw [hd]
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
  have hre : (s - C).re = s.re - 1/2 := by simp [C, T02, T0]
  have him2 : (s - C).im = s.im - T02 := by simp [C, T02, T0]
  rw [hre, him2] at hsq
  have h1 : 0 ≤ s.im - T02 := by
    have hT : T0 = 2 * T02 := T02_mul2.symm
    linarith [him, T02_pos]
  have h2 : (s.im - T02)^2 ≤ R^2 := by linarith [sq_nonneg (s.re - 1/2)]
  have h3 : s.im - T02 ≤ R := by nlinarith [h1, h2, R_pos]
  have hT02 : T02 = 707/100 := by norm_num [T02, T0]
  constructor
  · have := R_lt_71
    linarith
  · have := R_lt_71
    linarith

/-! ## 3. piece0 tau-membership -/

example {{σ : ℝ}} (hσ : σ ∈ Set.Icc (0:ℝ) (1/16)) :
    T02 + Real.sqrt (R^2 - (σ - 1/2)^2) ∈
      Set.Icc ({tlo0}:ℝ) ({thi0}:ℝ) := by
  have hsqlo : (49/256:ℝ) ≤ (σ - 1/2)^2 := by
    have e : (σ - 1/2)^2 - 49/256 = (σ - 1/16) * (σ + 1/16 - 1) := by ring
    have h1 : σ - 1/16 ≤ (0:ℝ) := by linarith [hσ.2]
    have h2 : σ + 1/16 - 1 ≤ (0:ℝ) := by linarith [hσ.2]
    nlinarith
  have hsqhi : (σ - 1/2)^2 ≤ (1/4:ℝ) := by
    have e : 1/4 - (σ - 1/2)^2 = (0 - σ) * (0 + σ - 1) := by ring
    have h1 : (0:ℝ) - σ ≤ 0 := by linarith [hσ.1]
    have h2 : 0 + σ - 1 ≤ (0:ℝ) := by linarith [hσ.2]
    nlinarith
  constructor
  · have h1 : ({tlo0}:ℝ) - T02 ≤ Real.sqrt (R^2 - 1/4) := by
      apply le_sqrt_of_sq_le
      rw [R_sq_expand]
      simp only [T02, T0]
      have hq := qd_le (by norm_num :
        ((({tlo0}:ℝ) - 707/100)^2 + 1/4 - 502349/10000 - 1/10000)^2
          ≤ 502349/25000000)
      linarith
    have h2 : Real.sqrt (R^2 - 1/4) ≤ Real.sqrt (R^2 - (σ - 1/2)^2) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  · have h1 : Real.sqrt (R^2 - 49/256) ≤ ({thi0}:ℝ) - T02 := by
      apply sqrt_le_of_le_sq (by norm_num [T02, T0])
      rw [R_sq_expand]
      simp only [T02, T0]
      have hq := qd_ge (by norm_num :
        (0:ℝ) ≤ (({thi0}:ℝ) - 707/100)^2 - 502349/10000 - 1/10000 + 49/256) (by norm_num :
        502349/25000000
          ≤ ((({thi0}:ℝ) - 707/100)^2 - 502349/10000 - 1/10000 + 49/256)^2)
      linarith
    have h2 : Real.sqrt (R^2 - (σ - 1/2)^2) ≤ Real.sqrt (R^2 - 49/256) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith

/-! ## 4. hden -/

example {{s : ℂ}} (hs : s ∈ Metric.sphere C R)
    (him : T0 ≤ s.im) :
    1 - (2:ℂ)^(1-s) ≠ 0 := by
  intro h
  have h2 : (2:ℂ)^(1-s) = 1 := (sub_eq_zero.mp h).symm
  have hlog : Complex.log (2:ℂ) = (Real.log 2 : ℂ) := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.ofReal_re]
      congr 1
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ))]
    · rw [Complex.log_im, Complex.ofReal_im]
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0), hlog] at h2
  rw [Complex.exp_eq_one_iff] at h2
  obtain ⟨n, hn⟩ := h2
  have hpi : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
      = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hpi] at hn
  have him3 := congr_arg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
    Complex.sub_re, Complex.one_im, Complex.one_re, Complex.I_re, Complex.I_im] at him3
  ring_nf at him3
  have hsim : s.im < 1417/100 := by
    have hd : ‖s - C‖ = R := by
      rw [← Complex.dist_eq]
      exact Metric.mem_sphere.mp hs
    have hsq : ‖s - C‖^2 = R^2 := by rw [hd]
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
    have hre : (s - C).re = s.re - 1/2 := by simp [C, T02, T0]
    have him2 : (s - C).im = s.im - T02 := by simp [C, T02, T0]
    rw [hre, him2] at hsq
    have h1 : 0 ≤ s.im - T02 := by
      have hT : T0 = 2 * T02 := T02_mul2.symm
      linarith [him, T02_pos]
    have h2' : (s.im - T02)^2 ≤ R^2 := by linarith [sq_nonneg (s.re - 1/2)]
    have h3 : s.im - T02 ≤ R := by nlinarith [h1, h2', R_pos]
    have hT02 : T02 = 707/100 := by norm_num [T02, T0]
    have := R_lt_71
    linarith
  have hlo : (9.8:ℝ) < s.im * Real.log 2 := by
    have h1 : (707/50:ℝ) * Real.log 2 ≤ s.im * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by simpa [T0] using him) (by linarith [Real.log_two_gt_d9])
    linarith [Real.log_two_gt_d9]
  have hhi : s.im * Real.log 2 < (9.83:ℝ) := by
    have h1 : s.im * Real.log 2 < (1417/100:ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_right hsim (by linarith [Real.log_two_gt_d9])
    linarith [Real.log_two_lt_d9]
  have hneq : s.im * Real.log 2 = -(n:ℝ) * (2 * Real.pi) := by linarith
  have hpi1 : 2 * Real.pi < (6.2832:ℝ) := by linarith [Real.pi_lt_d20]
  have hpi2 : (12.5663:ℝ) < 4 * Real.pi := by linarith [Real.pi_gt_d20]
  by_cases hn0 : 0 ≤ n
  · have hnp : -(n:ℝ) * (2 * Real.pi) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · have hnn : (0:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn0
        linarith
      · linarith [Real.pi_pos]
    linarith
  · have hn1 : n ≤ -1 := by omega
    rcases eq_or_lt_of_le hn1 with hq | hq
    · subst hq
      simp only [Int.cast_neg, Int.cast_one] at hneq
      linarith
    · have hn2 : n ≤ -2 := by omega
      have hge : (4:ℝ) * Real.pi ≤ -(n:ℝ) * (2 * Real.pi) := by
        have h1 : (2:ℝ) ≤ -(n:ℝ) := by
          have hcn : (n:ℝ) ≤ -2 := by exact_mod_cast hn2
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1
          (by linarith [Real.pi_pos] : (0:ℝ) ≤ 2 * Real.pi)
        linarith
      linarith

/-! ## 5. hsep assembly -/

example {{s : ℂ}} (hE : ‖OnlineZetaEta6.etaEuler s 50‖ ≥ 1/100)
    (hs : s ∈ Metric.sphere C R) (hσ : 0 < s.re) (hσ1 : s.re ≤ 1) (him : T0 ≤ s.im) :
    ‖OnlineZetaEta6.etaEuler s 50‖
      > (1/2:ℝ)^50 * (1/(s.re + 50) + Real.exp (-1)) / ‖Complex.Gamma s‖ := by
  have him100 : (1414:ℝ)/100 ≤ s.im := by
    have hT : T0 = (1414:ℝ)/100 := by norm_num [T0]
    linarith
  have him118 : s.im ≤ 709/50 := by
    have hd : ‖s - C‖ = R := by
      rw [← Complex.dist_eq]
      exact Metric.mem_sphere.mp hs
    have hsq : ‖s - C‖^2 = R^2 := by rw [hd]
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
    have hre : (s - C).re = s.re - 1/2 := by simp [C, T02, T0]
    have him2 : (s - C).im = s.im - T02 := by simp [C, T02, T0]
    rw [hre, him2] at hsq
    have h1 : 0 ≤ s.im - T02 := by
      have hT : T0 = 2 * T02 := T02_mul2.symm
      linarith [him, T02_pos]
    have h2 : (s.im - T02)^2 ≤ R^2 := by linarith [sq_nonneg (s.re - 1/2)]
    have h3 : s.im - T02 ≤ R := by nlinarith [h1, h2, R_pos]
    have hT02 : T02 = 707/100 := by norm_num [T02, T0]
    have := R_lt_71
    linarith
  have hG : ‖Complex.Gamma s‖ > 41/10^15 :=
    OnlineZetaGammaUpperBand.norm_Gamma_upper_band hσ hσ1 him100 him118
  have hGpos : (0:ℝ) < ‖Complex.Gamma s‖ := by linarith
  have h1 : 1/(s.re + 50) < 1/50 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hexp : Real.exp (-1) < (0.3678794412:ℝ) := Real.exp_neg_one_lt_d9
  have h2 : (1/2:ℝ)^50 * (1/(s.re + 50) + Real.exp (-1))
      < (1/2:ℝ)^50 * ((1:ℝ)/50 + 0.3678794412) :=
    mul_lt_mul_of_pos_left (add_lt_add h1 hexp) (by positivity)
  have h3 : (1/2:ℝ)^50 * (1/(s.re + 50) + Real.exp (-1)) / ‖Complex.Gamma s‖
      < (1/2:ℝ)^50 * ((1:ℝ)/50 + 0.3678794412) / ‖Complex.Gamma s‖ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right h2 (inv_pos.mpr hGpos)
  have hinv : (‖Complex.Gamma s‖)⁻¹ < (41/10^15 : ℝ)⁻¹ := by
    rw [← one_div, ← one_div]
    exact (one_div_lt_one_div hGpos (by norm_num)).mpr hG
  have h4 : (1/2:ℝ)^50 * ((1:ℝ)/50 + 0.3678794412) / ‖Complex.Gamma s‖
      < (1/2:ℝ)^50 * ((1:ℝ)/50 + 0.3678794412) / (41/10^15) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left hinv (by positivity)
  have h5 : (1/2:ℝ)^50 * ((1:ℝ)/50 + 0.3678794412) / (41/10^15) < 1/100 := by
    norm_num
  linarith

/-! ## 6. norm_num timing on component literals -/

example : {worst} ≥ 21/2000 := by norm_num

example : {p0rehi} ≤ -(21/2000) := by norm_num

end MechTest
end
"""

open('/tmp/mainmech.lean', 'w').write(src)
print("wrote /tmp/mainmech.lean", len(src), "bytes")
