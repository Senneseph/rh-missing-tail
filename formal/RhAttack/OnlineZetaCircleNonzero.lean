/- NO RH CLAIM. Phase 2 N2 assembly: the zeta function has no zero at any
   point of the disk circle `|s - C| = R` with `C = 1/2 + 707/50/2 I` and
   `R = (sqrt 502349 + 1)/100`.  Case analysis on the circle:
     - `Re s ≤ 0`: the functional-equation left arc (OnlineZetaCircleLeft);
     - `0 < Re s ≤ 1` and `T0 ≤ Im s`: the certified upper band
       (OnlineZetaArcMain, K = 50 eta-Euler separation);
     - `0 < Re s ≤ 1` and `Im s < T0`: circle geometry forces
       `Im s ∈ [-3/100, -1/100]`, the thin band closed by the K = 3
       eta-Euler engine (OnlineZetaBandNonzero), with the denominator
       `1 - 2^{1-s} ≠ 0` re-certified on this arc via the `2πn` lattice;
     - `1 ≤ Re s`: Mathlib `riemannZeta_ne_zero_of_one_le_re`.
   Every numeric constant is an exact rational replayed by
   `norm_num`/`linarith`/`nlinarith`; nothing is proved by float arithmetic.
-/
import Mathlib
import RhAttack.OnlineZetaDiskGeom
import RhAttack.OnlineZetaCircleLeft
import RhAttack.OnlineZetaBandNonzero
import RhAttack.OnlineZetaArcMain

open Real Complex OnlineZetaDiskGeom

noncomputable section
namespace OnlineZetaCircleNonzero

/-! ## 1. circle geometry on the lower middle arc -/

lemma im_le_neg_hundredth {s : ℂ} (hs : s ∈ Metric.sphere C R)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (him : s.im < T0) :
    s.im ≤ -(1/100) := by
  have hT02 : T02 = 707/100 := by norm_num [T02, T0]
  have hsq := OnlineZetaArcMain.sphere_sq hs
  have h1 : (s.re - 1/2)^2 ≤ 1/4 := by nlinarith
  have h2 : R^2 - 1/4 ≤ (s.im - T02)^2 := by linarith
  have h3 : (708/100:ℝ)^2 ≤ R^2 - 1/4 := by
    rw [OnlineZetaArcMain.R_sq_expand]
    have hs5 : (707/100:ℝ) ≤ Real.sqrt (502349/10000) :=
      OnlineZetaArcMain.le_sqrt_of_sq_le (by norm_num)
    linarith
  have h4 : s.im - T02 < 708/100 := by
    have hT : T0 = 2 * T02 := T02_mul2.symm
    linarith [him, hT02]
  have h6 : (708/100:ℝ) ≤ |s.im - T02| := by
    have h7 : Real.sqrt (R^2 - 1/4) ≤ Real.sqrt ((s.im - T02)^2) :=
      Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq_eq_abs] at h7
    have h8 : (708/100:ℝ) ≤ Real.sqrt (R^2 - 1/4) := by
      have e : Real.sqrt ((708/100:ℝ)^2) = 708/100 := Real.sqrt_sq (by norm_num)
      rw [← e]
      exact Real.sqrt_le_sqrt h3
    linarith
  rcases le_total 0 (s.im - T02) with hge | hge
  · have h7 : |s.im - T02| = s.im - T02 := abs_of_nonneg hge
    linarith [h6, h4]
  · have h7 : |s.im - T02| = -(s.im - T02) := abs_of_nonpos hge
    linarith [h6, hT02]

lemma im_ge_neg_three_hundredth {s : ℂ} (hs : s ∈ Metric.sphere C R) :
    -(3/100:ℝ) ≤ s.im := by
  have hT02 : T02 = 707/100 := by norm_num [T02, T0]
  have hsq := OnlineZetaArcMain.sphere_sq hs
  have h1 : (s.im - T02)^2 ≤ R^2 := by linarith [sq_nonneg (s.re - 1/2)]
  have h2 : |s.im - T02| ≤ R := by
    have e1 : Real.sqrt ((s.im - T02)^2) ≤ Real.sqrt (R^2) :=
      Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt R_pos)] at e1
    exact e1
  have := R_lt_71
  linarith [abs_le.mp h2, hT02]

lemma im_abs_le_three_hundredth {s : ℂ} (hs : s ∈ Metric.sphere C R)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (him : s.im < T0) :
    |s.im| ≤ 3/100 := by
  have hlo := im_le_neg_hundredth hs hσ0 hσ1 him
  have hhi := im_ge_neg_three_hundredth hs
  rw [abs_of_nonpos (by linarith)]
  linarith

/-! ## 2. the denominator on the lower arc -/

lemma one_sub_two_cpow_ne_zero_lower {s : ℂ} (hs : s ∈ Metric.sphere C R)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (him : s.im < T0) :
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
  have hneq : s.im * Real.log 2 = -(n:ℝ) * (2 * Real.pi) := by linarith
  have himlo : s.im ≤ -(1/100) := im_le_neg_hundredth hs hσ0 hσ1 him
  have himhi : -(3/100:ℝ) ≤ s.im := im_ge_neg_three_hundredth hs
  have hlogpos : (0:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hhi : s.im * Real.log 2 < (0:ℝ) :=
    mul_neg_of_neg_of_pos (by linarith) hlogpos
  have hlo : (-(0.0208):ℝ) < s.im * Real.log 2 := by
    have h1 : (-(3/100):ℝ) * Real.log 2 ≤ s.im * Real.log 2 :=
      mul_le_mul_of_nonneg_right himhi (by linarith [Real.log_two_gt_d9])
    have h2 : (-(0.0208):ℝ) < (-(3/100):ℝ) * Real.log 2 := by
      linarith [Real.log_two_lt_d9]
    linarith
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Int.cast_zero, zero_mul, neg_zero] at hneq
    linarith
  · have hnn : n ≤ -1 ∨ 1 ≤ n := by omega
    rcases hnn with hq | hq
    · have h1 : (n:ℝ) ≤ -1 := by exact_mod_cast hq
      have h2 : (2:ℝ) * Real.pi ≤ -(n:ℝ) * (2 * Real.pi) := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) ≤ -(n:ℝ))
          (by linarith [Real.pi_pos] : (0:ℝ) ≤ 2 * Real.pi)
        linarith
      linarith [Real.pi_gt_d20]
    · have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hq
      have h2 : -(n:ℝ) * (2 * Real.pi) ≤ -(2:ℝ) * Real.pi := by
        have := mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ (n:ℝ))
          (by linarith [Real.pi_pos] : (0:ℝ) ≤ 2 * Real.pi)
        linarith
      linarith [Real.pi_gt_d20]

/-! ## 3. the N2 assembly -/

theorem zeta_nonzero_circle (s : ℂ) (hs : s ∈ Metric.sphere C R) :
    riemannZeta s ≠ 0 := by
  by_cases hσ0 : s.re ≤ 0
  · exact OnlineZetaCircleLeft.zeta_nonzero_circle_left hs hσ0
  by_cases hσ1 : s.re ≤ 1
  · by_cases him : T0 ≤ s.im
    · exact OnlineZetaArcMain.zeta_nonzero_upper_band s hs (by linarith) hσ1 him
    · exact OnlineZetaBandNonzero.zeta_nonzero_band s (by linarith) hσ1
        (im_abs_le_three_hundredth hs (by linarith) hσ1 (by linarith))
        (one_sub_two_cpow_ne_zero_lower hs (by linarith) hσ1 (by linarith))
  · exact riemannZeta_ne_zero_of_one_le_re (by linarith)

end OnlineZetaCircleNonzero
end
