import Mathlib
import RhAttack.OnlineZetaDiskGeom
import RhAttack.OnlineZetaAnnulus
import RhAttack.OnlineZetaPoleRemoved

/-
NO RH CLAIM.  Phase 3 N1 / J1 toolkit: the hand-written (non-generator)
pieces of the 2D annulus nonvanishing J1-in / J1-out.

J1 (scope doc) needs `ffun` zero-free on `{R−η ≤ |z−C| ≤ R}` (inner) and
`{R ≤ |z−C| ≤ R+η'}` (outer).  Each strip splits by `Re z` into:
  - the LEFT piece (`Re ≤ 0`): functional-equation route — this module
    generalizes `OnlineZetaAnnulus.zeta_nonzero_left_disk` from radius `R`
    to any radius `r` with `r² < 562349/10000` (the trivial zeros `-2k`
    satisfy `‖-2k - C‖² ≥ 562349/10000`, so they stay out up to `r < 7.499`);
  - the RIGHT piece (`1 ≤ Re`): Mathlib `riemannZeta_ne_zero_of_one_le_re`;
  - the upper arc (J1a, 39-piece generator re-emit) and the thin band
    (J1b, 2D K=3 engine): separate increments.

The `ffun`-level statements reduce to the `ζ`-level ones via
`ffun s = (s - 1) * ζ s` off `{1}` (`OnlineZetaPoleRemoved.ffun_eq_off_one`)
and `ffun 1 = 1`; on the left piece `z = 1` is impossible (`z.re ≤ 0`).

Every constant is an exact rational replayed by `norm_num`/`linarith`/
`nlinarith`; nothing is proved by float arithmetic.  No `sorry`, no
`admit`, no new axioms.
-/

namespace OnlineZetaJ1Base

open Real Complex OnlineZetaDiskGeom OnlineZetaPoleRemoved

/-! ## 1. the generalized trivial-zero distance -/

lemma triv_zero_dist_of_lt {r : ℝ} (hr : r ^ 2 < 562349 / 10000) (k : ℤ) (hk : 1 ≤ k) :
    r < ‖(-(2 * (k : ℂ)) - C)‖ := by
  have h1 : (562349 / 10000 : ℝ) ≤ ‖(-(2 * (k : ℂ)) - C)‖ ^ 2 :=
    OnlineZetaAnnulus.norm_sq_neg_two_mul_sub_C k hk
  by_cases hr0 : 0 ≤ r
  · have h2 : r ^ 2 < ‖(-(2 * (k : ℂ)) - C)‖ ^ 2 := by linarith
    have h3 : 0 ≤ ‖(-(2 * (k : ℂ)) - C)‖ := norm_nonneg _
    have h4 := Real.sqrt_lt_sqrt (sq_nonneg r) h2
    rwa [Real.sqrt_sq hr0, Real.sqrt_sq h3] at h4
  · rw [not_le] at hr0
    linarith [norm_nonneg (-(2 * (k : ℂ)) - C)]

/-! ## 2. the generalized left half-plane piece -/

lemma zeta_nonzero_left_of_norm_le {r : ℝ} (hr : r ^ 2 < 562349 / 10000)
    {z : ℂ} (hσ : z.re ≤ 0) (hz : ‖z - C‖ ≤ r) : riemannZeta z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [riemannZeta_zero]
    norm_num
  · have hnn : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := by
      intro n hn
      have hre := congr_arg (·.re) hn
      have hlhs : (1 - z : ℂ).re = 1 - z.re := by
        rw [Complex.ofReal_one.symm, sub_re, Complex.ofReal_re]
      have hrhs : (-(n : ℂ)).re = -((n : ℝ)) := by
        simp only [neg_re, natCast_re]
      rw [hlhs, hrhs] at hre
      linarith
    have hsne1 : (1 : ℂ) - z ≠ 1 := by
      intro h
      apply hz0
      linear_combination -h
    have hFE := riemannZeta_one_sub hnn hsne1
    have hrw : (1 : ℂ) - (1 - z) = z := by ring
    rw [hrw] at hFE
    rw [hFE]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hzpow : ((2 * π : ℂ)) ^ (-(1 - z)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) hpi0))
    have hGamma : Complex.Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero hnn
    have hz1 : riemannZeta (1 - z) ≠ 0 := by
      apply riemannZeta_ne_zero_of_one_le_re
      have h : (1 - z).re = 1 - z.re := by
        rw [Complex.ofReal_one.symm, sub_re, Complex.ofReal_re]
      rw [h]
      linarith
    have hcos : Complex.cos (π * (1 - z) / 2) ≠ 0 := by
      intro hc
      rw [Complex.cos_eq_zero_iff] at hc
      obtain ⟨k, hk⟩ := hc
      have hpi : (π / 2 : ℂ) ≠ 0 := div_ne_zero hpi0 (by norm_num)
      have hL : (π / 2 : ℂ) * (1 - z) = π * (1 - z) / 2 := by ring
      have hR : (π / 2 : ℂ) * (2 * (k : ℂ) + 1) = (2 * (k : ℂ) + 1) * π / 2 := by
        ring
      rw [← hL, ← hR] at hk
      have hre : (1 - z : ℂ) = 2 * (k : ℂ) + 1 := mul_left_cancel₀ hpi hk
      have hz_eq : z = -(2 * (k : ℂ)) := by
        have h2' : z = 1 - (2 * (k : ℂ) + 1) := by
          rw [← hre]
          ring
        rw [h2']
        ring
      by_cases hk0 : k = 0
      · apply hz0
        rw [hk0] at hz_eq
        simpa using hz_eq
      · have hk1 : 1 ≤ k := by
          have hre' : z.re = -(2 * (k : ℝ)) := by
            rw [hz_eq]
            simp only [neg_re, mul_re, intCast_re, intCast_im, re_ofNat, im_ofNat]
            ring
          have hkle : (0 : ℝ) ≤ (k : ℝ) := by linarith
          have hki : (0 : ℤ) ≤ k := by exact_mod_cast hkle
          omega
        have hdst : ‖(-(2 * (k : ℂ)) - C)‖ ≤ r := by
          rw [← hz_eq]
          exact hz
        linarith [triv_zero_dist_of_lt hr k hk1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hzpow) hGamma) hcos) hz1

/-! ## 3. the radius certificates -/

lemma R_sq_lt : R ^ 2 < 562349 / 10000 := by
  have hR0 : 0 < R := R_pos
  have h := R_lt_71
  nlinarith

lemma rOut_sq_lt : (R + 3 / 100) ^ 2 < 562349 / 10000 := by
  have h1 : R + 3 / 100 < 713 / 100 := by linarith [R_lt_71]
  have h2 : 0 ≤ R + 3 / 100 := by linarith [R_pos]
  have h3 := mul_self_lt_mul_self h2 h1
  have h4 : (R + 3 / 100) ^ 2 = (R + 3 / 100) * (R + 3 / 100) := by ring
  have h5 : (713 / 100 : ℝ) * (713 / 100) < 562349 / 10000 := by norm_num
  rw [h4]
  linarith

/-! ## 4. the `ffun`-level conversion -/

lemma ffun_ne_zero_of_zeta_ne_zero {s : ℂ} (hs : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    ffun s ≠ 0 := by
  rw [OnlineZetaPoleRemoved.ffun_eq_off_one hs]
  exact mul_ne_zero (sub_ne_zero.mpr hs) hζ

/-! ## 5. the left and right annulus pieces (`ffun` level) -/

lemma ffun_ne_zero_left_of_norm_le {r : ℝ} (hr : r ^ 2 < 562349 / 10000)
    {z : ℂ} (hσ : z.re ≤ 0) (hz : ‖z - C‖ ≤ r) : ffun z ≠ 0 := by
  have hne : z ≠ 1 := by
    intro h
    rw [h] at hσ
    norm_num at hσ
  exact ffun_ne_zero_of_zeta_ne_zero hne (zeta_nonzero_left_of_norm_le hr hσ hz)

lemma ffun_ne_zero_left_annulus_in {z : ℂ} (hσ : z.re ≤ 0) (hz : ‖z - C‖ ≤ R) :
    ffun z ≠ 0 :=
  ffun_ne_zero_left_of_norm_le R_sq_lt hσ hz

lemma ffun_ne_zero_left_annulus_out {z : ℂ} (hσ : z.re ≤ 0)
    (hz : ‖z - C‖ ≤ R + 3 / 100) : ffun z ≠ 0 :=
  ffun_ne_zero_left_of_norm_le rOut_sq_lt hσ hz

lemma ffun_ne_zero_right_of_one_le_re {z : ℂ} (hσ : 1 ≤ z.re) : ffun z ≠ 0 := by
  by_cases hz1 : z = 1
  · rw [hz1, OnlineZetaPoleRemoved.ffun_one]
    exact one_ne_zero
  · exact ffun_ne_zero_of_zeta_ne_zero hz1 (riemannZeta_ne_zero_of_one_le_re hσ)

end OnlineZetaJ1Base
