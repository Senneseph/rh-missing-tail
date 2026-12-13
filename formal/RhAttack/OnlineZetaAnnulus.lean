import Mathlib
import RhAttack.OnlineZetaDiskGeom

/-
NO RH CLAIM.  Phase 3 / N1 / J1c: the LEFT HALF-DISK is zero-free.

The functional-equation route of `OnlineZetaCircleLeft.zeta_nonzero_circle_left`
uses sphere membership only to exclude the trivial zeros `s = -2k`.  Inside
the open disk those are already excluded by distance: `‖-2k - C‖ ≥
sqrt(562349/10000) > 71/10 > R` for integers `k ≥ 1`, and `ζ 0 = -1/2 ≠ 0`
covers `k = 0`.  Hence the nonvanishing extends from the left arc to the
whole left half-disk `{z | z.re ≤ 0, ‖z - C‖ < R}`, which is the region
needed for the N1 annulus nonvanishing (Jensen route, see the scope doc).

Route: for `z.re ≤ 0`, `z ≠ 0`, Mathlib's `riemannZeta_one_sub` (applied at
`w = 1 - z`) gives

    ζ(z) = 2 · (2π)^{-(1-z)} · Γ(1-z) · cos(π(1-z)/2) · ζ(1-z),

with `(1 - z).re = 1 - z.re ≥ 1`, so every factor is nonzero: `cos` vanishes
only at `z = -2k` (`k : ℤ`), excluded as above.  All constants exact.
-/

namespace OnlineZetaAnnulus

open Complex Real OnlineZetaDiskGeom

/-! ## 1. The trivial zeros are far from the disk center -/

lemma norm_sq_neg_two_mul_sub_C (k : ℤ) (hk : 1 ≤ k) :
    (562349 / 10000 : ℝ) ≤ ‖(-(2 * (k : ℂ)) - C)‖ ^ 2 := by
  have h1 : ‖(-(2 * (k : ℂ)) - C)‖ ^ 2
      = Complex.normSq (-(2 * (k : ℂ)) - C) := by
    rw [Complex.normSq_eq_norm_sq]
  rw [h1, Complex.normSq_apply]
  have hCr : C.re = 1 / 2 := by simp [C]
  have hCi : C.im = T02 := by simp [C]
  have hr : (-(2 * (k : ℂ)) - C).re = -(2 * (k : ℝ)) - 1 / 2 := by
    simp only [neg_re, sub_re, mul_re, intCast_re, intCast_im, re_ofNat, im_ofNat,
      hCr]
    ring
  have hi : (-(2 * (k : ℂ)) - C).im = -T02 := by
    simp only [neg_im, sub_im, mul_im, intCast_re, intCast_im, re_ofNat, im_ofNat,
      hCi]
    ring
  rw [hr, hi]
  have hk' : (2 : ℝ) ≤ 2 * (k : ℝ) := by
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hT : T02 = 707 / 100 := by norm_num [T02, T0]
  rw [hT]
  nlinarith

lemma triv_zero_dist (k : ℤ) (hk : 1 ≤ k) : R < ‖(-(2 * (k : ℂ)) - C)‖ := by
  have h1 : (562349 / 10000 : ℝ) ≤ ‖(-(2 * (k : ℂ)) - C)‖ ^ 2 :=
    norm_sq_neg_two_mul_sub_C k hk
  have hR2 : R ^ 2 < (562349 / 10000 : ℝ) := by
    have hR0 : 0 < R := R_pos
    have h := R_lt_71
    nlinarith
  by_contra hcon
  rw [not_lt] at hcon
  have h2 : ‖(-(2 * (k : ℂ)) - C)‖ ^ 2 ≤ R ^ 2 := by
    nlinarith [norm_nonneg (-(2 * (k : ℂ)) - C)]
  linarith

/-! ## 2. The left half-disk is zero-free -/

theorem zeta_nonzero_left_disk {z : ℂ} (hσ : z.re ≤ 0) (hz : ‖z - C‖ < R) :
    riemannZeta z ≠ 0 := by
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
      have hR : (π / 2 : ℂ) * (2 * (k : ℂ) + 1) = (2 * (k : ℂ) + 1) * π / 2 := by ring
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
        rw [hz_eq] at hz
        linarith [triv_zero_dist k hk1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hzpow) hGamma) hcos) hz1

end OnlineZetaAnnulus
