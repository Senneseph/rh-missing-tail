import Mathlib
import RhAttack.OnlineZetaDiskGeom

/-
honline increment 4 — ζ nonvanishing on the LEFT arc of the disk circle
(`Re s ≤ 0`), the remaining circle arc after:

- `Re s ≥ 9/5` — `OnlineZetaNonvanishing.zeta_norm_lower_re95` (discovery 0515), and
- `1 ≤ Re s` — Mathlib `riemannZeta_ne_zero_of_one_le_re` (pinned v4.33.1,
  `Mathlib/NumberTheory/LSeries/Nonvanishing.lean:411`),

which together cover the whole right side `Re s ≥ 1`.

Route (functional equation, transport orientation): for `Re s ≤ 0` on the
circle, `s ≠ 0` (0 is strictly inside the disk) and `1 - s ≠ -n` (`n : ℕ`),
so Mathlib's `riemannZeta_one_sub` (applied at `1 - s`) gives

    ζ(s) = 2 · (2π)^{-(1-s)} · Γ(1-s) · cos(π(1-s)/2) · ζ(1-s),

with `(1 - s).re = 1 - s.re ≥ 1`. Each factor is then shown nonzero:

- `2`, `(2π)^{-(1-s)}` — `Complex.cpow_ne_zero_iff` + `2π ≠ 0`;
- `Γ(1-s)` — `Complex.Gamma_ne_zero` (`Gamma/Beta.lean:427`, needs `1 - s ≠ -n`);
- `ζ(1-s)` — `riemannZeta_ne_zero_of_one_le_re` at `1 - s.re ≥ 1`;
- `cos(π(1-s)/2)` — `Complex.cos_eq_zero_iff` puts its zeros at
  `1 - s = 2k + 1` (`k : ℤ`), i.e. `s = -2k`; with `s.re ≤ 0` this forces
  `k ≥ 0`, and no such point lies ON the circle: `k = 0` is `s = 0`
  (strictly inside, `cornerDist` + the `1/100` slack), and `k ≥ 1` gives
  `dist C s ≥ sqrt((5/2)^2 + T02^2) > R` (exact rational computation).

NO RH CLAIM: a nonvanishing statement on the circle of the disk, one of
the N2 arcs. All constants exact; no numerical approximation.
-/

namespace OnlineZetaCircleLeft

open Complex Real OnlineZetaDiskGeom

/-! ## 1. Circle geometry facts -/

/-- `0` is strictly inside the disk, hence off the circle
    (`dist 0 C = sqrt(1/4 + T02^2) = R - 1/100 < R`). -/
theorem sphere_ne_zero {s : ℂ} (hs : s ∈ Metric.sphere C R) : s ≠ 0 := by
  intro h
  subst h
  have hdist : dist (0 : ℂ) C = Real.sqrt (1 / 4 + T02 ^ 2) := by
    rw [Complex.dist_eq, cornerDist]
  have hR : R = Real.sqrt (1 / 4 + T02 ^ 2) + 1 / 100 := rfl
  have hne : dist (0 : ℂ) C ≠ R := by
    rw [hdist, hR]
    intro heq
    have hpos : (0 : ℝ) < 1 / 100 := by norm_num
    linarith
  exact hne (Metric.mem_sphere.mp hs)

/-- No negative even integer `-2k` (`k : ℤ`, `k ≥ 0`) lies on the disk
    circle: `k = 0` is the origin (strictly inside), and `k ≥ 1` places the
    point at distance `≥ sqrt((5/2)^2 + T02^2) > R` from the center. -/
theorem sphere_left_arc_off_even_negative_integers
    {s : ℂ} (hs : s ∈ Metric.sphere C R) (hσ : s.re ≤ 0)
    (h : ∃ k : ℤ, s = -(2 * (k : ℂ))) : False := by
  obtain ⟨k, hk⟩ := h
  have hkre : s.re = -2 * (k : ℝ) := by
    rw [hk]
    simp only [neg_re, mul_re, intCast_re, intCast_im, re_ofNat, im_ofNat]
    ring
  have hkneg : 0 ≤ (k : ℤ) := by
    by_contra hcon
    have hk0 : k < 0 := by omega
    have hnegr : (k : ℝ) < 0 := by exact_mod_cast hk0
    have hcontra : 0 < s.re := by
      rw [hkre]
      nlinarith
    linarith
  by_cases hkz : k = 0
  · subst hkz
    have hs0' : s = 0 := by simpa using hk
    subst hs0'
    exact sphere_ne_zero hs rfl
  · have hkp1 : 1 ≤ (k : ℤ) := by
      omega
    -- s = -2k with k ≥ 1:  dist s C = sqrt((2k + 1/2)^2 + T02^2) ≥ sqrt((5/2)^2 + T02^2) > R.
    have h2k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp1
    have hreal : (5 / 2 : ℝ) ≤ 2 * (k : ℝ) + 1 / 2 := by linarith
    have hpow : (5 / 2 : ℝ) ^ 2 ≤ (2 * (k : ℝ) + 1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hreal 2
    have hnorm : dist s C = Real.sqrt ((2 * (k : ℝ) + 1 / 2) ^ 2 + T02 ^ 2) := by
      rw [Complex.dist_eq, hk]
      have hneg : ‖-(2 * (k : ℂ)) - C‖ = ‖(2 * (k : ℂ)) + C‖ := by
        have e : -(2 * (k : ℂ)) - C = -((2 * (k : ℂ)) + C) := by ring
        rw [e, norm_neg]
      rw [hneg]
      have hsum : (2 * (k : ℂ)) + C =
          (((2 * (k : ℝ) + 1 / 2) : ℝ) : ℂ) + (T02 : ℂ) * Complex.I := by
        simp only [C]
        push_cast
        ring
      rw [hsum, normRealIm]
    have hsq0 : (0 : ℝ) ≤ 1 / 4 + T02 ^ 2 := by nlinarith [sq_nonneg T02]
    have hsq : Real.sqrt (1 / 4 + T02 ^ 2) < 8 := by
      rw [Real.sqrt_lt hsq0 (by norm_num)]
      norm_num [T02_eq]
    have hR2 : R ^ 2 < (5 / 2 : ℝ) ^ 2 + T02 ^ 2 := by
      have hRR : R = Real.sqrt (1 / 4 + T02 ^ 2) + 1 / 100 := rfl
      rw [hRR, add_sq, Real.sq_sqrt hsq0]
      nlinarith [hsq, Real.sqrt_nonneg (1 / 4 + T02 ^ 2)]
    have hsqrt : Real.sqrt ((5 / 2 : ℝ) ^ 2 + T02 ^ 2) > R := by
      rw [gt_iff_lt, Real.lt_sqrt (le_of_lt R_pos)]
      exact hR2
    have hdistS : dist s C ≥ Real.sqrt ((5 / 2 : ℝ) ^ 2 + T02 ^ 2) := by
      rw [hnorm]
      apply Real.sqrt_le_sqrt
      linarith [hpow]
    have heq : dist s C = R := Metric.mem_sphere.mp hs
    linarith

/-! ## 2. The left-arc nonvanishing theorem -/

/-- **N2, left arc.** On the disk circle, `ζ(s) ≠ 0` whenever `Re s ≤ 0`.
    (Functional equation at `1 - s`, whose real part is `≥ 1`; every factor
    nonzero; the cos factor's zeros — the negative even integers — are all
    off the circle, see `sphere_left_arc_off_even_negative_integers`.) -/
theorem zeta_nonzero_circle_left {s : ℂ} (hs : s ∈ Metric.sphere C R) (hσ : s.re ≤ 0) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hs0 : s ≠ 0 := sphere_ne_zero hs
  have hnn : ∀ n : ℕ, 1 - s ≠ -n := by
    intro n hn
    have hre := congr_arg (·.re) hn
    have hlhs : (1 - s : ℂ).re = 1 - s.re := by
      rw [Complex.ofReal_one.symm, sub_re, Complex.ofReal_re]
    have hrhs : (-n : ℂ).re = -((n : ℝ)) := by
      simp only [neg_re, natCast_re]
    rw [hlhs, hrhs] at hre
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
    linarith
  have hsne1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
  have hFE := riemannZeta_one_sub hnn hsne1
  have hrw : (1 : ℂ) - (1 - s) = s := by ring
  rw [hrw] at hFE
  rw [hFE] at hz
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzpow : ((2 * π : ℂ)) ^ (-(1 - s)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) hpi0))
  have hGamma : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hnn
  have hz1 : riemannZeta (1 - s) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    have h : (1 - s).re = 1 - s.re := by
      rw [Complex.ofReal_one.symm, sub_re, Complex.ofReal_re]
    rw [h]
    linarith
  have hcos : Complex.cos (π * (1 - s) / 2) ≠ 0 := by
    intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hpi : (π / 2 : ℂ) ≠ 0 := div_ne_zero hpi0 (by norm_num)
    have hL : (π / 2 : ℂ) * (1 - s) = π * (1 - s) / 2 := by ring
    have hR : (π / 2 : ℂ) * (2 * (k : ℂ) + 1) = (2 * (k : ℂ) + 1) * π / 2 := by ring
    rw [← hL, ← hR] at hk
    have hre : (1 - s : ℂ) = 2 * (k : ℂ) + 1 := mul_left_cancel₀ hpi hk
    have hs_eq : s = -(2 * (k : ℂ)) := by
      have h2' : s = 1 - (2 * (k : ℂ) + 1) := by
        rw [← hre]
        ring
      rw [h2']
      ring
    exact sphere_left_arc_off_even_negative_integers hs hσ ⟨k, hs_eq⟩
  have hprod : 2 * ((2 * π : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
      Complex.cos (π * (1 - s) / 2) * riemannZeta (1 - s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hzpow) hGamma) hcos) hz1
  exact hprod hz

end OnlineZetaCircleLeft
