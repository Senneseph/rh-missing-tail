import Mathlib
import RhAttack.OnlineZetaEta6

/-
OnlineZetaEtaSeparation.lean — the reusable eta-engine separation template.

This module packages the ANALYTIC CORE that turns the Euler-transformed eta
engine (`OnlineZetaEta6.etaEuler_engine_bound`) into a nonvanishing statement
for ANY Euler truncation order `K`:

  if the K-term Euler partial sum `etaEuler s K` strictly dominates the engine's
  rigorous error band, then `riemannZeta s ≠ 0`.

Concretely, from
  `‖ζ s − etaEuler s K / (1 − 2^{1−s})‖ ≤ 2^{-K} (1/(Re s + K) + e^{-1})
     / (‖Γ s‖ · ‖1 − 2^{1−s}‖)`
setting `ζ s = 0` and clearing the positive denominators `‖1 − 2^{1−s}‖` and
`‖Γ s‖` yields the contradiction hypothesis

  `(2:ℝ)^K · ‖etaEuler s K‖ · ‖Γ s‖ > 1/(Re s + K) + e^{-1}`   (multiplicative
  separation, `zeta_nonzero_of_eta_separation`), or equivalently the divisive
  form `‖etaEuler s K‖ > 2^{-K}(1/(Re s + K) + e^{-1})/‖Γ s‖`
  (`zeta_nonzero_of_eta_separation_div`).

Why this matters for the program: the middle arc `0 < Re s ≤ 1` of the disk
circle splits into a LOWER band (`|Im s| ≤ 3/100`, already closed by increment
5b at K = 3) and an UPPER band (`Im s ≈ 14.15…14.168`, just above the first
critical-line zero at `14.1347…`). On the upper band `‖Γ s‖ ≈ 1.5e−10`, so the
K = 3 separation fails; a numerical study of the band shows the separation
first succeeds at K = 34 (margin +0.019) and is comfortable at K = 40 (margin
+0.061, saturating at `|η s| ≈ 0.062`). This template is the engine that the
upper-band increment instantiates at K = 40: it reduces that increment to the
two explicit numeric side-conditions

  (i)  a Gamma lower bound `‖Γ s‖ > c_G` on the upper band, and
  (ii) a lower bound `‖etaEuler s 40‖ ≥ c_E` on the upper band,

with the rational separation check `(2:ℝ)^40 · c_E · c_G > 1/(Re s + 40) + e^{-1}`.

No RH claim: a pure analytic separation criterion on `0 < Re s ≤ 1`.
-/

open Set Real Complex Filter MeasureTheory Topology

noncomputable section

namespace OnlineZetaEtaSeparation

open OnlineZetaEta6

/-! ### The multiplicative separation template (primary form) -/

/-- **Eta-engine separation criterion.** For `0 < Re s ≤ 1`, if the `K`-term
    Euler partial sum separates from the engine error band in the multiplicative
    form `(2:ℝ)^K · ‖etaEuler s K‖ · ‖Γ s‖ > 1/(Re s + K) + e^{-1}`, then
    `riemannZeta s ≠ 0`. The denominator hypothesis `1 − 2^{1−s} ≠ 0` excludes
    `s = 1` (and holds automatically on the disk circle). -/
theorem zeta_nonzero_of_eta_separation (s : ℂ) (hs : 0 < s.re) (hσ : s.re ≤ 1)
    (K : ℕ) (hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0)
    (hsep : (2 : ℝ) ^ K * ‖etaEuler s K‖ * ‖Complex.Gamma s‖
        > 1 / (s.re + (K : ℝ)) + Real.exp (-1)) :
    riemannZeta s ≠ 0 := by
  by_contra hζ
  -- the engine bound at truncation order K
  have hE := etaEuler_engine_bound s hs hσ K hden
  -- with ζ s = 0 the left side is ‖etaEuler s K / (1 - 2^{1-s})‖
  have hsub : riemannZeta s - etaEuler s K / (1 - (2 : ℂ) ^ (1 - s))
      = -(etaEuler s K / (1 - (2 : ℂ) ^ (1 - s))) := by
    rw [hζ]
    ring
  have hM : ‖etaEuler s K / (1 - (2 : ℂ) ^ (1 - s))‖
      ≤ (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖) := by
    have := hE
    rw [hsub, norm_neg] at this
    exact this
  rw [Complex.norm_div] at hM
  -- the two norms in the denominator are positive
  have hD : (0 : ℝ) < ‖1 - (2 : ℂ) ^ (1 - s)‖ := norm_pos_iff.mpr hden
  have hGpos : (0 : ℝ) < ‖Complex.Gamma s‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs)
  have hDG : (0 : ℝ) < ‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖Complex.Gamma s‖ := mul_pos hD hGpos
  -- clear the denominator: ‖etaEuler s K‖ * ‖Γ s‖ ≤ (1/2)^K (1/(σ+K)+e⁻¹)
  have h1 : ‖etaEuler s K‖ * ‖Complex.Gamma s‖
      ≤ (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) := by
    have h2 := mul_le_mul_of_nonneg_right hM hDG.le
    have hL : (‖etaEuler s K‖ / ‖1 - (2 : ℂ) ^ (1 - s)‖)
        * (‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖Complex.Gamma s‖)
        = ‖etaEuler s K‖ * ‖Complex.Gamma s‖ := by field_simp
    have hR : ((1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖))
        * (‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖Complex.Gamma s‖)
        = (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) := by field_simp
    rw [hL, hR] at h2
    exact h2
  -- multiply by 2^K > 0 and use 2^K · (1/2)^K = 1
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 h2K.le
  have h4 : (2 : ℝ) ^ K * ((1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1)))
      = 1 / (s.re + (K : ℝ)) + Real.exp (-1) := by
    have h5 : (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K = 1 := by
      rw [← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow]
    rw [← mul_assoc, h5, one_mul]
  have h6 : (2 : ℝ) ^ K * ‖etaEuler s K‖ * ‖Complex.Gamma s‖
      ≤ 1 / (s.re + (K : ℝ)) + Real.exp (-1) := by
    have := h3.trans (le_of_eq h4)
    rwa [← mul_assoc] at this
  linarith

/-! ### The divisive separation template (convenience form) -/

/-- **Eta-engine separation criterion, divisive form.** The same criterion with
    the separation stated as `‖etaEuler s K‖ > 2^{-K}(1/(Re s + K) + e^{-1})/‖Γ s‖`,
    the shape in which the Gamma and Euler bounds are naturally supplied. -/
theorem zeta_nonzero_of_eta_separation_div (s : ℂ) (hs : 0 < s.re) (hσ : s.re ≤ 1)
    (K : ℕ) (hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0)
    (hsep : ‖etaEuler s K‖
        > (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1))
          / ‖Complex.Gamma s‖) :
    riemannZeta s ≠ 0 := by
  have hGpos : (0 : ℝ) < ‖Complex.Gamma s‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs)
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have h1 : (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1))
      < ‖etaEuler s K‖ * ‖Complex.Gamma s‖ :=
    (div_lt_iff₀ hGpos).mp (gt_iff_lt.mp hsep)
  have h5 : (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K = 1 := by
    rw [← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow]
  have hmult : (2 : ℝ) ^ K * ‖etaEuler s K‖ * ‖Complex.Gamma s‖
      > 1 / (s.re + (K : ℝ)) + Real.exp (-1) := by
    calc (2 : ℝ) ^ K * ‖etaEuler s K‖ * ‖Complex.Gamma s‖
        = (2 : ℝ) ^ K * (‖etaEuler s K‖ * ‖Complex.Gamma s‖) := by rw [mul_assoc]
      _ > (2 : ℝ) ^ K * ((1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + Real.exp (-1))) :=
          mul_lt_mul_of_pos_left h1 h2K
      _ = ((2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K) * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) := by
          rw [← mul_assoc]
      _ = 1 * (1 / (s.re + (K : ℝ)) + Real.exp (-1)) := by rw [h5]
      _ = 1 / (s.re + (K : ℝ)) + Real.exp (-1) := by rw [one_mul]
  exact zeta_nonzero_of_eta_separation s hs hσ K hden hmult

end OnlineZetaEtaSeparation
end
