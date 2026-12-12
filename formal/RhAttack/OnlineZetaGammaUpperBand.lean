import Mathlib
import RhAttack.OnlineZetaGammaBound

/-
OnlineZetaGammaUpperBand.lean — increment 5d: a rigorous lower bound for ‖Γ(s)‖ on
the UPPER band of the N2 disk circle,
`{0 < Re s ≤ 1, 1414/100 ≤ Im s ≤ 709/50}`, needed by the eta-transform
engine separation template (`OnlineZetaEtaSeparation.zeta_nonzero_of_eta_separation`)
at truncation order K = 50.

Main theorem:
  `norm_Gamma_upper_band : 0 < s.re → s.re ≤ 1 → 1414/100 ≤ s.im → s.im ≤ 709/50 →
    ‖Complex.Gamma s‖ > 41/10^15`

Route (pinned Mathlib v4.33.1; no sorry, no new axioms):
  A. Reflection formula (`Complex.Gamma_mul_Gamma_one_sub`):
     `‖Γ s‖ * ‖Γ (1−s)‖ * ‖sin (π s)‖ = π` (with `sin (π s) ≠ 0` since `s.im ≠ 0`).
  B. Recurrence (`Complex.Gamma_add_one`, 14 steps, local `Gamma_add_nat_mul`):
     `Γ(15−s) = (∏_{k<14} ((1−s)+k)) * Γ(1−s)`; each factor has norm `≥ s.im ≥ 1414/100`
     (`RCLike.abs_im_le_norm`), and `‖Γ(15−s)‖ ≤ Real.Gamma (15−σ) ≤ 14!`
     (`OnlineZetaGammaBound.cGammaLeRealGammaRe`, `Real.convexOn_Gamma`,
     `Real.Gamma_nat_eq_factorial`), giving `‖Γ(1−s)‖ ≤ 14!/(1414/100)^14`.
  C. Sine bound: `‖sin (π s)‖ ≤ (e^{π t} + e^{−π t})/2 ≤ (2.7182818286^44 * (867/500) + 1)/2`
     via the definition of `Complex.sin`, `Complex.norm_exp_ofReal_mul_I`, `Real.pi_lt_d4`,
     `Real.exp_one_lt_d9`, and the exact rational estimate `e^{11/20} < 867/500`
     (20th-power certificate `(exp 1)^11 < (867/500)^20` by `norm_num`).
  D. Combine: `‖Γ s‖ ≥ π/(U₂U₁) ≥ 3.1415/(U₂U₁) > 41/10^15` (`Real.pi_gt_d4`, `norm_num`).

Numerical context (mpmath + exact rationals): the true minimum of `‖Γ‖` on the band is
≈ 1.48e−10; the proved bound 4.1e−14 leaves a >3000× margin and supports the
eta-engine separation at K = 50 with `‖etaEuler s 50‖ ≥ 1/100`
(`2^50 * (1/100) * 4.1e−14 ≈ 0.46 > 1/50 + e^{-1} ≈ 0.388`).

No RH claim: a pure estimate for the complex Gamma function on a compact band.
-/

open Set Real Complex Filter MeasureTheory Topology

noncomputable section

namespace OnlineZetaGammaUpperBand

/-- The norm of `exp (w * I)` for complex `w`. -/
lemma norm_exp_mul_I (w : ℂ) : ‖Complex.exp (w * I)‖ = Real.exp (-w.im) := by
  have hw : w * I = (↑(-w.im) : ℂ) + ↑(w.re) * I := by
    apply Complex.ext <;> simp
  rw [hw, Complex.exp_add, norm_mul]
  have h1 : ‖Complex.exp (↑(-w.im) : ℂ)‖ = Real.exp (-w.im) := by
    have hcast : Complex.exp (↑(-w.im) : ℂ) = ↑(Real.exp (-w.im)) := by
      apply Complex.ext <;> simp
    rw [hcast, Complex.norm_of_nonneg (Real.exp_pos _).le]
  rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The exact rational estimate `e^{11/20} < 867/500`, certified by 20th powers:
`e^{11/20} ^ 20 = (e)^{11} < 2.7182818286^{11} < (867/500)^{20}`. -/
lemma exp_eleven_twentieths : Real.exp (11 / 20 : ℝ) < 867 / 500 := by
  have hpow : Real.exp (11 / 20 : ℝ) ^ 20 < (867 / 500 : ℝ) ^ 20 := by
    have h11 : Real.exp (11 / 20 : ℝ) ^ 20 = Real.exp 11 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h11, show (11 : ℝ) = (11 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11
    have hnum : (2.7182818286 : ℝ) ^ 11 < (867 / 500 : ℝ) ^ 20 := by norm_num
    linarith
  by_contra hcon
  rw [not_lt] at hcon
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 867 / 500) hcon 20
  linarith

/-- Sine bound on the upper band: `‖sin (π s)‖ ≤ (2.7182818286^44 * (867/500) + 1)/2`
for `0 < s.im ≤ 709/50`. -/
lemma norm_sin_pi_mul_le (s : ℂ) (ht : 0 < s.im) (hT : s.im ≤ 709 / 50) :
    ‖Complex.sin ((π : ℂ) * s)‖
      ≤ ((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2 := by
  have hpiT : Real.exp (π * s.im) ≤ (2.7182818286 : ℝ) ^ 44 * (867 / 500) := by
    have hle : π * s.im ≤ (2784243 / 62500 : ℝ) := by
      have h1 : π * s.im ≤ π * (709 / 50 : ℝ) := mul_le_mul_of_nonneg_left hT Real.pi_pos.le
      have h2 : π * (709 / 50 : ℝ) ≤ (2784243 / 62500 : ℝ) := by
        have h3 : (3.1416 : ℝ) * (709 / 50 : ℝ) = 2784243 / 62500 := by norm_num
        linarith [Real.pi_lt_d4]
      linarith
    have hexp : Real.exp (π * s.im) ≤ Real.exp (2784243 / 62500 : ℝ) :=
      Real.exp_le_exp.mpr hle
    have hsplit : Real.exp (2784243 / 62500 : ℝ)
        = Real.exp (44 : ℝ) * Real.exp (34243 / 62500 : ℝ) := by
      rw [show (2784243 / 62500 : ℝ) = (44 : ℝ) + 34243 / 62500 by norm_num, Real.exp_add]
    have h44 : Real.exp (44 : ℝ) = Real.exp 1 ^ 44 := by
      rw [show (44 : ℝ) = (44 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hfr : Real.exp (34243 / 62500 : ℝ) ≤ Real.exp (11 / 20 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hpow : Real.exp 1 ^ 44 ≤ (2.7182818286 : ℝ) ^ 44 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 44
    calc Real.exp (π * s.im) ≤ Real.exp (2784243 / 62500 : ℝ) := hexp
      _ = Real.exp (44 : ℝ) * Real.exp (34243 / 62500 : ℝ) := hsplit
      _ = Real.exp 1 ^ 44 * Real.exp (34243 / 62500 : ℝ) := by rw [h44]
      _ ≤ (2.7182818286 : ℝ) ^ 44 * Real.exp (34243 / 62500 : ℝ) := by gcongr
      _ ≤ (2.7182818286 : ℝ) ^ 44 * (867 / 500) := by
          gcongr
          exact hfr.trans exp_eleven_twentieths.le
  have h4 : Real.exp (-(π * s.im)) ≤ 1 := by
    have hneg : -(π * s.im) ≤ (0 : ℝ) := by
      have : (0 : ℝ) < π * s.im := mul_pos Real.pi_pos ht
      linarith
    calc Real.exp (-(π * s.im)) ≤ Real.exp 0 := Real.exp_le_exp.mpr hneg
      _ = 1 := Real.exp_zero
  have hnorm : ‖(Complex.exp (-(π * s) * I) - Complex.exp ((π * s) * I)) * I / 2‖
      ≤ (Real.exp (π * s.im) + Real.exp (-(π * s.im))) / 2 := by
    have he1 : ‖Complex.exp (-(π * s) * I)‖ = Real.exp (π * s.im) := by
      rw [norm_exp_mul_I]; congr 1; simp
    have he2 : ‖Complex.exp ((π * s) * I)‖ = Real.exp (-(π * s.im)) := by
      rw [norm_exp_mul_I]; congr 1; simp
    have hsub : ‖Complex.exp (-(π * s) * I) - Complex.exp ((π * s) * I)‖
        ≤ ‖Complex.exp (-(π * s) * I)‖ + ‖Complex.exp ((π * s) * I)‖ := norm_sub_le _ _
    rw [he1, he2] at hsub
    rw [norm_div, norm_mul, Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  rw [Complex.sin]
  linarith

/-- `Real.Gamma (15 − σ) ≤ 14!` for `0 < σ ≤ 1`, by convexity of `Real.Gamma`
on the positive reals (`Real.convexOn_Gamma`) and `Real.Gamma_nat_eq_factorial`. -/
lemma gamma15_le (σ : ℝ) (hs : 0 < σ) (hσ : σ ≤ 1) :
    Real.Gamma (15 - σ) ≤ (Nat.factorial 14 : ℝ) := by
  have hcx := Real.convexOn_Gamma.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 14))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 15)) hs.le (by linarith)
    (by ring : σ + (1 - σ) = 1)
  simp only [smul_eq_mul] at hcx
  have hconv : σ * (14 : ℝ) + (1 - σ) * (15 : ℝ) = 15 - σ := by ring
  rw [hconv] at hcx
  have h14 : Real.Gamma (14 : ℝ) = (Nat.factorial 13 : ℝ) := by
    rw [show (14 : ℝ) = (13 : ℝ) + 1 by norm_num]
    exact Real.Gamma_nat_eq_factorial 13
  have h15 : Real.Gamma (15 : ℝ) = (Nat.factorial 14 : ℝ) := by
    rw [show (15 : ℝ) = (14 : ℝ) + 1 by norm_num]
    exact Real.Gamma_nat_eq_factorial 14
  rw [h14, h15] at hcx
  have hle : σ * (Nat.factorial 13 : ℝ) + (1 - σ) * (Nat.factorial 14 : ℝ)
      ≤ (Nat.factorial 14 : ℝ) := by
    have h13 : (Nat.factorial 13 : ℝ) ≤ (Nat.factorial 14 : ℝ) := by norm_num
    calc σ * (Nat.factorial 13 : ℝ) + (1 - σ) * (Nat.factorial 14 : ℝ)
        ≤ σ * (Nat.factorial 14 : ℝ) + (1 - σ) * (Nat.factorial 14 : ℝ) := by gcongr
      _ = (Nat.factorial 14 : ℝ) := by ring
  linarith

/-- The final exact-rational comparison (verified independently with `Fraction`
arithmetic): `3.1415 / (U₂ * U₁) > 41/10^15` where
`U₂ = 14!/(1414/100)^14` and `U₁ = (2.7182818286^44 * (867/500) + 1)/2`. -/
lemma final_comparison :
    (3.1415 : ℝ) / ((Nat.factorial 14 : ℝ) / (1414 / 100 : ℝ) ^ 14
      * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) > (41 : ℝ) / 10 ^ 15 := by
  norm_num

/-- The Gamma recurrence iterated `n` times:
`Γ (z + n) = (∏ k ∈ Finset.range n, (z + k)) * Γ z`, given `z + m ≠ 0` for all `m`. -/
lemma Gamma_add_nat_mul (z : ℂ) (hz : ∀ m : ℕ, z + m ≠ 0) (n : ℕ) :
    Complex.Gamma (z + n) = (∏ k ∈ Finset.range n, (z + k)) * Complex.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz' : z + (n : ℂ) ≠ 0 := hz n
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hz', ih,
      Finset.prod_range_succ]
    ring

/-- Main theorem: on the upper band `0 < Re s ≤ 1`, `1414/100 ≤ Im s ≤ 709/50`,
`‖Γ s‖ > 41/10^15`. -/
theorem norm_Gamma_upper_band {s : ℂ} (hs : 0 < s.re) (hσ : s.re ≤ 1)
    (ht1 : (1414 / 100 : ℝ) ≤ s.im) (ht2 : s.im ≤ (709 / 50 : ℝ)) :
    ‖Complex.Gamma s‖ > (41 : ℝ) / 10 ^ 15 := by
  have ht : 0 < s.im := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1414 / 100) ht1
  -- `sin (π s) ≠ 0` since `s.im ≠ 0`
  have hsin0 : Complex.sin ((π : ℂ) * s) ≠ 0 := by
    intro hsin
    rw [Complex.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hk' : (π : ℂ) * s = (π : ℂ) * (k : ℂ) := by rw [hk, mul_comm]
    have hsk : s = (k : ℂ) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)) hk'
    have him : s.im = 0 := by rw [hsk, Complex.intCast_im]
    linarith
  -- Reflection: `‖Γ s‖ * ‖Γ (1−s)‖ * ‖sin (π s)‖ = π`
  have hnorm_refl : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖
      * ‖Complex.sin ((π : ℂ) * s)‖ = Real.pi := by
    have h1 : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖
        = ‖(π : ℂ) / Complex.sin ((π : ℂ) * s)‖ := by
      rw [← norm_mul, Complex.Gamma_mul_Gamma_one_sub]
    have h2 : ‖Complex.sin ((π : ℂ) * s)‖ ≠ 0 := norm_ne_zero_iff.mpr hsin0
    rw [h1, norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
    field_simp
  -- Recurrence bound: `‖Γ (1−s)‖ ≤ 14!/(1414/100)^14`
  have hrec : Complex.Gamma ((1 - s) + ((14 : ℕ) : ℂ))
      = (∏ k ∈ Finset.range 14, ((1 - s) + (k : ℂ))) * Complex.Gamma (1 - s) :=
    Gamma_add_nat_mul (1 - s) (fun m hcon => by
      have him : ((1 - s) + (m : ℂ)).im = -s.im := by simp
      have h0 : ((1 - s) + (m : ℂ)).im = (0 : ℂ).im := by rw [hcon]
      simp at h0
      linarith) 14
  have hcast : (1 - s) + ((14 : ℕ) : ℂ) = (15 : ℂ) - s := by push_cast; ring
  have hnorm_rec : ‖Complex.Gamma ((15 : ℂ) - s)‖
      = (∏ k ∈ Finset.range 14, ‖((1 - s) + (k : ℂ))‖) * ‖Complex.Gamma (1 - s)‖ := by
    rw [hcast] at hrec
    rw [hrec, norm_mul, norm_prod]
  have hprod : (1414 / 100 : ℝ) ^ 14
      ≤ ∏ k ∈ Finset.range 14, ‖((1 - s) + (k : ℂ))‖ := by
    calc (1414 / 100 : ℝ) ^ 14
        = ∏ k ∈ Finset.range 14, (1414 / 100 : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range 14, ‖((1 - s) + (k : ℂ))‖ :=
          Finset.prod_le_prod (fun _ _ => by norm_num) (fun k _ => by
            have him : ((1 - s) + (k : ℂ)).im = -s.im := by simp
            calc (1414 / 100 : ℝ) ≤ s.im := ht1
              _ = |(-s.im : ℝ)| := by rw [abs_neg, abs_of_pos ht]
              _ = |((1 - s) + (k : ℂ)).im| := by rw [him]
              _ ≤ ‖((1 - s) + (k : ℂ))‖ :=
                RCLike.abs_im_le_norm ((1 - s) + (k : ℂ)))
  have hcg : ‖Complex.Gamma ((15 : ℂ) - s)‖ ≤ Real.Gamma (15 - s.re) := by
    have hz : 0 < ((15 : ℂ) - s).re := by
      have : ((15 : ℂ) - s).re = (15 : ℝ) - s.re := by simp
      linarith
    simpa using OnlineZetaGammaBound.cGammaLeRealGammaRe (z := (15 : ℂ) - s) hz
  have hrg : Real.Gamma (15 - s.re) ≤ (Nat.factorial 14 : ℝ) := gamma15_le s.re hs hσ
  have hU2 : ‖Complex.Gamma (1 - s)‖ ≤ (Nat.factorial 14 : ℝ) / (1414 / 100 : ℝ) ^ 14 := by
    have hpos : (0 : ℝ) < (1414 / 100 : ℝ) ^ 14 := by positivity
    have key : ‖Complex.Gamma (1 - s)‖ * (1414 / 100 : ℝ) ^ 14
        ≤ (Nat.factorial 14 : ℝ) := by
      calc ‖Complex.Gamma (1 - s)‖ * (1414 / 100 : ℝ) ^ 14
          ≤ ‖Complex.Gamma (1 - s)‖
            * (∏ k ∈ Finset.range 14, ‖((1 - s) + (k : ℂ))‖) :=
              mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = ‖Complex.Gamma ((15 : ℂ) - s)‖ := by rw [mul_comm, hnorm_rec]
        _ ≤ Real.Gamma (15 - s.re) := hcg
        _ ≤ (Nat.factorial 14 : ℝ) := hrg
    exact (le_div_iff₀ hpos).mpr key
  -- Sine bound
  have hsin_le : ‖Complex.sin ((π : ℂ) * s)‖
      ≤ ((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2 :=
    norm_sin_pi_mul_le s ht ht2
  -- Combine: `π ≤ ‖Γ s‖ * (U₂ * U₁)`
  have hcomb : Real.pi ≤ ‖Complex.Gamma s‖
      * ((Nat.factorial 14 : ℝ) / (1414 / 100 : ℝ) ^ 14
        * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) := by
    have ha : ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin ((π : ℂ) * s)‖
        ≤ ((Nat.factorial 14 : ℝ) / (1414 / 100 : ℝ) ^ 14)
          * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2) :=
      mul_le_mul hU2 hsin_le (norm_nonneg _) (by positivity)
    have h2 : ‖Complex.Gamma s‖ * (‖Complex.Gamma (1 - s)‖
          * ‖Complex.sin ((π : ℂ) * s)‖)
        ≤ ‖Complex.Gamma s‖ * ((Nat.factorial 14 : ℝ) / (1414 / 100 : ℝ) ^ 14
          * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) :=
      mul_le_mul_of_nonneg_left ha (norm_nonneg _)
    rw [← hnorm_refl, mul_assoc]
    exact h2
  have hU2U1pos : (0 : ℝ) < (Nat.factorial 14 : ℝ) / (1414 / 100 : ℝ) ^ 14
      * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2) := by positivity
  have hge : Real.pi / ((Nat.factorial 14 : ℝ) / (1414 / 100 : ℝ) ^ 14
      * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) ≤ ‖Complex.Gamma s‖ :=
    (div_le_iff₀ hU2U1pos).mpr hcomb
  calc (41 : ℝ) / 10 ^ 15
    _ < (3.1415 : ℝ) / ((Nat.factorial 14 : ℝ) / (1414 / 100 : ℝ) ^ 14
        * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) := final_comparison
    _ ≤ Real.pi / ((Nat.factorial 14 : ℝ) / (1414 / 100 : ℝ) ^ 14
        * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right Real.pi_gt_d4.le
          (inv_nonneg.mpr hU2U1pos.le)
    _ ≤ ‖Complex.Gamma s‖ := hge

end OnlineZetaGammaUpperBand
end
