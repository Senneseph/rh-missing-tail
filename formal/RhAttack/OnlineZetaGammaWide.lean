import Mathlib
import RhAttack.OnlineZetaGammaLower
import RhAttack.OnlineZetaBandNonzero

/-
OnlineZetaGammaWide.lean — J1-D11: widening the thin band from `|Im s| ≤ 3/100`
to `|Im s| ≤ 6/100`, needed by the J1 annulus nonvanishing assembly (D12):
the η-annulus `{R − 3/100 ≤ ‖z − C‖ ≤ R + 3/100}` reaches down to
`Im z = 707/100 − (R + 3/100) ≈ −0.0577` at `Re z = 1/2`, below the old
band width.

The only `|Im|`-dependent input to the K = 3 separation is the Gamma lower
bound `OnlineZetaGammaLower.norm_Gamma_lower_band`, whose Part B estimate
`‖Γ((σ+1)+it) − Γ(σ+1)‖ ≤ 9/50` is linear in `|t|` with constant 6
(`4|t|` from `(0,1]` + `2|t|` from `(1,∞)`).  Replacing the `(0,1]` majorant
`−log x ≤ 2 x^(−1/2)` (which integrates to `4|t|`) by
`e^{−x} x^σ (−log x) ≤ −log x` (which integrates to `∫₀¹ (−log x) = 1`, via
`intervalIntegral.intervalIntegrable_log'` + `integral_log_from_zero`)
brings the constant down to 3, so `3 · (6/100) = 9/50` and the whole
constant chain is preserved:
  `‖Γ s‖ ≥ (7/12 − 9/50)/‖s‖ = (121/300)/(501/500) = 605/1503 > 2/5`.

Main theorem:
  `zeta_nonzero_band_wide : 0 < s.re → s.re ≤ 1 → |s.im| ≤ 6/100 →
     1 - (2:ℂ)^(1-s) ≠ 0 → riemannZeta s ≠ 0`

No RH claim: a pure analytic nonvanishing estimate on a compact band.
-/

open Set Real Complex Filter MeasureTheory Topology

noncomputable section

namespace OnlineZetaGammaWide

open OnlineZetaGammaLower OnlineZetaBandNonzero OnlineZetaEta6

set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 800000

/-! ### 1. The improved pointwise majorant on `(0,1]` -/

lemma pointwise_maj_log_le {σ t x : ℝ} (hσ : 0 < σ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      ≤ |t| * (-Real.log x) := by
  have hx0 : 0 < x := hx.1
  have hle : x ≤ 1 := hx.2
  have hlog : Real.log x ≤ 0 := by linarith [Real.log_le_sub_one_of_pos hx0, hle]
  calc ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      = Real.exp (-x) * x^σ * ‖(x:ℂ)^((t:ℂ)*I) - 1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          Complex.ofReal_re]
    _ ≤ Real.exp (-x) * x^σ * |t * Real.log x| := by
        gcongr
        exact OnlineZetaGammaLower.norm_cpow_I_sub_one_le x t hx0
    _ = Real.exp (-x) * |t| * (x^σ * (-Real.log x)) := by
        rw [abs_mul, abs_of_nonpos hlog]
        ring
    _ ≤ 1 * |t| * (1 * (-Real.log x)) := by
        have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hxσ : x^σ ≤ 1 := Real.rpow_le_one hx0.le hle hσ.le
        have hn : (0:ℝ) ≤ -Real.log x := by linarith
        have h3 : (0:ℝ) ≤ x^σ * (-Real.log x) :=
          mul_nonneg (Real.rpow_nonneg hx0.le _) hn
        have hstep1 : Real.exp (-x) * |t| * (x^σ * (-Real.log x))
            ≤ 1 * |t| * (x^σ * (-Real.log x)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right he (abs_nonneg t)) h3
        have hstep2 : 1 * |t| * (x^σ * (-Real.log x))
            ≤ 1 * |t| * (1 * (-Real.log x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxσ hn)
            (mul_nonneg zero_le_one (abs_nonneg t))
        exact le_trans hstep1 hstep2
    _ = |t| * (-Real.log x) := by ring

/-! ### 2. Part B on the wide band -/

/-- Part B, wide: for `0 < σ ≤ 1` and `|t| ≤ 6/100`,
`‖Γ((σ+1) + t·I) − Γ(σ+1)‖ ≤ 9/50`. -/
theorem norm_Gamma_add_it_sub_real_Gamma_le_wide {σ t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (ht : |t| ≤ 6 / 100) :
    ‖Complex.Gamma (((σ+1:ℝ):ℂ) + (t:ℂ)*I) - (Real.Gamma (σ+1) : ℂ)‖ ≤ 9/50 := by
  have hwre : (((σ+1:ℝ):ℂ) + (t:ℂ)*I : ℂ).re = σ + 1 := by simp
  have hw0 : 0 < (((σ+1:ℝ):ℂ) + (t:ℂ)*I : ℂ).re := by rw [hwre]; linarith
  have hwre2' : 0 < ((σ+1:ℝ):ℂ).re := by
    simp only [Complex.ofReal_re]
    linarith
  -- integral representations
  have hGw : Complex.Gamma (((σ+1:ℝ):ℂ) + (t:ℂ)*I)
      = ∫ x in Ioi (0:ℝ), ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) + (t:ℂ)*I - 1) := by
    rw [Complex.Gamma_eq_integral hw0]
    rfl
  have hGr : Complex.Gamma ((σ+1:ℝ):ℂ)
      = ∫ x in Ioi (0:ℝ), ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) - 1) := by
    rw [Complex.Gamma_eq_integral hwre2']
    rfl
  rw [← Complex.Gamma_ofReal (σ+1), hGw, hGr,
    OnlineZetaGammaLower.setIntegral_sub_Ioi
      (Complex.GammaIntegral_convergent hw0)
      (Complex.GammaIntegral_convergent hwre2')]
  -- congruence to product form
  have heq : ∀ x ∈ Ioi (0:ℝ),
      ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) + (t:ℂ)*I - 1)
        - ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) - 1)
      = ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1) := by
    intro x hx
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h1 : ((σ+1:ℝ):ℂ) + (t:ℂ)*I - 1 = (σ:ℂ) + (t:ℂ)*I := by push_cast; ring
    have h2 : ((σ+1:ℝ):ℂ) - 1 = (σ:ℂ) := by push_cast; ring
    rw [h1, h2, Complex.cpow_add _ _ hx0]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  -- majorant integrability on (0,1] via the log integral
  have hlogi : IntervalIntegrable Real.log volume (0:ℝ) 1 :=
    intervalIntegral.intervalIntegrable_log'
  have hlogon : IntegrableOn Real.log (Ioc (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hlogi
  have hmaj : IntegrableOn (fun x : ℝ => |t| * (-Real.log x)) (Ioc (0:ℝ) 1) :=
    Integrable.const_mul (Integrable.neg hlogon) |t|
  -- integrability of the norm integrand
  have hGint : IntegrableOn (fun x => ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
      * ((x:ℂ)^((t:ℂ)*I) - 1)) (Ioi (0:ℝ)) := by
    have hsub : IntegrableOn
        (fun x => ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) + (t:ℂ)*I - 1)
          - ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) - 1)) (Ioi (0:ℝ)) :=
      (Complex.GammaIntegral_convergent hw0).sub
        (Complex.GammaIntegral_convergent hwre2')
    have hae : (fun x => ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) + (t:ℂ)*I - 1)
          - ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) - 1))
        =ᵐ[volume.restrict (Ioi (0:ℝ))]
        (fun x => ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)) :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => heq x hx)
    exact Integrable.congr hsub hae
  have hnormG : IntegrableOn (fun x => ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
      * ((x:ℂ)^((t:ℂ)*I) - 1)‖) (Ioi (0:ℝ)) :=
    Integrable.norm hGint
  have hint1 : IntegrableOn
      (fun x => ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖)
      (Ioc (0:ℝ) 1) := hnormG.mono_set (fun x hx => hx.1)
  have hgam3on0 : IntegrableOn (fun x : ℝ => |t| * (Real.exp (-x) * x^2)) (Ioi (0:ℝ)) := by
    have h := Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 3)
    simp only [show (3:ℝ) - 1 = 2 by norm_num, Real.rpow_two] at h
    have h' : Integrable (fun x : ℝ => Real.exp (-x) * x^2)
        (volume.restrict (Ioi (0:ℝ))) := h
    exact h'.const_mul |t|
  have hint2 : IntegrableOn
      (fun x => ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖)
      (Ioi (1:ℝ)) := hnormG.mono_set (Ioi_subset_Ioi zero_le_one)
  -- split the norm integral over (0,1] ∪ (1,∞)
  have hsplit : ∫ x in Ioi (0:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
        * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume
      = ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume
        + ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume := by
    have huni : Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) = Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi (by norm_num)
    have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)) := Set.Ioc_disjoint_Ioi_same
    rw [← huni]
    exact setIntegral_union hdisj measurableSet_Ioi hint1 hint2
  -- piece 1: the improved majorant `|t| * (-log x)`, integral `|t| * 1`
  have hval1log : ∫ x in (0:ℝ)..1, Real.log x = -1 := by
    rw [integral_log_from_zero]
    norm_num
  have piece1 : ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
      * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ≤ |t| * 1 := by
    calc ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖
        ≤ ∫ x in Ioc (0:ℝ) 1, (|t| * (-Real.log x) : ℝ) :=
          setIntegral_mono_on (hf := hint1) (hg := hmaj) measurableSet_Ioc
            (fun x hx => pointwise_maj_log_le hσ0 hx)
      _ = |t| * (-∫ x in Ioc (0:ℝ) 1, Real.log x) := by
          rw [integral_const_mul, integral_neg]
      _ = |t| * (-∫ x in (0:ℝ)..1, Real.log x) := by
          rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      _ = |t| * -(-1 : ℝ) := by rw [hval1log]
      _ = |t| * 1 := by ring
  -- piece 2 (unchanged from the 3/100 proof)
  have hgam3val : ∫ x in Ioi (0:ℝ), Real.exp (-x) * x^2 = 2 := by
    have h := Real.Gamma_eq_integral (by norm_num : (0:ℝ) < 3)
    simp only [show (3:ℝ) - 1 = 2 by norm_num, Real.rpow_two] at h
    have h2 : Real.Gamma 3 = 2 := by
      have h3 : (3:ℝ) = (2:ℕ) + 1 := by norm_num
      rw [h3, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [← h]
    exact h2
  have piece2 : ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
      * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ≤ 2*|t| := by
    calc ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖
        ≤ ∫ x in Ioi (1:ℝ), |t| * (Real.exp (-x) * x^2) :=
          setIntegral_mono_on (hf := hint2)
            (hg := hgam3on0.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi
            (fun x hx => OnlineZetaGammaLower.bound2 σ t x hσ1 hx)
      _ ≤ ∫ x in Ioi (0:ℝ), |t| * (Real.exp (-x) * x^2) :=
          setIntegral_mono_set hgam3on0
            (Filter.Eventually.of_forall (fun x =>
              mul_nonneg (abs_nonneg t)
                (mul_nonneg (Real.exp_pos (-x)).le (sq_nonneg x))))
            ((Filter.Eventually.of_forall (fun x hx => Ioi_subset_Ioi zero_le_one hx))
              : ∀ᵐ x ∂volume, x ∈ Ioi (1:ℝ) → x ∈ Ioi (0:ℝ))
      _ = |t| * ∫ x in Ioi (0:ℝ), Real.exp (-x) * x^2 := by
          rw [integral_const_mul]
      _ = |t| * 2 := by rw [hgam3val]
      _ = 2*|t| := by ring
  -- assemble: |t| + 2|t| = 3|t| ≤ 3 * 6/100 = 9/50
  calc ‖∫ x in Ioi (0:ℝ), ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
        * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      ≤ ∫ x in Ioi (0:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ :=
        OnlineZetaGammaLower.norm_setIntegral_le_setIntegral_norm _ measurableSet_Ioi
    _ = ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume
        + ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume := hsplit
    _ ≤ |t| * 1 + 2*|t| := add_le_add piece1 piece2
    _ ≤ 9/50 := by
        have h5 : |t| * 1 + 2*|t| = 3*|t| := by ring
        rw [h5]
        have h6 : (3:ℝ)*|t| ≤ 3*(6/100) := mul_le_mul_of_nonneg_left ht (by norm_num)
        have h7 : (3:ℝ)*(6/100) ≤ 9/50 := by norm_num
        linarith

/-! ### 3. The norm bound `‖s‖ ≤ 501/500` on the wide band -/

lemma norm_le_five_hundred_one {s : ℂ} (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (ht : |s.im| ≤ 6 / 100) : ‖s‖ ≤ 501/500 := by
  have hsq : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg s), Complex.normSq_apply]
    ring
  have h2 : ‖s‖^2 ≤ (501/500)^2 := by
    rw [hsq]
    have ht2 : s.im^2 ≤ (6/100)^2 := by
      rw [← sq_abs]
      gcongr
    nlinarith [hσ0, hσ1, ht2]
  nlinarith [h2, norm_nonneg s]

/-! ### 4. The wide Gamma lower bound -/

/-- `‖Γ s‖ > 2/5` on the band `{0 < Re s ≤ 1, |Im s| ≤ 6/100}`. -/
theorem norm_Gamma_lower_band_wide {s : ℂ} (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (ht : |s.im| ≤ 6 / 100) : ‖Complex.Gamma s‖ > 2/5 := by
  -- step 1: Part B at s (wide)
  have hB : ‖Complex.Gamma (s + 1) - (Real.Gamma (s.re + 1) : ℂ)‖ ≤ 9/50 := by
    have hse : s + 1 = ((s.re + 1 : ℝ):ℂ) + (s.im:ℂ)*I := by
      apply Complex.ext <;> simp
    have hbt := norm_Gamma_add_it_sub_real_Gamma_le_wide hσ0 hσ1 ht
    rw [hse]
    exact hbt
  -- step 2: Part A at σ+1
  have hA : Real.Gamma (s.re + 1) ≥ 7/12 :=
    real_Gamma_ge_seven_twelfths (by linarith) (by linarith)
  -- step 3: ‖Γ(s+1)‖ ≥ 7/12 - 9/50 = 121/300
  have h3 : ‖Complex.Gamma (s + 1)‖ ≥ 121/300 := by
    have h4 : ‖(Real.Gamma (s.re + 1) : ℂ)‖ = Real.Gamma (s.re + 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.Gamma (s.re + 1))]
    have h5 : ‖(Real.Gamma (s.re + 1) : ℂ)‖ - ‖Complex.Gamma (s + 1)‖
        ≤ ‖(Real.Gamma (s.re + 1) : ℂ) - Complex.Gamma (s + 1)‖ :=
      norm_sub_norm_le _ _
    have h6 : ‖(Real.Gamma (s.re + 1) : ℂ) - Complex.Gamma (s + 1)‖
        = ‖Complex.Gamma (s + 1) - (Real.Gamma (s.re + 1) : ℂ)‖ :=
      norm_sub_rev _ _
    linarith
  -- step 4: recurrence Γ(s+1) = s Γ(s)
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hσ0
    simp at hσ0
  have h7 : Complex.Gamma (s + 1) = s * Complex.Gamma s :=
    Complex.Gamma_add_one s hsne
  have hpos : 0 < ‖s‖ := by
    rw [norm_pos_iff]
    exact hsne
  have h8 : ‖Complex.Gamma s‖ = ‖Complex.Gamma (s + 1)‖ / ‖s‖ := by
    rw [h7, norm_mul]
    field_simp
  -- step 5: ‖s‖ ≤ 501/500
  have h9 : ‖s‖ ≤ 501/500 := norm_le_five_hundred_one hσ0 hσ1 ht
  -- step 6: chain
  have h11 : (121/300:ℝ) / (501/500) ≤ (121/300) / ‖s‖ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h12 := one_div_le_one_div_of_le hpos h9
    simpa [one_div] using h12
  have h13 : (121/300:ℝ) / ‖s‖ ≤ ‖Complex.Gamma (s + 1)‖ / ‖s‖ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hpos.le)
  have h10 : ‖Complex.Gamma s‖ ≥ (121/300) / (501/500) := by
    rw [h8]
    linarith
  -- step 7: numeric finish: (121/300)/(501/500) = 605/1503 > 2/5
  have h14 : (2:ℝ)/5 < (121/300) / (501/500) := by norm_num
  linarith

/-! ### 5. The denominator on the wide band -/

/-- On the wide band, `1 - 2^(1-s) = 0` forces `s = 1`. -/
lemma one_sub_two_cpow_ne_zero_band_wide {s : ℂ}
    (ht : |s.im| ≤ 6 / 100) (hs : s ≠ 1) :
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
  -- |s.im * log 2| ≤ 0.06 * log 2 < 0.042 < 2π
  have habs : |s.im * Real.log 2| < (0.042:ℝ) := by
    have h1 : s.im * Real.log 2 ≤ (6/100:ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (abs_le.mp ht).2
        (by linarith [Real.log_two_gt_d9])
    have h2 : -(6/100:ℝ) * Real.log 2 ≤ s.im * Real.log 2 :=
      mul_le_mul_of_nonneg_right (abs_le.mp ht).1
        (by linarith [Real.log_two_gt_d9])
    have h3 : (6/100:ℝ) * Real.log 2 < (0.042:ℝ) := by
      calc (6/100:ℝ) * Real.log 2
          ≤ (6/100:ℝ) * (0.6931471808:ℝ) :=
            mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by norm_num)
        _ < (0.042:ℝ) := by norm_num
    have h4 : (-(0.042:ℝ)) < -(6/100:ℝ) * Real.log 2 := by linarith
    rw [abs_lt]
    constructor <;> linarith
  -- hence n = 0
  have hn0 : n = 0 := by
    by_contra hnz
    have h2pi : (6:ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d20]
    by_cases hnpos : 0 ≤ n
    · have hn1 : (1:ℝ) ≤ (n:ℝ) := by
        exact_mod_cast (by omega : (1:ℤ) ≤ n)
      have h5 : -(n:ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by
        have h6 := mul_le_mul_of_nonneg_right hn1
          (by linarith [Real.pi_pos] : (0:ℝ) ≤ 2 * Real.pi)
        linarith
      have h6 : s.im * Real.log 2 ≤ -(2 * Real.pi) := by linarith
      have h7 : |s.im * Real.log 2| ≥ 2 * Real.pi := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      linarith
    · have hn1 : (n:ℝ) ≤ -1 := by
        exact_mod_cast (by omega : n ≤ -1)
      have h5 : -(n:ℝ) * (2 * Real.pi) ≥ 2 * Real.pi := by
        have h6 : (1:ℝ) ≤ -(n:ℝ) := by linarith
        have h7 := mul_le_mul_of_nonneg_right h6
          (by linarith [Real.pi_pos] : (0:ℝ) ≤ 2 * Real.pi)
        linarith
      have h6 : s.im * Real.log 2 ≥ 2 * Real.pi := by linarith
      have h7 : |s.im * Real.log 2| ≥ 2 * Real.pi := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      linarith
  -- n = 0 forces s = 1
  subst hn0
  norm_num at hn
  -- hn : ↑(Real.log 2) * (1 - s) = 0
  have h1s : (1 - s) = 0 := by
    rcases hn with h | h
    · rw [hlog] at h
      have : Real.log 2 = 0 := by exact_mod_cast h
      linarith [Real.log_two_gt_d9]
    · exact h
  exact hs (sub_eq_zero.mp h1s).symm

/-! ### 6. The main wide-band theorem -/

theorem zeta_nonzero_band_wide (s : ℂ) (hs : 0 < s.re) (hσ : s.re ≤ 1)
    (ht : |s.im| ≤ 6 / 100) (hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) :
    riemannZeta s ≠ 0 := by
  by_contra hζ
  -- the engine bound at K = 3
  have hE := etaEuler_engine_bound s hs hσ 3 hden
  -- with ζ s = 0 the left side is ‖etaEuler s 3 / (1 - 2^{1-s})‖
  have hsub : riemannZeta s - etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s))
      = -(etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s))) := by
    rw [hζ]
    ring
  have hM : ‖etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s))‖
      ≤ (1 / 2) ^ 3 * (1 / (s.re + (3 : ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖) := by
    have := hE
    rw [hsub, norm_neg] at this
    exact this
  rw [Complex.norm_div] at hM
  have h8 : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
  rw [h8] at hM
  -- ‖etaEuler s 3‖ ≥ 1/4 and ‖Γ s‖ > 2/5 (wide)
  have hEta : ‖etaEuler s 3‖ ≥ 1 / 4 := etaEuler_three_norm_ge s hs.le
  have hG : ‖Complex.Gamma s‖ > 2 / 5 := norm_Gamma_lower_band_wide hs hσ ht
  -- the two norms in the denominator are positive
  have hD : (0 : ℝ) < ‖1 - (2 : ℂ) ^ (1 - s)‖ := norm_pos_iff.mpr hden
  have hGpos : (0 : ℝ) < ‖Complex.Gamma s‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs)
  -- clear the denominator: ‖etaEuler s 3‖ * ‖Γ s‖ ≤ (1/8)(1/(σ+3)+e⁻¹)
  have h1 : ‖etaEuler s 3‖ * ‖Complex.Gamma s‖
      ≤ (1 / 8) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) := by
    have hDG : (0 : ℝ)
        < ‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖Complex.Gamma s‖ := mul_pos hD hGpos
    have h2 := mul_le_mul_of_nonneg_right hM hDG.le
    have hL : (‖etaEuler s 3‖ / ‖1 - (2 : ℂ) ^ (1 - s)‖)
        * (‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖Complex.Gamma s‖)
        = ‖etaEuler s 3‖ * ‖Complex.Gamma s‖ := by field_simp
    have hR : ((1 / 8) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖))
        * (‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖Complex.Gamma s‖)
        = (1 / 8) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) := by field_simp
    rw [hL, hR] at h2
    exact h2
  -- with ‖etaEuler s 3‖ ≥ 1/4:  (1/4)‖Γ s‖ ≤ (1/8)(1/(σ+3)+e⁻¹)
  have h3 : (1 / 4 : ℝ) * ‖Complex.Gamma s‖
      ≤ (1 / 8) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) := by
    have h4 : (1 / 4 : ℝ) * ‖Complex.Gamma s‖
        ≤ ‖etaEuler s 3‖ * ‖Complex.Gamma s‖ :=
      mul_le_mul_of_nonneg_right hEta hGpos.le
    linarith
  -- so ‖Γ s‖ ≤ (1/2)(1/(σ+3)+e⁻¹) < 2/5, contradicting ‖Γ s‖ > 2/5
  have h5 : ‖Complex.Gamma s‖
      ≤ (1 / 2) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) := by
    linarith
  have h6 : (1 / 2) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) < 2 / 5 :=
    band_sep s.re hs
  linarith

end OnlineZetaGammaWide
end
