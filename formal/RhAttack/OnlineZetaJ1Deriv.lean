/- NO RH CLAIM. J1 derivative machinery (route: monotonicity + endpoint engine,
   discovery 0534): t-derivatives of the binomial-collapsed eta-engine component
   sums, in real form, plus the termwise majorant scale `Sbound`.

   `sreTerm j σ t` / `simTerm j σ t` (OnlineZetaArcPieceBase) are the re/im
   summands of `etaEuler (σ + t*I) 50`; their t-derivatives are

     ∂_t sre = (-1)^(j+1) c_j L_j e^{-σ L_j} sin(t L_j)
     ∂_t sim = (-1)^(j+1) c_j L_j e^{-σ L_j} cos(t L_j)

   with `L_j = log (j+1)`.  All facts here are calculus identities on finite
   sums — no nonvanishing statement. -/
import Mathlib
import RhAttack.OnlineZetaArcMain

open Real Finset BigOperators

noncomputable section

namespace OnlineZetaJ1Deriv

/-- The t-derivative summand of `OnlineZetaArcPiece.sreTerm`:
`(-1)^(j+1) c_j L_j e^{-σ L_j} sin(t L_j)`. -/
def sreDerivTerm (j : ℕ) (σ t : ℝ) : ℝ :=
  (-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
    Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
    Real.sin (t * Real.log ((j:ℝ) + 1))

/-- The t-derivative summand of `OnlineZetaArcPiece.simTerm`:
`(-1)^(j+1) c_j L_j e^{-σ L_j} cos(t L_j)`. -/
def simDerivTerm (j : ℕ) (σ t : ℝ) : ℝ :=
  (-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
    Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
    Real.cos (t * Real.log ((j:ℝ) + 1))

lemma linMul_hasDerivAt (j : ℕ) (t : ℝ) :
    HasDerivAt (fun t' : ℝ => t' * Real.log ((j:ℝ) + 1))
      (Real.log ((j:ℝ) + 1)) t := by
  simpa using (hasDerivAt_id' t).mul_const (Real.log ((j:ℝ) + 1))

lemma hasDerivAt_sreDerivTerm (j : ℕ) (σ t : ℝ) :
    HasDerivAt (OnlineZetaArcPiece.sreTerm j σ) (sreDerivTerm j σ t) t := by
  have h2 : HasDerivAt (fun t' : ℝ => Real.cos (t' * Real.log ((j:ℝ) + 1)))
      (-Real.sin (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1)) t :=
    (Real.hasDerivAt_cos _).comp t (linMul_hasDerivAt j t)
  have h3 : HasDerivAt (fun t' : ℝ => (-1:ℝ)^j *
      OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      Real.cos (t' * Real.log ((j:ℝ) + 1)))
      ((-1:ℝ)^j * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      (-Real.sin (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1))) t :=
    h2.const_mul _
  have hfun : OnlineZetaArcPiece.sreTerm j σ
      = (fun t' : ℝ => (-1:ℝ)^j * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      Real.cos (t' * Real.log ((j:ℝ) + 1))) := by
    funext t'
    rfl
  have hderiv : sreDerivTerm j σ t
      = (-1:ℝ)^j * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      (-Real.sin (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1)) := by
    simp only [sreDerivTerm, pow_succ]
    ring
  rw [hfun, hderiv]
  exact h3

lemma hasDerivAt_simDerivTerm (j : ℕ) (σ t : ℝ) :
    HasDerivAt (OnlineZetaArcPiece.simTerm j σ) (simDerivTerm j σ t) t := by
  have h2 : HasDerivAt (fun t' : ℝ => Real.sin (t' * Real.log ((j:ℝ) + 1)))
      (Real.cos (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1)) t :=
    (Real.hasDerivAt_sin _).comp t (linMul_hasDerivAt j t)
  have h3 : HasDerivAt (fun t' : ℝ => (-1:ℝ)^(j+1) *
      OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      Real.sin (t' * Real.log ((j:ℝ) + 1)))
      ((-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      (Real.cos (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1))) t :=
    h2.const_mul _
  have hfun : OnlineZetaArcPiece.simTerm j σ
      = (fun t' : ℝ => (-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      Real.sin (t' * Real.log ((j:ℝ) + 1))) := by
    funext t'
    rfl
  have hderiv : simDerivTerm j σ t
      = (-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      (Real.cos (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1)) := by
    simp only [simDerivTerm]
    ring
  rw [hfun, hderiv]
  exact h3

/-- The summed real-part derivative: `∂_t (etaEuler (σ+t*I) 50).re`. -/
def sreDerivSum (σ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 50, sreDerivTerm j σ t

/-- The summed imaginary-part derivative: `∂_t (etaEuler (σ+t*I) 50).im`. -/
def simDerivSum (σ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 50, simDerivTerm j σ t

lemma hasDerivAt_sreDerivSum (σ t : ℝ) :
    HasDerivAt (fun t' : ℝ => ∑ j ∈ Finset.range 50, OnlineZetaArcPiece.sreTerm j σ t')
      (sreDerivSum σ t) t :=
  HasDerivAt.fun_sum (fun j _ => hasDerivAt_sreDerivTerm j σ t)

lemma hasDerivAt_simDerivSum (σ t : ℝ) :
    HasDerivAt (fun t' : ℝ => ∑ j ∈ Finset.range 50, OnlineZetaArcPiece.simTerm j σ t')
      (simDerivSum σ t) t :=
  HasDerivAt.fun_sum (fun j _ => hasDerivAt_simDerivTerm j σ t)

/-- Bridge: `sreDerivSum` is the t-derivative of `t ↦ (etaEuler (σ+t*I) 50).re`. -/
lemma hasDerivAt_etaEuler_re (σ t : ℝ) :
    HasDerivAt (fun t' : ℝ => (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t':ℂ) * Complex.I) 50).re)
      (sreDerivSum σ t) t := by
  have hsum : (fun t' : ℝ => (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t':ℂ) * Complex.I) 50).re)
      = (fun t' : ℝ => ∑ j ∈ Finset.range 50, OnlineZetaArcPiece.sreTerm j σ t') := by
    funext t'
    rw [OnlineZetaArcMain.etaEuler_re]
    simp
  rw [hsum]
  exact hasDerivAt_sreDerivSum σ t

/-- Bridge: `simDerivSum` is the t-derivative of `t ↦ (etaEuler (σ+t*I) 50).im`. -/
lemma hasDerivAt_etaEuler_im (σ t : ℝ) :
    HasDerivAt (fun t' : ℝ => (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t':ℂ) * Complex.I) 50).im)
      (simDerivSum σ t) t := by
  have hsum : (fun t' : ℝ => (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t':ℂ) * Complex.I) 50).im)
      = (fun t' : ℝ => ∑ j ∈ Finset.range 50, OnlineZetaArcPiece.simTerm j σ t') := by
    funext t'
    rw [OnlineZetaArcMain.etaEuler_im]
    simp
  rw [hsum]
  exact hasDerivAt_simDerivSum σ t

/-- Termwise majorant scale `S_m(σ) = ∑_{j<50} c_j L_j^m e^{-σ L_j}`. -/
def Sbound (m : ℕ) (σ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 50, OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
    Real.log ((j:ℝ) + 1) ^ m * Real.exp (-(σ * Real.log ((j:ℝ) + 1)))

lemma etaBinomCoeff_nonneg (j : ℕ) :
    0 ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 50 := by
  apply Finset.sum_nonneg
  intro k _
  positivity

lemma log_nonneg_j (j : ℕ) : 0 ≤ Real.log ((j:ℝ) + 1) := by
  apply Real.log_nonneg
  norm_num

lemma abs_neg_one_pow (j : ℕ) : |(-1:ℝ)^(j+1)| = 1 := by
  rw [abs_pow, abs_neg, abs_one, one_pow]

lemma abs_neg_one_pow_j (j : ℕ) : |(-1:ℝ)^j| = 1 := by
  rw [abs_pow, abs_neg, abs_one, one_pow]

lemma factor_nonneg (j : ℕ) (σ : ℝ) :
    0 ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) :=
  mul_nonneg (mul_nonneg (etaBinomCoeff_nonneg j) (log_nonneg_j j))
    (Real.exp_pos _).le

lemma abs_sreDerivTerm_le (j : ℕ) (σ t : ℝ) :
    |sreDerivTerm j σ t| ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) := by
  have h1 : |sreDerivTerm j σ t|
      = OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
        |Real.sin (t * Real.log ((j:ℝ) + 1))| := by
    simp only [sreDerivTerm]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg_one_pow,
      abs_of_nonneg (etaBinomCoeff_nonneg j), abs_of_nonneg (log_nonneg_j j),
      abs_of_nonneg (Real.exp_pos _).le]
    ring
  rw [h1]
  calc OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
        |Real.sin (t * Real.log ((j:ℝ) + 1))|
      ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) * 1 :=
        mul_le_mul_of_nonneg_left (abs_sin_le_one _) (factor_nonneg j σ)
    _ = _ := by ring

lemma abs_simDerivTerm_le (j : ℕ) (σ t : ℝ) :
    |simDerivTerm j σ t| ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) := by
  have h1 : |simDerivTerm j σ t|
      = OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
        |Real.cos (t * Real.log ((j:ℝ) + 1))| := by
    simp only [simDerivTerm]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg_one_pow,
      abs_of_nonneg (etaBinomCoeff_nonneg j), abs_of_nonneg (log_nonneg_j j),
      abs_of_nonneg (Real.exp_pos _).le]
    ring
  rw [h1]
  calc OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
        |Real.cos (t * Real.log ((j:ℝ) + 1))|
      ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one _) (factor_nonneg j σ)
    _ = _ := by ring

lemma abs_sreDerivSum_le (σ t : ℝ) : |sreDerivSum σ t| ≤ Sbound 1 σ := by
  simp only [sreDerivSum, Sbound]
  calc |∑ j ∈ Finset.range 50, sreDerivTerm j σ t|
      ≤ ∑ j ∈ Finset.range 50, |sreDerivTerm j σ t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 50, (OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
        Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1)))) :=
        Finset.sum_le_sum (fun j _ => abs_sreDerivTerm_le j σ t)
    _ = ∑ j ∈ Finset.range 50, (OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
        Real.log ((j:ℝ) + 1) ^ 1 * Real.exp (-(σ * Real.log ((j:ℝ) + 1)))) := by
        apply Finset.sum_congr rfl
        intro j _
        ring

lemma abs_simDerivSum_le (σ t : ℝ) : |simDerivSum σ t| ≤ Sbound 1 σ := by
  simp only [simDerivSum, Sbound]
  calc |∑ j ∈ Finset.range 50, simDerivTerm j σ t|
      ≤ ∑ j ∈ Finset.range 50, |simDerivTerm j σ t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 50, (OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
        Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1)))) :=
        Finset.sum_le_sum (fun j _ => abs_simDerivTerm_le j σ t)
    _ = ∑ j ∈ Finset.range 50, (OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
        Real.log ((j:ℝ) + 1) ^ 1 * Real.exp (-(σ * Real.log ((j:ℝ) + 1)))) := by
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- Mean-value inequality, one-sided form: if `deriv f ≥ d` on `(a, b)`,
then `f b − f a ≥ d · (b − a)` for `a ≤ b`. -/
lemma sub_ge_of_deriv_ge {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hge : ∀ u ∈ Set.Ioo a b, d ≤ deriv f u) :
    d * (b - a) ≤ f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  · obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope f hab' hcont hdiff
    have hd : d ≤ (f b - f a) / (b - a) := by
      rw [← hc']
      exact hge c hc
    have hb : 0 < b - a := sub_pos.mpr hab'
    calc d * (b - a) ≤ (f b - f a) / (b - a) * (b - a) :=
        mul_le_mul_of_nonneg_right hd hb.le
      _ = f b - f a := div_mul_cancel₀ _ (ne_of_gt hb)

/-- The second t-derivative summand of `sreTerm`:
`(-1)^(j+1) c_j L_j^2 e^{-σ L_j} cos(t L_j)`. -/
def sreDeriv2Term (j : ℕ) (σ t : ℝ) : ℝ :=
  (-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
    Real.log ((j:ℝ) + 1) ^ 2 * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
    Real.cos (t * Real.log ((j:ℝ) + 1))

/-- The second t-derivative summand of `simTerm`:
`(-1)^j c_j L_j^2 e^{-σ L_j} sin(t L_j)`. -/
def simDeriv2Term (j : ℕ) (σ t : ℝ) : ℝ :=
  (-1:ℝ)^j * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
    Real.log ((j:ℝ) + 1) ^ 2 * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
    Real.sin (t * Real.log ((j:ℝ) + 1))

lemma hasDerivAt_sreDeriv2Term (j : ℕ) (σ t : ℝ) :
    HasDerivAt (sreDerivTerm j σ) (sreDeriv2Term j σ t) t := by
  have h2 : HasDerivAt (fun t' : ℝ => Real.sin (t' * Real.log ((j:ℝ) + 1)))
      (Real.cos (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1)) t :=
    (Real.hasDerivAt_sin _).comp t (linMul_hasDerivAt j t)
  have h3 : HasDerivAt (fun t' : ℝ => (-1:ℝ)^(j+1) *
      OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      Real.sin (t' * Real.log ((j:ℝ) + 1)))
      ((-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      (Real.cos (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1))) t :=
    h2.const_mul _
  have hfun : sreDerivTerm j σ
      = (fun t' : ℝ => (-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      Real.sin (t' * Real.log ((j:ℝ) + 1))) := by
    funext t'
    rfl
  have hderiv : sreDeriv2Term j σ t
      = (-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      (Real.cos (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1)) := by
    simp only [sreDeriv2Term]
    ring
  rw [hfun, hderiv]
  exact h3

lemma hasDerivAt_simDeriv2Term (j : ℕ) (σ t : ℝ) :
    HasDerivAt (simDerivTerm j σ) (simDeriv2Term j σ t) t := by
  have h2 : HasDerivAt (fun t' : ℝ => Real.cos (t' * Real.log ((j:ℝ) + 1)))
      (-Real.sin (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1)) t :=
    (Real.hasDerivAt_cos _).comp t (linMul_hasDerivAt j t)
  have h3 : HasDerivAt (fun t' : ℝ => (-1:ℝ)^(j+1) *
      OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      Real.cos (t' * Real.log ((j:ℝ) + 1)))
      ((-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      (-Real.sin (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1))) t :=
    h2.const_mul _
  have hfun : simDerivTerm j σ
      = (fun t' : ℝ => (-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      Real.cos (t' * Real.log ((j:ℝ) + 1))) := by
    funext t'
    rfl
  have hsign : (-1:ℝ)^j = -((-1:ℝ)^(j+1)) := by
    have h := pow_succ (-1:ℝ) j
    linarith
  have hderiv : simDeriv2Term j σ t
      = (-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
      (-Real.sin (t * Real.log ((j:ℝ) + 1)) * Real.log ((j:ℝ) + 1)) := by
    simp only [simDeriv2Term, hsign]
    ring
  rw [hfun, hderiv]
  exact h3

/-- The summed second real-part derivative: `∂_tt (etaEuler (σ+t*I) 50).re`. -/
def sreDeriv2Sum (σ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 50, sreDeriv2Term j σ t

/-- The summed second imaginary-part derivative: `∂_tt (etaEuler (σ+t*I) 50).im`. -/
def simDeriv2Sum (σ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 50, simDeriv2Term j σ t

lemma hasDerivAt_sreDeriv2Sum (σ t : ℝ) :
    HasDerivAt (fun t' : ℝ => ∑ j ∈ Finset.range 50, sreDerivTerm j σ t')
      (sreDeriv2Sum σ t) t :=
  HasDerivAt.fun_sum (fun j _ => hasDerivAt_sreDeriv2Term j σ t)

lemma hasDerivAt_simDeriv2Sum (σ t : ℝ) :
    HasDerivAt (fun t' : ℝ => ∑ j ∈ Finset.range 50, simDerivTerm j σ t')
      (simDeriv2Sum σ t) t :=
  HasDerivAt.fun_sum (fun j _ => hasDerivAt_simDeriv2Term j σ t)

lemma abs_sreDeriv2Term_le (j : ℕ) (σ t : ℝ) :
    |sreDeriv2Term j σ t| ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) ^ 2 * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) := by
  have h1 : |sreDeriv2Term j σ t|
      = OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) ^ 2 *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
        |Real.cos (t * Real.log ((j:ℝ) + 1))| := by
    simp only [sreDeriv2Term]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg_one_pow,
      abs_of_nonneg (etaBinomCoeff_nonneg j),
      abs_of_nonneg (pow_nonneg (log_nonneg_j j) 2),
      abs_of_nonneg (Real.exp_pos _).le]
    ring
  rw [h1]
  calc OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) ^ 2 *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
        |Real.cos (t * Real.log ((j:ℝ) + 1))|
      ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) ^ 2 *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one _)
          (mul_nonneg (mul_nonneg (etaBinomCoeff_nonneg j)
            (pow_nonneg (log_nonneg_j j) 2)) (Real.exp_pos _).le)
    _ = _ := by ring

lemma abs_simDeriv2Term_le (j : ℕ) (σ t : ℝ) :
    |simDeriv2Term j σ t| ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
      Real.log ((j:ℝ) + 1) ^ 2 * Real.exp (-(σ * Real.log ((j:ℝ) + 1))) := by
  have h1 : |simDeriv2Term j σ t|
      = OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) ^ 2 *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
        |Real.sin (t * Real.log ((j:ℝ) + 1))| := by
    simp only [simDeriv2Term]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg_one_pow_j,
      abs_of_nonneg (etaBinomCoeff_nonneg j),
      abs_of_nonneg (pow_nonneg (log_nonneg_j j) 2),
      abs_of_nonneg (Real.exp_pos _).le]
    ring
  rw [h1]
  calc OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) ^ 2 *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) *
        |Real.sin (t * Real.log ((j:ℝ) + 1))|
      ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 50 * Real.log ((j:ℝ) + 1) ^ 2 *
        Real.exp (-(σ * Real.log ((j:ℝ) + 1))) * 1 :=
        mul_le_mul_of_nonneg_left (abs_sin_le_one _)
          (mul_nonneg (mul_nonneg (etaBinomCoeff_nonneg j)
            (pow_nonneg (log_nonneg_j j) 2)) (Real.exp_pos _).le)
    _ = _ := by ring

lemma abs_sreDeriv2Sum_le (σ t : ℝ) : |sreDeriv2Sum σ t| ≤ Sbound 2 σ := by
  simp only [sreDeriv2Sum, Sbound]
  calc |∑ j ∈ Finset.range 50, sreDeriv2Term j σ t|
      ≤ ∑ j ∈ Finset.range 50, |sreDeriv2Term j σ t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 50, (OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
        Real.log ((j:ℝ) + 1) ^ 2 * Real.exp (-(σ * Real.log ((j:ℝ) + 1)))) :=
        Finset.sum_le_sum (fun j _ => abs_sreDeriv2Term_le j σ t)

lemma abs_simDeriv2Sum_le (σ t : ℝ) : |simDeriv2Sum σ t| ≤ Sbound 2 σ := by
  simp only [simDeriv2Sum, Sbound]
  calc |∑ j ∈ Finset.range 50, simDeriv2Term j σ t|
      ≤ ∑ j ∈ Finset.range 50, |simDeriv2Term j σ t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 50, (OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
        Real.log ((j:ℝ) + 1) ^ 2 * Real.exp (-(σ * Real.log ((j:ℝ) + 1)))) :=
        Finset.sum_le_sum (fun j _ => abs_simDeriv2Term_le j σ t)

/-- Bridge: `sreDeriv2Sum` is the t-derivative of `sreDerivSum`, i.e.
`∂_tt (etaEuler (σ+t*I) 50).re`. -/
lemma hasDerivAt_sreDerivSum_deriv2 (σ t : ℝ) :
    HasDerivAt (fun t' : ℝ => sreDerivSum σ t') (sreDeriv2Sum σ t) t :=
  hasDerivAt_sreDeriv2Sum σ t

/-- Bridge: `simDeriv2Sum` is the t-derivative of `simDerivSum`, i.e.
`∂_tt (etaEuler (σ+t*I) 50).im`. -/
lemma hasDerivAt_simDerivSum_deriv2 (σ t : ℝ) :
    HasDerivAt (fun t' : ℝ => simDerivSum σ t') (simDeriv2Sum σ t) t :=
  hasDerivAt_simDeriv2Sum σ t

/-- One-sided MVT bound for the imaginary part: if the t-derivative of
`(etaEuler (σ+·I) 50).im` is `≥ d` on `(a, b)`, then the increment is
`≥ d · (b − a)`. -/
lemma etaEuler_im_sub_ge {σ d a b : ℝ} (hab : a ≤ b)
    (hge : ∀ u ∈ Set.Ioo a b, d ≤ simDerivSum σ u) :
    d * (b - a) ≤
      (OnlineZetaEta6.etaEuler ((σ:ℂ) + (b:ℂ) * Complex.I) 50).im
        - (OnlineZetaEta6.etaEuler ((σ:ℂ) + (a:ℂ) * Complex.I) 50).im :=
  sub_ge_of_deriv_ge hab
    (fun u _ => (hasDerivAt_etaEuler_im σ u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_etaEuler_im σ u).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hasDerivAt_etaEuler_im σ u).deriv]
      exact hge u hu)

/-- One-sided MVT bound for the real part: if the t-derivative of
`(etaEuler (σ+·I) 50).re` is `≥ d` on `(a, b)`, then the increment is
`≥ d · (b − a)`. -/
lemma etaEuler_re_sub_ge {σ d a b : ℝ} (hab : a ≤ b)
    (hge : ∀ u ∈ Set.Ioo a b, d ≤ sreDerivSum σ u) :
    d * (b - a) ≤
      (OnlineZetaEta6.etaEuler ((σ:ℂ) + (b:ℂ) * Complex.I) 50).re
        - (OnlineZetaEta6.etaEuler ((σ:ℂ) + (a:ℂ) * Complex.I) 50).re :=
  sub_ge_of_deriv_ge hab
    (fun u _ => (hasDerivAt_etaEuler_re σ u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_etaEuler_re σ u).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hasDerivAt_etaEuler_re σ u).deriv]
      exact hge u hu)


/-- Mean-value inequality, dual one-sided form: if `deriv f ≤ d` on `(a, b)`,
then `f b − f a ≤ d · (b − a)` for `a ≤ b`. -/
lemma sub_le_of_deriv_le {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hle : ∀ u ∈ Set.Ioo a b, deriv f u ≤ d) :
    f b - f a ≤ d * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  · obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope f hab' hcont hdiff
    have hd : (f b - f a) / (b - a) ≤ d := by
      rw [← hc']
      exact hle c hc
    have hb : 0 < b - a := sub_pos.mpr hab'
    calc f b - f a = (f b - f a) / (b - a) * (b - a) :=
        (div_mul_cancel₀ _ (ne_of_gt hb)).symm
      _ ≤ d * (b - a) := mul_le_mul_of_nonneg_right hd hb.le

/-- One-sided MVT bound (dual) for the real part: if the t-derivative of
`(etaEuler (σ+·I) 50).re` is `≤ d` on `(a, b)`, then the increment is
`≤ d · (b − a)`.  Used for the re_arc radial shift (region C). -/
lemma etaEuler_re_sub_le {σ d a b : ℝ} (hab : a ≤ b)
    (hle : ∀ u ∈ Set.Ioo a b, sreDerivSum σ u ≤ d) :
    (OnlineZetaEta6.etaEuler ((σ:ℂ) + (b:ℂ) * Complex.I) 50).re
        - (OnlineZetaEta6.etaEuler ((σ:ℂ) + (a:ℂ) * Complex.I) 50).re
      ≤ d * (b - a) :=
  sub_le_of_deriv_le hab
    (fun u _ => (hasDerivAt_etaEuler_re σ u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_etaEuler_re σ u).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hasDerivAt_etaEuler_re σ u).deriv]
      exact hle u hu)

/-- One-sided MVT bound (dual) for the imaginary part. -/
lemma etaEuler_im_sub_le {σ d a b : ℝ} (hab : a ≤ b)
    (hle : ∀ u ∈ Set.Ioo a b, simDerivSum σ u ≤ d) :
    (OnlineZetaEta6.etaEuler ((σ:ℂ) + (b:ℂ) * Complex.I) 50).im
        - (OnlineZetaEta6.etaEuler ((σ:ℂ) + (a:ℂ) * Complex.I) 50).im
      ≤ d * (b - a) :=
  sub_le_of_deriv_le hab
    (fun u _ => (hasDerivAt_etaEuler_im σ u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_etaEuler_im σ u).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hasDerivAt_etaEuler_im σ u).deriv]
      exact hle u hu)


/-- **Region-B im mechanism (assembly core).**  If the t-derivative of
`(etaEuler (σ+·I) 50).im` is `≥ d ≥ 0` on `(a, t)` and the imaginary part at
the left endpoint `a` is `≥ e > 0`, then the imaginary part at `t` is `> 0`.
Instantiating `a := τ_in(σ)`, `t` anywhere in the band, and the cell
certificates `d > 0`, `e > 0` from `cert5e4_imcells` gives nonvanishing on
the whole J1-in band piece (imaginary-part mechanism). -/
lemma etaEuler_im_pos_of_edge {σ e d a t : ℝ} (hab : a ≤ t)
    (hge : ∀ u ∈ Set.Ioo a t, d ≤ simDerivSum σ u)
    (hedge : e ≤ (OnlineZetaEta6.etaEuler ((σ:ℂ) + (a:ℂ) * Complex.I) 50).im)
    (hd : 0 ≤ d) (he : 0 < e) :
    0 < (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I) 50).im := by
  have h1 := etaEuler_im_sub_ge hab hge
  have h2 : 0 ≤ d * (t - a) := mul_nonneg hd (sub_nonneg.mpr hab)
  linarith

/-- Dual assembly core for the real-part mechanism (region C): if the
t-derivative of `(etaEuler (σ+·I) 50).re` is `≤ d` on `(a, t)` and the real
part at the RIGHT endpoint `t` (the outer arc) is `≥ e`, then the real part
at the left endpoint `a` is `≥ e - d·(t-a)`. -/
lemma etaEuler_re_ge_of_arc {σ e d a t : ℝ} (hab : a ≤ t)
    (hle : ∀ u ∈ Set.Ioo a t, sreDerivSum σ u ≤ d)
    (hedge : e ≤ (OnlineZetaEta6.etaEuler ((σ:ℂ) + (t:ℂ) * Complex.I) 50).re) :
    e - d * (t - a) ≤ (OnlineZetaEta6.etaEuler ((σ:ℂ) + (a:ℂ) * Complex.I) 50).re := by
  have h1 := etaEuler_re_sub_le hab hle
  linarith


end OnlineZetaJ1Deriv
