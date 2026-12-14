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

end OnlineZetaJ1Deriv
