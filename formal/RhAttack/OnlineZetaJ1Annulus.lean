import Mathlib
import RhAttack.OnlineZetaJ1Base
import RhAttack.OnlineZetaJ1BandNonzero
import RhAttack.OnlineZetaJ1BandNonzeroOut
import RhAttack.OnlineZetaGammaWide

/-
OnlineZetaJ1Annulus.lean — J1-D12: the FULL annulus nonvanishing for `ffun`,
the last prerequisite of the J3 certified-quadrature instantiation:

  `ffun_nonzero_annulus : R − 3/100 ≤ ‖z − C‖ → ‖z − C‖ ≤ R + 3/100 →
     ffun z ≠ 0`

The η-annulus with rational radii contains the α-annulus
`{R·e^{−α} ≤ ‖z−C‖ ≤ R·e^{α}}` (α ≈ 0.0042) that the Fourier contour shift
needs, since `R·(e^α − 1) ≈ 0.0298 < 3/100`.

Case split:
- `z.re ≤ 0`: `ffun_ne_zero_left_annulus_out` (FE route, J1Base).
- `1 ≤ z.re`: `ffun_ne_zero_right_of_one_le_re` (Mathlib, J1Base);
  the point `z = 1` is handled there by `ffun_one`.
- `0 < z.re ≤ 1`: geometry — either the THIN band (`z.im ≤ 6/100`, with
  the annulus lower edge forcing `z.im ≥ 707/100 − (R+3/100) ≥ −6/100`),
  covered by `zeta_nonzero_band_wide` (J1-D11) with `z ≠ 1` by hypothesis
  (`z = 1` handled by `ffun_one`), or the HIGH band
  `tauIn z.re ≤ z.im ≤ tauP z.re`, split at `tauOut`:
  `[tauIn, tauOut]` by `zeta_nonzero_band_J1` (J1-D8c) and
  `[tauOut, tauP]` by `zeta_nonzero_band_J1out` (J1-D10); the ffun level
  follows from `ffun_ne_zero_of_zeta_ne_zero` since `z.im ≥ tauIn ≥ 707/100`
  excludes `z = 1`.

Geometry facts used: `‖z−C‖² = (z.re−1/2)² + (z.im−707/100)²`;
`R ≤ 71/10` and `R ≥ 709/100` (both via `√(502349/10000)` rational
bounds); the high-band sqrt inequalities via
`OnlineZetaArcMain.sqrt_le_of_le_sq` and `Real.sqrt_le_sqrt`.

No RH claim: a pure nonvanishing estimate on a compact annulus.
-/

open Set Real Complex Filter MeasureTheory Topology

noncomputable section

namespace OnlineZetaJ1Annulus

open OnlineZetaDiskGeom OnlineZetaJ1Band OnlineZetaJ1BandOut
open OnlineZetaJ1BandNonzero OnlineZetaJ1BandNonzeroOut OnlineZetaJ1Base
open OnlineZetaGammaWide OnlineZetaPoleRemoved

set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 400000

lemma T02_eq : T02 = (707:ℝ)/100 := by norm_num [T02, T0]

lemma C_re : C.re = (1:ℝ)/2 := by
  simp [C, T02, T0]

lemma C_im : C.im = (707:ℝ)/100 := by
  simp [C, T02, T0]
  norm_num

/-- The rational form of `R`. -/
lemma R_eq : R = Real.sqrt (502349/10000) + 1/100 := by
  have e1 : (1/4 + T02^2 : ℝ) = 502349/10000 := by norm_num [T02, T0]
  have e2 : Δ = (1/100 : ℝ) := by norm_num [Δ]
  rw [show R = Real.sqrt (1/4 + T02^2) + Δ from rfl, e1, e2]

lemma R_le_71_10 : R ≤ (71:ℝ)/10 := by
  rw [R_eq]
  have h2 : Real.sqrt (502349/10000) ≤ Real.sqrt (((709:ℝ)/100)^2) :=
    Real.sqrt_le_sqrt (by norm_num)
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 709/100)] at h2
  linarith

lemma R_ge_709_100 : R ≥ (709:ℝ)/100 := by
  rw [R_eq]
  have h2 : (708:ℝ)/100 ≤ Real.sqrt (502349/10000) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  linarith

/-- The norm expansion around `C`. -/
lemma normSq_sub_C (z : ℂ) :
    ‖z - C‖^2 = (z.re - 1/2)^2 + (z.im - 707/100)^2 := by
  have h1 : ‖z - C‖^2 = Complex.normSq (z - C) := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  rw [h1, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, C_re, C_im]
  ring

/-- The lower edge of the annulus bounds `z.im` from below. -/
lemma im_lower {z : ℂ} (hzout : ‖z - C‖ ≤ R + 3 / 100) :
    (707:ℝ)/100 - (R + 3/100) ≤ z.im := by
  have hsq := normSq_sub_C z
  have h2 : ‖z - C‖^2 ≤ (R + 3/100)^2 := by
    nlinarith [hzout, norm_nonneg (z - C)]
  have h3 : (z.im - 707/100)^2 ≤ (R + 3/100)^2 := by
    nlinarith [hsq, h2, sq_nonneg (z.re - 1/2)]
  have h4 : (0:ℝ) ≤ R + 3/100 := by linarith [R_pos]
  have h5 : |z.im - 707/100| ≤ R + 3/100 := by
    have h6 := sq_le_sq.mp h3
    rwa [abs_of_nonneg h4] at h6
  linarith [abs_le.mp h5]

/-- The geometric split of the annulus over `0 < Re z ≤ 1`. -/
lemma geom_split {z : ℂ} (hs0 : 0 < z.re) (hs1 : z.re ≤ 1)
    (hzin : R - 3 / 100 ≤ ‖z - C‖) (hzout : ‖z - C‖ ≤ R + 3 / 100) :
    z.im ≤ 6/100 ∨ (tauIn z.re ≤ z.im ∧ z.im ≤ tauP z.re) := by
  have hsq := normSq_sub_C z
  have hRin0 : (0:ℝ) ≤ R - 3/100 := by linarith [R_ge_709_100]
  have hrin : (R - 3/100)^2 ≤ ‖z - C‖^2 := by
    nlinarith [hzin, hRin0, norm_nonneg (z - C)]
  have hRout : ‖z - C‖^2 ≤ (R + 3/100)^2 := by
    nlinarith [hzout, norm_nonneg (z - C)]
  by_cases him : z.im ≤ 6/100
  · exact Or.inl him
  · -- the high case: z.im > 6/100 forces z.im ≥ 707/100
    have him2 : (6:ℝ)/100 < z.im := by linarith
    have hnonneg : (0:ℝ) ≤ z.im - 707/100 := by
      by_contra h
      have h1 : z.im < (707:ℝ)/100 := by linarith
      have hA : (0:ℝ) < (707:ℝ)/100 - z.im := by linarith
      have hB : (0:ℝ) < z.im - (6:ℝ)/100 := by linarith
      have h7 : ((707:ℝ)/100 - z.im)^2 < ((701:ℝ)/100)^2 := by
        have hfac : ((701:ℝ)/100)^2 - ((707:ℝ)/100 - z.im)^2
            = ((701:ℝ)/100 - ((707:ℝ)/100 - z.im))
              * ((701:ℝ)/100 + ((707:ℝ)/100 - z.im)) := by ring
        have hpos : (0:ℝ)
            < ((701:ℝ)/100 - ((707:ℝ)/100 - z.im))
              * ((701:ℝ)/100 + ((707:ℝ)/100 - z.im)) := by
          apply mul_pos
          · linarith
          · linarith
        nlinarith
      have h5 : (R - 3/100)^2 ≥ ((706:ℝ)/100)^2 := by
        have h6 : R - 3/100 ≥ (706:ℝ)/100 := by linarith [R_ge_709_100]
        nlinarith
      have h2 : (R - 3/100)^2 ≤ (z.re - 1/2)^2 + (z.im - 707/100)^2 := by
        linarith [hsq, hrin]
      have h3 : (z.re - 1/2)^2 ≤ (1/4:ℝ) := by
        have h4 : |z.re - 1/2| ≤ (1:ℝ)/2 := by
          rw [abs_le]
          constructor <;> linarith
        have h5 : |z.re - 1/2| ^ 2 ≤ ((1:ℝ)/2) ^ 2 := by gcongr
        have h6 : |z.re - 1/2| ^ 2 = (z.re - 1/2) ^ 2 := by rw [sq_abs]
        nlinarith
      have h8 : (z.im - 707/100)^2 = ((707:ℝ)/100 - z.im)^2 := by ring
      nlinarith
    -- lower: tauIn z.re ≤ z.im
    have hlo2 : (R - 3/100)^2 - (z.re - 1/2)^2 ≤ (z.im - 707/100)^2 := by
      linarith [hsq, hrin]
    have hsqrtlo : Real.sqrt ((R - 3/100)^2 - (z.re - 1/2)^2) ≤ z.im - 707/100 :=
      OnlineZetaArcMain.sqrt_le_of_le_sq hnonneg hlo2
    have htauIn : tauIn z.re
        = (707:ℝ)/100 + Real.sqrt ((R - 3/100)^2 - (z.re - 1/2)^2) := by
      dsimp [tauIn, Rin, etaBand]
      norm_num [T02, T0]
    have hlo : tauIn z.re ≤ z.im := by linarith [hsqrtlo, htauIn]
    -- upper: z.im ≤ tauP z.re
    have hhi2 : (z.im - 707/100)^2 ≤ (R + 3/100)^2 - (z.re - 1/2)^2 := by
      linarith [hsq, hRout]
    have hsqrtHi : Real.sqrt ((z.im - 707/100)^2)
        ≤ Real.sqrt ((R + 3/100)^2 - (z.re - 1/2)^2) :=
      Real.sqrt_le_sqrt hhi2
    have h1 : Real.sqrt ((z.im - 707/100)^2) = z.im - 707/100 :=
      Real.sqrt_sq hnonneg
    have htauP : tauP z.re
        = (707:ℝ)/100 + Real.sqrt ((R + 3/100)^2 - (z.re - 1/2)^2) := by
      dsimp [tauP]
      norm_num [T02, T0]
    have hhi : z.im ≤ tauP z.re := by linarith [hsqrtHi, h1, htauP]
    exact Or.inr ⟨hlo, hhi⟩

/-- The full annulus nonvanishing for `ffun`. -/
theorem ffun_nonzero_annulus {z : ℂ} (hzin : R - 3 / 100 ≤ ‖z - C‖)
    (hzout : ‖z - C‖ ≤ R + 3 / 100) : ffun z ≠ 0 := by
  by_cases hσ : z.re ≤ 0
  · exact ffun_ne_zero_left_annulus_out hσ hzout
  · by_cases hσ1 : 1 ≤ z.re
    · exact ffun_ne_zero_right_of_one_le_re hσ1
    · have hs0 : (0:ℝ) < z.re := by linarith
      have hs1 : z.re ≤ 1 := by linarith
      have hsplit := geom_split hs0 hs1 hzin hzout
      cases hsplit with
      | inl hthin =>
        by_cases hz1 : z = 1
        · rw [hz1, OnlineZetaPoleRemoved.ffun_one]
          exact one_ne_zero
        · have hthnin : |z.im| ≤ (6:ℝ)/100 := by
            have h2 := im_lower hzout
            have h3 : (707:ℝ)/100 - (R + 3/100) ≥ -(6:ℝ)/100 := by
              linarith [R_le_71_10]
            rw [abs_le]
            constructor <;> linarith
          have hden := one_sub_two_cpow_ne_zero_band_wide hthnin hz1
          exact ffun_ne_zero_of_zeta_ne_zero hz1
            (zeta_nonzero_band_wide z hs0 hs1 hthnin hden)
      | inr hhigh =>
        have hz1 : z ≠ 1 := by
          intro h
          have h2 : tauIn z.re ≤ z.im := hhigh.1
          rw [h] at h2
          simp at h2
          have h3 : (707:ℝ)/100 ≤ tauIn (1:ℝ) := by
            have h4 : Real.sqrt (Rin ^ 2 - ((1:ℝ) - 1 / 2) ^ 2) ≥ 0 :=
              Real.sqrt_nonneg _
            have h5 : tauIn (1:ℝ)
                = T02 + Real.sqrt (Rin ^ 2 - ((1:ℝ) - 1 / 2) ^ 2) := rfl
            rw [h5]
            have h6 : T02 = (707:ℝ)/100 := T02_eq
            linarith
          linarith
        by_cases hto : z.im ≤ tauOut z.re
        · have hζ := zeta_nonzero_band_J1 hs0 hs1 hhigh.1 hto
          exact ffun_ne_zero_of_zeta_ne_zero hz1 hζ
        · have hζ := zeta_nonzero_band_J1out hs0 hs1 (by linarith) hhigh.2
          exact ffun_ne_zero_of_zeta_ne_zero hz1 hζ

end OnlineZetaJ1Annulus
end
