import Mathlib
import RhAttack.OnlineZetaDiskGeom

open Complex Real Set

/-!
# J1-in band geometry

The J1-in annulus `{R - η ≤ ‖z - C‖ ≤ R} ∩ {0 < Re z ≤ 1}` (upper half) is
parametrized by the inner/outer edge heights

    tauIn  σ = T02 + √((R-η)² - (σ-½)²),
    tauOut σ = T02 + √( R²    - (σ-½)²),

with η = 3/100.  A point `z` with `Re z ∈ [0,1]` and `Im z > T02` lies in the
annulus iff `tauIn (Re z) ≤ Im z ≤ tauOut (Re z)`.  This is the geometric
scaffold for the imaginary-part mechanism (region-plan v2/v3): the inner edge
`tauIn` carries the edge certificate, the outer edge `tauOut` is the N2
circle.  Pure geometry over exact rationals; NO RH CLAIM.
-/

namespace OnlineZetaJ1Band
noncomputable section

open OnlineZetaDiskGeom (T02 R C Δ)

/-- The J1-in annulus radial width η = 3/100. -/
def etaBand : ℝ := (3 : ℝ) / 100

/-- Inner radius of the J1-in annulus. -/
def Rin : ℝ := R - etaBand

/-- Inner-edge height. -/
def tauIn (σ : ℝ) : ℝ := T02 + Real.sqrt (Rin ^ 2 - (σ - 1 / 2) ^ 2)

/-- Outer-edge height (the circle). -/
def tauOut (σ : ℝ) : ℝ := T02 + Real.sqrt (R ^ 2 - (σ - 1 / 2) ^ 2)

theorem etaBand_pos : 0 < etaBand := by norm_num [etaBand]

theorem R_gt_7 : (7 : ℝ) < R := by
  dsimp [R]
  have h1 : (7 : ℝ) < Real.sqrt (1 / 4 + T02 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [T02, OnlineZetaDiskGeom.T0]
  linarith [OnlineZetaDiskGeom.Δ_pos]

theorem Rin_pos : 0 < Rin := by dsimp [Rin, etaBand]; linarith [R_gt_7]

private theorem le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h' : |a| ≤ |b| := sq_le_sq.mp h
  rw [abs_of_nonneg ha, abs_of_nonneg hb] at h'
  exact h'

theorem sq_sub_le_quarter {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    (σ - 1 / 2) ^ 2 ≤ 1 / 4 := by
  have h1 : -1 / 2 ≤ σ - 1 / 2 := by linarith [hσ.1]
  have h2 : σ - 1 / 2 ≤ 1 / 2 := by linarith [hσ.2]
  nlinarith

theorem rin_sq_sub_pos {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    0 < Rin ^ 2 - (σ - 1 / 2) ^ 2 := by
  have h1 : (σ - 1 / 2) ^ 2 ≤ 1 / 4 := sq_sub_le_quarter hσ
  have h2 : (1 : ℝ) / 4 < Rin ^ 2 := by
    have h3 : (1 : ℝ) / 2 < Rin := by dsimp [Rin, etaBand]; linarith [R_gt_7]
    nlinarith
  linarith

theorem r_sq_sub_pos {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    0 < R ^ 2 - (σ - 1 / 2) ^ 2 := by
  have h1 : (σ - 1 / 2) ^ 2 ≤ 1 / 4 := sq_sub_le_quarter hσ
  have h2 : (1 : ℝ) / 4 < R ^ 2 := by
    have h3 : (1 : ℝ) / 2 < R := by linarith [R_gt_7]
    nlinarith
  linarith

theorem tauIn_le_tauOut {σ : ℝ} (_hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    tauIn σ ≤ tauOut σ := by
  dsimp [tauIn, tauOut]
  refine add_le_add (le_refl T02) ?_
  apply Real.sqrt_le_sqrt
  dsimp [Rin, etaBand]
  nlinarith [R_gt_7, etaBand_pos]

theorem norm_sub_C_sq {z : ℂ} :
    ‖z - C‖ ^ 2 = (z.re - 1 / 2) ^ 2 + (z.im - T02) ^ 2 := by
  dsimp [C]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sub_re, sub_im]
  ring_nf

/-- Band membership: for `Re z ∈ [0,1]`, `Im z > T02`, the point lies in the
closed annulus `{Rin ≤ ‖z-C‖ ≤ R}` iff `tauIn (Re z) ≤ Im z ≤ tauOut (Re z)`. -/
theorem mem_band_iff {z : ℂ} (hzre : z.re ∈ Set.Icc (0 : ℝ) 1) (hzim : T02 < z.im) :
    (Rin ≤ ‖z - C‖ ∧ ‖z - C‖ ≤ R) ↔
      (tauIn z.re ≤ z.im ∧ z.im ≤ tauOut z.re) := by
  have hnsq : ‖z - C‖ ^ 2 = (z.re - 1 / 2) ^ 2 + (z.im - T02) ^ 2 := norm_sub_C_sq
  have htim : 0 < z.im - T02 := sub_pos.mpr hzim
  have hRin0 : 0 ≤ Rin := le_of_lt Rin_pos
  have hnorm0 : 0 ≤ ‖z - C‖ := norm_nonneg _
  have hR0 : 0 ≤ R := by linarith [R_gt_7]
  constructor
  · rintro ⟨h1, h2⟩
    have hsq1 : Rin ^ 2 ≤ ‖z - C‖ ^ 2 := by
      simp only [pow_two]; exact mul_self_le_mul_self hRin0 h1
    have hsq2 : ‖z - C‖ ^ 2 ≤ R ^ 2 := by
      simp only [pow_two]; exact mul_self_le_mul_self hnorm0 h2
    constructor
    · dsimp [tauIn]
      have h3 : Rin ^ 2 - (z.re - 1 / 2) ^ 2 ≤ (z.im - T02) ^ 2 := by
        rw [hnsq] at hsq1; linarith
      have h4 : Real.sqrt (Rin ^ 2 - (z.re - 1 / 2) ^ 2) ≤ z.im - T02 :=
        Real.sqrt_le_iff.mpr ⟨htim.le, h3⟩
      linarith
    · dsimp [tauOut]
      have h3 : (z.im - T02) ^ 2 ≤ R ^ 2 - (z.re - 1 / 2) ^ 2 := by
        rw [hnsq] at hsq2; linarith
      have h4 : z.im - T02 ≤ Real.sqrt (R ^ 2 - (z.re - 1 / 2) ^ 2) := by
        rw [← Real.sqrt_sq htim.le]
        apply Real.sqrt_le_sqrt
        linarith
      linarith
  · rintro ⟨h1, h2⟩
    have h1' : Real.sqrt (Rin ^ 2 - (z.re - 1 / 2) ^ 2) ≤ z.im - T02 := by
      dsimp [tauIn] at h1; linarith
    have h2' : z.im - T02 ≤ Real.sqrt (R ^ 2 - (z.re - 1 / 2) ^ 2) := by
      dsimp [tauOut] at h2; linarith
    constructor
    · have h4 : Rin ^ 2 - (z.re - 1 / 2) ^ 2 ≤ (z.im - T02) ^ 2 :=
        (Real.sqrt_le_iff.mp h1').2
      have h5 : Rin ^ 2 ≤ (z.re - 1 / 2) ^ 2 + (z.im - T02) ^ 2 := by linarith
      have h6 : Rin ^ 2 ≤ ‖z - C‖ ^ 2 := by rw [hnsq]; exact h5
      exact le_of_sq_le_sq_nonneg hRin0 hnorm0 h6
    · have h4 : (z.im - T02) ^ 2 ≤ R ^ 2 - (z.re - 1 / 2) ^ 2 := by
        have hx : 0 ≤ R ^ 2 - (z.re - 1 / 2) ^ 2 := le_of_lt (r_sq_sub_pos hzre)
        have h6 : Real.sqrt (R ^ 2 - (z.re - 1 / 2) ^ 2)
            * Real.sqrt (R ^ 2 - (z.re - 1 / 2) ^ 2) = R ^ 2 - (z.re - 1 / 2) ^ 2 := by
          rw [← pow_two]; exact Real.sq_sqrt hx
        have h5 : (z.im - T02) * (z.im - T02)
            ≤ Real.sqrt (R ^ 2 - (z.re - 1 / 2) ^ 2)
              * Real.sqrt (R ^ 2 - (z.re - 1 / 2) ^ 2) :=
          mul_self_le_mul_self htim.le h2'
        rw [h6, ← pow_two] at h5
        exact h5
      have h5 : (z.re - 1 / 2) ^ 2 + (z.im - T02) ^ 2 ≤ R ^ 2 := by linarith
      have h6 : ‖z - C‖ ^ 2 ≤ R ^ 2 := by rw [hnsq]; exact h5
      exact le_of_sq_le_sq_nonneg hnorm0 hR0 h6

end
end OnlineZetaJ1Band
