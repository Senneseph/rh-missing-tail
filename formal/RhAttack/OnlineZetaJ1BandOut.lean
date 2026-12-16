/- NO RH CLAIM. J1-out band geometry: the outer radial band between the
   N2 circle (radius R) and radius R + 3/100.  `tauP` is the upper arc
   (radius R + 3/100); the band over a sigma-column is
   {tauOut σ ≤ t ≤ tauP σ}.  Side-lemmas consumed by the J1-out assembly
   (`OnlineZetaJ1OutBandNonzero`) and the outer GAP chain:
   * `tauOut_le_tauP`      — the band is nonempty and ordered
   * `tauP_le_142_10`      — upper height bound (denominator certificate)
   * `tauOut_ge_1415_100`  — lower height bound (denominator certificate)
   * `tauOut_sub_tauIn_ge` — the radial gap tauOut - tauIn >= 3/100,
     feeding the monotonicity chain im(t) >= im(tauIn) + DLO*(t - tauIn).
-/
import Mathlib
import RhAttack.OnlineZetaJ1Band
import RhAttack.OnlineZetaArcMain

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 400000

open Real Complex OnlineZetaDiskGeom OnlineZetaJ1Band

noncomputable section

namespace OnlineZetaJ1BandOut

noncomputable def tauP (σ : ℝ) : ℝ :=
    T02 + Real.sqrt ((R + 3 / 100) ^ 2 - (σ - 1 / 2) ^ 2)

lemma tauOut_le_tauP {σ : ℝ} : tauOut σ ≤ tauP σ := by
  dsimp [tauOut, tauP]
  apply add_le_add (le_refl T02)
  apply Real.sqrt_le_sqrt
  nlinarith [OnlineZetaDiskGeom.R_pos]

lemma tauP_le_142_10 {σ : ℝ} : tauP σ ≤ 142 / 10 := by
  dsimp [tauP]
  have h1 : Real.sqrt ((R + 3 / 100) ^ 2 - (σ - 1 / 2) ^ 2) ≤ R + 3 / 100 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith [OnlineZetaDiskGeom.R_pos]
    · nlinarith [sq_nonneg (σ - 1 / 2), OnlineZetaDiskGeom.R_pos]
  have hR : R ≤ 71 / 10 := (OnlineZetaDiskGeom.R_lt_71).le
  have hT : T02 = (707:ℝ) / 100 := by norm_num [T02, T0]
  linarith

lemma tauOut_ge_1415_100 {σ : ℝ} (hσ : σ ∈ Set.Icc (0:ℝ) 1) :
    (1415:ℝ) / 100 ≤ tauOut σ := by
  rcases hσ with ⟨hσa, hσb⟩
  dsimp [tauOut]
  have hx : (σ - 1 / 2) ^ 2 ≤ 1 / 4 := by
    nlinarith
  have hw : (707:ℝ) / 100 ≤ Real.sqrt (502349 / 10000) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h2 : ((1415:ℝ) / 100 - T02) ^ 2 ≤ R ^ 2 - (σ - 1 / 2) ^ 2 := by
    have hR2 : R ^ 2 = 502349 / 10000
        + Real.sqrt (502349 / 10000) * (1 / 50) + 1 / 10000 :=
      OnlineZetaArcMain.R_sq_expand
    have hT : T02 = (707:ℝ) / 100 := by norm_num [T02, T0]
    nlinarith
  have h3 := OnlineZetaArcMain.le_sqrt_of_sq_le h2
  have hT : T02 = (707:ℝ) / 100 := by norm_num [T02, T0]
  linarith

lemma tauOut_sub_tauIn_ge {σ : ℝ} (hσ : σ ∈ Set.Icc (0:ℝ) 1) :
    (3:ℝ) / 100 ≤ tauOut σ - tauIn σ := by
  rcases hσ with ⟨hσa, hσb⟩
  have hx : (σ - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have hge : R ≥ 709 / 100 := by
    have h1 : Real.sqrt (502349 / 10000) ≥ 708 / 100 := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    have hR2 : R ^ 2 = 502349 / 10000
        + Real.sqrt (502349 / 10000) * (1 / 50) + 1 / 10000 :=
      OnlineZetaArcMain.R_sq_expand
    nlinarith [OnlineZetaDiskGeom.R_pos]
  have hRin : R = Rin + 3 / 100 := by
    dsimp [Rin, etaBand]
    ring
  have hRin2 : (1:ℝ) / 4 ≤ Rin ^ 2 := by
    dsimp [Rin, etaBand]
    nlinarith
  have hA : (0:ℝ) ≤ Rin ^ 2 - (σ - 1 / 2) ^ 2 := by nlinarith
  have h3 : Real.sqrt (Rin ^ 2 - (σ - 1 / 2) ^ 2) ≤ Rin := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsq : (Real.sqrt (Rin ^ 2 - (σ - 1 / 2) ^ 2) + 3 / 100) ^ 2
      ≤ R ^ 2 - (σ - 1 / 2) ^ 2 := by
    have h1 : Real.sqrt (Rin ^ 2 - (σ - 1 / 2) ^ 2) ^ 2
        = Rin ^ 2 - (σ - 1 / 2) ^ 2 := Real.sq_sqrt hA
    have hR2 : R ^ 2 = (Rin + 3 / 100) ^ 2 := by rw [hRin]
    nlinarith
  have h4 := OnlineZetaArcMain.le_sqrt_of_sq_le hsq
  dsimp [tauOut, tauIn]
  linarith

end OnlineZetaJ1BandOut
