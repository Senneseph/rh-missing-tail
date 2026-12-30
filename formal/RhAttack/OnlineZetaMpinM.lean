import RhAttack.OnlineZetaJ3G
import RhAttack.OnlineZetaMpinD3
import RhAttack.OnlineZetaAnnulusBound
import RhAttack.OnlineZetaDiskGeom

open Complex OnlineZetaDiskGeom OnlineZetaJ3H OnlineZetaAnnulusBound OnlineZetaJ3G

namespace OnlineZetaMpinM

/-- The concrete `gprime` constant, given an explicit annulus lower bound `m`. -/
noncomputable def Mprime_of_m (m : ℝ) : ℝ :=
  (ffunAnnulusM_142 * ffunAnnulusM_142 / alphaStrip) / (2 * (m * m))

/-- The concrete `gCircle` constant, given an explicit annulus lower bound `m`. -/
noncomputable def C_of_m (m : ℝ) : ℝ :=
  max |Real.log m| (Real.log ffunAnnulusM)

/-- The concrete trapz decay constant, given an explicit annulus lower bound `m`. -/
noncomputable def M_of_m (m : ℝ) : ℝ := max (Mprime_of_m m) (C_of_m m)

/-- **Strip lower bound for `hfun`, given an explicit annulus lower bound `m`.**
The `circleW` factor follows by conjugation, as in `norm_hfun_ge_on_strip`. -/
lemma norm_hfun_ge_on_strip_of_m {m : ℝ} (hm : 0 < m)
    (hlo : ∀ s : ℂ, R - 3 / 100 ≤ ‖s - C‖ → ‖s - C‖ ≤ R + 3 / 100 →
      m ≤ ‖OnlineZetaPoleRemoved.ffun s‖) :
    ∀ t : ℂ, |t.im| < alphaStrip → m * m ≤ ‖hfun t‖ := by
  intro t ht
  have hZ := OnlineZetaJ3H.circleZ_norm_mem_annulus ht
  have hct : |(starRingEnd ℂ t).im| < alphaStrip := by
    have h1 : (starRingEnd ℂ t).im = -(t.im) := by
      rw [OnlineZetaJ3H.starRingEnd_eq_conj, Complex.conj_im]
    rw [h1, abs_neg]; exact ht
  have hW := OnlineZetaJ3H.circleZ_norm_mem_annulus hct
  have heq : OnlineZetaPoleRemoved.ffun (circleW t)
      = starRingEnd ℂ (OnlineZetaPoleRemoved.ffun (circleZ (starRingEnd ℂ t))) := by
    rw [OnlineZetaJ3H.circleW_eq_starRingEnd_circleZ, OnlineZetaJ3H.ffun_conj]
  have h1 : m ≤ ‖OnlineZetaPoleRemoved.ffun (circleZ t)‖ := hlo _ hZ.1 hZ.2
  have h2 : m ≤ ‖OnlineZetaPoleRemoved.ffun (circleZ (starRingEnd ℂ t))‖ :=
    hlo _ hW.1 hW.2
  calc m * m ≤ ‖OnlineZetaPoleRemoved.ffun (circleZ t)‖ *
        ‖OnlineZetaPoleRemoved.ffun (circleZ (starRingEnd ℂ t))‖ :=
        mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
    _ = ‖OnlineZetaPoleRemoved.ffun (circleZ t)‖ *
        ‖starRingEnd ℂ (OnlineZetaPoleRemoved.ffun (circleZ (starRingEnd ℂ t)))‖ := by
        rw [OnlineZetaJ3G.norm_starRingEnd]
    _ = ‖OnlineZetaPoleRemoved.ffun (circleZ t)‖ *
        ‖OnlineZetaPoleRemoved.ffun (circleW t)‖ := by rw [heq]
    _ = ‖hfun t‖ := by simp only [hfun]; rw [norm_mul]

/-- **`gprime` bound, instantiated at `D = ffunAnnulusM_142² / alphaStrip`.** -/
lemma gprime_norm_le_instantiated {m : ℝ} (hm : 0 < m)
    (hlo : ∀ s : ℂ, R - 3 / 100 ≤ ‖s - C‖ → ‖s - C‖ ≤ R + 3 / 100 →
      m ≤ ‖OnlineZetaPoleRemoved.ffun s‖) :
    ∀ t : ℂ, |t.im| < alphaStrip → ‖gprime t‖ ≤ Mprime_of_m m := by
  have hD : ∀ t : ℂ, |t.im| < alphaStrip →
      ‖deriv hfun t‖ ≤ ffunAnnulusM_142 * ffunAnnulusM_142 / alphaStrip :=
    fun t ht => OnlineZetaMpinD3.deriv_hfun_norm_le_instantiated ht
  have hmm : 0 < m * m := mul_pos hm hm
  have h := OnlineZetaJ3G.gprime_norm_le (D := ffunAnnulusM_142 * ffunAnnulusM_142 / alphaStrip)
    (m' := m * m) hmm (norm_hfun_ge_on_strip_of_m hm hlo) hD
  intro t ht
  exact h t ht

/-- **`gCircle` bound, given an explicit annulus lower bound `m`.** -/
lemma norm_gCircle_le_C_of_m {m : ℝ} (hm : 0 < m)
    (hlo : ∀ s : ℂ, R - 3 / 100 ≤ ‖s - C‖ → ‖s - C‖ ≤ R + 3 / 100 →
      m ≤ ‖OnlineZetaPoleRemoved.ffun s‖) :
    ∀ t : ℝ, ‖(gCircle t : ℂ)‖ ≤ C_of_m m := by
  intro t
  have hge : m ≤ ‖OnlineZetaPoleRemoved.ffun (circleZ (t : ℂ))‖ := by
    apply hlo
    · rw [OnlineZetaJ3G.norm_circleZ_sub_C_of_real]; linarith [R_pos]
    · rw [OnlineZetaJ3G.norm_circleZ_sub_C_of_real]; linarith [R_pos]
  have hle : ‖OnlineZetaPoleRemoved.ffun (circleZ (t : ℂ))‖ ≤ ffunAnnulusM :=
    OnlineZetaJ3G.norm_ffun_circleZ_le t
  have hpos : 0 < ‖OnlineZetaPoleRemoved.ffun (circleZ (t : ℂ))‖ :=
    lt_of_lt_of_le hm hge
  have hre : ‖(gCircle t : ℂ)‖ = |gCircle t| := by simp
  rw [hre]
  have hlo' : Real.log m ≤ gCircle t := by
    simp only [gCircle]; exact Real.log_le_log hm hge
  have hhi' : gCircle t ≤ Real.log ffunAnnulusM := by
    simp only [gCircle]; exact Real.log_le_log hpos hle
  have h1 : gCircle t ≤ C_of_m m :=
    le_trans hhi' (le_max_right _ _)
  have h2 : -(C_of_m m) ≤ gCircle t := by
    have h3 : -gCircle t ≤ -Real.log m := by linarith
    have h4 : -Real.log m ≤ |Real.log m| := neg_le_abs _
    have h5 : |Real.log m| ≤ C_of_m m := le_max_left _ _
    linarith
  exact abs_le.mpr ⟨h2, h1⟩

/-- **Fourier decay for `gCircle`, with the concrete constant `M_of_m`.** -/
lemma fourierCoeffOn_gCircle_coe_le_of_m {m : ℝ} (hm : 0 < m)
    (hlo : ∀ s : ℂ, R - 3 / 100 ≤ ‖s - C‖ → ‖s - C‖ ≤ R + 3 / 100 →
      m ≤ ‖OnlineZetaPoleRemoved.ffun s‖) (k : ℤ) :
    ‖fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k‖
      ≤ M_of_m m * Real.exp (-(k.natAbs : ℝ) * OnlineZetaJ3G.alphaShift) :=
  OnlineZetaJ3G.norm_fourierCoeffOn_gCircle_coe_le_int
    (M' := Mprime_of_m m) (C := C_of_m m) (α' := OnlineZetaJ3G.alphaShift)
    (gprime_norm_le_instantiated hm hlo)
    (norm_gCircle_le_C_of_m hm hlo)
    OnlineZetaJ3G.alphaShift_nonneg OnlineZetaJ3G.alphaShift_lt k

/-- **Trapz error bound with the concrete constant `M_of_m` and `α = alphaShift`.** -/
lemma trapz_gCircle_error_of_m {m : ℝ} (hm : 0 < m)
    (hlo : ∀ s : ℂ, R - 3 / 100 ≤ ‖s - C‖ → ‖s - C‖ ≤ R + 3 / 100 →
      m ≤ ‖OnlineZetaPoleRemoved.ffun s‖) (N : ℕ) (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, (gCircle (2 * Real.pi * (j : ℝ) / N) : ℂ)
        - fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) 0‖
      ≤ 2 * M_of_m m * Real.exp (-((N : ℝ) * OnlineZetaJ3G.alphaShift))
          / (1 - Real.exp (-((N : ℝ) * OnlineZetaJ3G.alphaShift))) := by
  have hM : 0 ≤ M_of_m m := by
    have h142 : 0 < ffunAnnulusM_142 := by
      unfold ffunAnnulusM_142
      positivity
    unfold M_of_m
    apply le_max_of_le_left
    unfold Mprime_of_m
    apply div_nonneg
    · exact div_nonneg (mul_nonneg h142.le h142.le) (le_of_lt OnlineZetaJ3G.alphaStrip_pos)
    · apply mul_nonneg (by norm_num) (le_of_lt (mul_pos hm hm))
  have hser : ∀ x : ℝ, HasSum
      (fun k : ℤ => fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k *
        cexp ((k : ℂ) * (x : ℂ) * I)) ((gCircle x : ℂ)) := by
    have hinst : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    intro x
    exact @OnlineZetaJ3G.hser_gCircle _ x
  exact TrapzAliasing.norm_trapz_sub_fourierCoeffOn_zero_le
    (fun t => (gCircle t : ℂ)) N hN (M_of_m m) OnlineZetaJ3G.alphaShift hM
    OnlineZetaJ3G.alphaShift_pos
    (fourierCoeffOn_gCircle_coe_le_of_m hm hlo) hser

end OnlineZetaMpinM
