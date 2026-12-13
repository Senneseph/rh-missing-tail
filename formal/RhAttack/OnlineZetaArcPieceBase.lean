/- NO RH CLAIM. Phase 1 increment 5e (part 2): shared base for the certified
   per-piece eta-component enclosures on the critical-circle arc.

   This module contains only reusable interval-arithmetic machinery
   (products, sums, trig quadratics, exp windows) and the two term-shape
   definitions used by the generated piece modules
   `OnlineZetaArcPieceNN`. Every numeric fact lives in the generated
   modules, where exact rationals are replayed by `norm_num`/`linarith`.

   Generated helpers: see scripts/rh/cert5e2_pieces.py and
   scripts/rh/cert5e2_emit_pieces.py. -/
import Mathlib
import RhAttack.OnlineZetaEtaUpperBand

set_option linter.style.longLine false
set_option linter.style.whitespace false

open Real

noncomputable section

namespace OnlineZetaArcPiece

/-- The real-part summand of `etaEuler s 50` at `s = σ + t*I`, binomially
collapsed: `(-1)^j c_j e^{-σ L_j} cos(t L_j)` with `L_j = log (j+1)`. -/
def sreTerm (j : ℕ) (σ t : ℝ) : ℝ :=
  (-1:ℝ)^j * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
    Real.exp (-(σ * Real.log ((j:ℝ) + 1))) * Real.cos (t * Real.log ((j:ℝ) + 1))

/-- The imaginary-part summand (sign-flipped): `(-1)^(j+1) c_j e^{-σ L_j} sin(t L_j)`. -/
def simTerm (j : ℕ) (σ t : ℝ) : ℝ :=
  (-1:ℝ)^(j+1) * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 *
    Real.exp (-(σ * Real.log ((j:ℝ) + 1))) * Real.sin (t * Real.log ((j:ℝ) + 1))



-- 1. product of two intervals: min/max of the four corners
lemma mul_mem_Icc (c1 c2 d1 d2 p q : ℝ)
    (hp : p ∈ Set.Icc c1 c2) (hq : q ∈ Set.Icc d1 d2) :
    p * q ∈ Set.Icc (min (c1*d1) (min (c1*d2) (min (c2*d1) (c2*d2))))
                   (max (c1*d1) (max (c1*d2) (max (c2*d1) (c2*d2)))) := by
  rcases hp with ⟨hc1, hc2⟩
  rcases hq with ⟨hd1, hd2⟩
  constructor
  · -- min4 ≤ min(c1*q, c2*q) ≤ p*q
    have hlo : min (c1*q) (c2*q) ≤ p * q := by
      rcases le_total 0 q with hq0 | hq0
      · exact le_trans (min_le_left (c1*q) (c2*q)) (mul_le_mul_of_nonneg_right hc1 hq0)
      · exact le_trans (min_le_right (c1*q) (c2*q)) (mul_le_mul_of_nonpos_right hc2 hq0)
    have ha : min (c1*d1) (c1*d2) ≤ c1*q := by
      rcases le_total 0 c1 with hc | hc
      · exact le_trans (min_le_left (c1*d1) (c1*d2)) (mul_le_mul_of_nonneg_left hd1 hc)
      · exact le_trans (min_le_right (c1*d1) (c1*d2)) (mul_le_mul_of_nonpos_left hd2 hc)
    have hb : min (c2*d1) (c2*d2) ≤ c2*q := by
      rcases le_total 0 c2 with hc | hc
      · exact le_trans (min_le_left (c2*d1) (c2*d2)) (mul_le_mul_of_nonneg_left hd1 hc)
      · exact le_trans (min_le_right (c2*d1) (c2*d2)) (mul_le_mul_of_nonpos_left hd2 hc)
    have h1 : min (c1*d1) (min (c1*d2) (min (c2*d1) (c2*d2))) ≤ min (c1*d1) (c1*d2) :=
      min_le_min_left (c1*d1) (min_le_left (c1*d2) (min (c2*d1) (c2*d2)))
    have h2 : min (c1*d1) (min (c1*d2) (min (c2*d1) (c2*d2))) ≤ min (c2*d1) (c2*d2) :=
      le_trans (min_le_right (c1*d1) (min (c1*d2) (min (c2*d1) (c2*d2))))
        (min_le_right (c1*d2) (min (c2*d1) (c2*d2)))
    exact le_trans (le_min (le_trans h1 ha) (le_trans h2 hb)) hlo
  · -- p*q ≤ max(c1*q, c2*q) ≤ max4
    have hup : p * q ≤ max (c1*q) (c2*q) := by
      rcases le_total 0 q with hq0 | hq0
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hc2 hq0)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hc1 hq0)
    have ha : c1*q ≤ max (c1*d1) (c1*d2) := by
      rcases le_total 0 c1 with hc | hc
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hd2 hc)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hd1 hc)
    have hb : c2*q ≤ max (c2*d1) (c2*d2) := by
      rcases le_total 0 c2 with hc | hc
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hd2 hc)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hd1 hc)
    have hu : max (c1*q) (c2*q) ≤ max (max (c1*d1) (c1*d2)) (max (c2*d1) (c2*d2)) :=
      max_le_max ha hb
    have he : max (max (c1*d1) (c1*d2)) (max (c2*d1) (c2*d2))
        = max (c1*d1) (max (c1*d2) (max (c2*d1) (c2*d2))) := max_assoc _ _ _
    exact le_trans hup (he ▸ hu)

lemma add_mem_Icc (a1 a2 b1 b2 x y : ℝ) (hx : x ∈ Set.Icc a1 a2) (hy : y ∈ Set.Icc b1 b2) :
    x + y ∈ Set.Icc (a1+b1) (a2+b2) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma sub_mem_Icc (a1 a2 b1 b2 x y : ℝ) (hx : x ∈ Set.Icc a1 a2) (hy : y ∈ Set.Icc b1 b2) :
    x - y ∈ Set.Icc (a1-b2) (a2-b1) :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma sum_mem_Icc {ι : Type*} (s : Finset ι) (f g h : ι → ℝ)
    (hfg : ∀ i ∈ s, f i ∈ Set.Icc (g i) (h i)) :
    ∑ i ∈ s, f i ∈ Set.Icc (∑ i ∈ s, g i) (∑ i ∈ s, h i) :=
  ⟨Finset.sum_le_sum (fun i hi => (hfg i hi).1),
   Finset.sum_le_sum (fun i hi => (hfg i hi).2)⟩

-- 2. cos y quadratic enclosure (cos_bound + decreasing-in-|y| factorization)
lemma cos_quad_mem_Icc (y mlo M : ℝ) (hyM : |y| ≤ M) (hmlo : mlo ≤ |y|)
    (hmM : M ≤ 1/4) (hmlo0 : 0 ≤ mlo) :
    Real.cos y ∈ Set.Icc (1 - M^2/2 - 5*M^4/96) (1 - mlo^2/2 + 5*mlo^4/96) := by
  have h1 : |y| ≤ 1 := by linarith [hyM, hmM]
  have hb := Real.cos_bound h1
  rw [abs_le] at hb
  have hy2 : y^2 ≤ M^2 := by
    have := abs_le.mp hyM
    nlinarith [sq_nonneg y, sq_nonneg M]
  have h4y : |y|^4 = y^4 := by
    calc |y|^4 = (|y|^2)^2 := by ring
      _ = (y^2)^2 := by rw [sq_abs]
      _ = y^4 := by ring
  have hm2 : mlo^2 ≤ y^2 := by
    have := mul_self_le_mul_self hmlo0 hmlo
    nlinarith [sq_abs y]
  constructor
  · have hc : Real.cos y ≥ 1 - y^2/2 - |y|^4*(5/96) := by linarith [hb.1]
    rw [h4y] at hc
    nlinarith [hc, hy2]
  · have hc : Real.cos y ≤ 1 - y^2/2 + |y|^4*(5/96) := by linarith [hb.2]
    rw [h4y] at hc
    have hM2 : 0 ≤ M := by linarith [hyM, abs_nonneg y]
    have hsum : y^2 + mlo^2 ≤ 2*M^2 := by nlinarith [hy2, hm2, sq_nonneg M]
    have hfac : 0 ≤ (y^2 - mlo^2) * (1/2 - 5*(y^2+mlo^2)/96) :=
      mul_nonneg (by nlinarith [hm2]) (by nlinarith [hsum, hM2, hmM])
    nlinarith [hc, hfac]

-- 3. sin y quadratic enclosure (sin_bound + increasing g(y)=y-y^3/6, M-symmetric rem)
lemma sin_quad_mem_Icc (y ylo yhi M : ℝ) (hlo : ylo ≤ y) (hhi : y ≤ yhi)
    (hyM : |y| ≤ M) (hymlo : |ylo| ≤ M) (hyhM : |yhi| ≤ M) (hmM : M ≤ 1/4) :
    Real.sin y ∈ Set.Icc (ylo - ylo^3/6 - M^5/100) (yhi - yhi^3/6 + M^5/100) := by
  have h1 : |y| ≤ 1 := by linarith [hyM, hmM]
  have hb := Real.sin_bound h1
  rw [abs_le] at hb
  have hy5 : |y|^5 ≤ M^5 := by gcongr
  have hyl : y - y^3/6 - M^5/100 ≤ Real.sin y := by linarith [hb.1]
  have hyu : Real.sin y ≤ y - y^3/6 + M^5/100 := by linarith [hb.2]
  have hg1 : y - y^3/6 - (ylo - ylo^3/6) = (y - ylo) * (1 - (y^2 + y*ylo + ylo^2)/6) := by ring
  have hg2 : yhi - yhi^3/6 - (y - y^3/6) = (yhi - y) * (1 - (yhi^2 + yhi*y + y^2)/6) := by ring
  have hM2 : 0 ≤ M := by linarith [hyM, abs_nonneg y]
  have hy2 : y^2 ≤ M^2 := by nlinarith [abs_le.mp hyM, sq_nonneg y, sq_nonneg M]
  have hlo2 : ylo^2 ≤ M^2 := by nlinarith [abs_le.mp hymlo, sq_nonneg ylo, sq_nonneg M]
  have hhi2 : yhi^2 ≤ M^2 := by nlinarith [abs_le.mp hyhM, sq_nonneg yhi, sq_nonneg M]
  have p1 : 0 ≤ 1 - (y^2 + y*ylo + ylo^2)/6 := by
    have hyy : 2*(y*ylo) ≤ y^2 + ylo^2 := by
      nlinarith [mul_self_nonneg (y - ylo)]
    nlinarith [hy2, hlo2, hyy, hmM, hM2]
  have p2 : 0 ≤ 1 - (yhi^2 + yhi*y + y^2)/6 := by
    have hyy : 2*(yhi*y) ≤ yhi^2 + y^2 := by
      nlinarith [mul_self_nonneg (yhi - y)]
    nlinarith [hy2, hhi2, hyy, hmM, hM2]
  constructor
  · have hgg : ylo - ylo^3/6 ≤ y - y^3/6 := by
      have := mul_nonneg (sub_nonneg.mpr hlo) p1
      linarith [hg1]
    linarith [hyl, hgg]
  · have hgg : y - y^3/6 ≤ yhi - yhi^3/6 := by
      have := mul_nonneg (sub_nonneg.mpr hhi) p2
      linarith [hg2]
    linarith [hyu, hgg]

-- 4. exp x ≤ 1/(1-x) for x < 1
lemma exp_le_one_div (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1/(1-x) := by
  have h1 : 0 < 1 - x := by linarith
  have h3 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have h5 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    have : x + -x = 0 := by ring
    rw [this, Real.exp_zero]
  have h6 : Real.exp x * (1-x) ≤ 1 := by
    calc Real.exp x * (1-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos x).le
      _ = 1 := h5
  exact (le_div_iff₀ h1).mpr h6

-- 5. exp zr ∈ [P-Rb, P+Rb] from Real.exp_bound at n = 13
lemma exp_range_bound (zr P Rb : ℝ) (hz : |zr| ≤ 1)
    (hP : (∑ m ∈ Finset.range 13, zr^m / (Nat.factorial m : ℝ)) = P)
    (hR : |zr|^13 * ((Nat.succ 13 : ℝ) / ((Nat.factorial 13 : ℝ) * ((13:ℕ):ℝ))) = Rb) :
    Real.exp zr ∈ Set.Icc (P - Rb) (P + Rb) := by
  have hb := Real.exp_bound (x := zr) (n := 13) hz (by norm_num)
  rw [hP, hR] at hb
  rw [abs_le] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

-- 6. exp (4d) ∈ [1/Zf, Zf] when Zf = 1/(1-4|d|)-style
lemma exp_four_d_mem (d ad Zf : ℝ) (hd : |d| ≤ ad) (had : 4*ad < 1)
    (hZf : Zf = 1/(1 - 4*ad)) : Real.exp (4*d) ∈ Set.Icc (1/Zf) Zf := by
  have h1 : Real.exp (4*d) ≤ Real.exp (4*ad) :=
    Real.exp_le_exp.mpr (by linarith [abs_le.mp hd])
  have h2 : Real.exp (4*ad) ≤ 1/(1-4*ad) := exp_le_one_div (4*ad) (by linarith)
  have h3 : Real.exp (-(4*ad)) ≤ Real.exp (4*d) :=
    Real.exp_le_exp.mpr (by linarith [abs_le.mp hd])
  have h4 : 1/Zf ≤ Real.exp (-(4*ad)) := by
    have hZ : 1/Zf = 1 - 4*ad := by rw [hZf]; field_simp
    have := Real.add_one_le_exp (-(4*ad))
    linarith [hZ]
  exact ⟨by linarith [h3, h4], by linarith [h1, h2, hZf]⟩

-- 7. the fat exp window
lemma exp_window_mem_Icc (x zr d eps P Rb Zf h : ℝ)
    (heps : x = 4*zr + 4*d + eps)
    (habs : |eps| ≤ h)
    (hh : h < 1/5)
    (hPpos : 0 ≤ P - Rb)
    (hexp : Real.exp zr ∈ Set.Icc (P - Rb) (P + Rb))
    (hd : Real.exp (4*d) ∈ Set.Icc (1/Zf) Zf)
    (hZf : 1 ≤ Zf) :
    Real.exp x ∈ Set.Icc ((P-Rb)^4 * (1/Zf) * (1-h)) ((P+Rb)^4 * Zf * (1/(1-h))) := by
  have he1 : 1 - h ≤ Real.exp eps := by
    have e1 : Real.exp (-h) ≤ Real.exp eps := Real.exp_le_exp.mpr (by linarith [abs_le.mp habs])
    have e2 : -h + 1 ≤ Real.exp (-h) := Real.add_one_le_exp (-h)
    linarith
  have he2 : Real.exp eps ≤ 1/(1-h) :=
    le_trans (Real.exp_le_exp.mpr (by linarith [abs_le.mp habs])) (exp_le_one_div h (by linarith))
  have h4z : Real.exp (4*zr) = Real.exp zr ^ 4 := by
    have e : (4:ℝ)*zr = zr+zr+zr+zr := by ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  have hx2 : Real.exp x = Real.exp (4*zr) * Real.exp (4*d) * Real.exp eps := by
    rw [heps, Real.exp_add, Real.exp_add]
  have hP1 : P - Rb ≤ Real.exp zr := hexp.1
  have hP2 : Real.exp zr ≤ P + Rb := hexp.2
  have hD1 : 1/Zf ≤ Real.exp (4*d) := hd.1
  have hD2 : Real.exp (4*d) ≤ Zf := hd.2
  have f1 : (P-Rb)^4 ≤ Real.exp zr ^ 4 := by gcongr
  have f2 : Real.exp zr ^ 4 ≤ (P+Rb)^4 := by gcongr
  rw [hx2, h4z]
  constructor
  · have n2 : 0 ≤ 1-h := by linarith [hh]
    have s1 : (P-Rb)^4 * (1/Zf) * (1-h) ≤ Real.exp zr^4 * (1/Zf) * (1-h) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f1 (by positivity)) n2
    have s2 : Real.exp zr^4 * (1/Zf) * (1-h) ≤ Real.exp zr^4 * Real.exp (4*d) * (1-h) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD1 (by positivity)) n2
    have s3 : Real.exp zr^4 * Real.exp (4*d) * (1-h) ≤
        Real.exp zr^4 * Real.exp (4*d) * Real.exp eps :=
      mul_le_mul_of_nonneg_left he1 (by positivity)
    exact le_trans s1 (le_trans s2 s3)
  · have s1 : Real.exp zr^4 * Real.exp (4*d) * Real.exp eps ≤
        (P+Rb)^4 * Real.exp (4*d) * Real.exp eps :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f2 (by positivity)) (by positivity)
    have s2 : (P+Rb)^4 * Real.exp (4*d) * Real.exp eps ≤ (P+Rb)^4 * Zf * Real.exp eps :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD2 (by positivity)) (by positivity)
    have s3 : (P+Rb)^4 * Zf * Real.exp eps ≤ (P+Rb)^4 * Zf * (1/(1-h)) :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    exact le_trans s1 (le_trans s2 s3)

end OnlineZetaArcPiece
