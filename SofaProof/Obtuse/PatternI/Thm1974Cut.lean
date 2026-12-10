import SofaProof.Obtuse.PatternI.Thm1974Geom
import SofaProof.OnePhase.Area

/-!
# The area of the corner cut (Proposition 3.3.4(c))

`cutArea : CutArea`: for `0 < ε < π/2` the region `R_ε` cut off at `O` by the corner cut has
area at most `∆(ε) = tan(ε/2) − ε/2`.

The proof slices horizontally (Cavalieri's principle, `OnePhase.volume_eq_lintegral_horiz`).
With `d = C − p = (X, Y)`, a point of `R_ε` has `X ≥ 0` and `|d| > 1`, and `d · n(ε) ≤ 1`. So at
height `p₂ = 1 − Y`, `cos ε ≤ Y ≤ 1` (by (19.18)), the slice of `R_ε` lies in the interval
`√(1 − Y²) ≤ X ≤ (1 − Y cos ε)/sin ε`. Integrating the lengths gives
`(1 − cos ε)²(2 + cos ε)/(2 sin ε) − (ε − sin ε cos ε)/2 = tan(ε/2) − ε/2`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.T1974

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal

/-- The lower end of the slice at height `y`. -/
def cutLo (ε y : ℝ) : ℝ := tan (ε / 2) - (1 - (1 - y) * cos ε) / sin ε

/-- The upper end of the slice at height `y`. -/
def cutHi (ε y : ℝ) : ℝ := tan (ε / 2) - √(1 - (1 - y) ^ 2)

/-- A closed region containing `R_ε` whose horizontal slices are intervals. -/
def cutBox (ε : ℝ) : Set ℝ² :=
  {p | 0 ≤ p 1 ∧ p 1 ≤ 1 - cos ε ∧ cutLo ε (p 1) ≤ p 0 ∧ p 0 ≤ cutHi ε (p 1)}

/-- A point with an intermediate projection of `d = (X, Y)` above one, `0 ≤ Y ≤ 1`, has
`X ≥ 0` and `|d| > 1`. -/
theorem cut_X {X Y sg cg : ℝ} (hcg1 : cg ≤ 1) (hsg : 0 ≤ sg) (hsc : sg ^ 2 + cg ^ 2 = 1)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hgt : 1 < X * sg + Y * cg) : 0 ≤ X ∧ 1 < X ^ 2 + Y ^ 2 := by
  constructor
  · by_contra hneg
    push Not at hneg
    have e1 : X * sg ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hsg
    have e2 : Y * cg ≤ Y * 1 := mul_le_mul_of_nonneg_left hcg1 hY0
    linarith
  · have e : (X * sg + Y * cg) ^ 2 + (X * cg - Y * sg) ^ 2 = X ^ 2 + Y ^ 2 := by
      linear_combination (X ^ 2 + Y ^ 2) * hsc
    nlinarith [sq_nonneg (X * cg - Y * sg)]

theorem Rcut_subset_cutBox {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) : Rcut ε ⊆ cutBox ε := by
  intro p hp
  have hb := fillet_bounds h0 h1 hp
  obtain ⟨⟨hp0, hp1, hp2, -⟩, γ, hγ, hgt⟩ := hp
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hxs := tan_half_mul_sin h0 h1
  rw [inner_sub_left, inner_Cpt, inner_nv] at hgt
  rw [inner_nv] at hp2
  have hsg : 0 ≤ sin γ := sin_nonneg_of_nonneg_of_le_pi hγ.1 (by linarith [hγ.2, pi_pos])
  obtain ⟨hX, hd⟩ := cut_X (X := tan (ε / 2) - p 0) (Y := 1 - p 1) (cos_le_one γ) hsg
    (sin_sq_add_cos_sq γ) (by linarith) (by linarith) (by linarith)
  refine ⟨hp0, hb.1, ?_, ?_⟩
  · rw [cutLo]
    have : (tan (ε / 2) - p 0) * sin ε ≤ 1 - (1 - p 1) * cos ε := by linarith
    have := (le_div_iff₀ hse).2 this
    linarith
  · rw [cutHi]
    have : √(1 - (1 - p 1) ^ 2) ≤ tan (ε / 2) - p 0 := by
      rw [sqrt_le_iff]; exact ⟨hX, by linarith⟩
    linarith

theorem continuous_cutLo (ε : ℝ) : Continuous (cutLo ε) := by unfold cutLo; fun_prop

theorem continuous_cutHi (ε : ℝ) : Continuous (cutHi ε) := by unfold cutHi; fun_prop

theorem isClosed_cutBox (ε : ℝ) : IsClosed (cutBox ε) := by
  have hc1 : Continuous fun p : ℝ² => p 1 := by fun_prop
  have hc0 : Continuous fun p : ℝ² => p 0 := by fun_prop
  exact (isClosed_le continuous_const hc1).inter ((isClosed_le hc1 continuous_const).inter
    ((isClosed_le ((continuous_cutLo ε).comp hc1) hc0).inter
      (isClosed_le hc0 ((continuous_cutHi ε).comp hc1))))

/-- The slice lengths are nonnegative. -/
theorem cutLo_le_cutHi {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) {y : ℝ}
    (hy : y ∈ Icc 0 (1 - cos ε)) : cutLo ε y ≤ cutHi ε y := by
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hsc := sin_sq_add_cos_sq ε
  have hce1 : cos ε ≤ 1 := cos_le_one ε
  rw [cutLo, cutHi]
  have hA : 0 ≤ 1 - (1 - y) * cos ε := by nlinarith [hy.1, hy.2]
  have : √(1 - (1 - y) ^ 2) ≤ (1 - (1 - y) * cos ε) / sin ε := by
    rw [sqrt_le_iff]
    refine ⟨div_nonneg hA hse.le, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    have e : (1 - (1 - y) * cos ε) ^ 2 - (1 - (1 - y) ^ 2) * sin ε ^ 2 = ((1 - y) - cos ε) ^ 2 := by
      linear_combination ((1 - y) ^ 2 - 1) * hsc
    nlinarith [sq_nonneg ((1 - y) - cos ε)]
  linarith

theorem volume_slice_cutBox (ε y : ℝ) :
    volume {x : ℝ | !₂[x, y] ∈ cutBox ε} =
      (Icc 0 (1 - cos ε)).indicator (fun y => ENNReal.ofReal (cutHi ε y - cutLo ε y)) y := by
  by_cases hy : y ∈ Icc 0 (1 - cos ε)
  · rw [indicator_of_mem hy]
    have : {x : ℝ | !₂[x, y] ∈ cutBox ε} = Icc (cutLo ε y) (cutHi ε y) := by
      ext x; simp [cutBox, hy.1, hy.2]
    rw [this, Real.volume_Icc]
  · rw [indicator_of_notMem hy]
    have : {x : ℝ | !₂[x, y] ∈ cutBox ε} = ∅ := by
      ext x
      simp only [cutBox, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h0, h1, -⟩
      exact hy ⟨by simpa using h0, by simpa using h1⟩
    rw [this, measure_empty]

/-- `∫_{cos ε}^1 √(1 − Y²) dY = (ε − sin ε cos ε)/2`, the circular segment. -/
theorem integral_segment {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) :
    ∫ Y in cos ε..1, √(1 - Y ^ 2) = (ε - sin ε * cos ε) / 2 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := π / 2 - ε) (b := π / 2)
    (f := sin) (f' := cos) (g := fun Y : ℝ => √(1 - Y ^ 2)) (fun x _ => hasDerivAt_sin x)
    continuousOn_cos (by fun_prop)
  rw [sin_pi_div_two_sub, sin_pi_div_two] at hsub
  rw [← hsub]
  have : ∫ x in (π / 2 - ε)..(π / 2), ((fun Y : ℝ => √(1 - Y ^ 2)) ∘ sin) x * cos x =
      ∫ x in (π / 2 - ε)..(π / 2), cos x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [Function.comp]
    rw [← cos_eq_sqrt_one_sub_sin_sq (by linarith [hx.1]) hx.2, pow_two]
  rw [this, integral_cos_sq, cos_pi_div_two, sin_pi_div_two, cos_pi_div_two_sub,
    sin_pi_div_two_sub]
  ring

/-- `∫_0^{1−cos ε} (cutHi − cutLo) = tan(ε/2) − ε/2`. -/
theorem integral_cut {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) :
    ∫ y in (0 : ℝ)..(1 - cos ε), (cutHi ε y - cutLo ε y) = tan (ε / 2) - ε / 2 := by
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hxs := tan_half_mul_sin h0 h1
  have hsc := sin_sq_add_cos_sq ε
  have hfun : (fun y => cutHi ε y - cutLo ε y) =
      fun y => (1 - (1 - y) * cos ε) / sin ε - √(1 - (1 - y) ^ 2) := by
    funext y; rw [cutHi, cutLo]; ring
  rw [hfun, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hlin : ∫ y in (0 : ℝ)..(1 - cos ε), (1 - (1 - y) * cos ε) / sin ε =
      ((1 - cos ε) - cos ε * ((1 - cos ε) - (1 - cos ε) ^ 2 / 2)) / sin ε := by
    have hd : ∀ y ∈ uIcc (0 : ℝ) (1 - cos ε), HasDerivAt
        (fun y => (y - cos ε * (y - y ^ 2 / 2)) / sin ε) ((1 - (1 - y) * cos ε) / sin ε) y := by
      intro y _
      have := ((hasDerivAt_id' y).sub (((hasDerivAt_id' y).sub
        ((hasDerivAt_pow 2 y).div_const 2)).const_mul (cos ε))).div_const (sin ε)
      refine this.congr_deriv ?_
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have hsq : ∫ y in (0 : ℝ)..(1 - cos ε), √(1 - (1 - y) ^ 2) = (ε - sin ε * cos ε) / 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun Y => √(1 - Y ^ 2)) 1,
      show (1 : ℝ) - (1 - cos ε) = cos ε by ring, sub_zero]
    exact integral_segment h0 h1
  rw [hlin, hsq]
  have hx : tan (ε / 2) = (1 - cos ε) / sin ε := by field_simp; linarith
  rw [hx]
  field_simp
  linear_combination (cos ε) * hsc

/-- **Proposition 3.3.4(c)** (corner cut), the area: `|R_ε| ≤ ∆(ε)`. -/
theorem cutArea : CutArea := by
  intro ε h0 h1
  have hc : 0 ≤ 1 - cos ε := by linarith [cos_le_one ε]
  have hD : Delta ε = tan (ε / 2) - ε / 2 := by
    rw [Delta, arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]
  refine (measure_mono (Rcut_subset_cutBox h0 h1)).trans (le_of_eq ?_)
  rw [OnePhase.volume_eq_lintegral_horiz (isClosed_cutBox ε).measurableSet]
  simp_rw [volume_slice_cutBox]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    (by apply Continuous.integrableOn_Icc; exact (continuous_cutHi ε).sub (continuous_cutLo ε))
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun y hy => sub_nonneg.2 (cutLo_le_cutHi h0 h1 hy))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc, integral_cut h0 h1, hD]

end AngledSofa.Obtuse.PatternI.T1974
