import SofaProof.Acute.NicheArea
import SofaProof.Acute.Interfaces2

/-!
# Proposition 10.3.1(a): the width condition from area

If a θ-cap `K` violates (W) at the cut `φ`, then `|K| ≤ (2 + cos χ)/sin χ`, `χ = θ − φ`.
`K` lies in the strip `0 ≤ y ≤ 1` and in the two half-planes `p · u_{α(φ)} ≤ a(φ)`,
`p · u_{β(χ)} ≤ b(χ)`. Its slice at height `y` therefore has length at most
`(a + b − 2y cos χ)/sin χ ≤ (2 + 2 cos χ − 2y cos χ)/sin χ`. Integrating over `[0, 1]` gives the
bound.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-- Cavalieri's principle with horizontal slices. -/
theorem volume_eq_lintegral_slices_y {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    volume A = ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ A} := by
  rw [← toProdN_measurePreserving.symm.measure_preimage_equiv A, Measure.volume_eq_prod,
    Measure.prod_apply_symm (toProdN.symm.measurable hA)]
  rfl

/-- The trapezoid `{0 ≤ y ≤ 1, x S + y C ≤ a, −x S + y C ≤ b}` has area at most `(2 + C)/S`
when `a + b ≤ 2 + 2C`, `S > 0`, `C ≥ 0`. -/
theorem volume_trapezoid_le {S C a b : ℝ} (hS : 0 < S) (hC : 0 ≤ C) (hab : a + b ≤ 2 + 2 * C) :
    volume {p : ℝ² | 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ p 0 * S + p 1 * C ≤ a ∧ -(p 0 * S) + p 1 * C ≤ b} ≤
      ENNReal.ofReal ((2 + C) / S) := by
  set T := {p : ℝ² | 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ p 0 * S + p 1 * C ≤ a ∧ -(p 0 * S) + p 1 * C ≤ b}
  have hc0 : Continuous fun p : ℝ² => p 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun p : ℝ² => p 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hT : IsClosed T :=
    (isClosed_le continuous_const hc1).inter ((isClosed_le hc1 continuous_const).inter
      ((isClosed_le ((hc0.mul continuous_const).add (hc1.mul continuous_const))
        continuous_const).inter
        (isClosed_le ((hc0.mul continuous_const).neg.add (hc1.mul continuous_const))
          continuous_const)))
  set g : ℝ → ℝ := fun y => (2 + 2 * C - 2 * y * C) / S
  have hslice : ∀ y, volume {x : ℝ | !₂[x, y] ∈ T} ≤
      (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (g y)) y := by
    intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      have hsub : {x : ℝ | !₂[x, y] ∈ T} ⊆ Icc ((y * C - b) / S) ((a - y * C) / S) := by
        intro x hx
        simp only [T, mem_ofPred_eq] at hx
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx
        obtain ⟨-, -, h1, h2⟩ := hx
        constructor
        · rw [div_le_iff₀ hS]; linarith
        · rw [le_div_iff₀ hS]; linarith
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [g]
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hS.le
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | !₂[x, y] ∈ T} = ∅ := by
        ext x
        simp only [T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        intro h
        exact hy ⟨h.1, h.2.1⟩
      rw [this, measure_empty]
  rw [volume_eq_lintegral_slices_y hT.measurableSet]
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_indicator measurableSet_Icc]
  have hgc : Continuous g := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hgc.integrableOn_Icc)
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun y hy => by
      simp only [g]; apply div_nonneg _ hS.le; nlinarith [hy.2]))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hF : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => ((2 + 2 * C) * y - C * y ^ 2) / S) (g y) y := by
    intro y _
    have := (((hasDerivAt_id y).const_mul (2 + 2 * C)).sub
      ((hasDerivAt_pow 2 y).const_mul C)).div_const S
    refine (show HasDerivAt (fun y => ((2 + 2 * C) * y - C * y ^ 2) / S) _ y from
      this).congr_deriv ?_
    simp only [g]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hgc.intervalIntegrable 0 1)]
  ring

/-- **Proposition 10.3.1(a).** If a θ-cap `K` violates (W), then `|K| ≤ (2 + cos χ)/sin χ`. -/
theorem prop1031a : Prop1031a := by
  intro θ φ K hθ0 hθ1 hφ0 hφ1 hK hW
  have hχ0 : 0 < θ - φ := by linarith
  have hχ1 : θ - φ ≤ π / 2 := by linarith
  have hS : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi hχ0 (by linarith [pi_pos])
  have hC : 0 ≤ cos (θ - φ) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hχ1⟩
  have hab := not_lt.1 hW
  have hsub : K ⊆ {p : ℝ² | 0 ≤ p 1 ∧ p 1 ≤ 1 ∧
      p 0 * sin (θ - φ) + p 1 * cos (θ - φ) ≤ supportFn K (al θ φ) ∧
      -(p 0 * sin (θ - φ)) + p 1 * cos (θ - φ) ≤ supportFn K (be (θ - φ))} := by
    intro p hp
    have h1 := le_supportFn hK.isCompact hp (π / 2)
    have h2 := le_supportFn hK.isCompact hp (3 * π / 2)
    have h3 := le_supportFn hK.isCompact hp (al θ φ)
    have h4 := le_supportFn hK.isCompact hp (be (θ - φ))
    rw [hK.supp_top] at h1
    rw [hK.supp_floor] at h2
    rw [inner_eq] at h1 h2 h3 h4
    simp only [u_coord_zero, u_coord_one, cos_pi_div_two, sin_pi_div_two] at h1 h2 h3 h4
    have e1 : cos (3 * π / 2) = 0 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
    have e2 : sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    have e3 : cos (al θ φ) = sin (θ - φ) := by
      rw [al, show φ + (π / 2 - θ) = π / 2 - (θ - φ) by ring, cos_pi_div_two_sub]
    have e4 : sin (al θ φ) = cos (θ - φ) := by
      rw [al, show φ + (π / 2 - θ) = π / 2 - (θ - φ) by ring, sin_pi_div_two_sub]
    have e5 : cos (be (θ - φ)) = -sin (θ - φ) := by rw [be, cos_add_pi_div_two]
    have e6 : sin (be (θ - φ)) = cos (θ - φ) := by rw [be, sin_add_pi_div_two]
    rw [e1, e2] at h2
    rw [e3, e4] at h3
    rw [e5, e6] at h4
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hfin := (measure_mono hsub).trans (volume_trapezoid_le hS hC hab)
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (by linarith) hS.le) hfin

end AngledSofa.Acute
