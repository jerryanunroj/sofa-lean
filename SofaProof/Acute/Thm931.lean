import SofaProof.Acute.Interfaces2
import Sofa.CurveArea

/-!
# Theorem 9.3.1: the signed area of a convex arc

For a convex body `K` and `a < b < a + π`, the convex arc is
`u^{a,b}_K = {v⁺_K(a)} ∪ ⋃_{ψ ∈ (a,b)} e_K(ψ) ∪ {v⁻_K(b)}` (Section 9.3).

* `convexArc`: the convex arc `u^{a,b}_K`.
* `arcJ_eq_integral_cross_vtxP`, `arcJ_eq_integral_cross_vtxM`: the second equality of
  Theorem 9.3.1, `½ ∫_{(a,b)} h_K dσ_K = ½ ∫_{(a,b)} v^±_K(ψ) × dv⁺_K(ψ)`, written with
  `dv⁺_K = v_ψ dσ_K`.
* `Thm931`: **Theorem 9.3.1**, as a named `Prop`: `u^{a,b}_K` is a point or a rectifiable Jordan
  arc from `v⁺_K(a)` to `v⁻_K(b)`, and its curve-area functional is `arcJ K a b`.

The project takes `J(u^{a,b}_K) = ½ ∫_{(a,b)} h_K dσ_K` as the definition `arcJ` (as `Sofa` does
with `convJ`, after Baek's Theorem 7.3.2). No result of Chapter 9 uses `Thm931`: Lemma 9.5.2 is
proved in `SofaProof/Acute/Lem952.lean` from the tangent-cap formula of `Sofa.TangentCap`, which
computes the area between the arc and its two tangent segments directly from `arcJ`.
-/

noncomputable section

namespace AngledSofa.Acute.Arc

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

/-- The convex arc `u^{a,b}_K = {v⁺_K(a)} ∪ ⋃_{ψ ∈ (a,b)} e_K(ψ) ∪ {v⁻_K(b)}` (Section 9.3). -/
def convexArc (K : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  {vtxP K a} ∪ (⋃ ψ ∈ Ioo a b, edge K ψ) ∪ {vtxM K b}

theorem cross_vtxP_v (K : Set ℝ²) (ψ : ℝ) : Sofa.cross (vtxP K ψ) (v ψ) = supportFn K ψ := by
  have h := cross_frame (supportFn K ψ) (edgeMax K ψ) 0 1 ψ
  simp only [zero_smul, one_smul, zero_add, mul_one, mul_zero, sub_zero] at h
  exact h

theorem cross_vtxM_v (K : Set ℝ²) (ψ : ℝ) : Sofa.cross (vtxM K ψ) (v ψ) = supportFn K ψ := by
  have h := cross_frame (supportFn K ψ) (edgeMin K ψ) 0 1 ψ
  simp only [zero_smul, one_smul, zero_add, mul_one, mul_zero, sub_zero] at h
  exact h

/-- Theorem 9.3.1, second equality, with `v⁺`: `½ ∫ h_K dσ_K = ½ ∫ v⁺_K(ψ) × v_ψ dσ_K(ψ)`. -/
theorem arcJ_eq_integral_cross_vtxP (K : Set ℝ²) (a b : ℝ) :
    arcJ K a b = (1 / 2) * ∫ ψ in Ioo a b, Sofa.cross (vtxP K ψ) (v ψ) ∂(sigmaK K) := by
  simp only [arcJ, cross_vtxP_v]

/-- Theorem 9.3.1, second equality, with `v⁻`: `½ ∫ h_K dσ_K = ½ ∫ v⁻_K(ψ) × v_ψ dσ_K(ψ)`. -/
theorem arcJ_eq_integral_cross_vtxM (K : Set ℝ²) (a b : ℝ) :
    arcJ K a b = (1 / 2) * ∫ ψ in Ioo a b, Sofa.cross (vtxM K ψ) (v ψ) ∂(sigmaK K) := by
  simp only [arcJ, cross_vtxM_v]

/-- **Theorem 9.3.1.** For a convex body `K` and `a < b < a + π`, the convex arc `u^{a,b}_K` is
traced by a `1`-Lipschitz (rectifiable) curve `X : [0, ℓ] → ℝ²` from `v⁺_K(a)` to `v⁻_K(b)`,
which is a point (`ℓ = 0`) or injective (a Jordan arc), and whose curve-area functional
`J(X) = ½ ∫_0^ℓ X × X'` equals `½ ∫_{(a,b)} h_K dσ_K`. -/
def Thm931 : Prop :=
  ∀ (K : Set ℝ²) (a b : ℝ), IsConvexBody K → a < b → b < a + π →
    ∃ (ℓ : ℝ) (X : ℝ → ℝ²), 0 ≤ ℓ ∧ LipschitzWith 1 X ∧
      X '' Icc 0 ℓ = convexArc K a b ∧ X 0 = vtxP K a ∧ X ℓ = vtxM K b ∧
      (ℓ = 0 ∨ InjOn X (Icc 0 ℓ)) ∧ curveJ X 0 ℓ = arcJ K a b

end AngledSofa.Acute.Arc
