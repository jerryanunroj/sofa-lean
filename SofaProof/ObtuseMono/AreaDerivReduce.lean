import SofaProof.ObtuseMono.AreaDerivBalance
import SofaProof.ObtuseMono.AreaFormula

/-!
# `ObtuseFiveAreaDeriv` from the Green-form variation (Lemma 9.6.7, (9.6))

The named obligation `ObtuseFiveAreaDeriv` (`AreaSplit.lean`) is the variation formula
`d/dθ ∫_0^θ ρ_β (1 + cos t) dt = -s ∫_I F G` along the five-phase branch on `(π/2, θ₂)`, at a
point `θ ≠ θ₁` where the constants are differentiable (proof of Theorem 13.6.5(a),
Section 16.5.2: "The balance law (13.3) gives the same signed wall coefficients as in
Lemma 15.3.1, with core `I = [φ, θ - φ]`. Thus Proposition 13.3.5 and (9.6) give
`G'(θ) = -s ∫ F G`").

We split it as the acute five-phase family is split (`AcuteMono.FiveGreenVariation`,
`AcuteMono.fiveAreaEnvelope_of_green`):

* `ObtuseCornerVariation`: along the branch the outer corner `y(θ, t) = outerCorner θ (armO θ) t`
  is jointly differentiable at `(θ₀, t)` for `t ∈ [0, θ₀]`, with a continuous variation
  `Ẏ(t) = ∂_θ y(θ₀, t)` at fixed time (open obligation; the obtuse analog of
  `AcuteMono.FiveCornerVariation`);
* `ObtuseGreenArea`: for such a variation, the derivative of the area (13.4) is the Green-form
  derivative `greenRHSO` of Lemma 9.6.7 (open obligation; the obtuse analog of
  `AcuteMono.FiveGreenArea`).

Both are stated at the points of the target: `θ₀ ∈ (π/2, θ₂)`, `θ₀ ≠ θ₁`, with the constants
differentiable at `θ₀` (the conclusion of `ObtuseMono.obtuseConstDiff`).

This file proves the rest: the reflection relations of `Ẏ` follow from the reflection symmetry
`y₁(θ - t) = M - y₁(t)`, `y₂(θ - t) = y₂(t)` of the outer corner (Lemma 13.2.4(e);
`FiveSofa.Y1_sub`, `FiveSofa.Y2_sub`) for every `θ` near `θ₀` (`corner_symO`), and the balance half
(`SliceHyp.greenRHSO_eq`, at the slice hypotheses `sliceHyp_branch`) turns the Green-form
derivative into `-s ∫_I F G` (`obtuseFiveAreaDeriv_of_green`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa
open AcuteMono (dotA dotB Y1t Y2t hasDerivAt_along_sub hasDerivAt_along_const)

/-- The variation `(Y₁, Y₂)` of the outer corner of the obtuse five-phase family at `θ₀`:
continuous, and the joint derivative of `(θ, t) ↦ y(θ, t)` at `(θ₀, t)` is
`(Y₁(t), ∂_t y₁(θ₀, t))`, resp. `(Y₂(t), ∂_t y₂(θ₀, t))`, for `t ∈ [0, θ₀]`. -/
def IsObtuseCornerVariation (θ₀ : ℝ) (Y₁ Y₂ : ℝ → ℝ) : Prop :=
  Continuous Y₁ ∧ Continuous Y₂ ∧
    (∀ t ∈ Icc 0 θ₀, HasFDerivAt (fun z : ℝ × ℝ => Y1 z.1 (armO z.1) z.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Y₁ t) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Y1t θ₀ (armO θ₀) t)) (θ₀, t)) ∧
    (∀ t ∈ Icc 0 θ₀, HasFDerivAt (fun z : ℝ × ℝ => Y2 z.1 (armO z.1) z.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Y₂ t) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Y2t θ₀ (armO θ₀) t)) (θ₀, t))

/-- The variation of `M = y₁(0) + y₁(θ)` along the branch, given the variation `Ẏ₁` of `y₁` at
fixed time: `M' = τ'(θ) + Ẏ₁(θ) + ∂_t y₁(θ, θ)`, with `τ' = 1 / (2 cos² (θ/2))`. -/
def midDotO (θ : ℝ) (Y₁ : ℝ → ℝ) : ℝ :=
  1 / cos (θ / 2) ^ 2 / 2 + Y₁ θ + Y1t θ (armO θ) θ

/-- **The outer corner varies differentiably along the obtuse five-phase branch** (open
obligation; the regularity of the family used in Lemma 9.6.7, for the analytic dependence of
the phase data of Theorem 13.6.3): at `θ₀ ∈ (π/2, θ₂)`, `θ₀ ≠ θ₁`, where the constants are
differentiable, the outer corner has a variation in the sense of `IsObtuseCornerVariation`. -/
def ObtuseCornerVariation : Prop :=
  ∀ θ₀ ∈ Ioo (π / 2) θ₂, θ₀ ≠ θ₁ → DifferentiableAt ℝ obtuseFivePhaseConstants θ₀ →
    ∃ Y₁ Y₂ : ℝ → ℝ, IsObtuseCornerVariation θ₀ Y₁ Y₂

/-- **The Green-form derivative of the area along the obtuse branch** (open obligation):
Lemma 9.6.7, (9.6), applied to the boundary curves of the five-phase sofa of
Proposition 13.3.5 (cap, `D`-tail, core, `B`-tail) between the moving breakpoints, with the end
terms canceling: for a variation of the outer corner, the area (13.4) has the derivative
`greenRHSO`. -/
def ObtuseGreenArea : Prop :=
  ∀ θ₀ ∈ Ioo (π / 2) θ₂, θ₀ ≠ θ₁ → DifferentiableAt ℝ obtuseFivePhaseConstants θ₀ →
    ∀ Y₁ Y₂ : ℝ → ℝ, IsObtuseCornerVariation θ₀ Y₁ Y₂ →
      HasDerivAt obtuseFiveArea
        (greenRHSO θ₀ (obtuseFivePhaseConstants θ₀).1 (obtuseFivePhaseConstants θ₀).2.1
          (armO θ₀) Y₁ Y₂ (midDotO θ₀ Y₁)) θ₀

section Branch

variable (po : ObtuseParameters) (hfv : FiveValidity)
include po hfv

/-- The variation of `M = y₁(0) + y₁(θ)` along the branch. -/
theorem hasDerivAt_MidO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsObtuseCornerVariation θ₀ Y₁ Y₂) :
    HasDerivAt (fun θ => Mid θ (armO θ)) (midDotO θ₀ Y₁) θ₀ := by
  have OS := oSetup_branch po hfv hθ
  have hcos : cos (θ₀ / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, OS.h0],
    by linarith [pi_pos, OS.hπ]⟩).ne'
  have ht : HasDerivAt (fun θ => tan (θ / 2)) (1 / cos (θ₀ / 2) ^ 2 / 2) θ₀ := by
    have := (hasDerivAt_tan hcos).comp θ₀ ((hasDerivAt_id θ₀).div_const 2)
    exact this.congr_deriv (by ring)
  have hy := hasDerivAt_along_sub (t := 0) (by simpa using hY.2.2.1 θ₀ ⟨OS.h0.le, le_rfl⟩)
  simp only [sub_zero] at hy
  refine (ht.add hy).congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_) |>.congr_deriv ?_
  · show Mid θ (armO θ) = tan (θ / 2) + Y1 θ (armO θ) θ
    rw [Mid, Y1_zero]
  · simp only [midDotO]; ring

/-- **The reflection relations for the variation of the outer corner** (Lemma 13.2.4(e),
differentiated along the branch): differentiating
`y₁(θ, θ - t) = M(θ) - y₁(θ, t)` and `y₂(θ, θ - t) = y₂(θ, t)` in `θ`. -/
theorem corner_symO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsObtuseCornerVariation θ₀ Y₁ Y₂) :
    (∀ t ∈ Icc 0 θ₀, Y₁ (θ₀ - t) + Y1t θ₀ (armO θ₀) (θ₀ - t) = midDotO θ₀ Y₁ - Y₁ t) ∧
    (∀ t ∈ Icc 0 θ₀, Y₂ (θ₀ - t) + Y2t θ₀ (armO θ₀) (θ₀ - t) = Y₂ t) := by
  have hnear : ∀ᶠ θ in 𝓝 θ₀, Continuous (armO θ) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with θ hθ'
    exact (oSetup_branch po hfv hθ').hf
  have hM := hasDerivAt_MidO po hfv hθ hY
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have ht' : θ₀ - t ∈ Icc 0 θ₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hL := hasDerivAt_along_sub (hY.2.2.1 (θ₀ - t) ht')
    have hR := hM.sub (hasDerivAt_along_const (hY.2.2.1 t ht))
    have heq : (fun θ => Y1 θ (armO θ) (θ - t)) =ᶠ[𝓝 θ₀]
        fun θ => Mid θ (armO θ) - Y1 θ (armO θ) t := by
      filter_upwards [hnear] with θ hθ' using Y1_sub hθ' t
    exact (hL.congr_of_eventuallyEq heq.symm).unique hR
  · have ht' : θ₀ - t ∈ Icc 0 θ₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hL := hasDerivAt_along_sub (hY.2.2.2 (θ₀ - t) ht')
    have hR := hasDerivAt_along_const (hY.2.2.2 t ht)
    have heq : (fun θ => Y2 θ (armO θ) (θ - t)) =ᶠ[𝓝 θ₀] fun θ => Y2 θ (armO θ) t := by
      filter_upwards [hnear] with θ hθ' using Y2_sub hθ' t
    exact (hL.congr_of_eventuallyEq heq.symm).unique hR

/-- **`ObtuseFiveAreaDeriv` from the Green-form variation** (proof of Theorem 13.6.5(a),
Section 16.5.2): the balance law (13.3) (`SliceHyp.greenRHSO_eq`, at the slice hypotheses of the
branch) turns the derivative of Lemma 9.6.7 into `-s ∫_I F G`. The inputs are the niche-boundary
data of Theorem 13.5.4 (`ObtuseSigma`, the input `obtuseSigma`), the validity conditions
(`FiveValidity`), and the two analytic halves of Lemma 9.6.7 along the branch. -/
theorem obtuseFiveAreaDeriv_of_green
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ)
    (hC : ObtuseCornerVariation) (hA : ObtuseGreenArea) : ObtuseFiveAreaDeriv := by
  intro θ₀ hθ h1 hd
  obtain ⟨Y₁, Y₂, hY⟩ := hC θ₀ hθ h1 hd
  have hA' := hA θ₀ hθ h1 hd Y₁ Y₂ hY
  obtain ⟨a, b, D⟩ := hσ θ₀ hθ.1 hθ.2
  have S := sliceHyp_branch po hfv hθ D
  obtain ⟨hsym₁, hsym₂⟩ := corner_symO po hfv hθ hY
  rw [S.greenRHSO_eq hY.1 hY.2.1 hsym₁ hsym₂] at hA'
  exact hA'

end Branch

end AngledSofa.ObtuseMono
