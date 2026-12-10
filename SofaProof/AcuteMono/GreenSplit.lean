import SofaProof.AcuteMono.GreenReduce

/-!
# Splitting `FiveGreenVariation`

`FiveGreenVariation` has two parts:

* `FiveCornerVariation`: along `c(θ)` the outer corner `y(θ, t)` is jointly differentiable at
  `(θ₀, t)` for `t ∈ [0, θ₀]`, with a continuous variation `Ẏ(t) = ∂_θ y(θ₀, t)` at fixed time;
* `FiveGreenArea`: for that variation, `μ'(θ₀)` is the Green-form derivative `greenRHS` of
  Lemma 9.6.7 (the differentiation of the four area integrals under the integral sign, piece by
  piece between the moving breakpoints, followed by integration by parts in `t`).

`fiveGreenVariation_of_split` recombines them.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology FivePhase FiveSofa

/-- The variation `(Y₁, Y₂)` of the outer corner of the family at `θ₀`. -/
def IsCornerVariation (θ₀ : ℝ) (Y₁ Y₂ : ℝ → ℝ) : Prop :=
  Continuous Y₁ ∧ Continuous Y₂ ∧
    (∀ t ∈ Icc 0 θ₀, HasFDerivAt (fun z : ℝ × ℝ => Y1 z.1 (arm5 z.1) z.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Y₁ t) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Y1t θ₀ (arm5 θ₀) t)) (θ₀, t)) ∧
    (∀ t ∈ Icc 0 θ₀, HasFDerivAt (fun z : ℝ × ℝ => Y2 z.1 (arm5 z.1) z.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Y₂ t) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Y2t θ₀ (arm5 θ₀) t)) (θ₀, t))

/-- **The outer corner varies differentiably along the family** (open obligation). -/
def FiveCornerVariation : Prop :=
  ∀ θ₀ : ℝ, φStar < θ₀ → θ₀ < π / 2 → ∃ Y₁ Y₂ : ℝ → ℝ, IsCornerVariation θ₀ Y₁ Y₂

/-- **The Green-form derivative of the area** for the variation of the outer corner (open
obligation): Lemma 9.6.7 applied to the pieces of `fivePhaseArea` between the moving
breakpoints, with the end terms canceling. -/
def FiveGreenArea : Prop :=
  ∀ θ₀ : ℝ, φStar < θ₀ → θ₀ < π / 2 → ∀ Y₁ Y₂ : ℝ → ℝ, IsCornerVariation θ₀ Y₁ Y₂ →
    HasDerivAt area5
      (greenRHS θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1
        (fivePhaseConstants θ₀).2.2 Y₁ Y₂ (midDot θ₀ Y₁)) θ₀

theorem fiveGreenVariation_of_split (hC : FiveCornerVariation) (hA : FiveGreenArea) :
    FiveGreenVariation := by
  intro θ₀ h₀ h₁ _
  obtain ⟨Y₁, Y₂, hY⟩ := hC θ₀ h₀ h₁
  exact ⟨Y₁, Y₂, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2, hA θ₀ h₀ h₁ Y₁ Y₂ hY⟩

end AngledSofa.AcuteMono
