import SofaProof.AcuteMono.ConstDiff
import SofaProof.AcuteMono.Reduce

/-!
# The variation formula on the acute five-phase branch

`FiveAreaVariation` (from `Reduce.lean`) is the formula `μ'(θ) = -s ∫_I F G` of the proof of
Corollary 22.2.1 for `φ* < θ < π/2`. Its proof in the paper has two parts:

1. the constants `c(θ) = (φ, ψ, λ)` depend smoothly on `θ` (Theorem 10.5.1, with Proposition
   10.5.2 for the Jacobian). This is **proved** in `ConstDiff.lean`
   (`differentiableAt_fivePhaseConstants`), through the implicit function theorem;
2. the first-variation (Green's formula) computation of the area of the balanced five-phase
   cap along a differentiable family of constants. This is the balanced-variation formula used
   in the proof of Corollary 22.2.1: the terms that come from varying the constants cancel by
   the balance of Theorem 10.3.3, and the remaining term is `-s ∫_I F G`. It is isolated here as
   the named obligation `FiveAreaEnvelope`.

`FiveAreaEnvelope` is `FiveAreaVariation` with the differentiability of `c` available as a
hypothesis. `fiveAreaVariation_of_envelope` derives `FiveAreaVariation` from it.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set

/-- **The first variation of the five-phase area** along the differentiable family of balanced
constants (proof of Corollary 22.2.1; the balance of Theorem 10.3.3): if `c` is differentiable
at `θ`, then `μ'(θ) = -s ∫_I F G` (open obligation). -/
def FiveAreaEnvelope : Prop :=
  ∀ θ : ℝ, φStar < θ → θ < π / 2 → DifferentiableAt ℝ fivePhaseConstants θ →
    HasDerivAt area5 (-(sin θ) * coreFG θ) θ

/-- The variation formula follows from the first-variation computation, since the constants
are differentiable on the open branch (Theorem 10.5.1). -/
theorem fiveAreaVariation_of_envelope (pa : AcuteParameters) (h : FiveAreaEnvelope) :
    FiveAreaVariation := fun _ h₀ h₁ =>
  h _ h₀ h₁ (differentiableAt_fivePhaseConstants pa h₀ h₁)

end AngledSofa.AcuteMono
