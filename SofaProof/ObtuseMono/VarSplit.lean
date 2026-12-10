import SofaProof.ObtuseMono.FiveAnti

/-!
# Splitting `ObtuseFiveAreaVariation`

The proof of Theorem 13.6.5(a) (Section 16.5.2) derives `G'(θ) = -s ∫_I F G` on the open
five-phase branches from two facts, as the acute side does (`AcuteMono.FiveAreaEnvelope` and
`AcuteMono.differentiableAt_fivePhaseConstants`):

* `ObtuseConstDiff`: "On each open five-phase branch the phase data vary analytically by
  Theorem 13.6.3" (the Jacobian of the applicable system is invertible, Theorem 13.6.3(a), so
  the implicit function theorem applies);
* `ObtuseFiveAreaEnvelope`: at an angle where the phase data are differentiable, "The balance law
  (13.3) gives the same signed wall coefficients as in Lemma 15.3.1, with core `I = [φ, θ - φ]`.
  Thus Proposition 13.3.5 and (9.6) give `G'(θ) = -s ∫_φ^{θ-φ} F G dt`."

`obtuseFiveAreaVariation_of` recombines them.

On the acute side the envelope statement is reduced further (`AcuteMono.GreenReduce`,
`GreenSplit`) through the explicit area `FiveSofa.fivePhaseArea` of the Gerver-order sofa and
`FiveSofa.volume_fivePhaseSofa`, which are proved for `θ < π / 2` only.  The obtuse analogues (the
area formula `|G_θ| = ∫_0^θ ρ_β (1 + cos t) dt` of Theorem 13.6.3(e) for `π/2 < θ < θ₂`, for the
order of either type, and its Green-form derivative) are not formalized yet.
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology

/-- **Theorem 13.6.3(a), analytic dependence** ("The Jacobian is invertible in the applicable
type ... The implicit function theorem gives real analyticity on each open branch"): the branch
constants are differentiable on `(π/2, θ₁)` and on `(θ₁, θ₂)` (open obligation). -/
def ObtuseConstDiff : Prop :=
  ∀ θ ∈ Ioo (π / 2) θ₂, θ ≠ θ₁ → DifferentiableAt ℝ obtuseFivePhaseConstants θ

/-- **The area variation at a differentiable point of the branch** (proof of Theorem 13.6.5(a),
Section 16.5.2: Proposition 13.3.5 with (9.6), and the balance law (13.3)) (open obligation). -/
def ObtuseFiveAreaEnvelope : Prop :=
  ∀ θ ∈ Ioo (π / 2) θ₂, θ ≠ θ₁ → DifferentiableAt ℝ obtuseFivePhaseConstants θ →
    HasDerivAt volG (-(sin θ) * coreFGo θ) θ

theorem obtuseFiveAreaVariation_of (hD : ObtuseConstDiff) (hE : ObtuseFiveAreaEnvelope) :
    ObtuseFiveAreaVariation := fun θ hθ h1 => hE θ hθ h1 (hD θ hθ h1)

end AngledSofa.ObtuseMono
