import SofaProof.ObtuseMono.VarSplit

/-!
# Splitting `ObtuseFiveAreaEnvelope`: the area formula and its derivative

Theorem 13.6.3(e) gives the area of the five-phase sofa as `|G_θ| = ∫_0^θ ρ_β (1 + cos t) dt`
(Proposition 13.3.5, (13.4)), with the density table (13.3) of a balanced datum
(Definition 13.3.1):

  `ρ_β = 1/2` on `[0, φ)`, `(1 + F)/2` on `[φ, ψ]`, `F` on `(ψ, θ - φ]`, `0` on `(θ - φ, θ]`.

We write this explicit area as `obtuseFiveArea θ` along the branch, and split
`ObtuseFiveAreaEnvelope` into

* `ObtuseFiveAreaFormula`: `volG θ = obtuseFiveArea θ` on `(π/2, θ₂)` (Theorem 13.6.3(e),
  Proposition 13.3.5); this is the obtuse analogue of `FiveSofa.volume_fivePhaseSofa` (acute,
  Theorem 10.4.1) and of `ThreeSofa.Hyp.volume_eq` (three-phase, by horizontal slices);
* `ObtuseFiveAreaDeriv`: the derivative of the explicit area along the branch at a point where
  the constants are differentiable is `-s ∫_φ^{θ-φ} F G` (proof of Theorem 13.6.5(a): "The
  balance law (13.3) gives the same signed wall coefficients as in Lemma 15.3.1 ... Thus
  Proposition 13.3.5 and (9.6) give ...").

`obtuseFiveAreaEnvelope_of` recombines them: the two areas agree on the open interval, hence
near every point of it.
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology FiveSofa

/-- The density `ρ_β` of a balanced datum, table (13.3) (Definition 13.3.1). -/
def rhoB (θ φ ψ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < φ then 1 / 2
  else if t ≤ ψ then (1 + Fa θ f t) / 2
  else if t ≤ θ - φ then Fa θ f t
  else 0

/-- The area (13.4), `∫_0^θ ρ_β (1 + cos t) dt`, along the five-phase branch. -/
def obtuseFiveArea (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..θ,
    rhoB θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1 (armO θ) t *
      (1 + cos t)

/-- **The area of the five-phase sofa** (Theorem 13.6.3(e), Proposition 13.3.5, (13.4)):
`|G_θ| = ∫_0^θ ρ_β (1 + cos t) dt` on `(π/2, θ₂)` (open obligation). -/
def ObtuseFiveAreaFormula : Prop := ∀ θ ∈ Ioo (π / 2) θ₂, volG θ = obtuseFiveArea θ

/-- **The variation of the area (13.4) along the branch** (proof of Theorem 13.6.5(a),
Section 16.5.2: the balance law (13.3), Lemma 15.3.1, Proposition 13.3.5 and (9.6)): at a point
of `(π/2, θ₁) ∪ (θ₁, θ₂)` where the constants are differentiable, the explicit area has the
derivative `-s ∫_φ^{θ-φ} F G` (open obligation). -/
def ObtuseFiveAreaDeriv : Prop :=
  ∀ θ ∈ Ioo (π / 2) θ₂, θ ≠ θ₁ → DifferentiableAt ℝ obtuseFivePhaseConstants θ →
    HasDerivAt obtuseFiveArea (-(sin θ) * coreFGo θ) θ

theorem obtuseFiveAreaEnvelope_of (hA : ObtuseFiveAreaFormula) (hD : ObtuseFiveAreaDeriv) :
    ObtuseFiveAreaEnvelope := by
  intro θ hθ h1 hd
  refine (hD θ hθ h1 hd).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx
  exact hA x hx

/-- **`ObtuseFiveAreaVariation`** from the simplicity of the roots
(`ObtuseFive.GerverSimple`, `ObtuseFive.ObtuseSimple`, through `ObtuseConstDiff`), the area
formula and the variation of the explicit area. -/
theorem obtuseFiveAreaVariation_of_split (hD : ObtuseConstDiff) (hA : ObtuseFiveAreaFormula)
    (hV : ObtuseFiveAreaDeriv) : ObtuseFiveAreaVariation :=
  obtuseFiveAreaVariation_of hD (obtuseFiveAreaEnvelope_of hA hV)

end AngledSofa.ObtuseMono
