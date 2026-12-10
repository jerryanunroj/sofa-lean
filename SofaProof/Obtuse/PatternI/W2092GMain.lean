import SofaProof.Obtuse.PatternI.W2092GApex
import SofaProof.Obtuse.PatternI.W2092GThreeStrict

/-!
# `GobtuseFacts` and `ApexRect2092` from the two families of `G_θ`

We combine the three-phase range `[θ₂, θc]` (`W2092GThree.lean`) and the five-phase range
`(π/2, θ₂)` (`W2092GFive.lean`, `W2092GApex.lean`).

Two named steps remain.

* `Reg2091`: **Proposition 20.9.1**, that `G_θ` is regularly closed.
* `ApexStrict2092`: two strict inequalities for the five-phase arm (`π/2 < θ < θ₂`). The
  first is the half-width `ℓ > 0` of Lemma 13.3.2 (`c_β₁(θ) = x₀ − 2ℓ < x₀ − ℓ = c_β₁(0)`).
  The second is the niche height `H = q₂(θ/2) < 1` of (N1) (Definition 13.3.4). On the
  three-phase range both are proved (`three_strict`, `W2092GThreeStrict.lean`).

## Main statements

* `gobtuseArm θ`: the arm of `G_θ` (five-phase below `θ₂`, three-phase from `θ₂` on), with
  `Gobtuse_eq_gobtuseArm`.
* `gobtuseFacts_of`: `GobtuseFacts θ` for `π/2 < θ ≤ θc`, from `ObtuseSigma`, `FiveValidity`
  and `Reg2091`.
* `apexRect2092_of`: `ApexRect2092` from `ObtuseSigma`, `FiveValidity` and `ApexStrict2092`.
* `gReverse2092_of'`: `GReverse2092` (Lemma 20.9.2, last sentence) from the same inputs.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.FiveSofa (Q1 Q2 Cb1)

/-- The arm length of `G_θ`: the obtuse five-phase arm below `θ₂`, the three-phase arm from
`θ₂` on. -/
def gobtuseArm (θ : ℝ) : ℝ → ℝ :=
  if θ < θ₂ then ObtuseMono.armO θ else threePhaseArm θ (threePhaseAngle θ)

theorem Gobtuse_eq_gobtuseArm (θ : ℝ) : Gobtuse θ = sofaOfArm θ (gobtuseArm θ) := by
  unfold gobtuseArm
  split_ifs with h
  · exact ObtuseMono.Gobtuse_eq_armO h
  · exact Gobtuse_of_le (not_lt.1 h)

/-- **Proposition 20.9.1**: for `π/2 < θ ≤ θc`, `G_θ = K* ∖ N(K*)` is regularly closed. -/
def Reg2091 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → closure (interior (Gobtuse θ)) = Gobtuse θ

/-- The strict inequalities for the five-phase arm `f = armO θ` of `G_θ`, for
`π/2 < θ < θ₂`. (On the three-phase range `[θ₂, θc]` they are proved: `three_strict`.)

* `c_β₁(θ) < c_β₁(0)`: the half-width `ℓ` of **Lemma 13.3.2** is positive. Then
  `c_β(θ) = (x₀ − 2ℓ, 0)` and `c_β(0) = (x₀ − ℓ, 1)`. Here `ℓ > 0` is a hypothesis of
  Lemma 13.3.3 and of Proposition 13.3.5, verified for the five-phase family in Theorem 13.5.4.
* `q₂(θ/2) < 1`: the niche lies below the ceiling, by **(N1)** of Definition 13.3.4
  (`Σ ∖ {E_D(0), E_B(θ)} ⊂ (x₀ − ℓ, x₀ + ℓ) × (0, 1)`, applied to the apex `q(θ/2) ∈ Σ`). -/
def ApexStrict2092 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < θ₂ →
    Cb1 θ (ObtuseMono.armO θ) θ < Cb1 θ (ObtuseMono.armO θ) 0 ∧
      Q2 θ (ObtuseMono.armO θ) (θ / 2) < 1

theorem armG_strict (hst : ApexStrict2092) {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    Cb1 θ (gobtuseArm θ) θ < Cb1 θ (gobtuseArm θ) 0 ∧ Q2 θ (gobtuseArm θ) (θ / 2) < 1 := by
  unfold gobtuseArm
  split_ifs with h
  · exact hst θ h0 h
  · exact three_strict (not_lt.1 h) hc

/-- `ArmFacts` for the arm of `G_θ`, together with the apex facts. -/
theorem armG_facts (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) {θ : ℝ} (h0 : π / 2 < θ)
    (hc : θ ≤ θc) :
    ArmFacts θ (gobtuseArm θ) ∧ (∀ t ∈ Ioo 0 θ, 0 < Q2 θ (gobtuseArm θ) t) ∧
      (∀ t ∈ Icc 0 θ, Cb1 θ (gobtuseArm θ) 0 ≤ Q1 θ (gobtuseArm θ) t) ∧
      ∀ t ∈ Icc 0 θ, Q2 θ (gobtuseArm θ) t ≤ Q2 θ (gobtuseArm θ) (θ / 2) := by
  unfold gobtuseArm
  split_ifs with h
  · obtain ⟨p1, p2⟩ := five_apex po hfv h0 h (hσ θ h0 h)
    obtain ⟨a, b, D⟩ := hσ θ h0 h
    exact ⟨five_armFacts po hfv h0 h ⟨a, b, D⟩, p1, p2, fun t ht => D.Q2_le_top ht⟩
  · have h2 := not_lt.1 h
    obtain ⟨p1, p2⟩ := three_apex h2 hc
    obtain ⟨H, h1, -, -, -, -, hG0⟩ := three_hyp h2 hc
    exact ⟨three_armFacts h2 hc, p1, p2, fun t ht => H.qy_le_Hn h1 hG0 ht⟩

/-- **`GobtuseFacts θ`** for `π/2 < θ ≤ θc`, from the five-phase inputs (`ObtuseSigma`,
`FiveValidity`) and Proposition 20.9.1 (`Reg2091`). -/
theorem gobtuseFacts_of (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) (hreg : Reg2091) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → GobtuseFacts θ := by
  intro θ h0 hc
  have hG := Gobtuse_eq_gobtuseArm θ
  exact (armG_facts po hfv hσ h0 hc).1.gobtuseFacts hG (hG ▸ hreg θ h0 hc)

/-- **`ApexRect2092`** from the five-phase inputs and `ApexStrict2092`. -/
theorem apexRect2092_of (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) (hst : ApexStrict2092) :
    ApexRect2092 := by
  intro θ h0 hc
  obtain ⟨A, hpos, hQ1, hH⟩ := armG_facts po hfv hσ h0 hc
  obtain ⟨hab, hH1⟩ := armG_strict hst h0 hc
  exact A.apexRect (Gobtuse_eq_gobtuseArm θ) hab fun t ht =>
    ⟨hQ1 t ht, A.Q2_nonneg hpos ht, (hH t ht).trans_lt hH1⟩

/-- **Lemma 20.9.2, last sentence** (`GReverse2092`) from the five-phase inputs and
`ApexStrict2092`. -/
theorem gReverse2092_of' (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) (hst : ApexStrict2092) :
    GReverse2092 :=
  gReverse2092_of (apexRect2092_of po hfv hσ hst)

end AngledSofa.Obtuse.PatternI
