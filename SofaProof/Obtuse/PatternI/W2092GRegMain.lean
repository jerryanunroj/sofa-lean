import SofaProof.Obtuse.PatternI.W2092GRegFive
import SofaProof.Obtuse.PatternI.W2092GRegThree

/-!
# Proposition 20.9.1: `G_θ` is regularly closed

We combine the five-phase range `(π/2, θ₂)` (`W2092GRegFive.lean`) with the three-phase range
`[θ₂, θc]` (`W2092GRegThree.lean`). In both ranges, the swept niche calculation identifies `G_θ`
with the cap minus the open region between the two halves of `Σ`, and the abstract step
`regClosed_of_niche` (`W2092GRegAbs.lean`) applies.

## Main statements

* `reg2091_of`: `Reg2091` from the five-phase inputs (`ObtuseParameters`, `FiveValidity` and
  `ObtuseSigma` on `(π/2, θ₂)`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set AngledSofa.Obtuse

/-- **Proposition 20.9.1**: for `π/2 < θ ≤ θc`, `G_θ` is regularly closed. -/
theorem reg2091_of (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) : Reg2091 := by
  intro θ h0 hc
  rcases lt_or_ge θ θ₂ with h | h
  · exact five_reg2091 po hfv h0 h (hσ θ h0 h)
  · exact three_reg2091 h hc

end AngledSofa.Obtuse.PatternI
