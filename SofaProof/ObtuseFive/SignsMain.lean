import SofaProof.ObtuseFive.Assembly
import SofaProof.ObtuseFive.Signs

/-!
# `FiveSigns` from its Gerver-type half

The obtuse-type half of `FiveSigns` is proved (`obtuse_signs`, Lemma 16.1.1 for `d = L`).
The Gerver-type half (Lemma 16.1.1 for `d < L`) is the named statement `FiveSignsGerver`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set

theorem θ₂_lt_two_pi_div_three : θ₂ < 2 * π / 3 :=
  ThreePhaseMatch.Γ₂_zero_lt theta2Spec_θ₂'.1 (ThreePhaseMatch.theta2Spec_iff.mp theta2Spec_θ₂').2

/-- **Lemma 16.1.1 for the Gerver order** (`d < L`): at every Gerver-type root on `[π/2, θ₂)`,
`τ ≤ f(φ)` and `τ ≤ g(φ)` (`u > 0`, `v > 1`). -/
def FiveSignsGerver : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ φ ψ lam, GerverTypeRoot θ φ ψ lam →
    tan (θ / 2) ≤ fI θ lam φ ∧ tan (θ / 2) ≤ gI θ lam φ

/-- **`FiveSigns` from its Gerver-type half**; the obtuse-type half is `obtuse_signs`. -/
theorem fiveSigns_of_gerver (h : FiveSignsGerver) : FiveSigns := by
  intro θ hθ c hc
  rcases hc with hG | hO
  · exact h θ hθ _ _ _ hG
  · obtain ⟨h1, h2⟩ := obtuse_signs hθ.1 (hθ.2.trans θ₂_lt_two_pi_div_three) hO
    exact ⟨h1.le, h2.le⟩

end AngledSofa.ObtuseFive
