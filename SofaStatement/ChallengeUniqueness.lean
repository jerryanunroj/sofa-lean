import SofaStatement.ChallengeObtuse

/-!
# Equality cases for the paper

In each clause the input set is already placed in the first arm. All equalities
are literal equalities of sets, including the two cases involving the teardrop.
-/

noncomputable section
namespace AngledSofa

open MeasureTheory Real

/-- The four equality cases and the separation of the two candidates at the switch.
These are the geometric inputs required in part (e). -/
structure EqualityCases : Prop where
  acute : ∀ θ : ℝ, 0 < θ → θ ≤ π / 2 → ∀ s : Set ℝ², (∃ m, IsMovingSofa θ s m) →
    (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' G θ)
  obtuse : ∀ θ : ℝ, π / 2 < θ → θ < θc → ∀ s : Set ℝ², (∃ m, IsMovingSofa θ s m) →
    (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' Gobtuse θ)
  crossing : ∀ s : Set ℝ², (∃ m, IsMovingSofa θc s m) →
    (volume s = sofaConstant θc ↔
      (∃ g : E(2), s = g '' Gobtuse θc) ∨ (∃ g : E(2), s = g '' teardrop θc))
  teardropOnly : ∀ θ : ℝ, θc < θ → θ < π → ∀ s : Set ℝ², (∃ m, IsMovingSofa θ s m) →
    (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' teardrop θ)
  distinct : ∀ g : E(2), g '' Gobtuse θc ≠ teardrop θc

theorem optimal_at_θc (p : ObtuseParameters) (b : ObtuseBounds) :
    (∃ m, IsMovingSofa θc (Gobtuse θc) m) ∧ volume (Gobtuse θc) = sofaConstant θc ∧
      (∃ m, IsMovingSofa θc (placedTeardrop θc) m) ∧ volume (teardrop θc) = sofaConstant θc := by
  obtain ⟨hm, hv⟩ := Gobtuse_optimal p b (pi_div_two_lt_θc p) le_rfl
  exact ⟨hm, hv.symm, b.tearMoves _ (pi_div_two_lt_θc p).le (θc_lt_pi p),
    (b.tearOptimal _ le_rfl (θc_lt_pi p)).symm⟩

end AngledSofa
