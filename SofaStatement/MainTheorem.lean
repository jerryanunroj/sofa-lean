import SofaStatement.ChallengeUniqueness
import SofaStatement.GerverFormula

/-!
# The Moving Sofa Problem in Angled Hallways

`MainTheoremStatement` is a closed proposition. Its first clauses *assert* the
existence, uniqueness and ordering of all parameters used below, including the
zero-length middle phase at θ₁. The two corollaries are also available individually
and together with the theorem as `FullStatement`. This module imports only Mathlib
and the local definitions. See `Assembly.lean` for the conditional proofs.
-/

noncomputable section
namespace AngledSofa

open MeasureTheory Real
open scoped unitInterval ENNReal

/-- The unpositioned predicate from the introduction. -/
def IsPaperSofa (θ : ℝ) (s : Set ℝ²) : Prop :=
  s.Nonempty ∧ IsCompact s ∧ IsConnected s ∧
  ∃ (v : ℝ²) (m : I → E(2)), IsMovingSofa θ ((fun z => z + v) '' s) m

def paperConstant (θ : ℝ) : ℝ≥0∞ := ⨆ (s : Set ℝ²) (_ : IsPaperSofa θ s), volume s

/-- The right-angle construction is specified independently by Gerver's four equations. -/
def GerverParameters : Prop := ∃! c, GerverFormula.tupleSpec c

/-- Main Theorem (a)–(e), including well-definedness of the candidates.
At θ₁, ψ = θ₁ / 2, so the interval between ψ and θ₁ − ψ has length zero.
At θ₂, the definition of Gobtuse changes from five to three phases. -/
def MainTheoremStatement : Prop :=
  AcuteParameters ∧ ObtuseParameters ∧ GerverParameters ∧
  (obtuseFivePhaseConstants θ₁).2.1 = θ₁ / 2 ∧
  G (π / 2) = GerverFormula.sofa ∧
  (∀ θ : ℝ, 0 < θ → θ < π → paperConstant θ = sofaConstant θ) ∧
  -- (a) The one-phase solution.
  (∀ θ : ℝ, 0 < θ → θ ≤ φStar →
    (∃ m, IsMovingSofa θ (G θ) m) ∧ volume (G θ) = sofaConstant θ ∧
      sofaConstant θ = ENNReal.ofReal (A₁ θ)) ∧
  -- (b) The five-phase solution, including Gerver at the right angle.
  (∀ θ : ℝ, φStar < θ → θ ≤ π / 2 →
    (∃ m, IsMovingSofa θ (G θ) m) ∧ volume (G θ) = sofaConstant θ) ∧
  -- (c) The obtuse pattern-I family, including the tie.
  (∀ θ : ℝ, π / 2 < θ → θ ≤ θc →
    (∃ m, IsMovingSofa θ (Gobtuse θ) m) ∧ volume (Gobtuse θ) = sofaConstant θ) ∧
  -- (d) The teardrop, including the tie. Translation places it in the first arm.
  (∀ θ : ℝ, θc ≤ θ → θ < π →
    (∃ m, IsMovingSofa θ (placedTeardrop θ) m) ∧ volume (teardrop θ) = sofaConstant θ) ∧
  -- (e) Exact congruence of every maximizer. Both alternatives occur at θc.
  (∀ θ : ℝ, ∀ s : Set ℝ², IsPaperSofa θ s →
    (0 < θ → θ ≤ π / 2 → (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' G θ)) ∧
    (π / 2 < θ → θ < θc → (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' Gobtuse θ)) ∧
    (θ = θc → (volume s = sofaConstant θ ↔
      (∃ g : E(2), s = g '' Gobtuse θ) ∨ (∃ g : E(2), s = g '' teardrop θ))) ∧
    (θc < θ → θ < π → (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' teardrop θ))) ∧
  (∀ g : E(2), g '' Gobtuse θc ≠ teardrop θc)

/-- Corollary “Monotonicity in the angle”. -/
def MonotonicityStatement : Prop :=
  StrictAntiOn sofaConstant (Set.Ioc 0 θc) ∧ StrictMonoOn sofaConstant (Set.Ico θc π)

/-- The area at the crossing, evaluated by the explicit teardrop formula. -/
def M₀ : ℝ := Tarea θc

/-- Corollary “The hardest corner”, including the exact value at the unique minimum. -/
def HardestCornerStatement : Prop :=
  0 < θc ∧ θc < π ∧ sofaConstant θc = ENNReal.ofReal M₀ ∧
  ∀ θ : ℝ, 0 < θ → θ < π → θ ≠ θc → sofaConstant θc < sofaConstant θ

/-- A single proof target for the main theorem and the two final corollaries. -/
def FullStatement : Prop :=
  MainTheoremStatement ∧ MonotonicityStatement ∧ HardestCornerStatement

/-- The two strict monotonicity assertions imply uniqueness of the minimizing angle.
The value at that angle follows from the area formula and attainment. -/
theorem hardestCorner (p : ObtuseParameters) (b : ObtuseBounds)
    (h : MonotonicityStatement) : HardestCornerStatement := by
  have h₀ : 0 < θc := lt_trans (by positivity) (pi_div_two_lt_θc p)
  have hπ := θc_lt_pi p
  refine ⟨h₀, hπ, (b.tearOptimal _ le_rfl hπ).trans
    (b.tearArea _ (pi_div_two_lt_θc p).le hπ), ?_⟩
  intro θ hpos hlt hne
  rcases lt_or_gt_of_ne hne with hleft | hright
  · exact h.1 ⟨hpos, hleft.le⟩ ⟨h₀, le_rfl⟩ hleft
  · exact h.2 ⟨le_rfl, hπ⟩ ⟨hright.le, hlt⟩ hright

end AngledSofa
