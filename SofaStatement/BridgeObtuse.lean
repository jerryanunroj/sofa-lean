import SofaStatement.BridgeGerver
import SofaStatement.TestsObtuse

/-!
# The obtuse family's right-angle endpoint

The proof separates the parameterized equations, the selected acute constants,
and the pinned external names. The statement asserts continuity on the entire
five-phase range through `ObtuseParameters.branch`.
-/

noncomputable section

namespace AngledSofa.Bridge

open AngledSofa MeasureTheory Real
open scoped unitInterval ENNReal

/-- At `θ = π / 2` the equations of the obtuse five-phase family of Gerver type imply the
official `ABφθSpec`. -/
theorem abφθSpec_of_obtuseFivePhaseSpec {φ ψ lam : ℝ}
    (h : ObtuseFivePhaseSpec (π / 2) φ ψ lam) (hψ : ψ < π / 2 / 2) :
    MovingSofa.GerversSofa.ABφθSpec (fI (π / 2) lam φ - 1) (gI (π / 2) lam φ - 1) φ ψ :=
  abφθSpec_of_fivePhaseSpec ((obtuseFivePhaseSpec_iff_of_lt hψ).mp h)

/-- **Continuity at `θ = π / 2`, constants.**  A solution of Gerver type of the equations of
the obtuse five-phase family at `θ = π / 2` consists of Gerver's constants. -/
theorem eq_gerversSofa_constants_of_obtuseFivePhaseSpec {φ ψ lam : ℝ}
    (h : ObtuseFivePhaseSpec (π / 2) φ ψ lam) (hψ : ψ < π / 2 / 2) :
    φ = MovingSofa.GerversSofa.φ ∧ ψ = MovingSofa.GerversSofa.θ ∧
      fI (π / 2) lam φ - 1 = MovingSofa.GerversSofa.A ∧
      gI (π / 2) lam φ - 1 = MovingSofa.GerversSofa.B :=
  eq_gerversSofa_constants ((obtuseFivePhaseSpec_iff_of_lt hψ).mp h)

/-- **Continuity at `θ = π / 2`, sofa.**  The sofa of the obtuse five-phase family at
`θ = π / 2` is Gerver's sofa of formal-conjectures. -/
theorem obtuseFivePhaseSofa_pi_div_two_eq_gerversSofa {φ ψ lam : ℝ}
    (h : ObtuseFivePhaseSpec (π / 2) φ ψ lam) (hψ : ψ < π / 2 / 2) :
    obtuseFivePhaseSofa (π / 2) φ ψ lam = MovingSofa.gerversSofa := by
  rw [obtuseFivePhaseSofa_of_lt hψ]
  exact fivePhaseSofa_pi_div_two_eq_gerversSofa ((obtuseFivePhaseSpec_iff_of_lt hψ).mp h)

/-- The constants of the acute sofa `G (π / 2)` of `Challenge.lean` solve the equations of the
obtuse five-phase family at `θ = π / 2`: the two families share their end point. -/
theorem obtuseFivePhaseSpec_fivePhaseConstants_pi_div_two (pa : AcuteParameters) :
    ObtuseFivePhaseSpec (π / 2) (fivePhaseConstants (π / 2)).1 (fivePhaseConstants (π / 2)).2.1
      (fivePhaseConstants (π / 2)).2.2 :=
  .of_fivePhaseSpec (fivePhaseSpec_fivePhaseConstants pa (φStar_lt_pi_div_two pa) le_rfl)

/-- With those constants the sofa of the obtuse family at `θ = π / 2` is `G (π / 2)`. -/
theorem obtuseFivePhaseSofa_fivePhaseConstants_pi_div_two (pa : AcuteParameters) :
    obtuseFivePhaseSofa (π / 2) (fivePhaseConstants (π / 2)).1 (fivePhaseConstants (π / 2)).2.1
      (fivePhaseConstants (π / 2)).2.2 = G (π / 2) := by
  have h := fivePhaseSpec_fivePhaseConstants pa (φStar_lt_pi_div_two pa) le_rfl
  rw [obtuseFivePhaseSofa_of_lt h.2.2.1, G_pi_div_two pa]

/-- The selected obtuse branch and the acute construction meet as sets. -/
theorem Gobtuse_pi_div_two (pa : AcuteParameters) (po : ObtuseParameters) :
    Gobtuse (π / 2) = G (π / 2) := by
  rw [Gobtuse_of_lt (pi_div_two_lt_θ₂ po), po.branch.2.1]
  exact obtuseFivePhaseSofa_fivePhaseConstants_pi_div_two pa

end AngledSofa.Bridge
