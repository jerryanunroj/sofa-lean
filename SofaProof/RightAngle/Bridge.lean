import SofaStatement.Assembly
import SofaProof.RightAngle.GerverParameters
import Sofa.Main

/-!
# The right angle: our definitions against sofa-formal

sofa-formal (R. Cao, Apache-2.0) proves Baek's theorem for the definitions of
formal-conjectures, which it copies verbatim into `SofaSubmission.Defs` (namespace
`MovingSofa`). This file shows that at `θ = π / 2` our hallway, moving sofas, sofa constant and
Gerver's sofa `GerverFormula.sofa` are exactly those objects. Consequently:

* `sofaConstant_pi_div_two_eq_volume_gerverFormula_sofa`: μ(π/2) = |Gerver's sofa|
  (Baek's theorem, the right-angle case of Main Theorem (b));
* `isMovingSofa_gerverFormula_sofa`: Gerver's sofa is a moving sofa.

This module must not be imported together with formal-conjectures' `MovingSofa` (both declare
the namespace `MovingSofa`), so it does not use `SofaStatement.Bridge`.
-/

noncomputable section
namespace AngledSofa.RightAngle

open AngledSofa MeasureTheory Real
open scoped unitInterval ENNReal

theorem firstArm_pi_div_two : firstArm (π / 2) = MovingSofa.horizontalHallway := by
  simp [firstArm, MovingSofa.horizontalHallway]

theorem secondArm_pi_div_two : secondArm (π / 2) = MovingSofa.verticalHallway := by
  simp [secondArm, MovingSofa.verticalHallway]

theorem hallway_pi_div_two : hallway (π / 2) = MovingSofa.hallway := by
  rw [hallway, MovingSofa.hallway, firstArm_pi_div_two, secondArm_pi_div_two]

theorem isMovingSofa_pi_div_two_iff (s : Set ℝ²) (m : I → E(2)) :
    IsMovingSofa (π / 2) s m ↔ MovingSofa.IsMovingSofa s m := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, h₄, firstArm_pi_div_two ▸ h₅, fun t => hallway_pi_div_two ▸ h₆ t,
      secondArm_pi_div_two ▸ h₇⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, h₄, firstArm_pi_div_two ▸ h₅, fun t => hallway_pi_div_two ▸ h₆ t,
      secondArm_pi_div_two ▸ h₇⟩

theorem sofaConstant_pi_div_two : sofaConstant (π / 2) = MovingSofa.sofaConstant := by
  simp only [sofaConstant, MovingSofa.sofaConstant, isMovingSofa_pi_div_two_iff]

theorem rotateTranslate_eq (α : Real.Angle) (p : ℝ²) :
    rotateTranslate α p = MovingSofa.rotateTranslate α p := rfl

theorem sofaOfRotateTranslatePath_pi_div_two (p : ℝ → ℝ²) :
    sofaOfRotateTranslatePath (π / 2) p = MovingSofa.sofaOfRotateTranslatePath p := by
  simp only [sofaOfRotateTranslatePath, MovingSofa.sofaOfRotateTranslatePath,
    firstArm_pi_div_two, secondArm_pi_div_two, hallway_pi_div_two, rotateTranslate_eq]

/-- The constants selected by the specification are sofa-formal's constants. -/
theorem gerverFormula_constants_eq :
    GerverFormula.constants = (MovingSofa.GerversSofa.A, MovingSofa.GerversSofa.B,
      MovingSofa.GerversSofa.φ, MovingSofa.GerversSofa.θ) := by
  have hc : GerverFormula.tupleSpec GerverFormula.constants :=
    Classical.epsilon_spec gerverParameters.exists
  exact gerverParameters.unique hc MovingSofa.GerversSofa.ABφθSpec.existsUnique.choose_spec.1

/-- The specification's transcription of Gerver's path is sofa-formal's path. -/
theorem gerverFormula_p_eq :
    GerverFormula.p MovingSofa.GerversSofa.A MovingSofa.GerversSofa.B
      MovingSofa.GerversSofa.φ MovingSofa.GerversSofa.θ = MovingSofa.GerversSofa.p := rfl

/-- **`GerverFormula.sofa` is sofa-formal's `gerversSofa`**, as a set. -/
theorem gerverFormula_sofa_eq : GerverFormula.sofa = MovingSofa.gerversSofa := by
  rw [GerverFormula.sofa, gerverFormula_constants_eq]
  exact (sofaOfRotateTranslatePath_pi_div_two _).trans (by rw [gerverFormula_p_eq]; rfl)

/-- **Baek's theorem** for our definitions: μ(π/2) is the area of Gerver's sofa. -/
theorem sofaConstant_pi_div_two_eq_volume_gerverFormula_sofa :
    sofaConstant (π / 2) = volume GerverFormula.sofa := by
  rw [sofaConstant_pi_div_two, gerverFormula_sofa_eq]
  exact Sofa.sofaConstant_eq_volume_gerversSofa'

/-- Gerver's sofa is a moving sofa in the hallway turning by `π / 2`. -/
theorem isMovingSofa_gerverFormula_sofa : ∃ m, IsMovingSofa (π / 2) GerverFormula.sofa m := by
  obtain ⟨m, hm⟩ := Sofa.GP.isMovingSofa_gerversSofa'
  exact ⟨m, (isMovingSofa_pi_div_two_iff _ m).2 (gerverFormula_sofa_eq ▸ hm)⟩

end AngledSofa.RightAngle
