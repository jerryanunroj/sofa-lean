/-
Bridge between `SofaStatement/Challenge.lean` and the official right-angle statement
`FormalConjectures/Wikipedia/MovingSofa.lean` (google-deepmind/formal-conjectures, pinned in
`lakefile.toml` to commit 07633450d6b53c2899c797c7a0c20e2d5666beee).

Everything in this file is proved (no `sorry`).  Gerver's sofa is in `BridgeGerver.lean`.
-/
import SofaStatement.Tests
import FormalConjectures.Wikipedia.MovingSofa

-- formal-conjectures enables its own style linters in files that import it
set_option linter.style.moduleDocstring false

/-!
# At `θ = π / 2` the generalized definitions are the official ones

* `firstArm_pi_div_two`, `secondArm_pi_div_two`, `hallway_pi_div_two`;
* `isMovingSofa_pi_div_two_iff`;
* `sofaConstant_pi_div_two`;
* `rotateTranslate_eq`, `sofaOfRotateTranslatePath_pi_div_two`;
* `cornerRhombus_pi_div_two`: the test set of `Tests.lean` is the official unit square.

-/

noncomputable section

namespace AngledSofa.Bridge

open AngledSofa MeasureTheory Real
open scoped unitInterval ENNReal

/-! ## The instances agree -/

/-- The orientation of the plane used in `Challenge.lean` is the one of formal-conjectures. -/
theorem orientedPlane_eq :
    (AngledSofa.orientedPlane : Module.Oriented ℝ ℝ² (Fin 2)) =
      Module.orientedEuclideanSpaceFinTwo := rfl

/-- The topology on `E(2)` used in `Challenge.lean` is the one of formal-conjectures. -/
theorem topologicalSpace_eq :
    (AngledSofa.instTopologicalSpaceE2 : TopologicalSpace E(2)) =
      MovingSofa.instTopologicalSpaceAffineIsometryEquivRealEuclideanSpaceFinOfNatNat_formalConjectures :=
  rfl

/-! ## The hallway -/

theorem firstArm_pi_div_two : firstArm (π / 2) = MovingSofa.horizontalHallway := by
  simp [firstArm, MovingSofa.horizontalHallway]

theorem secondArm_pi_div_two : secondArm (π / 2) = MovingSofa.verticalHallway := by
  simp [secondArm, MovingSofa.verticalHallway]

theorem hallway_pi_div_two : hallway (π / 2) = MovingSofa.hallway := by
  rw [hallway, MovingSofa.hallway, firstArm_pi_div_two, secondArm_pi_div_two]

/-! ## Moving sofas and the sofa constant -/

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

/-! ## Sofas cut out by a moving hallway -/

theorem rotateTranslate_eq (α : Real.Angle) (p : ℝ²) :
    rotateTranslate α p = MovingSofa.rotateTranslate α p := rfl

theorem sofaOfRotateTranslatePath_pi_div_two (p : ℝ → ℝ²) :
    sofaOfRotateTranslatePath (π / 2) p = MovingSofa.sofaOfRotateTranslatePath p := by
  simp only [sofaOfRotateTranslatePath, MovingSofa.sofaOfRotateTranslatePath,
    firstArm_pi_div_two, secondArm_pi_div_two, hallway_pi_div_two, rotateTranslate_eq]

/-- The sofa cut out by a path depends only on the path on `[0, θ]`. -/
theorem sofaOfRotateTranslatePath_congr {θ : ℝ} (hθ : 0 ≤ θ) {p p' : ℝ → ℝ²}
    (h : ∀ α ∈ Set.Icc 0 θ, p α = p' α) :
    sofaOfRotateTranslatePath θ p = sofaOfRotateTranslatePath θ p' := by
  have h0 : p 0 = p' 0 := h 0 ⟨le_rfl, hθ⟩
  have h1 : p θ = p' θ := h θ ⟨hθ, le_rfl⟩
  simp only [sofaOfRotateTranslatePath, h0, h1]
  congr 1
  refine Set.iInter₂_congr fun α hα => ?_
  rw [h α hα]

/-! ## The unit square -/

/-- For `θ = π / 2` the corner rhombus of `Tests.lean` is the unit square of
formal-conjectures, so `isMovingSofa_cornerRhombus` and `one_le_sofaConstant` are the official
tests `isMovingSofa_unitSquare` and `one_le_sofaConstant`. -/
theorem cornerRhombus_pi_div_two : cornerRhombus (π / 2) = MovingSofa.unitSquare := by
  ext p
  rw [show MovingSofa.unitSquare = unitSquare from rfl, mem_unitSquare, cornerRhombus,
    Set.mem_inter_iff, mem_firstArm, mem_secondArm, Fin.forall_fin_two]
  simp only [sin_pi_div_two, cos_pi_div_two, mul_one, mul_zero, add_zero, Set.mem_Icc]
  tauto

end AngledSofa.Bridge
