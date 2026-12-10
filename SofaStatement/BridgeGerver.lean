import SofaStatement.Bridge
import SofaStatement.GerverPath

/-!
# Comparison with the pinned formal-conjectures definitions

The formulas below reduce by definitional equality. Upstream selects its four named
constants with `ABφθSpec.existsUnique`, an admitted theorem in the pinned dependency.
The parameterized proof in `GerverPath.lean` is independent of this external choice.
-/

noncomputable section
namespace AngledSofa.Bridge
open AngledSofa MeasureTheory Real
open scoped unitInterval ENNReal

/-- The equation systems are definitionally identical for arbitrary inputs. -/
theorem gerver_equations_eq :
    GerverFormula.ABφθSpec = MovingSofa.GerversSofa.ABφθSpec := rfl

/-- This checks the transcription of the official piecewise radius, integrals and path. -/
theorem pinned_path_eq :
    GerverFormula.p MovingSofa.GerversSofa.A MovingSofa.GerversSofa.B
      MovingSofa.GerversSofa.φ MovingSofa.GerversSofa.θ = MovingSofa.GerversSofa.p := rfl

/- ## Consequences, using the official `ABφθSpec.existsUnique` -/

/-- The constants of any solution of `FivePhaseSpec (π / 2)` are Gerver's constants as defined in
formal-conjectures (`GerversSofa.φ`, `GerversSofa.θ`, `GerversSofa.A`, `GerversSofa.B`). -/
theorem eq_gerversSofa_constants {φ ψ lam : ℝ} (h : FivePhaseSpec (π / 2) φ ψ lam) :
    φ = MovingSofa.GerversSofa.φ ∧ ψ = MovingSofa.GerversSofa.θ ∧
      fI (π / 2) lam φ - 1 = MovingSofa.GerversSofa.A ∧
      gI (π / 2) lam φ - 1 = MovingSofa.GerversSofa.B := by
  have key := MovingSofa.GerversSofa.ABφθSpec.existsUnique.choose_spec.2
    (fI (π / 2) lam φ - 1, gI (π / 2) lam φ - 1, φ, ψ) (abφθSpec_of_fivePhaseSpec h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact congrArg (fun c : ℝ × ℝ × ℝ × ℝ => c.2.2.1) key
  · exact congrArg (fun c : ℝ × ℝ × ℝ × ℝ => c.2.2.2) key
  · exact congrArg (fun c : ℝ × ℝ × ℝ × ℝ => c.1) key
  · exact congrArg (fun c : ℝ × ℝ × ℝ × ℝ => c.2.1) key

/-- **At `θ = π / 2` the uniqueness of the constants follows from the official statement**
`ABφθSpec.existsUnique`. This argument needs no assumption on the other angles. -/
theorem fivePhaseSpec_unique_pi_div_two {φ ψ lam φ' ψ' lam' : ℝ}
    (h : FivePhaseSpec (π / 2) φ ψ lam) (h' : FivePhaseSpec (π / 2) φ' ψ' lam') :
    φ = φ' ∧ ψ = ψ' ∧ lam = lam' := by
  obtain ⟨e1, e2, e3, -⟩ := eq_gerversSofa_constants h
  obtain ⟨e1', e2', e3', -⟩ := eq_gerversSofa_constants h'
  have hφ : φ = φ' := e1.trans e1'.symm
  have hψ : ψ = ψ' := e2.trans e2'.symm
  refine ⟨hφ, hψ, ?_⟩
  subst hφ
  have hA : fI (π / 2) lam φ = fI (π / 2) lam' φ := by linarith
  rw [fI_pi_div_two, fI_pi_div_two] at hA
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2.1, h.2.2.1, pi_pos])
  have : (lam - lam') * sin φ = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact absurd h0 hs.ne'

/- ## Gerver's sofa -/

/-- The right-angle paths agree everywhere, including the four contact switches.
The only admitted dependency here is upstream's choice of named constants. -/
theorem pathOfArm_eq_gerversSofa_p {φ ψ lam : ℝ} (h : FivePhaseSpec (π / 2) φ ψ lam) :
    ∀ α ∈ Set.Icc 0 (π / 2),
      pathOfArm (π / 2) (fivePhaseArm (π / 2) φ ψ lam) α = MovingSofa.GerversSofa.p α := by
  intro t ht
  obtain ⟨hφ, hψ, hA, hB⟩ := eq_gerversSofa_constants h
  rw [pathOfArm_eq_gerverFormula h t ht, hA, hB, hφ, hψ, pinned_path_eq]

/-- Every five-phase sofa at `θ = π / 2` whose constants satisfy the spec is Gerver's sofa of
formal-conjectures, as a set (not only up to a rigid motion). -/
theorem fivePhaseSofa_pi_div_two_eq_gerversSofa {φ ψ lam : ℝ}
    (h : FivePhaseSpec (π / 2) φ ψ lam) :
    fivePhaseSofa (π / 2) φ ψ lam = MovingSofa.gerversSofa := by
  rw [fivePhaseSofa, sofaOfArm, MovingSofa.gerversSofa, ← sofaOfRotateTranslatePath_pi_div_two]
  exact sofaOfRotateTranslatePath_congr (by positivity) (pathOfArm_eq_gerversSofa_p h)

/-- `G (π / 2)` is a five-phase sofa: `φ* < π / 2`. -/
theorem G_pi_div_two (pa : AcuteParameters) :
    G (π / 2) = fivePhaseSofa (π / 2) (fivePhaseConstants (π / 2)).1
      (fivePhaseConstants (π / 2)).2.1 (fivePhaseConstants (π / 2)).2.2 :=
  G_of_lt (φStar_lt_pi_div_two pa)

/-- **`G (π / 2)` is Gerver's sofa of formal-conjectures.** -/
theorem G_pi_div_two_eq_gerversSofa (pa : AcuteParameters) : G (π / 2) = MovingSofa.gerversSofa := by
  rw [G_pi_div_two pa]
  exact fivePhaseSofa_pi_div_two_eq_gerversSofa
    (fivePhaseSpec_fivePhaseConstants pa (φStar_lt_pi_div_two pa) le_rfl)

theorem volume_G_pi_div_two (pa : AcuteParameters) : volume (G (π / 2)) = volume MovingSofa.gerversSofa := by
  rw [G_pi_div_two_eq_gerversSofa pa]

/-- **At `θ = π / 2` the headline statement `sofaConstant_eq_volume_G` is the official statement
`MovingSofa.sofaConstant_eq_volume_gerversSofa`** (Baek's theorem). -/
theorem sofaConstant_eq_volume_G_pi_div_two_iff (pa : AcuteParameters) :
    sofaConstant (π / 2) = volume (G (π / 2)) ↔
      MovingSofa.sofaConstant = volume MovingSofa.gerversSofa := by
  rw [sofaConstant_pi_div_two, G_pi_div_two_eq_gerversSofa pa]

/-- At `θ = π / 2`, "`G θ` is a moving sofa" is the official statement
`MovingSofa.isMovingSofa_gerversSofa`. -/
theorem isMovingSofa_G_pi_div_two_iff (pa : AcuteParameters) :
    (∃ m, IsMovingSofa (π / 2) (G (π / 2)) m) ↔
      ∃ m, MovingSofa.IsMovingSofa MovingSofa.gerversSofa m := by
  simp only [isMovingSofa_pi_div_two_iff, G_pi_div_two_eq_gerversSofa pa]

end AngledSofa.Bridge
