import SofaStatement.MainTheorem
import Sofa.GerverUnique

/-!
# Gerver's constants exist and are unique

`GerverParameters` asks for a unique solution of Romik's four equations for Gerver's
constants `A, B, φ, θ` (with the sign and order conditions of formal-conjectures). This is
`Sofa.GC.spec_existsUnique` of sofa-formal (R. Cao, Apache-2.0), proved there with
kernel-checked interval arithmetic and Banach's fixed-point theorem. Its predicate
`Sofa.GC.Spec` is literally the same formula as `GerverFormula.ABφθSpec`.
-/

namespace AngledSofa

/-- The predicate of sofa-formal is the specification's predicate, by definition. -/
theorem gerverFormula_spec_iff (A B φ θ : ℝ) :
    GerverFormula.ABφθSpec A B φ θ ↔ Sofa.GC.Spec A B φ θ := Iff.rfl

/-- **`GerverParameters`**: Gerver's four equations have exactly one solution. -/
theorem gerverParameters : GerverParameters := Sofa.GC.spec_existsUnique

end AngledSofa
