import SofaProof.Obtuse.PatternII.FullHeight
import SofaProof.Obtuse.Interfaces

/-!
# Theorem 17.0.1 (pattern II)

`thm1700_of` proves `Thm1700` (Theorem 17.0.1) from Theorem 17.8.2 (sets of full height) and
Theorem 17.9.4 (sets of reduced height). `thm1700_of_steps` gives it from the named steps of
`PatternII/FullHeight.lean` and `Thm1794`.

The lower bound `T(θ) ≤ µ*_II(θ)` is proved (`tear_le_muII`, Lemma 16.6.1(b)).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-- **Theorem 17.9.4** (sets of reduced height; track U2c): for `π/2 < θ < π`, every
`S ∈ S_II` that misses either edge of `P` has `|S| < T(θ)`. -/
def Thm1794 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ S ∈ classII θ, ((∀ p ∈ S, p 1 ≠ 0) ∨ (∀ p ∈ S, p 1 ≠ 1)) →
    volume S < ENNReal.ofReal (Tarea θ)

/-- The bound of Theorem 17.0.1 for one set, from Theorems 17.8.2 and 17.9.4. -/
theorem classII_bound (h1782 : Thm1782) (h1794 : Thm1794) {θ : ℝ} (h0 : π / 2 < θ)
    (h1 : θ < π) {S : Set ℝ²} (hS : S ∈ classII θ) :
    volume S ≤ ENNReal.ofReal (Tarea θ) ∧
      (volume S = ENNReal.ofReal (Tarea θ) → ∃ x₀ : ℝ, S = (· + !₂[x₀, 1 / 2]) '' teardrop θ) := by
  by_cases hfull : (∃ p ∈ S, p 1 = 0) ∧ (∃ p ∈ S, p 1 = 1)
  · exact h1782 θ h0 h1 S hS hfull.1 hfull.2
  · have hmiss : (∀ p ∈ S, p 1 ≠ 0) ∨ (∀ p ∈ S, p 1 ≠ 1) := by
      by_contra hc
      simp only [not_or, not_forall, not_not, exists_prop] at hc
      exact hfull hc
    have hlt := h1794 θ h0 h1 S hS hmiss
    exact ⟨hlt.le, fun h => absurd h hlt.ne⟩

/-- **Theorem 17.0.1** from Theorems 17.8.2 and 17.9.4. -/
theorem thm1700_of (h1782 : Thm1782) (h1794 : Thm1794) : Thm1700 := by
  intro θ h0 h1
  refine ⟨le_antisymm (iSup₂_le fun S hS => (classII_bound h1782 h1794 h0 h1 hS).1)
    (tear_le_muII h0.le h1), fun S hS => classII_bound h1782 h1794 h0 h1 hS⟩

/-- **Theorem 17.0.1** from the named steps of Chapter 17. -/
theorem thm1700_of_steps (h1742 : Thm1742) (h1732 : Lem1732b) (h1781 : Thm1781)
    (h1761 : Prop1761d) (h1794 : Thm1794) : Thm1700 :=
  thm1700_of (thm1782_of h1742 h1732 h1781 h1761) h1794

end AngledSofa.Obtuse
