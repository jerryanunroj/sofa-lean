import SofaProof.Obtuse.PatternII.Main
import SofaProof.Obtuse.PatternII.Crossings
import SofaProof.Obtuse.PatternII.Visits
import SofaProof.Obtuse.PatternII.Identity
import SofaProof.Obtuse.PatternII.TearCap
import SofaProof.Obtuse.PatternII.LossRescaleMain

/-!
# Theorem 17.0.1 (Pattern II), as printed

For every `θ ∈ (π/2, π)`, `µ*_II(θ) = µ^c_II(θ) = T(θ)`. Every `S ∈ S_II` has `|S| ≤ T(θ)`,
with equality if and only if `S = T_θ + (x₀, 1/2)` for some `x₀ ∈ ℝ`.

`µ^c_II` is the supremum of the areas of the connected members of `S_II` (Definition 3.1.2).

## Main results

* `AngledSofa.Obtuse.mucII`: `µ^c_II(θ)` (Definition 3.1.2).
* `AngledSofa.Obtuse.thm1701_full`: **Theorem 17.0.1**, every clause, unconditionally.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped ENNReal

/-- `µ^c_II(θ)`, the area supremum over the connected members of `S_II` (Definition 3.1.2). -/
def mucII (θ : ℝ) : ℝ≥0∞ := ⨆ S ∈ {S ∈ classII θ | IsConnected S}, volume S

/-- Theorem 17.0.1 as proved in the repository (from its named steps, all proved). -/
theorem thm1700_proved : Thm1700 :=
  thm1700_of_steps thm1742 lem1732b Identity.thm1781 prop1761d thm1794

/-- The translates `T_θ + (x₀, 1/2)` are connected. -/
theorem isConnected_translate_teardrop (θ x₀ : ℝ) (h1 : θ < π) :
    IsConnected ((· + !₂[x₀, 1 / 2]) '' teardrop θ) := by
  have hne : (teardrop θ).Nonempty := by
    refine ⟨Teardrop.A θ 0, subset_convexHull ℝ _ ?_⟩
    refine Or.inl (Or.inl ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩)
  have hc : IsConnected (teardrop θ) :=
    (convex_convexHull ℝ _).isConnected hne
  exact hc.image _ (by fun_prop)

/-- The area of a translate `T_θ + (x₀, 1/2)` is `T(θ)`. -/
theorem volume_translate_teardrop (θ x₀ : ℝ) (h0 : π / 2 ≤ θ) (h1 : θ < π) :
    volume ((· + !₂[x₀, 1 / 2]) '' teardrop θ) = ENNReal.ofReal (Tarea θ) := by
  rw [image_add_right, measure_preimage_add_right]
  exact Teardrop.obtuseBounds_tearArea' θ h0 h1

/-- **Theorem 17.0.1 (Pattern II).** For every `θ ∈ (π/2, π)`,
`µ*_II(θ) = µ^c_II(θ) = T(θ)`. Every `S ∈ S_II` has `|S| ≤ T(θ)`, with equality if and only if
`S = T_θ + (x₀, 1/2)` for some `x₀ ∈ ℝ`. -/
theorem thm1701_full {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) :
    muII θ = ENNReal.ofReal (Tarea θ) ∧ mucII θ = ENNReal.ofReal (Tarea θ) ∧
    ∀ S ∈ classII θ, volume S ≤ ENNReal.ofReal (Tarea θ) ∧
      (volume S = ENNReal.ofReal (Tarea θ) ↔
        ∃ x₀ : ℝ, S = (· + !₂[x₀, 1 / 2]) '' teardrop θ) := by
  obtain ⟨hmu, hS⟩ := thm1700_proved θ h0 h1
  refine ⟨hmu, ?_, fun S hSm => ⟨(hS S hSm).1, (hS S hSm).2, ?_⟩⟩
  · refine le_antisymm (iSup₂_le fun S hSm => (hS S hSm.1).1) ?_
    have hmem : (· + !₂[(0 : ℝ), 1 / 2]) '' teardrop θ ∈ {S ∈ classII θ | IsConnected S} :=
      ⟨translate_teardrop_mem_classII h0.le h1 0, isConnected_translate_teardrop θ 0 h1⟩
    rw [← volume_translate_teardrop θ 0 h0.le h1]
    exact le_iSup₂ (f := fun S (_ : S ∈ {S ∈ classII θ | IsConnected S}) => volume S) _ hmem
  · rintro ⟨x₀, rfl⟩
    exact volume_translate_teardrop θ x₀ h0.le h1

end AngledSofa.Obtuse
