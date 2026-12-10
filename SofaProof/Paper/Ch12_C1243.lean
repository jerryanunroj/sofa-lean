import SofaProof.Paper.Ch12_P1241
import SofaProof.Acute.Uniq2Reg
import SofaProof.Assembly

/-!
# Corollary 12.4.3, as printed

**Corollary 12.4.3** (Recovery of the sofa). For `0 < θ ≤ π/2`, `G_θ` is regularly closed.
Every closed subset of `G_θ` of the same area equals `G_θ`.

`corollary_12_4_3` states both claims with no further hypothesis. Regular closedness is
`Acute.cor1243Reg_of` applied to the proved parameter claims `acuteParameters`; the finite
area needed by `Acute.cor1243` comes from compactness of `G_θ` (`Paper.isCompact_G`).
`corollary_12_4_3_translate` gives the same statement for every translate `G_θ + q`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory
open AngledSofa.Acute

variable {θ : ℝ}

/-- The translate `G_θ + q` has finite area (it is compact, `isCompact_G`). -/
theorem volume_G_translate_ne_top (h0 : 0 < θ) (h1 : θ ≤ π / 2) (q : ℝ²) :
    volume ((· + q) '' G θ) ≠ ⊤ :=
  (((isCompact_G h0 h1).1.image (continuous_add_const q)).measure_lt_top).ne

/-- **Corollary 12.4.3**, for every translate `G_θ + q` (no finite-area hypothesis): for
`0 < θ ≤ π/2`, `G_θ + q` is regularly closed and every closed subset of `G_θ + q` of the same
area equals `G_θ + q`. -/
theorem corollary_12_4_3_translate (h0 : 0 < θ) (h1 : θ ≤ π / 2) (q : ℝ²) :
    closure (interior ((· + q) '' G θ)) = (· + q) '' G θ ∧
      ∀ C : Set ℝ², IsClosed C → C ⊆ (· + q) '' G θ →
        volume C = volume ((· + q) '' G θ) → C = (· + q) '' G θ := by
  refine ⟨?_, fun C hC hCZ hv =>
    cor1243 (cor1243Reg_of acuteParameters) h0 h1 q (volume_G_translate_ne_top h0 h1 q) hC hCZ hv⟩
  set e := Homeomorph.addRight q
  have he : ⇑e = (· + q) := rfl
  rw [← he, ← e.image_interior, ← e.image_closure, cor1243Reg_of acuteParameters θ h0 h1]

/-- **Corollary 12.4.3** (Recovery of the sofa), as printed: for `0 < θ ≤ π/2`, `G_θ` is
regularly closed, and every closed subset of `G_θ` of the same area equals `G_θ`. -/
theorem corollary_12_4_3 (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    closure (interior (G θ)) = G θ ∧
      ∀ C : Set ℝ², IsClosed C → C ⊆ G θ → volume C = volume (G θ) → C = G θ := by
  have h := corollary_12_4_3_translate h0 h1 0
  simp only [add_zero, Set.image_id'] at h
  exact h

end AngledSofa.Paper
