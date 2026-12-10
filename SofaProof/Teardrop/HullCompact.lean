import Mathlib

/-!
# The convex hull of a compact set in a finite-dimensional space is compact

By Carathéodory's theorem, every point of the convex hull of `s` is a convex combination of at
most `finrank + 1` points of `s`, so the hull is a finite union of continuous images of the
compact sets `stdSimplex ℝ (Fin k) × s ^ k`.  Mathlib only has the case of a finite set
(`Set.Finite.isCompact_convexHull`).
-/

open Set

namespace AngledSofa.Teardrop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex combinations of `k` points of `s`. -/
private def combos (s : Set E) (k : ℕ) : Set E :=
  (fun p : (Fin k → ℝ) × (Fin k → E) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin k) ×ˢ Set.univ.pi fun _ => s)

private theorem isCompact_combos {s : Set E} (hs : IsCompact s) (k : ℕ) :
    IsCompact (combos s k) := by
  refine ((isCompact_stdSimplex ℝ (Fin k)).prod (isCompact_univ_pi fun _ => hs)).image ?_
  fun_prop

private theorem combos_subset (s : Set E) (k : ℕ) : combos s k ⊆ convexHull ℝ s := by
  rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
  exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
    (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i)))

theorem convexHull_eq_iUnion_combos [FiniteDimensional ℝ E] (s : Set E) :
    convexHull ℝ s = ⋃ k : Fin (Module.finrank ℝ E + 2), combos s k := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun k => combos_subset s k)
  obtain ⟨ι, _, z, w, hzs, hai, hw0, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
    hai.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  let e := Fintype.equivFin ι
  refine mem_iUnion.2 ⟨⟨Fintype.card ι, by omega⟩, ?_⟩
  refine ⟨(w ∘ e.symm, z ∘ e.symm), ⟨⟨fun i => (hw0 _).le, ?_⟩, fun i _ => hzs ⟨_, rfl⟩⟩, ?_⟩
  · simpa [Function.comp] using (e.symm.sum_comp w).trans hw1
  · simpa [Function.comp] using (e.symm.sum_comp fun i => w i • z i).trans hx

/-- **The convex hull of a compact set in a finite-dimensional real normed space is
compact.** -/
theorem isCompact_convexHull [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rw [convexHull_eq_iUnion_combos]
  exact isCompact_iUnion fun k => isCompact_combos hs k

end AngledSofa.Teardrop
