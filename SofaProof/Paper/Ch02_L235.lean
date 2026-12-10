import SofaProof.Obtuse.PatternII.FullHeight

/-!
# Lemma 2.3.5 (Recovery from full area), as printed

**Lemma 2.3.5.** If `Z` is regularly closed, `X` is closed and `|Z ∖ X| = 0`, then `Z ⊆ X`. In
particular a closed subset of the same finite area as `Z` equals `Z`, and regularly closed sets
agreeing almost everywhere are equal.

The first two assertions are `Obtuse.subset_of_volume_sdiff_eq_zero` and
`Obtuse.eq_of_subset_of_volume_eq` (`Obtuse/PatternII/FullHeight.lean`). This file adds the
last one, `eq_of_ae_eq_of_closure_interior`, and collects the three in `lem235_full`. A set `Z`
is regularly closed when `closure (interior Z) = Z`; "agreeing almost everywhere" is
`Z =ᵐ[volume] X`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Set MeasureTheory
open scoped ENNReal

/-- **Lemma 2.3.5**, last assertion: regularly closed sets agreeing almost everywhere are
equal. -/
theorem eq_of_ae_eq_of_closure_interior {Z X : Set ℝ²} (hZ : closure (interior Z) = Z)
    (hX : closure (interior X) = X) (h : Z =ᵐ[volume] X) : Z = X := by
  rw [ae_eq_set] at h
  have hZc : IsClosed Z := hZ ▸ isClosed_closure
  have hXc : IsClosed X := hX ▸ isClosed_closure
  exact (subset_of_volume_sdiff_eq_zero hZ hXc h.1).antisymm
    (subset_of_volume_sdiff_eq_zero hX hZc h.2)

/-- **Lemma 2.3.5 (Recovery from full area)**, as printed: (1) if `Z` is regularly closed, `X`
is closed and `|Z ∖ X| = 0`, then `Z ⊆ X`; (2) a closed subset `X` of a regularly closed `Z`
of the same finite area equals `Z`; (3) regularly closed sets agreeing almost everywhere are
equal. -/
theorem lem235_full :
    (∀ Z X : Set ℝ², closure (interior Z) = Z → IsClosed X → volume (Z \ X) = 0 → Z ⊆ X) ∧
    (∀ Z X : Set ℝ², closure (interior Z) = Z → IsClosed X → X ⊆ Z → volume Z ≠ ∞ →
      volume X = volume Z → X = Z) ∧
    (∀ Z X : Set ℝ², closure (interior Z) = Z → closure (interior X) = X →
      Z =ᵐ[volume] X → Z = X) :=
  ⟨fun _ _ hZ hX h => subset_of_volume_sdiff_eq_zero hZ hX h,
    fun _ _ hZ hX hXZ hfin hv => eq_of_subset_of_volume_eq hZ hX hXZ hfin hv,
    fun _ _ hZ hX h => eq_of_ae_eq_of_closure_interior hZ hX h⟩

end AngledSofa.Obtuse
