import SofaProof.Obtuse.PatternI.C2063Side

/-!
# Lemma 20.4.1 (The closed niche), as printed

For every cap, `cl W(u) = {z : A_z(u) ≤ 0, B_z(u) ≤ 0}`, `cl N(K) = ⋃_{0≤u≤θ} cl W(u)`, and
`q([0, θ]) ⊂ cl N(K)`.

Here `W(u) = W_K(u)` is the open wedge `wedgeS θ K u`, `N(K) = nicheI θ K`,
`A_z(u) = z · u_α(u) − (a(u) − 1)` and `B_z(u) = z · u_β(u) − (b(u) − 1)` (`C2076.Aval`,
`C2076.Bval`), and `q = innerC θ K` is the inner corner. The proof needs only that `K` is
compact and nonempty, which every cap is. The angle range is that of Chapter 20,
`π/2 < θ < π` (only `θ < π`, so that `1 + cos θ > 0`, and `sin θ ≠ 0` are used).

The inclusion `cl N(K) ⊆ ⋃ cl W(u)` is `C2076.S2063.exists_active`; the inclusion
`{A ≤ 0, B ≤ 0} ⊆ cl W(u)` is `C2076.S2063.mem_closure_wedge`.

## Main results

* `closure_wedgeS_eq`, `closure_nicheI_eq`, `innerC_mem_closure_nicheI`, and
  `lem2041`: **Lemma 20.4.1**, all three statements.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch20L2041

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open AngledSofa.Obtuse.PatternI.C2076 AngledSofa.Obtuse.PatternI.C2076.S2063
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-- `cl W(u) = {z : A_z(u) ≤ 0, B_z(u) ≤ 0}` (Lemma 20.4.1). -/
theorem closure_wedgeS_eq (hθ0 : 0 < θ) (hθπ : θ < π) (t : ℝ) : closure (wedgeS θ K t) = {z | Aval θ K z t ≤ 0 ∧ Bval K z t ≤ 0} := by
  have hc : 0 < 1 + cos θ := one_add_cos_pos hθ0.le hθπ
  apply Subset.antisymm
  swap
  · rintro p ⟨ha, hb⟩
    exact mem_closure_wedge (K := K) hc ha hb
  have hcl : IsClosed {z : ℝ² | Aval θ K z t ≤ 0 ∧ Bval K z t ≤ 0} := by
    have ha : Continuous fun z : ℝ² => Aval θ K z t := by
      unfold Aval; exact (continuous_id.inner continuous_const).sub continuous_const
    have hb : Continuous fun z : ℝ² => Bval K z t := by
      unfold Bval; exact (continuous_id.inner continuous_const).sub continuous_const
    exact (isClosed_le ha continuous_const).inter (isClosed_le hb continuous_const)
  refine closure_minimal (fun z hz => ?_) hcl
  obtain ⟨h1, h2⟩ := mem_wedgeS_iff.1 hz
  exact ⟨h1.le, h2.le⟩

/-- `cl N(K) = ⋃_{0≤u≤θ} cl W(u)` (Lemma 20.4.1). -/
theorem closure_nicheI_eq (hθ0 : 0 < θ) (hθπ : θ < π) (hK : IsCompact K) (hne : K.Nonempty) :
    closure (nicheI θ K) = ⋃ t ∈ Icc 0 θ, closure (wedgeS θ K t) := by
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨w, hw, ha, hb⟩ := exists_active hK hne hp
    refine mem_iUnion₂.2 ⟨w, hw, ?_⟩
    rw [closure_wedgeS_eq (K := K) hθ0 hθπ]
    exact ⟨ha, hb⟩
  · refine iUnion₂_subset fun t ht => closure_mono ?_
    exact subset_iUnion₂ (s := fun t (_ : t ∈ Icc 0 θ) => wedgeS θ K t) t ht

/-- `q([0, θ]) ⊂ cl N(K)` (Lemma 20.4.1). -/
theorem innerC_mem_closure_nicheI (hθ0 : 0 < θ) (hθπ : θ < π) (hK : IsCompact K)
    (hne : K.Nonempty) {t : ℝ} (ht : t ∈ Icc 0 θ) : innerC θ K t ∈ closure (nicheI θ K) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have hc : 1 + cos θ ≠ 0 := (one_add_cos_pos hθ0.le hθπ).ne'
  rw [closure_nicheI_eq hθ0 hθπ hK hne]
  refine mem_iUnion₂.2 ⟨t, ht, ?_⟩
  rw [closure_wedgeS_eq (K := K) hθ0 hθπ]
  refine ⟨?_, ?_⟩
  · rw [aval_eq hs hc, sub_self, inner_zero_left]
  · rw [bval_eq hs hc, sub_self, inner_zero_left]

/-- **Lemma 20.4.1 (The closed niche).** For every cap `K` (indeed every nonempty compact
`K`) and `π/2 < θ < π`: `cl W(u) = {z : A_z(u) ≤ 0, B_z(u) ≤ 0}` for every `u`,
`cl N(K) = ⋃_{0≤u≤θ} cl W(u)`, and `q([0, θ]) ⊂ cl N(K)`. -/
theorem lem2041 (hθ : π / 2 < θ) (hθπ : θ < π) (hK : IsCompact K) (hne : K.Nonempty) :
    (∀ t : ℝ, closure (wedgeS θ K t) = {z | Aval θ K z t ≤ 0 ∧ Bval K z t ≤ 0}) ∧
    closure (nicheI θ K) = ⋃ t ∈ Icc 0 θ, closure (wedgeS θ K t) ∧
    innerC θ K '' Icc 0 θ ⊆ closure (nicheI θ K) := by
  have hθ0 : 0 < θ := by linarith [pi_pos]
  refine ⟨closure_wedgeS_eq (K := K) hθ0 hθπ, closure_nicheI_eq hθ0 hθπ hK hne, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact innerC_mem_closure_nicheI hθ0 hθπ hK hne ht

end AngledSofa.Obtuse.PatternI.Ch20L2041
