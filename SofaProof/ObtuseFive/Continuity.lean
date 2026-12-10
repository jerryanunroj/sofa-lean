import Mathlib

/-!
# Continuity of a uniquely determined root

The branch of Theorem 13.6.3 is continuous because the root is unique and the roots stay in a
compact set: no implicit function theorem is needed. If `f θ` is the unique solution of
`R θ ·` for `θ ∈ S`, all values `f θ` lie in a compact set `K`, and the solution relation is
closed over `S` (a limit of solutions at angles of `S` tending to `θ ∈ S` is a solution at
`θ`), then `f` is continuous on `S`.
-/

open Filter Topology Set

namespace AngledSofa

namespace ObtuseFive

/-- A function into a compact set whose only cluster point at each `θ ∈ S` is `f θ` is
continuous on `S`. -/
theorem continuousOn_of_unique_mapClusterPt {E : Type*} [TopologicalSpace E] {S : Set ℝ}
    {K : Set E} (hK : IsCompact K) {f : ℝ → E} (hfK : ∀ θ ∈ S, f θ ∈ K)
    (h : ∀ θ ∈ S, ∀ c ∈ K, MapClusterPt c (𝓝[S] θ) f → c = f θ) : ContinuousOn f S :=
  fun θ hθ => hK.tendsto_nhds_of_unique_mapClusterPt (eventually_nhdsWithin_of_forall hfK)
    (h θ hθ)

/-- **Continuity of a unique root.** Let `f θ` be the unique solution of `R θ ·` for
`θ ∈ S`, with all solutions in the compact set `K`, and let the solution set be closed over
`S`. Then `f` is continuous on `S`. -/
theorem continuousOn_of_unique_root {E : Type*} [TopologicalSpace E] {S : Set ℝ} {K : Set E}
    (hK : IsCompact K) {R : ℝ → E → Prop} {f : ℝ → E} (hf : ∀ θ ∈ S, R θ (f θ))
    (huniq : ∀ θ ∈ S, ∀ c, R θ c → c = f θ) (hRK : ∀ θ ∈ S, ∀ c, R θ c → c ∈ K)
    (hclosed : ∀ θ ∈ S, ∀ c, (θ, c) ∈ closure {p : ℝ × E | p.1 ∈ S ∧ R p.1 p.2} → R θ c) :
    ContinuousOn f S := by
  refine continuousOn_of_unique_mapClusterPt hK (fun θ hθ => hRK θ hθ _ (hf θ hθ)) ?_
  intro θ hθ c _ hc
  refine huniq θ hθ c (hclosed θ hθ c ?_)
  have hb : (𝓝 (θ, c)).HasBasis (fun i : Set ℝ × Set E => i.1 ∈ 𝓝 θ ∧ i.2 ∈ 𝓝 c)
      (fun i => i.1 ×ˢ i.2) := by
    rw [nhds_prod_eq]; exact (𝓝 θ).basis_sets.prod (𝓝 c).basis_sets
  rw [mem_closure_iff_nhds_basis' hb]
  rintro ⟨U, V⟩ ⟨hU, hV⟩
  have hfr := (mapClusterPt_iff_frequently.1 hc) V hV
  have h1 : ∀ᶠ x in 𝓝[S] θ, x ∈ U := mem_nhdsWithin_of_mem_nhds hU
  have h2 : ∀ᶠ x in 𝓝[S] θ, x ∈ S := self_mem_nhdsWithin
  have hev : ∀ᶠ x in 𝓝[S] θ, x ∈ U ∧ x ∈ S := h1.and h2
  obtain ⟨x, hxV, hxU, hxS⟩ := (hfr.and_eventually hev).exists
  exact ⟨(x, f x), ⟨hxU, hxV⟩, hxS, hf x hxS⟩

end ObtuseFive

end AngledSofa
