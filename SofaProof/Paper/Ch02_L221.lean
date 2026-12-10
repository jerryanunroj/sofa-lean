import Sofa.SigmaLimit

/-!
# Lemma 2.2.1 (Limits of vertices), as printed

**Lemma 2.2.1** (Limits of vertices). If `K_i → K`, `ψ_i → φ` and `p_i ∈ e_{K_i}(ψ_i)`, every
limit point of `p_i` lies in `e_K(φ)`. In particular the contacts converge whenever this face
is a point.

For a fixed convex body `K`, as `ψ ↓ φ`, both `v^±_K(ψ)` tend to `v^+_K(φ)`, and so does
`ℓ_K(φ) ∩ ℓ_K(ψ)`. As `ψ ↑ φ`, all three tend to `v^-_K(φ)`. In particular `v^+_K` is
right-continuous and `v^-_K` is left-continuous.

Here `K_i → K` is convergence in Hausdorff distance, sequences are replaced by an arbitrary
filter `l` and "limit point" by `MapClusterPt`. The face is `Sofa.edge K φ`, the vertices are
`Sofa.vtxP`, `Sofa.vtxM`, and `ℓ_K(φ) ∩ ℓ_K(ψ)` is `Sofa.vtx2 K φ ψ` (`lem221_vtx2_mem_supportLines`
shows that it lies on both lines). The statements hold for all compact nonempty sets, not
only for convex bodies.

## Proof

The first claim follows by passing to the limit in `p_i ∈ K_i` and `p_i · u_{ψ_i} = h_{K_i}(ψ_i)`,
using (C1) (`Sofa.abs_supportFn_sub_le_hausdorffDist`). For the "in particular", the `p_i` lie
eventually in a fixed closed ball, so a unique cluster point is a limit. The one-sided limits
for a fixed body are sofa-formal's `Sofa.tendsto_vtxP_right`, `tendsto_vtxM_right`,
`tendsto_vtx2_right` and their left versions (Baek's Theorem 2.1.3), which follow the printed
squeeze argument.

## Main statements

* `lem221_mem_edge`: every cluster point of `p_i` lies in `e_K(φ)`.
* `lem221_tendsto`: if `e_K(φ)` is a point `{z}`, then `p_i → z`.
* `lem221_right`, `lem221_left`: the one-sided limits for a fixed body.
* `lem221_continuity`: `v^+_K` is right-continuous and `v^-_K` left-continuous.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology Metric Sofa
open scoped RealInnerProductSpace EuclideanGeometry

/-- In a Hausdorff space, a cluster point of a convergent map is its limit. -/
theorem lem221_eq_of_mapClusterPt {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {f : α → β} {x c : β} (hx : MapClusterPt x l f) (hf : Tendsto f l (𝓝 c)) :
    x = c := by
  by_contra h
  have hd : Disjoint (𝓝 x) (map f l) := (disjoint_nhds_nhds.2 h).mono_right hf
  exact hx.neBot.ne (disjoint_iff.1 hd)

/-- The points `p_i ∈ K_i` are eventually in a fixed ball around `K`. -/
theorem lem221_eventually_norm_le {ι : Type*} {l : Filter ι} {Ks : ι → Set ℝ²}
    {K : Set ℝ²} (hKs : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty) (hK : IsCompact K)
    (hne : K.Nonempty) (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) l (𝓝 0))
    {R : ℝ} (hR : ∀ q ∈ K, ‖q‖ ≤ R) {p : ι → ℝ²} (hp : ∀ i, p i ∈ Ks i) :
    ∀ᶠ i in l, ‖p i‖ ≤ R + 1 := by
  filter_upwards [(tendsto_order.1 hlim).2 1 one_pos] with i hi
  obtain ⟨q, hqK, hpq⟩ := hK.exists_infDist_eq_dist hne (p i)
  have hd : dist (p i) q ≤ hausdorffDist (Ks i) K := by
    rw [← hpq]
    exact infDist_le_hausdorffDist_of_mem (hp i)
      (hausdorffEDist_ne_top_of_isCompact (hKs i) hK (hKsne i) hne)
  have := hR q hqK
  calc ‖p i‖ ≤ ‖p i - q‖ + ‖q‖ := norm_le_norm_sub_add _ _
    _ ≤ R + 1 := by rw [← dist_eq_norm]; linarith

/-- **Lemma 2.2.1**, first claim: if `K_i → K` in Hausdorff distance, `ψ_i → φ` and
`p_i ∈ e_{K_i}(ψ_i)`, every limit (cluster) point of `p_i` lies in `e_K(φ)`. -/
theorem lem221_mem_edge {ι : Type*} {l : Filter ι} {Ks : ι → Set ℝ²} {K : Set ℝ²}
    (hKs : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty) (hK : IsCompact K)
    (hne : K.Nonempty) (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) l (𝓝 0))
    {ψ : ι → ℝ} {φ : ℝ} (hψ : Tendsto ψ l (𝓝 φ)) {p : ι → ℝ²}
    (hp : ∀ i, p i ∈ edge (Ks i) (ψ i)) {q : ℝ²} (hq : MapClusterPt q l p) :
    q ∈ edge K φ := by
  -- `q ∈ K`
  have hinf : Tendsto (fun i => infDist (p i) K) l (𝓝 0) := by
    refine squeeze_zero (fun _ => infDist_nonneg) (fun i => ?_) hlim
    exact infDist_le_hausdorffDist_of_mem (edge_subset _ _ (hp i))
      (hausdorffEDist_ne_top_of_isCompact (hKs i) hK (hKsne i) hne)
  have hqK : q ∈ K := by
    have hc := hq.continuousAt_comp (continuous_infDist_pt K).continuousAt
    have h0 : infDist q K = 0 := lem221_eq_of_mapClusterPt hc hinf
    exact (hK.isClosed.mem_iff_infDist_zero hne).2 h0
  -- `q · u_φ = h_K(φ)`
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hbdd := lem221_eventually_norm_le hKs hKsne hK hne hlim hR
    (fun i => edge_subset _ _ (hp i))
  have hcont := continuous_supportFn hK hne
  have hsupp : Tendsto (fun i => supportFn (Ks i) (ψ i)) l (𝓝 (supportFn K φ)) := by
    have h1 : Tendsto (fun i => supportFn K (ψ i)) l (𝓝 (supportFn K φ)) :=
      (hcont.tendsto φ).comp hψ
    have h2 : Tendsto (fun i => supportFn (Ks i) (ψ i) - supportFn K (ψ i)) l (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) hlim
      rw [Real.norm_eq_abs]
      exact abs_supportFn_sub_le_hausdorffDist (hKs i) hK (hKsne i) hne _
    simpa using h2.add h1
  have hu : Tendsto (fun i => u (ψ i)) l (𝓝 (u φ)) := (continuous_u.tendsto φ).comp hψ
  have hinner : Tendsto (fun i => ⟪p i, u φ⟫) l (𝓝 (supportFn K φ)) := by
    have hdiff : Tendsto (fun i => ⟪p i, u φ - u (ψ i)⟫) l (𝓝 0) := by
      have hz : Tendsto (fun i => (R + 1) * ‖u φ - u (ψ i)‖) l (𝓝 0) := by
        have : Tendsto (fun i => u φ - u (ψ i)) l (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := u φ)).sub hu
        simpa using this.norm.const_mul (R + 1)
      refine squeeze_zero_norm' ?_ hz
      filter_upwards [hbdd] with i hi
      rw [Real.norm_eq_abs]
      calc |⟪p i, u φ - u (ψ i)⟫| ≤ ‖p i‖ * ‖u φ - u (ψ i)‖ := abs_real_inner_le_norm _ _
        _ ≤ (R + 1) * ‖u φ - u (ψ i)‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)
    have heq : ∀ i, ⟪p i, u φ⟫ = ⟪p i, u φ - u (ψ i)⟫ + supportFn (Ks i) (ψ i) := by
      intro i
      have h2 : ⟪p i, u (ψ i)⟫ = supportFn (Ks i) (ψ i) := (hp i).2
      rw [inner_sub_right, h2]
      ring
    simp_rw [heq]
    simpa using hdiff.add hsupp
  have hc := hq.continuousAt_comp (continuous_inner_u φ).continuousAt
  have hqu : ⟪q, u φ⟫ = supportFn K φ := lem221_eq_of_mapClusterPt hc hinner
  exact ⟨hqK, hqu⟩

/-- **Lemma 2.2.1**, "in particular": the contacts converge whenever the limiting face is a
point. -/
theorem lem221_tendsto {ι : Type*} {l : Filter ι} {Ks : ι → Set ℝ²} {K : Set ℝ²}
    (hKs : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty) (hK : IsCompact K)
    (hne : K.Nonempty) (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) l (𝓝 0))
    {ψ : ι → ℝ} {φ : ℝ} (hψ : Tendsto ψ l (𝓝 φ)) {p : ι → ℝ²}
    (hp : ∀ i, p i ∈ edge (Ks i) (ψ i)) {z : ℝ²} (hpt : edge K φ = {z}) :
    Tendsto p l (𝓝 z) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hbdd := lem221_eventually_norm_le hKs hKsne hK hne hlim hR
    (fun i => edge_subset _ _ (hp i))
  refine (isCompact_closedBall (0 : ℝ²) (R + 1)).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hbdd] with i hi
    rwa [mem_closedBall, dist_zero_right]
  · intro x _ hx
    have := lem221_mem_edge hKs hKsne hK hne hlim hψ hp hx
    rwa [hpt, mem_singleton_iff] at this

/-- `ℓ_K(φ) ∩ ℓ_K(ψ)`: the point `vtx2 K φ ψ` lies on both supporting lines when
`sin (ψ − φ) ≠ 0`. -/
theorem lem221_vtx2_mem_supportLines (K : Set ℝ²) {φ ψ : ℝ} (h : sin (ψ - φ) ≠ 0) :
    vtx2 K φ ψ ∈ supportLine K φ ∩ supportLine K ψ :=
  ⟨inner_vtx2_u_left K φ ψ, inner_vtx2_u_right K h⟩

/-- **Lemma 2.2.1**, the right limits: as `ψ ↓ φ`, `v^+_K(ψ)`, `v^-_K(ψ)` and
`ℓ_K(φ) ∩ ℓ_K(ψ)` tend to `v^+_K(φ)`. -/
theorem lem221_right {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) (φ : ℝ) :
    Tendsto (vtxP K) (𝓝[>] φ) (𝓝 (vtxP K φ)) ∧ Tendsto (vtxM K) (𝓝[>] φ) (𝓝 (vtxP K φ)) ∧
      Tendsto (vtx2 K φ) (𝓝[>] φ) (𝓝 (vtxP K φ)) :=
  ⟨tendsto_vtxP_right hK hne φ, tendsto_vtxM_right hK hne φ, tendsto_vtx2_right hK hne φ⟩

/-- **Lemma 2.2.1**, the left limits: as `ψ ↑ φ`, `v^+_K(ψ)`, `v^-_K(ψ)` and
`ℓ_K(ψ) ∩ ℓ_K(φ)` tend to `v^-_K(φ)`. -/
theorem lem221_left {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) (φ : ℝ) :
    Tendsto (vtxP K) (𝓝[<] φ) (𝓝 (vtxM K φ)) ∧ Tendsto (vtxM K) (𝓝[<] φ) (𝓝 (vtxM K φ)) ∧
      Tendsto (fun ψ => vtx2 K ψ φ) (𝓝[<] φ) (𝓝 (vtxM K φ)) :=
  ⟨tendsto_vtxP_left hK hne φ, tendsto_vtxM_left hK hne φ, tendsto_vtx2_left hK hne φ⟩

/-- **Lemma 2.2.1**: `v^+_K` is right-continuous and `v^-_K` is left-continuous. -/
theorem lem221_continuity {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) (φ : ℝ) :
    ContinuousWithinAt (vtxP K) (Ici φ) φ ∧ ContinuousWithinAt (vtxM K) (Iic φ) φ :=
  ⟨continuousWithinAt_vtxP hK hne φ, continuousWithinAt_vtxM hK hne φ⟩

end AngledSofa.Paper
