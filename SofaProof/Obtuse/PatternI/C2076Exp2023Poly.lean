import SofaProof.Obtuse.PatternI.C2076Exp2023Node
import SofaProof.Acute.PolyCells

/-!
# Polygon caps on the obtuse mesh

For a polygon cap `K = P ∩ ⋂_{ψ ∈ Θ⋄_n} H_K(ψ)` with interior, the normals of `K` lie in the
finite set `A = α(Θ_n) ∪ β(Θ_n) ∪ {π/2, 3π/2}`, since `P` contributes the ceiling `π/2` and the
floor `3π/2`. Between consecutive elements of `A` the faces are points (the general gap lemmas
of `Sofa/GapArm.lean` and `Sofa/NicheBound.lean`). Consequences:

* `expLenN_al_Ioo_le`: the exposed length over an arc `α((x, y))`, `θ − π < x`, `y ≤ θ`, is at
  most the sum of the exposed lengths of the node sides `α(jδ)` in the arc. The other points of
  the arc have point faces, which lie in a finite set of vertices.
* `vtxM_first_lowest`, `vtxP_last_lowest`: the lower end of the first `α`-side and the upper
  end of the last `β`-side are lowest points of `K`, because of the gaps `(−π/2, α(δ))` and
  `(β(θ − δ), 3π/2)` ("by groundedness and the gap in the normals", proof of
  Theorem 20.2.3(b)).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²} {n : ℕ}

/-- The node `jθ/n`. -/
def node (θ : ℝ) (n j : ℕ) : ℝ := (j : ℝ) * θ / n

/-- The normal set `A = α(Θ_n) ∪ β(Θ_n) ∪ {π/2, 3π/2}` of a polygon cap. -/
def polyAO (θ : ℝ) (n : ℕ) : Finset ℝ :=
  (meshO θ n).image (al θ) ∪ (meshO θ n).image be ∪ {π / 2, 3 * π / 2}

theorem mem_meshO {t : ℝ} : t ∈ meshO θ n ↔ ∃ j : ℕ, 0 < j ∧ j < n ∧ node θ n j = t := by
  simp only [meshO, uniformAngles, Finset.mem_image, Finset.mem_Ioo, node]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, h⟩; exact ⟨j, h1, h2, h⟩
  · rintro ⟨j, h1, h2, h⟩; exact ⟨j, ⟨h1, h2⟩, h⟩

theorem node_mem {j : ℕ} (hj0 : 0 < j) (hjn : j < n) : node θ n j ∈ meshO θ n :=
  mem_meshO.2 ⟨j, hj0, hjn, rfl⟩

theorem node_eq (θ : ℝ) (n j : ℕ) : node θ n j = j * (θ / n) := by
  simp only [node]; ring

theorem inner_u_three_pi_div_two (p : ℝ²) : ⟪p, u (3 * π / 2)⟫ = -p 1 := by
  rw [inner_u_decomp]
  have h1 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have h2 : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  rw [h1, h2]; ring

theorem inner_u_neg_pi_div_two (p : ℝ²) : ⟪p, u (-(π / 2))⟫ = -p 1 := by
  rw [inner_u_decomp, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]; ring

/-- The polygon cap is the intersection of its supporting half-planes with normals in `A`. -/
theorem eq_iInter_polyAO (hK : IsPolyCapO θ n K) :
    K = ⋂ r ∈ polyAO θ n, hpLe r (supportFn K r) := by
  have hKc := hK.1.isCompact
  apply Subset.antisymm
  · exact subset_iInter₂ fun r _ => subset_hpLe_supportFn hKc r
  · intro p hp
    simp only [mem_iInter₂] at hp
    have htop : ⟪p, u (π / 2)⟫ ≤ 1 := by
      have := hp (π / 2) (by simp [polyAO]); rwa [hK.1.supp_top] at this
    have hbot : ⟪p, u (3 * π / 2)⟫ ≤ 0 := by
      have h := hp (3 * π / 2) (by simp [polyAO])
      refine h.trans ?_
      refine (supportFn_le_iff hKc hK.1.nonempty _ _).2 fun z hz => ?_
      rw [inner_u_three_pi_div_two]
      linarith [(hK.1.subset hz).1]
    rw [hK.2]
    refine ⟨⟨?_, ?_⟩, mem_iInter₂.2 fun ψ hψ => hp ψ ?_⟩
    · rw [inner_u_three_pi_div_two] at hbot; linarith
    · rwa [inner_u_pi_div_two] at htop
    · rcases hψ with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | hψ
      · simp only [polyAO, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
      · simp only [polyAO, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
      · rw [mem_singleton_iff] at hψ; subst hψ; simp [polyAO]

/-- Positive width from interior. -/
theorem width_pos_of_interior (hKc : IsCompact K) (hint : (interior K).Nonempty) (s : ℝ) :
    0 < supportFn K s + supportFn K (s + π) := by
  obtain ⟨c, hc⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hmem : ∀ w : ℝ², ‖w‖ = 1 → c + (r / 2) • w ∈ K := fun w hw =>
    interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith))
  have h1 := le_supportFn hKc (hmem (u s) (norm_u s)) s
  have h2 := le_supportFn hKc (hmem (u (s + π)) (norm_u _)) (s + π)
  rw [inner_add_left, real_inner_smul_left, inner_u_u] at h1 h2
  have hu : u (s + π) = -u s := by
    ext i; fin_cases i <;> simp [u, cos_add_pi, sin_add_pi]
  rw [hu, inner_neg_right] at h2
  linarith

/-- A convex compact set of positive area has interior. -/
theorem interior_nonempty_of_volume (hcv : Convex ℝ K) (hKc : IsCompact K) (hv : 0 < volume K) :
    (interior K).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hf := hcv.addHaar_frontier volume
  rw [frontier, h, diff_empty, hKc.isClosed.closure_eq] at hf
  exact hv.ne' hf

section Gaps

variable (hθ0 : 0 < θ) (hθπ : θ < π) (hn : 0 < n)
include hθ0 hθπ hn

theorem step_pos' : 0 < θ / n := div_pos hθ0 (by exact_mod_cast hn)

theorem polyAO_bounds {r : ℝ} (hr : r ∈ polyAO θ n) : π / 2 - θ < r ∧ r ≤ 3 * π / 2 := by
  have hpi := pi_pos
  simp only [polyAO, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton] at hr
  rcases hr with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | rfl | rfl
  · obtain ⟨j, hj0, hjn, rfl⟩ := mem_meshO.1 hs
    have : 0 < node θ n j := by
      rw [node_eq]; exact mul_pos (by exact_mod_cast hj0) (step_pos' hθ0 hθπ hn)
    have : node θ n j < θ := by
      rw [node, div_lt_iff₀ (by exact_mod_cast hn)]
      have : (j : ℝ) < n := by exact_mod_cast hjn
      nlinarith
    simp only [al]; constructor <;> linarith
  · obtain ⟨j, hj0, hjn, rfl⟩ := mem_meshO.1 hs
    have : 0 < node θ n j := by
      rw [node_eq]; exact mul_pos (by exact_mod_cast hj0) (step_pos' hθ0 hθπ hn)
    have : node θ n j < θ := by
      rw [node, div_lt_iff₀ (by exact_mod_cast hn)]
      have : (j : ℝ) < n := by exact_mod_cast hjn
      nlinarith
    simp only [be]; constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith

/-- A gap without elements of `A` is a gap without normals. -/
theorem gap_of {a b : ℝ} (ha : -(π / 2) ≤ a) (hb : b ≤ 3 * π / 2)
    (h : ∀ r ∈ polyAO θ n, r ∉ Ioo a b) : ∀ t ∈ Ioo a b, ∀ r ∈ polyAO θ n, u r ≠ u t := by
  intro t ht r hr hu
  have hb' := polyAO_bounds hθ0 hθπ hn hr
  have := SideLimit.eq_of_u_eq (r := r) (t := t) (by linarith [ht.2]) (by linarith [ht.1]) hu
  exact h r hr (this ▸ ht)

/-- The elements of `A` in terms of nodes. -/
theorem mem_polyAO {r : ℝ} (hr : r ∈ polyAO θ n) :
    (∃ j : ℕ, 0 < j ∧ j < n ∧ r = al θ (node θ n j)) ∨
      (∃ j : ℕ, 0 < j ∧ j < n ∧ r = be (node θ n j)) ∨ r = π / 2 ∨ r = 3 * π / 2 := by
  simp only [polyAO, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton] at hr
  rcases hr with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | h | h
  · obtain ⟨j, hj0, hjn, rfl⟩ := mem_meshO.1 hs; exact Or.inl ⟨j, hj0, hjn, rfl⟩
  · obtain ⟨j, hj0, hjn, rfl⟩ := mem_meshO.1 hs; exact Or.inr (Or.inl ⟨j, hj0, hjn, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem node_le_theta {j : ℕ} (hjn : j ≤ n) : node θ n j ≤ θ := by
  rw [node, div_le_iff₀ (by exact_mod_cast hn)]
  have : (j : ℝ) ≤ n := by exact_mod_cast hjn
  nlinarith

theorem node_nonneg (j : ℕ) : 0 ≤ node θ n j := by
  rw [node_eq]; exact mul_nonneg (Nat.cast_nonneg _) (step_pos' hθ0 hθπ hn).le

theorem node_lt_node {i j : ℕ} (h : i < j) : node θ n i < node θ n j := by
  rw [node_eq, node_eq]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (step_pos' hθ0 hθπ hn)

theorem not_mem_cell {i j : ℕ} : node θ n i ∉ Ioo (node θ n j) (node θ n (j + 1)) := by
  rintro ⟨h1, h2⟩
  rw [node_eq, node_eq] at h1 h2
  have hδ := step_pos' hθ0 hθπ hn
  have a1 : (j : ℝ) < i := lt_of_mul_lt_mul_right h1 hδ.le
  have a2 : (i : ℝ) < (j + 1 : ℕ) := lt_of_mul_lt_mul_right h2 hδ.le
  have b1 : j < i := by exact_mod_cast a1
  have b2 : i < j + 1 := by exact_mod_cast a2
  omega

/-- The `α`-cell `(α(jδ), α((j+1)δ))`, `1 ≤ j < n`, contains no element of `A`. -/
theorem gap_al_cell {j : ℕ} (hjn : j < n) :
    ∀ r ∈ polyAO θ n, r ∉ Ioo (al θ (node θ n j)) (al θ (node θ n (j + 1))) := by
  have hpi := pi_pos
  have hle := node_le_theta hθ0 hθπ hn (j := j + 1) hjn
  intro r hr hmem
  rcases mem_polyAO hθ0 hθπ hn hr with ⟨i, -, -, rfl⟩ | ⟨i, -, -, rfl⟩ | rfl | rfl
  · refine not_mem_cell hθ0 hθπ hn (i := i) (j := j) ⟨?_, ?_⟩
    · have := hmem.1; simp only [al] at this; linarith
    · have := hmem.2; simp only [al] at this; linarith
  · have h := hmem.2; have := node_nonneg hθ0 hθπ hn i; simp only [al, be] at h; linarith
  · have h := hmem.2; simp only [al] at h; linarith
  · have h := hmem.2; simp only [al] at h; linarith

/-- The first gap `(−π/2, α(δ))` contains no element of `A`. -/
theorem gap_al_first (hn2 : 1 < n) : ∀ r ∈ polyAO θ n, r ∉ Ioo (-(π / 2)) (al θ (node θ n 1)) := by
  have hpi := pi_pos
  intro r hr hmem
  rcases mem_polyAO hθ0 hθπ hn hr with ⟨i, hi, -, rfl⟩ | ⟨i, -, -, rfl⟩ | rfl | rfl
  · have : node θ n 1 ≤ node θ n i := by
      rcases Nat.lt_or_ge 1 i with h | h
      · exact (node_lt_node hθ0 hθπ hn h).le
      · have : i = 1 := by omega
        rw [this]
    have h := hmem.2; simp only [al] at h; linarith
  · have h := hmem.2; have := node_nonneg hθ0 hθπ hn i
    have := node_le_theta hθ0 hθπ hn (j := 1) hn2.le; simp only [al, be] at h; linarith
  · have h := hmem.2; have := node_le_theta hθ0 hθπ hn (j := 1) hn2.le
    simp only [al] at h; linarith
  · have h := hmem.2; have := node_le_theta hθ0 hθπ hn (j := 1) hn2.le
    simp only [al] at h; linarith

/-- The `β`-cell `(β(jδ), β((j+1)δ))`, `j + 1 < n`, contains no element of `A`. -/
theorem gap_be_cell {j : ℕ} (hjn : j + 1 < n) :
    ∀ r ∈ polyAO θ n, r ∉ Ioo (be (node θ n j)) (be (node θ n (j + 1))) := by
  have hpi := pi_pos
  have hle := node_le_theta hθ0 hθπ hn (j := j + 1) hjn.le
  intro r hr hmem
  rcases mem_polyAO hθ0 hθπ hn hr with ⟨i, -, hin, rfl⟩ | ⟨i, -, -, rfl⟩ | rfl | rfl
  · have h := hmem.1; have := node_le_theta hθ0 hθπ hn (j := i) hin.le
    have := node_nonneg hθ0 hθπ hn j; simp only [al, be] at h; linarith
  · refine not_mem_cell hθ0 hθπ hn (i := i) (j := j) ⟨?_, ?_⟩
    · have := hmem.1; simp only [be] at this; linarith
    · have := hmem.2; simp only [be] at this; linarith
  · have h := hmem.1; have := node_nonneg hθ0 hθπ hn j; simp only [be] at h; linarith
  · have h := hmem.2; simp only [be] at h; linarith

/-- The last gap `(β((n−1)δ), 3π/2)` contains no element of `A`. -/
theorem gap_be_last (hn2 : 1 < n) :
    ∀ r ∈ polyAO θ n, r ∉ Ioo (be (node θ n (n - 1))) (3 * π / 2) := by
  have hpi := pi_pos
  intro r hr hmem
  rcases mem_polyAO hθ0 hθπ hn hr with ⟨i, -, hin', rfl⟩ | ⟨i, -, hin, rfl⟩ | rfl | rfl
  · have h := hmem.1; have := node_le_theta hθ0 hθπ hn (j := i) (by omega)
    have := node_nonneg hθ0 hθπ hn (n - 1); simp only [al, be] at h; linarith
  · have : node θ n i ≤ node θ n (n - 1) := by
      rcases Nat.lt_or_ge i (n - 1) with h | h
      · exact (node_lt_node hθ0 hθπ hn h).le
      · have : i = n - 1 := by omega
        rw [this]
    have h := hmem.1; simp only [be] at h; linarith
  · have h := hmem.1; have := node_nonneg hθ0 hθπ hn (n - 1); simp only [be] at h; linarith
  · exact lt_irrefl _ hmem.2

end Gaps

/-! ## Vertices on gaps -/

section Vert

variable (hKc : IsCompact K) (hKne : K.Nonempty) (hconv : Convex ℝ K)
  {A : Finset ℝ} (hA : K = ⋂ r ∈ A, hpLe r (supportFn K r))
  (hwidth : ∀ s, 0 < supportFn K s + supportFn K (s + π))
include hKc hKne hconv hA hwidth

/-- Across a gap `(a, b)` without normals, `v⁻_K(b) = v⁺_K(a)`. -/
theorem vtxM_eq_vtxP_of_gap {a b : ℝ} (hab : a < b) (hgap : ∀ t ∈ Ioo a b, ∀ r ∈ A, u r ≠ u t) :
    vtxM K b = vtxP K a := by
  have hP := vtxP_const_on_Ico_gap hKc hKne hconv hA hwidth hgap
  have h1 := tendsto_vtxP_left hKc hKne b
  have h2 : Tendsto (vtxP K) (𝓝[<] b) (𝓝 (vtxP K a)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsLT hab] with s hs
    exact (hP s ⟨hs.1.le, hs.2⟩).symm
  exact tendsto_nhds_unique h1 h2

/-- On a gap the face is the point `v⁺_K(a)`. -/
theorem edge_subset_of_gap {a b : ℝ} (hgap : ∀ t ∈ Ioo a b, ∀ r ∈ A, u r ≠ u t) {t : ℝ}
    (ht : t ∈ Ioo a b) : edge K t ⊆ {vtxP K a} := by
  have h0 : edgeLength K t = 0 :=
    edgeLength_eq_zero_of_no_normal hKc hKne hconv hA (hgap t ht) (hwidth t)
  rw [Sofa.edge_eq_singleton hKc hKne h0,
    vtxP_const_on_Ico_gap hKc hKne hconv hA hwidth hgap t ⟨ht.1.le, ht.2⟩]

end Vert

section Poly

variable (hθ0 : 0 < θ) (hθπ : θ < π) (hn2 : 1 < n) (hK : IsPolyCapO θ n K)
  (hint : (interior K).Nonempty)
include hθ0 hθπ hn2 hK hint

/-- The lower end of the first `α`-side is a lowest point. -/
theorem vtxM_first_lowest :
    ⟪vtxM K (al θ (node θ n 1)), u (-(π / 2))⟫ = supportFn K (-(π / 2)) := by
  have hn : 0 < n := by omega
  have hpi := pi_pos
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have hlt : -(π / 2) < al θ (node θ n 1) := by
    have := node_nonneg hθ0 hθπ hn 1; simp only [al]; linarith
  have hb : al θ (node θ n 1) ≤ 3 * π / 2 := by
    have := node_le_theta hθ0 hθπ hn (j := 1) hn2.le
    simp only [al]; linarith
  rw [vtxM_eq_vtxP_of_gap hKc hne hK.1.convex (eq_iInter_polyAO hK)
    (width_pos_of_interior hKc hint) hlt
    (gap_of hθ0 hθπ hn le_rfl hb (gap_al_first hθ0 hθπ hn hn2))]
  exact inner_vtxP_u K _

/-- The upper end of the last `β`-side is a lowest point. -/
theorem vtxP_last_lowest :
    ⟪vtxP K (be (node θ n (n - 1))), u (3 * π / 2)⟫ = supportFn K (3 * π / 2) := by
  have hn : 0 < n := by omega
  have hpi := pi_pos
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have hlt : be (node θ n (n - 1)) < 3 * π / 2 := by
    have := node_le_theta hθ0 hθπ hn (j := n - 1) (by omega); simp only [be]; linarith
  have ha : -(π / 2) ≤ be (node θ n (n - 1)) := by
    have := node_nonneg hθ0 hθπ hn (n - 1)
    simp only [be]; linarith
  rw [← vtxM_eq_vtxP_of_gap hKc hne hK.1.convex (eq_iInter_polyAO hK)
    (width_pos_of_interior hKc hint) hlt
    (gap_of hθ0 hθπ hn ha le_rfl (gap_be_last hθ0 hθπ hn hn2))]
  exact inner_vtxM_u K _

/-- **The polygon exposed length over an arc is carried by the nodes.** -/
theorem expLenN_al_Ioo_le {x y : ℝ} (hx : θ - π < x) (hy : y ≤ θ) :
    expLenN θ n K (al θ '' Ioo x y) ≤
      ∑ j ∈ (Finset.Ioo 0 n).filter (fun j => node θ n j ∈ Ioo x y),
        expLenN θ n K {al θ (node θ n j)} := by
  classical
  have hn : 0 < n := by omega
  have hpi := pi_pos
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have hA := eq_iInter_polyAO hK
  have hw := width_pos_of_interior hKc hint
  set C := closure (nicheN θ n K)
  set J := (Finset.Ioo 0 n).filter (fun j => node θ n j ∈ Ioo x y)
  set F : Finset ℝ² := insert (vtxP K (-(π / 2)))
    ((Finset.range n).image fun j => vtxP K (al θ (node θ n j)))
  have hsub : normPre K (al θ '' Ioo x y) \ C ⊆
      (⋃ j ∈ J, (normPre K {al θ (node θ n j)} \ C)) ∪ (F : Set ℝ²) := by
    rintro p ⟨hp, hpC⟩
    simp only [normPre, mem_iUnion₂] at hp
    obtain ⟨ψ, ⟨s, hs, rfl⟩, hpe⟩ := hp
    by_cases hnode : ∃ j, 0 < j ∧ j < n ∧ node θ n j = s
    · obtain ⟨j, hj0, hjn, rfl⟩ := hnode
      left
      refine mem_iUnion₂.2 ⟨j, ?_, ?_, hpC⟩
      · simp only [J, Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨hj0, hjn⟩, hs⟩
      · rw [normPre_singleton]; exact hpe
    · right
      push Not at hnode
      have hδ := step_pos' hθ0 hθπ hn
      by_cases hs1 : s < node θ n 1
      · have hmem : al θ s ∈ Ioo (-(π / 2)) (al θ (node θ n 1)) := by
          constructor <;> simp only [al] <;> linarith [hs.1]
        have hb : al θ (node θ n 1) ≤ 3 * π / 2 := by
          have := node_le_theta hθ0 hθπ hn (j := 1) hn2.le
          simp only [al]; linarith
        have := edge_subset_of_gap hKc hne hK.1.convex hA hw
          (gap_of hθ0 hθπ hn le_rfl hb (gap_al_first hθ0 hθπ hn hn2)) hmem hpe
        rw [mem_singleton_iff] at this
        simp [F, this]
      · push Not at hs1
        set j := ⌊s / (θ / n)⌋₊ with hj
        have hs0 : 0 ≤ s / (θ / n) := by
          have := node_nonneg hθ0 hθπ hn 1; exact div_nonneg (by linarith) hδ.le
        have hjl : node θ n j ≤ s := by
          rw [node_eq, ← le_div_iff₀ hδ]; exact Nat.floor_le hs0
        have hju : s < node θ n (j + 1) := by
          rw [node_eq, ← div_lt_iff₀ hδ]; push_cast; exact Nat.lt_floor_add_one _
        have hj1 : 1 ≤ j := by
          by_contra h
          have : j = 0 := by omega
          rw [this, zero_add] at hju; linarith
        have hjn : j < n := by
          by_contra h
          have := node_le_theta hθ0 hθπ hn (j := n) le_rfl
          have h' : node θ n n ≤ node θ n j := by
            rcases Nat.lt_or_ge n j with h'' | h''
            · exact (node_lt_node hθ0 hθπ hn h'').le
            · have : j = n := by omega
              rw [this]
          have : node θ n n = θ := by
            simp only [node]; field_simp
          linarith [hs.2]
        have hne' : node θ n j ≠ s := hnode j (by omega) hjn
        have hmem : al θ s ∈ Ioo (al θ (node θ n j)) (al θ (node θ n (j + 1))) := by
          constructor <;> simp only [al]
          · linarith [lt_of_le_of_ne hjl hne']
          · linarith
        have ha : -(π / 2) ≤ al θ (node θ n j) := by
          have := node_nonneg hθ0 hθπ hn j; simp only [al]; linarith
        have hb : al θ (node θ n (j + 1)) ≤ 3 * π / 2 := by
          have := node_le_theta hθ0 hθπ hn (j := j + 1) hjn
          simp only [al]; linarith
        have := edge_subset_of_gap hKc hne hK.1.convex hA hw
          (gap_of hθ0 hθπ hn ha hb (gap_al_cell hθ0 hθπ hn hjn)) hmem hpe
        rw [mem_singleton_iff] at this
        simp only [F, Finset.coe_insert, Finset.coe_image, Finset.coe_range, mem_insert_iff,
          mem_image, mem_Iio]
        exact Or.inr ⟨j, hjn, this.symm⟩
  have := Measure.nullSingletonClass_hausdorff (X := ℝ²) (d := 1) one_pos
  calc expLenN θ n K (al θ '' Ioo x y)
      ≤ Measure.hausdorffMeasure 1 ((⋃ j ∈ J, (normPre K {al θ (node θ n j)} \ C)) ∪
          (F : Set ℝ²)) := measure_mono hsub
    _ ≤ Measure.hausdorffMeasure 1 (⋃ j ∈ J, (normPre K {al θ (node θ n j)} \ C)) +
          Measure.hausdorffMeasure 1 (F : Set ℝ²) := measure_union_le _ _
    _ ≤ ∑ j ∈ J, Measure.hausdorffMeasure 1 (normPre K {al θ (node θ n j)} \ C) + 0 := by
        gcongr
        · exact measure_biUnion_finset_le _ _
        · exact le_of_eq (F.finite_toSet.measure_zero _)
    _ = _ := by rw [add_zero]; rfl

/-- **The polygon exposed length over a `β`-arc is carried by the nodes.** -/
theorem expLenN_be_Ioo_le {x y : ℝ} (hx : 0 ≤ x) (hy : y < π) :
    expLenN θ n K (be '' Ioo x y) ≤
      ∑ j ∈ (Finset.Ioo 0 n).filter (fun j => node θ n j ∈ Ioo x y),
        expLenN θ n K {be (node θ n j)} := by
  classical
  have hn : 0 < n := by omega
  have hpi := pi_pos
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have hA := eq_iInter_polyAO hK
  have hw := width_pos_of_interior hKc hint
  set C := closure (nicheN θ n K)
  set J := (Finset.Ioo 0 n).filter (fun j => node θ n j ∈ Ioo x y)
  set F : Finset ℝ² := (Finset.range n).image fun j => vtxP K (be (node θ n j))
  have hsub : normPre K (be '' Ioo x y) \ C ⊆
      (⋃ j ∈ J, (normPre K {be (node θ n j)} \ C)) ∪ (F : Set ℝ²) := by
    rintro p ⟨hp, hpC⟩
    simp only [normPre, mem_iUnion₂] at hp
    obtain ⟨ψ, ⟨s, hs, rfl⟩, hpe⟩ := hp
    by_cases hnode : ∃ j, 0 < j ∧ j < n ∧ node θ n j = s
    · obtain ⟨j, hj0, hjn, rfl⟩ := hnode
      left
      refine mem_iUnion₂.2 ⟨j, ?_, ?_, hpC⟩
      · simp only [J, Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨hj0, hjn⟩, hs⟩
      · rw [normPre_singleton]; exact hpe
    · right
      push Not at hnode
      have hδ := step_pos' hθ0 hθπ hn
      set j := ⌊s / (θ / n)⌋₊ with hj
      have hs0 : 0 ≤ s / (θ / n) := div_nonneg (by linarith [hs.1]) hδ.le
      have hjl : node θ n j ≤ s := by
        rw [node_eq, ← le_div_iff₀ hδ]; exact Nat.floor_le hs0
      have hju : s < node θ n (j + 1) := by
        rw [node_eq, ← div_lt_iff₀ hδ]; push_cast; exact Nat.lt_floor_add_one _
      have hsj : ∀ i, i ≤ j → i < n → node θ n i < s := by
        intro i hij hin
        have hle : node θ n i ≤ s := by
          rcases eq_or_lt_of_le hij with h | h
          · rw [h]; exact hjl
          · exact ((node_lt_node hθ0 hθπ hn h).trans_le hjl).le
        rcases eq_or_lt_of_le hle with h | h
        · exfalso
          rcases Nat.eq_zero_or_pos i with h0 | h0
          · rw [h0] at h; simp only [node, Nat.cast_zero, zero_mul, zero_div] at h
            linarith [hs.1]
          · exact hnode i h0 hin h
        · exact h
      by_cases hlast : n - 1 ≤ j
      · have hmem : be s ∈ Ioo (be (node θ n (n - 1))) (3 * π / 2) := by
          constructor <;> simp only [be]
          · linarith [hsj (n - 1) hlast (by omega)]
          · linarith [hs.2]
        have ha : -(π / 2) ≤ be (node θ n (n - 1)) := by
          have := node_nonneg hθ0 hθπ hn (n - 1); simp only [be]; linarith
        have := edge_subset_of_gap hKc hne hK.1.convex hA hw
          (gap_of hθ0 hθπ hn ha le_rfl (gap_be_last hθ0 hθπ hn hn2)) hmem hpe
        rw [mem_singleton_iff] at this
        simp only [F, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
        exact ⟨n - 1, by omega, this.symm⟩
      · push Not at hlast
        have hmem : be s ∈ Ioo (be (node θ n j)) (be (node θ n (j + 1))) := by
          have := hsj j le_rfl (by omega)
          constructor <;> simp only [be] <;> linarith
        have ha : -(π / 2) ≤ be (node θ n j) := by
          have := node_nonneg hθ0 hθπ hn j; simp only [be]; linarith
        have hb : be (node θ n (j + 1)) ≤ 3 * π / 2 := by
          have := node_le_theta hθ0 hθπ hn (j := j + 1) (by omega)
          simp only [be]; linarith
        have := edge_subset_of_gap hKc hne hK.1.convex hA hw
          (gap_of hθ0 hθπ hn ha hb (gap_be_cell hθ0 hθπ hn (by omega))) hmem hpe
        rw [mem_singleton_iff] at this
        simp only [F, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
        exact ⟨j, by omega, this.symm⟩
  have := Measure.nullSingletonClass_hausdorff (X := ℝ²) (d := 1) one_pos
  calc expLenN θ n K (be '' Ioo x y)
      ≤ Measure.hausdorffMeasure 1 ((⋃ j ∈ J, (normPre K {be (node θ n j)} \ C)) ∪
          (F : Set ℝ²)) := measure_mono hsub
    _ ≤ Measure.hausdorffMeasure 1 (⋃ j ∈ J, (normPre K {be (node θ n j)} \ C)) +
          Measure.hausdorffMeasure 1 (F : Set ℝ²) := measure_union_le _ _
    _ ≤ ∑ j ∈ J, Measure.hausdorffMeasure 1 (normPre K {be (node θ n j)} \ C) + 0 := by
        gcongr
        · exact measure_biUnion_finset_le _ _
        · exact le_of_eq (F.finite_toSet.measure_zero _)
    _ = _ := by rw [add_zero]; rfl

end Poly

end AngledSofa.Obtuse.PatternI.C2076.E2023
