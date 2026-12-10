import SofaProof.Obtuse.PatternI.S1911Lem1911

/-!
# Lemma 19.1.1 (Contact points), as printed

"Let `K` be a tight regular cap. Then `c_α(t) ∉ N(K)` for `0 ≤ t < θ` and `c_β(t) ∉ N(K)` for
`0 < t ≤ θ`; in particular `V_L, V_R ∉ N(K)`. Every point `p ∈ ∂K` with `0 < p₂ < 1` is a
contact point, and so is every endpoint of the floor edge."

The contact points of a cap are `c^±_α(t) = v^±_K(α(t))` and `c^±_β(t) = v^±_K(β(t))`,
`t ∈ [0, θ]` (Section 3.1; here `v^±_K = vtxP K`, `vtxM K` of sofa-formal). For a regular cap
the faces with normal `α(t)`, `t < θ`, and `β(t)`, `t > 0`, are single points, so
`c_α(t) = a(t) u_α + a'(t) v_α` of Section 19.1 is `c^+_α(t) = c^-_α(t)`; we state the
conclusion for both endpoints. The floor edge is `[V_L, V_R]` (`VL K`, `VR K`).

The repository's `Lem1911` (`lem1911_of_lt_pi`) has `V_R, V_L ∉ N(K)` and "boundary points with
`0 < p₂ < 1` are not in `N(K)`". Here `lemma_19_1_1` adds the statements on `c_α`, `c_β`, the
contact-point property of the boundary points and of the floor endpoints. It holds for every
`π/2 < θ < π` (the chapter uses `π/2 < θ ≤ θc`).

## Main statements

* `IsContactPtI θ K p`: `p` is one of `c^±_α(t)`, `c^±_β(t)` for some `t ∈ [0, θ]`.
* `lemma_19_1_1`: **Lemma 19.1.1**, all of it, for `π/2 < θ < π`.
* `lemma_19_1_1_c`: the same for `π/2 < θ ≤ θc`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19L1911

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
  C2076
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-- `p` is a **contact point** of `K`: `p = c^±_α(t) = v^±_K(α(t))` or
`p = c^±_β(t) = v^±_K(β(t))` for some `t ∈ [0, θ]` (Section 3.1). -/
def IsContactPtI (θ : ℝ) (K : Set ℝ²) (p : ℝ²) : Prop :=
  ∃ t ∈ Icc 0 θ, p = vtxP K (al θ t) ∨ p = vtxM K (al θ t) ∨ p = vtxP K (be t) ∨
    p = vtxM K (be t)

/-- On a regular cap the face with normal `ψ ∈ J ∖ {π/2}` is the point `v^+_K(ψ) = v^-_K(ψ)`. -/
theorem edge_eq_vtx (hR : IsRegularCapI θ K) {ψ : ℝ} (hψ : ψ ∈ Jθ θ \ {π / 2}) :
    edge K ψ = {vtxP K ψ} ∧ vtxM K ψ = vtxP K ψ := by
  have hKc := hR.isCap.isCompact
  have hne := hR.isCap.nonempty
  have h0 := edgeLength_eq_zero_of_ac hKc hne hR.ac hψ
  refine ⟨edge_eq_singleton hKc hne hR.isCap.convex h0, ?_⟩
  have := vtxP_sub_vtxM K ψ
  rw [h0, zero_smul, sub_eq_zero] at this
  exact this.symm

/-- `α(t) ∈ J ∖ {π/2}` for `0 ≤ t < θ`. -/
theorem al_mem_J_diff {t : ℝ} (ht : t ∈ Ico 0 θ) : al θ t ∈ Jθ θ \ {π / 2} :=
  ⟨al_mem_Jθ ⟨ht.1, ht.2.le⟩, by simp only [al, mem_singleton_iff]; linarith [ht.2]⟩

/-- `β(t) ∈ J ∖ {π/2}` for `0 < t ≤ θ`. -/
theorem be_mem_J_diff {t : ℝ} (ht : t ∈ Ioc 0 θ) : be t ∈ Jθ θ \ {π / 2} :=
  ⟨be_mem_Jθ ⟨ht.1.le, ht.2⟩, by simp only [be, mem_singleton_iff]; linarith [ht.1]⟩

/-- A point of a face with normal `ψ ∈ J ∖ {π/2}` of a regular cap is a contact point. -/
theorem isContactPtI_of_mem_edge (hR : IsRegularCapI θ K) {ψ : ℝ} (hψ : ψ ∈ Jθ θ \ {π / 2})
    {p : ℝ²} (hp : p ∈ edge K ψ) : IsContactPtI θ K p := by
  have hp' : p = vtxP K ψ := by
    have := (edge_eq_vtx hR hψ).1
    rw [this, mem_singleton_iff] at hp
    exact hp
  obtain ⟨⟨h1, h2⟩, -⟩ := hψ
  rcases le_total ψ (π / 2) with hle | hle
  · refine ⟨ψ - (π / 2 - θ), ⟨by linarith, by linarith⟩, Or.inl ?_⟩
    rw [hp']; congr 1; simp only [al]; ring
  · refine ⟨ψ - π / 2, ⟨by linarith, by linarith⟩, Or.inr (Or.inr (Or.inl ?_))⟩
    rw [hp']; congr 1; simp only [be]; ring

/-- **Lemma 19.1.1** (Contact points), as printed, for `π/2 < θ < π`. Let `K` be a tight
regular cap. Then `c^±_α(t) ∉ N(K)` for `0 ≤ t < θ` and `c^±_β(t) ∉ N(K)` for `0 < t ≤ θ`;
`V_L, V_R ∉ N(K)`; every `p ∈ ∂K` with `0 < p₂ < 1` is a contact point, and so are the two
endpoints `V_L`, `V_R` of the floor edge. -/
theorem lemma_19_1_1 (h1 : π / 2 < θ) (h2 : θ < π) (hT : IsTight θ K) (hR : IsRegularCapI θ K) :
    (∀ t ∈ Ico 0 θ, vtxP K (al θ t) ∉ nicheI θ K ∧ vtxM K (al θ t) ∉ nicheI θ K) ∧
    (∀ t ∈ Ioc 0 θ, vtxP K (be t) ∉ nicheI θ K ∧ vtxM K (be t) ∉ nicheI θ K) ∧
    VL K ∉ nicheI θ K ∧ VR K ∉ nicheI θ K ∧
    (∀ p ∈ frontier K, 0 < p 1 → p 1 < 1 → IsContactPtI θ K p) ∧
    IsContactPtI θ K (VL K) ∧ IsContactPtI θ K (VR K) := by
  have hθ : 0 < θ := by linarith [pi_pos]
  have hK := hR.isCap
  have hKc := hK.isCompact
  have hne := hK.nonempty
  obtain ⟨hVR, hVL, hint⟩ := lem1911_of_lt_pi h1 h2 K hT hR
  obtain ⟨-, hVRe, hVLe, -, -⟩ := lem2051 θ h1 h2 K hK hR.grounded
  have hα0 : al θ 0 ∈ Jθ θ \ {π / 2} := al_mem_J_diff ⟨le_rfl, hθ⟩
  have hβθ : be θ ∈ Jθ θ \ {π / 2} := be_mem_J_diff ⟨hθ, le_rfl⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_, hVL, hVR, fun p hp hp0 hp1 => ?_,
    isContactPtI_of_mem_edge hR hβθ hVLe, isContactPtI_of_mem_edge hR hα0 hVRe⟩
  · have hψ := al_mem_J_diff ht
    have hP := not_mem_nicheI_of_mem_edge hT hR hψ (vtxP_mem_edge hKc hne _)
    exact ⟨hP, by rw [(edge_eq_vtx hR hψ).2]; exact hP⟩
  · have hψ := be_mem_J_diff ht
    have hP := not_mem_nicheI_of_mem_edge hT hR hψ (vtxP_mem_edge hKc hne _)
    exact ⟨hP, by rw [(edge_eq_vtx hR hψ).2]; exact hP⟩
  · obtain ⟨ψ, hψ, hpe⟩ := exists_mem_edge_of_mem_frontier hK hθ.le hp hp0 hp1
    refine isContactPtI_of_mem_edge hR ⟨hψ, fun he => ?_⟩ hpe
    rw [mem_singleton_iff] at he
    have := hpe.2
    rw [he] at this
    change ⟪p, u (π / 2)⟫ = supportFn K (π / 2) at this
    rw [inner_u_pi_div_two, hK.supp_top] at this
    linarith

/-- **Lemma 19.1.1** for the chapter's range `π/2 < θ ≤ θc`. -/
theorem lemma_19_1_1_c (h1 : π / 2 < θ) (hc : θ ≤ θc) (hT : IsTight θ K)
    (hR : IsRegularCapI θ K) :
    (∀ t ∈ Ico 0 θ, vtxP K (al θ t) ∉ nicheI θ K ∧ vtxM K (al θ t) ∉ nicheI θ K) ∧
    (∀ t ∈ Ioc 0 θ, vtxP K (be t) ∉ nicheI θ K ∧ vtxM K (be t) ∉ nicheI θ K) ∧
    VL K ∉ nicheI θ K ∧ VR K ∉ nicheI θ K ∧
    (∀ p ∈ frontier K, 0 < p 1 → p 1 < 1 → IsContactPtI θ K p) ∧
    IsContactPtI θ K (VL K) ∧ IsContactPtI θ K (VR K) :=
  lemma_19_1_1 h1 (hc.trans_lt (θc_lt_θq.trans θq_lt_pi)) hT hR

end AngledSofa.Obtuse.PatternI.Ch19L1911
