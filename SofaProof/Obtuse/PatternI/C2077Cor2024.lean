import SofaProof.Obtuse.PatternI.C2076Props

/-!
# Corollary 20.2.4 (atoms lie in the closed niche)

"Under the hypotheses of Theorem 20.2.3, every face of positive length with normal in `J ∖ {π/2}`
lies in `cl N(K)`. Proof. Any point of the face outside this closed set would give a subsegment of
positive exposed length, hence an atom of the exposed measure."

By Theorem 20.2.3(b) (`ExpLaw`, in interval form) the exposed measure of `α([a, b])` is at most
`∫_a^b ρ`; for `a = b` this is zero, so the exposed measure has no atom. A point `z` of a face
`e_K(ψ)` of positive length outside `cl N(K)` has a neighborhood disjoint from `cl N(K)`; it
contains a subsegment of the face of positive length, which is exposed. Hence `cor2024_of`.

## Main statements

* `C24.exists_subsegment`: a point of a face of positive length has a nondegenerate subsegment
  of the face in any ball around it.
* `cor2024_of`: **Corollary 20.2.4**, from Theorem 20.2.3.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace C24

variable {K : Set ℝ²}

/-- A point `z` of a face of positive length has, in every ball around it, a subsegment of the
face of positive length. -/
theorem exists_subsegment (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K) {ψ : ℝ}
    (hl : 0 < edgeLength K ψ) {z : ℝ²} (hz : z ∈ edge K ψ) {r : ℝ} (hr : 0 < r) :
    ∃ y₁ y₂ : ℝ², y₁ ≠ y₂ ∧ segment ℝ y₁ y₂ ⊆ edge K ψ ∩ Metric.ball z r := by
  rw [edge_eq_segment hK hne hcv] at hz ⊢
  set M := vtxM K ψ
  set P := vtxP K ψ
  have hMP : dist M P = edgeLength K ψ := by
    rw [dist_eq_norm, ← norm_neg, neg_sub, vtxP_sub_vtxM, norm_smul, norm_v, mul_one,
      Real.norm_eq_abs, abs_of_pos hl]
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨τ, hτ, rfl⟩ := hz
  set L := edgeLength K ψ
  set δ := r / (L + 1) with hδ
  have hδ0 : 0 < δ := div_pos hr (by linarith)
  have hδL : δ * L < r := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  set τ₁ := max 0 (τ - δ)
  set τ₂ := min 1 (τ + δ)
  have h1 : τ₁ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [hτ.2])⟩
  have h2 : τ₂ ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith [hτ.1]), min_le_left _ _⟩
  have h12 : τ₁ < τ₂ := by
    rcases lt_or_eq_of_le hτ.2 with h | h
    · exact (max_le (by linarith [hτ.1]) (by linarith)).trans_lt (lt_min h (by linarith))
    · have e2 : τ₂ = 1 := min_eq_left (by linarith)
      rw [e2]
      exact max_lt (by norm_num) (by linarith)
  have hd1 : |τ₁ - τ| ≤ δ := by
    rw [abs_le]; constructor
    · linarith [le_max_right 0 (τ - δ)]
    · linarith [max_le (show (0 : ℝ) ≤ τ + δ by linarith [hτ.1]) (show τ - δ ≤ τ + δ by linarith)]
  have hd2 : |τ₂ - τ| ≤ δ := by
    rw [abs_le]; constructor
    · linarith [le_min (show τ - δ ≤ 1 by linarith [hτ.2]) (show τ - δ ≤ τ + δ by linarith)]
    · linarith [min_le_right 1 (τ + δ)]
  set f := AffineMap.lineMap (k := ℝ) M P
  have hball : ∀ s, |s - τ| ≤ δ → f s ∈ Metric.ball (f τ) r := by
    intro s hs
    rw [Metric.mem_ball, dist_lineMap_lineMap, hMP, Real.dist_eq]
    calc |s - τ| * L ≤ δ * L := mul_le_mul_of_nonneg_right hs hl.le
      _ < r := hδL
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ segment ℝ M P := fun s hs => by
    rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩
  refine ⟨f τ₁, f τ₂, ?_, ?_⟩
  · intro h
    have hd : dist (f τ₁) (f τ₂) = |τ₁ - τ₂| * L := by
      rw [dist_lineMap_lineMap, hMP, Real.dist_eq]
    rw [h, dist_self] at hd
    have : |τ₁ - τ₂| * L ≠ 0 :=
      mul_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 h12.ne)) hl.ne'
    exact this hd.symm
  · exact subset_inter ((convex_segment M P).segment_subset (hseg _ h1) (hseg _ h2))
      ((convex_ball _ _).segment_subset (hball _ hd1) (hball _ hd2))

end C24

/-- **Corollary 20.2.4** (atoms lie in the closed niche), from Theorem 20.2.3: "Any point of the
face outside this closed set would give a subsegment of positive exposed length, hence an atom of
the exposed measure." -/
theorem cor2024_of (h2023 : Thm2023) : Cor2024 := by
  intro θ h0 h1 K hseq ψ hψ hl z hz
  obtain ⟨hK, -, -, hexp⟩ := h2023 θ h0 h1 K hseq
  by_contra hzN
  -- the exposed measure of the single normal `ψ` vanishes
  have hzero : expLen θ K {ψ} = 0 := by
    obtain ⟨hJ, hne⟩ := hψ
    rw [mem_singleton_iff] at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ρ, -, -, hρ, -⟩ := hexp.alpha
      obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = ψ - (π / 2 - θ) := ⟨_, rfl⟩
      have ht : al θ t₀ = ψ := by rw [ht₀, al]; ring
      have h := hρ t₀ t₀ (by linarith [hJ.1]) le_rfl (by linarith)
      rw [intervalIntegral.integral_same, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
      rw [Icc_self, image_singleton, ht] at h
      exact h
    · obtain ⟨ρ, -, -, hρ, -⟩ := hexp.beta
      obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = ψ - π / 2 := ⟨_, rfl⟩
      have ht : be t₀ = ψ := by rw [ht₀, be]; ring
      have h := hρ t₀ t₀ (by linarith) le_rfl (by linarith [hJ.2])
      rw [intervalIntegral.integral_same, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
      rw [Icc_self, image_singleton, ht] at h
      exact h
  -- a subsegment of the face near `z` avoids `cl N(K)`
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isClosed_closure (s := nicheI θ K)).isOpen_compl
    z hzN
  obtain ⟨y₁, y₂, hne, hsub⟩ :=
    C24.exists_subsegment hK.isCompact hK.nonempty hK.convex hl hz hr
  have hsub' : segment ℝ y₁ y₂ ⊆ normPre K {ψ} \ closure (nicheI θ K) := by
    intro x hx
    refine ⟨?_, hball (hsub hx).2⟩
    simp only [normPre, mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_left]
    exact (hsub hx).1
  have hle := measure_mono (μ := Measure.hausdorffMeasure 1) hsub'
  rw [← expLen, hzero, hausdorffMeasure_segment, nonpos_iff_eq_zero, edist_eq_zero] at hle
  exact hne hle

end AngledSofa.Obtuse.PatternI.C2076
