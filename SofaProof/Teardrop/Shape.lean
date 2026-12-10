import SofaProof.Teardrop.AreaVolume

/-!
# Shape invariants of the teardrop

Facts about the teardrop meant for distinguishing it from other sofas (for instance the
pattern-I sofa at `θc`) by invariants preserved by rigid motions:

* it is a compact convex set (`convex_teardrop` in `TestsObtuse`, `isCompact_teardrop`);
* it lies in the strip `|y| ≤ 1/2` and touches both of its lines (`mem_strip`, `q_mem_teardrop`),
  so its width in the vertical direction is exactly `1`;
* every horizontal slice at height `|y| < 1/2` is a segment of length at least
  `ℓ = s ρA(0) > 0` (`slice_eq`, `slice_length_ge`), where `ℓ` is the length of the two
  horizontal edges (Lemma 14.2.3);
* both horizontal edges `[q(0), A(γ)]` and `[q(γ), C(0)]` lie in the teardrop and have length
  `ℓ` (`upper_edge_subset`, `lower_edge_subset`);
* its area is `Tarea θ > 0` (`tearArea`, `Tarea_pos`).
-/

noncomputable section

namespace AngledSofa.Teardrop

open Real Set MeasureTheory

set_option linter.unusedSectionVars false

/-- The common length `ℓ = s ρA(0)` of the two horizontal edges (Lemma 14.2.3). -/
def edgeLength (θ : ℝ) : ℝ := sin θ * ρA θ 0

namespace Angle

variable {θ : ℝ} (h : Angle θ)
include h

theorem edgeLength_pos : 0 < edgeLength θ := h.edge_length.2.2

/-- **Every slice is long**: for `|y| < 1/2`, `xR(y) - xL(y) ≥ ℓ`.  This comes from the margin
`ℓ |q'_y|` in the supporting half-plane at the inner corner. -/
theorem slice_length_ge {y : ℝ} (hy : y ∈ Ioo (-1 / 2) (1 / 2)) :
    xL θ y + edgeLength θ ≤ xR θ y := by
  obtain ⟨ht, hq⟩ := h.uq_spec ⟨hy.1.le, hy.2.le⟩
  have hQ := neg_pos.2 (h.Qy_neg ht)
  unfold edgeLength
  by_cases h0 : 0 ≤ y
  · obtain ⟨hu, hA⟩ := h.uA_spec ⟨h0, hy.2.le⟩
    have := h.NQ_A_ge ht hu
    unfold NQ at this
    rw [hA, hq, sub_self, mul_zero, zero_sub] at this
    rw [xR, if_pos h0, xL]
    nlinarith
  · obtain ⟨hu, hC⟩ := h.uC_spec ⟨hy.1.le, (not_le.1 h0).le⟩
    have := h.NQ_C_ge ht hu
    unfold NQ at this
    rw [hC, hq, sub_self, mul_zero, zero_sub] at this
    rw [xR, if_neg h0, xL]
    nlinarith

/-- **The slices are nondegenerate segments**: for `|y| < 1/2` the teardrop meets the
horizontal line at height `y` in a segment `[a, b]` with `b - a ≥ ℓ > 0`. -/
theorem slice_segment {y : ℝ} (hy : y ∈ Ioo (-1 / 2) (1 / 2)) :
    ∃ a b, a + edgeLength θ ≤ b ∧ {x | !₂[x, y] ∈ teardrop θ} = Icc a b :=
  ⟨_, _, h.slice_length_ge hy, h.slice_eq hy⟩

/-- The teardrop lies in the strip `|y| ≤ 1/2` and meets both of its boundary lines. -/
theorem vertical_extent :
    (∀ z ∈ teardrop θ, -1 / 2 ≤ z 1 ∧ z 1 ≤ 1 / 2) ∧
      q θ 0 ∈ teardrop θ ∧ q θ 0 1 = 1 / 2 ∧ q θ (π - θ) ∈ teardrop θ ∧
      q θ (π - θ) 1 = -1 / 2 := by
  refine ⟨fun z hz => ?_, ?_, ?_, ?_, ?_⟩
  · have : z = !₂[z 0, z 1] := by ext i; fin_cases i <;> simp
    rw [this] at hz
    exact h.mem_strip hz
  · rw [q_eq]; exact h.q_mem_teardrop h.zero_mem_Icc
  · simp [q_eq, qy_zero]
  · rw [q_eq]; exact h.q_mem_teardrop h.gamma_mem_Icc
  · simp [q_eq, h.qy_end]

/-- The upper edge `[q(0), A(γ)]` is a horizontal segment of length `ℓ` in the teardrop. -/
theorem upper_edge_subset :
    segment ℝ (q θ 0) (A θ (π - θ)) ⊆ teardrop θ ∧
      A θ (π - θ) - q θ 0 = !₂[edgeLength θ, 0] := by
  refine ⟨(convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (Or.inr ⟨0, h.zero_mem_Icc, rfl⟩))
    (subset_convexHull ℝ _ (Or.inl (Or.inl ⟨π - θ, h.gamma_mem_Icc, rfl⟩))), ?_⟩
  rw [A_eq, q_eq, h.Ax_end, h.Ay_end, qx_zero, qy_zero, edgeLength]
  ext i; fin_cases i <;> simp

/-- The lower edge `[q(γ), C(0)]` is a horizontal segment of length `ℓ` in the teardrop. -/
theorem lower_edge_subset :
    segment ℝ (q θ (π - θ)) (C θ 0) ⊆ teardrop θ ∧
      C θ 0 - q θ (π - θ) = !₂[edgeLength θ, 0] := by
  refine ⟨(convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (Or.inr ⟨π - θ, h.gamma_mem_Icc, rfl⟩))
    (subset_convexHull ℝ _ (Or.inl (Or.inr ⟨0, h.zero_mem_Icc, rfl⟩))), ?_⟩
  rw [C_eq, q_eq, h.Cx_zero, h.Cy_zero, h.qx_end, h.qy_end, edgeLength]
  ext i; fin_cases i <;> simp

/-- The area `Tarea θ` is positive. -/
theorem Tarea_pos : 0 < Tarea θ := by
  rw [h.Tarea_eq_integral, h.edge_length.1]
  have : 0 < ∫ t in (0 : ℝ)..(π - θ), ρA θ t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_ρA θ).intervalIntegrable _ _) (fun t ht => h.ρA_pos ht.1.le ht.2.le)
      h.gamma_pos
  have := h.edge_length.2.2
  linarith

end Angle

end AngledSofa.Teardrop
