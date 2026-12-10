import SofaProof.Teardrop.Moves

/-!
# The horizontal slices of the teardrop

For `|y| < 1/2` the horizontal line at height `y` meets the teardrop in the segment
`[xL(y), xR(y)]`, where `xL(y)` is the point of the corner path `q` at height `y` and `xR(y)`
is the point of the arc `A` (for `y ≥ 0`) or `C` (for `y < 0`) at height `y`.

* `⊆`: the supporting half-plane at `q(t)` and the outer walls at `A(t)`, `C(t)`
  (`teardrop_subset_fits`), each at the parameter `t` with the right height.
* `⊇`: the slice contains the two boundary points, and the teardrop is convex.

The heights are strictly monotone along the three curves (`A_y' = ρA sin(θ + u) > 0`,
`C_y' = ρC sin u > 0`, `q_y' < 0`), so the matching parameters exist and are unique.
-/

noncomputable section

namespace AngledSofa.Teardrop

open Real Set

set_option linter.unusedSectionVars false

/-- The parameter on `A` at height `y`. -/
def uA (θ y : ℝ) : ℝ := Function.invFunOn (Ay θ) (Icc 0 (π - θ)) y
/-- The parameter on `C` at height `y`. -/
def uC (θ y : ℝ) : ℝ := Function.invFunOn (Cy θ) (Icc 0 (π - θ)) y
/-- The parameter on `q` at height `y`. -/
def uq (θ y : ℝ) : ℝ := Function.invFunOn (qy θ) (Icc 0 (π - θ)) y

/-- The right end of the slice at height `y`. -/
def xR (θ y : ℝ) : ℝ := if 0 ≤ y then Ax θ (uA θ y) else Cx θ (uC θ y)
/-- The left end of the slice at height `y`. -/
def xL (θ y : ℝ) : ℝ := qx θ (uq θ y)

/-- A convex set containing two points at the same height contains the segment between them. -/
theorem mem_of_horizontal {S : Set ℝ²} (hS : Convex ℝ S) {a b x y : ℝ}
    (ha : !₂[a, y] ∈ S) (hb : !₂[b, y] ∈ S) (hax : a ≤ x) (hxb : x ≤ b) : !₂[x, y] ∈ S := by
  rcases eq_or_lt_of_le (hax.trans hxb) with hab | hab
  · have : x = a := le_antisymm (hab ▸ hxb) hax
    rwa [this]
  refine hS ha hb (a := (b - x) / (b - a)) (b := (x - a) / (b - a))
    (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
    (by field_simp; ring) |> fun h => ?_
  convert h using 1
  have hne : b - a ≠ 0 := by linarith
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

namespace Angle

variable {θ : ℝ} (h : Angle θ)
include h

theorem continuous_Ay : Continuous (Ay θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Ay θ t).continuousAt
theorem continuous_Cy : Continuous (Cy θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Cy θ t).continuousAt
theorem continuous_qy : Continuous (qy θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_qy θ t).continuousAt

theorem strictMonoOn_Ay : StrictMonoOn (Ay θ) (Icc 0 (π - θ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous_Ay.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_Ay θ x).deriv]
  exact mul_pos (h.ρA_pos hx.1.le hx.2.le) (h.sin_theta_add_pos hx.1.le hx.2)

theorem strictMonoOn_Cy : StrictMonoOn (Cy θ) (Icc 0 (π - θ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous_Cy.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_Cy θ x).deriv]
  exact mul_pos (h.ρC_pos hx.1.le hx.2.le) (h.sin_pos' hx.1 hx.2.le)

theorem strictAntiOn_qy : StrictAntiOn (qy θ) (Icc 0 (π - θ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) h.continuous_qy.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_qy θ x).deriv]
  exact h.Qy_neg ⟨hx.1.le, hx.2.le⟩

theorem uA_spec {y : ℝ} (hy : y ∈ Icc 0 (1 / 2)) : uA θ y ∈ Icc 0 (π - θ) ∧ Ay θ (uA θ y) = y := by
  apply Function.invFunOn_pos
  have := intermediate_value_Icc h.gamma_pos.le h.continuous_Ay.continuousOn
  rw [Ay_zero, h.Ay_end] at this
  exact this hy

theorem uC_spec {y : ℝ} (hy : y ∈ Icc (-1 / 2) 0) : uC θ y ∈ Icc 0 (π - θ) ∧ Cy θ (uC θ y) = y := by
  apply Function.invFunOn_pos
  have := intermediate_value_Icc h.gamma_pos.le h.continuous_Cy.continuousOn
  rw [h.Cy_zero, Cy_end] at this
  exact this hy

theorem uq_spec {y : ℝ} (hy : y ∈ Icc (-1 / 2) (1 / 2)) :
    uq θ y ∈ Icc 0 (π - θ) ∧ qy θ (uq θ y) = y := by
  apply Function.invFunOn_pos
  have := intermediate_value_Icc' h.gamma_pos.le h.continuous_qy.continuousOn
  rw [qy_zero, h.qy_end] at this
  exact this hy

theorem uA_Ay {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : uA θ (Ay θ u) = u :=
  h.strictMonoOn_Ay.injOn.leftInvOn_invFunOn hu

theorem uC_Cy {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : uC θ (Cy θ u) = u :=
  h.strictMonoOn_Cy.injOn.leftInvOn_invFunOn hu

theorem uq_qy {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : uq θ (qy θ u) = u :=
  h.strictAntiOn_qy.injOn.leftInvOn_invFunOn hu

theorem xL_qy {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : xL θ (qy θ u) = qx θ u := by
  rw [xL, h.uq_qy hu]

theorem xR_Ay {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : xR θ (Ay θ u) = Ax θ u := by
  rw [xR, if_pos (h.Ay_mem hu).1, h.uA_Ay hu]

theorem xR_Cy {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : xR θ (Cy θ u) = Cx θ u := by
  rcases (h.Cy_mem hu).2.lt_or_eq with hlt | heq
  · rw [xR, if_neg (not_le.2 hlt), h.uC_Cy hu]
  · -- `C_y(u) = 0` only at the tip `u = γ`, where `C(γ) = A(0) = 0`.
    have hγ : u = π - θ := h.strictMonoOn_Cy.injOn hu h.gamma_mem_Icc (by rw [heq, Cy_end])
    rw [heq, hγ, Cx_end]
    have := h.xR_Ay h.zero_mem_Icc
    rwa [Ay_zero, Ax_zero] at this

/-- Points of the teardrop lie in the strip `|y| ≤ 1/2`. -/
theorem mem_strip {x y : ℝ} (hz : !₂[x, y] ∈ teardrop θ) : y ∈ Icc (-1 / 2) (1 / 2) := by
  have := h.teardrop_subset_fits h.zero_mem_Icc hz
  rw [mem_fits] at this
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
  exact ⟨this.2.2.2.1, this.2.2.2.2⟩

theorem q_mem_teardrop {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) :
    !₂[qx θ u, qy θ u] ∈ teardrop θ := by
  rw [← q_eq]; exact subset_convexHull ℝ _ (Or.inr ⟨u, hu, rfl⟩)

theorem A_mem_teardrop {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) :
    !₂[Ax θ u, Ay θ u] ∈ teardrop θ := by
  rw [← A_eq]; exact subset_convexHull ℝ _ (Or.inl (Or.inl ⟨u, hu, rfl⟩))

theorem C_mem_teardrop {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) :
    !₂[Cx θ u, Cy θ u] ∈ teardrop θ := by
  rw [← C_eq]; exact subset_convexHull ℝ _ (Or.inl (Or.inr ⟨u, hu, rfl⟩))

theorem left_mem {y : ℝ} (hy : y ∈ Icc (-1 / 2) (1 / 2)) : !₂[xL θ y, y] ∈ teardrop θ := by
  obtain ⟨hu, hq⟩ := h.uq_spec hy
  have := h.q_mem_teardrop hu
  rwa [hq] at this

theorem right_mem {y : ℝ} (hy : y ∈ Icc (-1 / 2) (1 / 2)) : !₂[xR θ y, y] ∈ teardrop θ := by
  by_cases h0 : 0 ≤ y
  · obtain ⟨hu, hA⟩ := h.uA_spec ⟨h0, hy.2⟩
    have := h.A_mem_teardrop hu
    rwa [hA, ← h.xR_Ay hu, hA] at this
  · obtain ⟨hu, hC⟩ := h.uC_spec ⟨hy.1, (not_le.1 h0).le⟩
    have := h.C_mem_teardrop hu
    rwa [hC, ← h.xR_Cy hu, hC] at this

/-- The left bound: the supporting half-plane at `q(t)` with `q_y(t) = y`. -/
theorem xL_le {x y : ℝ} (hz : !₂[x, y] ∈ teardrop θ) : xL θ y ≤ x := by
  obtain ⟨hu, hq⟩ := h.uq_spec (h.mem_strip hz)
  have := h.teardrop_subset_fits hu hz
  rw [mem_fits] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at this
  have h3 := this.2.2.1
  unfold NQ at h3
  rw [hq, sub_self, mul_zero, zero_sub] at h3
  have := h.Qy_neg hu
  rw [xL]
  nlinarith

/-- The right bound: the outer wall at `A(t)` or `C(t)` at height `y`, for `|y| < 1/2`. -/
theorem le_xR {x y : ℝ} (hz : !₂[x, y] ∈ teardrop θ) (hy : y ∈ Ioo (-1 / 2) (1 / 2)) :
    x ≤ xR θ y := by
  by_cases h0 : 0 ≤ y
  · obtain ⟨hu, hA⟩ := h.uA_spec ⟨h0, hy.2.le⟩
    have hlt : uA θ y < π - θ := by
      refine lt_of_le_of_ne hu.2 fun he => ?_
      rw [he, h.Ay_end] at hA
      linarith [hy.2]
    have := h.teardrop_subset_fits hu hz
    rw [mem_fits] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    have h1 := this.1
    have hself := h.W1_A_self (uA θ y)
    rw [hA] at hself
    have hs := h.sin_theta_add_pos hu.1 hlt
    unfold W1 at h1 hself
    rw [xR, if_pos h0]
    nlinarith
  · push Not at h0
    obtain ⟨hu, hC⟩ := h.uC_spec ⟨hy.1.le, h0.le⟩
    have hpos : 0 < uC θ y := by
      refine lt_of_le_of_ne hu.1 fun he => ?_
      rw [← he, h.Cy_zero] at hC
      linarith [hy.1]
    have := h.teardrop_subset_fits hu hz
    rw [mem_fits] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    have h2 := this.2.1
    have hself := h.W2_C_self (uC θ y)
    rw [hC] at hself
    have hs := h.sin_pos' hpos hu.2
    unfold W2 at h2 hself
    rw [xR, if_neg (not_le.2 h0)]
    nlinarith

/-- **The slices of the teardrop**: for `|y| < 1/2`, the teardrop meets the horizontal line
at height `y` in the segment `[xL(y), xR(y)]`. -/
theorem slice_eq {y : ℝ} (hy : y ∈ Ioo (-1 / 2) (1 / 2)) :
    {x | !₂[x, y] ∈ teardrop θ} = Icc (xL θ y) (xR θ y) := by
  ext x
  constructor
  · intro hz
    exact ⟨h.xL_le hz, h.le_xR hz hy⟩
  · rintro ⟨h1, h2⟩
    exact mem_of_horizontal (convex_convexHull ℝ _) (h.left_mem ⟨hy.1.le, hy.2.le⟩)
      (h.right_mem ⟨hy.1.le, hy.2.le⟩) h1 h2

theorem xL_le_xR {y : ℝ} (hy : y ∈ Ioo (-1 / 2) (1 / 2)) : xL θ y ≤ xR θ y :=
  h.le_xR (h.left_mem ⟨hy.1.le, hy.2.le⟩) hy

theorem slice_empty {y : ℝ} (hy : y ∉ Icc (-1 / 2) (1 / 2)) :
    {x | !₂[x, y] ∈ teardrop θ} = ∅ :=
  eq_empty_of_forall_notMem fun _ hz => hy (h.mem_strip hz)

end Angle

end AngledSofa.Teardrop
