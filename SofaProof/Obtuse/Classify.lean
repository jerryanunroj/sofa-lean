import SofaProof.Obtuse.Interfaces

/-!
# Lemma 3.2.1 (Reduction): the classification of a moving sofa by its net rotation

Let `s` be a moving sofa for the motion `m` in the hallway turning by `θ ∈ (0, π)`. By
`Sofa.exists_rotationAngle` the motion is `m σ p = R_{ϑ(σ)} p + b(σ)` with `ϑ` continuous and
`ϑ(0) = 0`. Freezing the sofa, the hallway turns through `t(σ) = -ϑ(σ)`:

* `subset_hallAt_of_image`: `m σ '' s ⊆ hallway θ` gives `s ⊆ L_{t(σ)}(y)` for an explicit
  outer corner `y` (`hallAt θ (-ϑ σ) y`);
* by the intermediate value theorem `t(σ)` takes every value between `0` and the net rotation
  `ω = -ϑ(1)` (proof of Lemma 3.2.1);
* `m 1 '' s ⊆ secondArm θ` puts `s` in the exit strip `{h - 1 ≤ p · u_α(ω) ≤ h}`;
* `m 0 = id` and `s ⊆ firstArm θ` put `s` in `P = Hstrip`.

The three cases `ω ≥ θ`, `ω ≤ θ - π` and `θ - π < ω < θ` give `lem321 : Lem321`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace unitInterval

theorem rot_neg_rot (φ : ℝ) (z : ℝ²) : rot φ (rot (-φ) z) = z := by
  rw [rot_rot, add_neg_cancel, rot_zero]

/-- **Freezing the sofa** (proof of Lemma 3.2.1): if the moved copy `R_φ p + b` of every point
`p ∈ s` lies in the hallway with outer corner `y` at time `0`, then `s` lies in the hallway at
time `-φ` with outer corner `R_{-φ}(y - b)`. -/
theorem mem_hallAt_of_rot {θ φ : ℝ} {x b y : ℝ²}
    (h : rot φ x + b ∈ hallAt θ 0 y) : x ∈ hallAt θ (-φ) (rot (-φ) (y - b)) := by
  rw [mem_hallAt_iff_sub] at h ⊢
  have e : ∀ a : ℝ, ⟪rot φ x + b - y, u a⟫ = ⟪x - rot (-φ) (y - b), u (a - φ)⟫ := by
    intro a
    have : rot φ x + b - y = rot φ (x - rot (-φ) (y - b)) := by
      rw [show x - rot (-φ) (y - b) = x + (-1 : ℝ) • rot (-φ) (y - b) by
        rw [neg_one_smul, sub_eq_add_neg], rot_add, rot_smul, rot_neg_rot]
      rw [neg_one_smul]; abel
    rw [this, inner_rot_u]
  have ea : al θ 0 - φ = al θ (-φ) := by unfold al; ring
  have eb : be 0 - φ = be (-φ) := by unfold be; ring
  rw [e, e, ea, eb] at h
  exact h

/-- The motion as a rotation by the rotation angle plus a translation. -/
theorem subset_hallAt_of_image {θ : ℝ} (hθ : sin θ ≠ 0) {s : Set ℝ²} {g : ℝ² → ℝ²} {φ : ℝ}
    (hg : ∀ p, g p = rot φ p + g 0) (hs : g '' s ⊆ hallway θ) :
    s ⊆ hallAt θ (-φ) (rot (-φ) (y0 θ - g 0)) := by
  intro x hx
  have h := hs ⟨x, hx, rfl⟩
  rw [hallway_eq_hallAt hθ, hg] at h
  exact mem_hallAt_of_rot h

/-- The exit strip: `m 1 '' s ⊆ secondArm θ` puts `s` in `{h - 1 ≤ p · u_α(ω) ≤ h}`
with `ω = -φ`. -/
theorem subset_exitStrip_of_image {θ : ℝ} (hθ : sin θ ≠ 0) {s : Set ℝ²} {g : ℝ² → ℝ²}
    {φ : ℝ} (hg : ∀ p, g p = rot φ p + g 0) (hs : g '' s ⊆ secondArm θ) :
    s ⊆ exitStrip θ (-φ) (⟪y0 θ - g 0, u (al θ 0)⟫) := by
  intro x hx
  have h := hs ⟨x, hx, rfl⟩
  rw [secondArm_eq hθ, mem_secondArmAt_iff_sub, hg] at h
  have e : ⟪rot φ x + g 0 - y0 θ, u (al θ 0)⟫ =
      ⟪x, u (al θ (-φ))⟫ - ⟪y0 θ - g 0, u (al θ 0)⟫ := by
    have : rot φ x + g 0 - y0 θ = rot φ x - (y0 θ - g 0) := by abel
    rw [this, inner_sub_left, inner_rot_u]
    congr 2; unfold al; ring
  rw [e] at h
  exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

/-- **Lemma 3.2.1 (Reduction)**, in the frame of the specification: a moving sofa lies in
`S_I`, in `S_II`, or in `S_ω` for its net rotation `ω ∈ (θ - π, θ)`. -/
theorem lem321 : Lem321 := by
  intro θ h₀ h₁ s m hm
  have hθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h₀ h₁).ne'
  obtain ⟨ϑ, hϑc, hϑ0, hϑ⟩ := exists_rotationAngle hm.continuous hm.zero
  have hc : IsCompact s := hm.isCompact h₀ h₁
  have hP : s ⊆ Hstrip := fun p hp => by
    have := mem_firstArm.1 (hm.initial hp)
    exact ⟨this.2.1, this.2.2⟩
  -- every turned position between `0` and `ω = -ϑ 1` is visited
  set ω := -ϑ 1 with hω
  have hvisit : ∀ t ∈ uIcc 0 ω, ∃ y, s ⊆ hallAt θ t y := by
    intro t ht
    have hcont : Continuous fun r => -ϑ r := hϑc.neg
    have hrange : uIcc (-ϑ 0) (-ϑ 1) ⊆ range fun r => -ϑ r := by
      rcases le_total (-ϑ 0) (-ϑ 1) with h | h
      · rw [uIcc_of_le h]; exact intermediate_value_univ 0 1 hcont
      · rw [uIcc_of_ge h]; exact intermediate_value_univ 1 0 hcont
    rw [hϑ0, neg_zero] at hrange
    obtain ⟨r, hr⟩ := hrange ht
    have hsub := subset_hallAt_of_image hθ (hϑ r) (hm.subset_hallway r)
    simp only at hr
    rw [hr] at hsub
    exact ⟨_, hsub⟩
  have hrel : s ∈ relaxed θ (uIcc 0 ω) := ⟨hc, hP, hvisit⟩
  rcases le_or_gt θ ω with hI | hI
  · left
    refine relaxed_mono (fun t ht => ?_) hrel
    rw [uIcc_of_le (h₀.le.trans hI)]
    exact ⟨ht.1, ht.2.trans hI⟩
  rcases le_or_gt ω (θ - π) with hII | hII
  · right; left
    refine relaxed_mono (fun t ht => ?_) hrel
    rw [uIcc_of_ge (hII.trans (by linarith))]
    exact ⟨hII.trans ht.1, ht.2⟩
  · right; right
    exact ⟨ω, ⟨hII, hI⟩, hrel, _, subset_exitStrip_of_image hθ (hϑ 1) hm.final⟩

end AngledSofa.Obtuse
