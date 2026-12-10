import SofaProof.ThreeSofa.Floor

/-!
# The two optimal sofas at `θc` are not congruent (`EqualityCases.distinct`)

The end of the proof of Theorem 21.2.1: the teardrop is convex (`convex_teardrop`), while
`G_{θc}` is not, because the floor segment between the ends of the base of its niche contains
the open base, which the construction removes (Proposition 13.3.5).  Isometries preserve
convexity, so no isometry maps `G_{θc}` onto the teardrop.

The input from the parameter theorems is (T1) and (T2) of Theorem 13.4.5 at `θc` with
`t₁ = threePhaseAngle θc`; Theorem 13.6.1(d) gives them on `[θ₂, θ₃]`, and `θc ≤ θ₃` by
Theorem 13.6.5.

## Main statements

* `not_convex_threePhaseSofa`: for `θ ∈ I₃`, a solution `t₁` of (13.11) with (T1) and (T2)
  gives a non-convex three-phase sofa.
* `image_ne_teardrop`: a non-convex set is never congruent to the teardrop.
* `distinct_of`: `∀ g : E(2), g '' Gobtuse θc ≠ teardrop θc`, from `θ₂ ≤ θc`,
  `θc ∈ threePhaseRange`, the matching equation and (T1), (T2) at `θc`.
* `distinct`: the same from `ObtuseParameters` and (T1), (T2) at `θc`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

/-- `I₃ ⊆ (π/2, 5π/6]`. -/
theorem mem_threePhaseRange_bounds {θ : ℝ} (h : θ ∈ threePhaseRange) :
    π / 2 < θ ∧ θ < π ∧ θ ≤ 5 * π / 6 := by
  have h1 : π / 2 < arccos (-(1 / 3)) := by
    rw [arccos_neg]
    have : arccos (1 / 3) < π / 2 := arccos_lt_pi_div_two.2 (by norm_num)
    linarith
  have h2 : arccos (-(4 / 5)) < π := arccos_lt_pi.2 (by norm_num)
  refine ⟨h1.trans_le h.1, h.2.trans_lt h2, ?_⟩
  have hc : -(4 / 5) ≤ cos θ := by
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith [h.1, pi_pos]) (arccos_le_pi _) h.2
    rwa [cos_arccos (by norm_num) (by norm_num)] at this
  by_contra hlt
  push Not at hlt
  have h3 : cos θ < cos (5 * π / 6) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [h.2.trans_lt h2]) hlt
  have e : cos (5 * π / 6) = -(√3 / 2) := by
    rw [show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]
  have hs : (8 / 5 : ℝ) < √3 := by
    rw [show (8 / 5 : ℝ) = √((8 / 5) ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **The three-phase sofa is not convex** under (T1) and (T2). -/
theorem not_convex_threePhaseSofa {θ t₁ : ℝ} (hθ : θ ∈ threePhaseRange)
    (hs : ThreePhaseSpec θ t₁) (h1 : T1 θ t₁) (h2 : T2 θ t₁) :
    ¬ Convex ℝ (threePhaseSofa θ t₁) := by
  obtain ⟨hgt, hlt, h56⟩ := mem_threePhaseRange_bounds hθ
  exact (Hyp.mk hgt hlt hs).not_convex h1.1 h1.2 h2 h56

/-- **A non-convex set is not congruent to the teardrop**, which is convex. -/
theorem image_ne_teardrop {X : Set ℝ²} (hX : ¬ Convex ℝ X) (θ : ℝ) (g : E(2)) :
    g '' X ≠ teardrop θ := by
  intro h
  apply hX
  have hc := (convex_teardrop θ).affine_image g.symm.toAffineEquiv.toAffineMap
  rw [← h] at hc
  have e : (g.symm.toAffineEquiv.toAffineMap : ℝ² → ℝ²) '' (g '' X) = X := by
    rw [← image_comp]
    convert image_id X with x
    simp
  rwa [e] at hc

/-- **`EqualityCases.distinct`** from the parameter facts at `θc`: `θ₂ ≤ θc`,
`θc ∈ I₃`, the matching equation (13.11) for `t₁ = threePhaseAngle θc`, and (T1), (T2) of
Theorem 13.4.5 there (Theorem 13.6.1(d), with `θc ≤ θ₃`). -/
theorem distinct_of (hθ₂ : θ₂ ≤ θc) (hmem : θc ∈ threePhaseRange)
    (hs : ThreePhaseSpec θc (threePhaseAngle θc)) (h1 : T1 θc (threePhaseAngle θc))
    (h2 : T2 θc (threePhaseAngle θc)) : ∀ g : E(2), g '' Gobtuse θc ≠ teardrop θc := by
  intro g
  rw [Gobtuse_of_le hθ₂]
  exact image_ne_teardrop (not_convex_threePhaseSofa hmem hs h1 h2) θc g

/-- **`EqualityCases.distinct`** from `ObtuseParameters` and (T1), (T2) at `θc`
(Theorem 13.6.1(d) with `θc ≤ θ₃`). -/
theorem distinct (p : ObtuseParameters) (h1 : T1 θc (threePhaseAngle θc))
    (h2 : T2 θc (threePhaseAngle θc)) : ∀ g : E(2), g '' Gobtuse θc ≠ teardrop θc := by
  have hmem := (thetaCSpec_θc p).1
  exact distinct_of (θ₂_lt_θc p).le hmem (threePhaseSpec_threePhaseAngle p hmem) h1 h2

end AngledSofa.ThreeSofa
