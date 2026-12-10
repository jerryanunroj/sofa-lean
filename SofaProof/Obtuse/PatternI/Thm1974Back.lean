import SofaProof.Obtuse.PatternI.Thm1974Geom
import SofaProof.Obtuse.PartialII.Extend

/-!
# Theorem 19.7.4: extending backward

The last step of the proof of Theorem 19.7.4 ("Extending backward"). Suppose an earlier
`β`-wall at time `0 < t₁ < 2ω − π` obstructs the triangle so strongly that
`x sin(t₁ + ε) < b(t₁) − 1`. Then no point of `S` violates an inner wall at a time
`−ε ≤ t < 0`: such a point would lie in `R_ε`, below height `1 − cos ε`, outside the arm of
the obstructing wall, and therefore above height `sin ε` by the interpolation (19.17). So `S`
fits throughout `[−ε, ω]`, and rotating by `ε` gives a copy in `S_I`.

## Main statements

* `back_trig`: the trigonometric inequality behind the last display of the proof.
* `back_fit`: `S` fits the hallway at every time of `[−ε, ω]`.
* `back_classI`: a congruent copy of `S` lies in `S_I`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.T1974

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal

/-- For `γ₁ = θ − t₁ < γ' = θ − t ≤ π` with bisector beyond `π/2 + ε`,
`sin γ₁ − sin γ' ≥ sin ε sin(γ' − γ₁)`. -/
theorem back_trig {θ ε t₁ t : ℝ} (hθ1 : θ < π) (hε0 : 0 < ε) (hθε : θ + ε ≤ π)
    (ht0 : -ε ≤ t) (ht1 : t < 0) (ht₁0 : 0 < t₁) (ht₁1 : t₁ < 2 * (θ - ε) - π) :
    sin ε * sin (t₁ - t) ≤ sin (θ - t₁) - sin (θ - t) := by
  set m := θ - (t + t₁) / 2 with hm
  set d := (t₁ - t) / 2 with hd
  have e1 : θ - t₁ = m - d := by rw [hm, hd]; ring
  have e2 : θ - t = m + d := by rw [hm, hd]; ring
  have e3 : t₁ - t = 2 * d := by rw [hd]; ring
  rw [e1, e2, e3, sin_sub, sin_add, sin_two_mul]
  have hcm : cos m = -sin (m - π / 2) := by
    rw [← cos_add_pi_div_two, sub_add_cancel]
  have hsm : sin ε ≤ sin (m - π / 2) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have hsd : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcd : 0 ≤ cos d := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hcd1 : cos d ≤ 1 := cos_le_one d
  have hse : 0 ≤ sin ε := sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith)
  rw [hcm]
  have : sin ε * cos d ≤ sin (m - π / 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hsd]

section Back

variable {θ ε : ℝ} {S : Set ℝ²}

/-- Extending backward: `S` fits the hallway at every time of `[−ε, ω]`. -/
theorem back_fit (_hθ0 : π / 2 < θ) (hθ1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hθε : θ + ε ≤ π) (hF : Frame θ ε S) {t₁ : ℝ} (ht₁0 : 0 < t₁)
    (ht₁1 : t₁ < 2 * (θ - ε) - π) (hb : tan (ε / 2) * sin (t₁ + ε) < bS S t₁ - 1) :
    ∀ t ∈ Icc (-ε) (θ - ε), ∃ y, S ⊆ hallAt θ t y := by
  have hω0 : 0 < θ - ε := by linarith
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθ1).ne'
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hε1⟩
  have hx1 := tan_half_lt_one hε0 hε1
  have hxs := tan_half_mul_sin hε0 hε1
  intro t ht
  by_cases ht0 : 0 ≤ t
  · exact hF.fit hω0.le t ⟨ht0, ht.2⟩
  push Not at ht0
  rw [exists_subset_hallAt_iff_wb hsθ hF.compact hF.nonempty]
  intro p hp
  by_cases hβ : WB S p (-t) 1
  · exact Or.inr hβ
  left
  by_contra hα
  -- `p` violates the inner `β`-wall, so it lies in `R_ε`
  have hβ' : ∃ r ∈ S, 1 < ⟪r - p, nv (-t)⟫ := by
    by_contra h
    push Not at h
    exact hβ h
  obtain ⟨r, hr, hr1⟩ := hβ'
  have hpR : p ∈ Rcut ε := by
    refine ⟨hF.rhomb hp, -t, ⟨by linarith, by linarith [ht.1]⟩, ?_⟩
    have := le_Cpt hε0 hε1 (hF.rhomb hr) (γ := -t) ⟨by linarith, by linarith [ht.1]⟩
    rw [inner_sub_left] at hr1 ⊢
    linarith
  have hp2 : p 1 ≤ 1 - cos ε := (fillet_bounds hε0 hε1 hpR).1
  -- the slanted floor bounds the projection of `p` on `u_β(t₁)`
  have hst : 0 ≤ sin t₁ := sin_nonneg_of_nonneg_of_le_pi ht₁0.le (by linarith)
  have hst' : 0 ≤ sin (t₁ + ε) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hpβ : ⟪p, nv (-t₁)⟫ ≤ tan (ε / 2) * sin (t₁ + ε) := by
    have hpε := (hF.exit hp).1
    rw [inner_nv] at hpε ⊢
    rw [sin_neg, cos_neg]
    have h1 : sin ε * (p 0 * -sin t₁ + p 1 * cos t₁) ≤ p 1 * sin (t₁ + ε) := by
      rw [sin_add]; nlinarith [mul_nonneg hpε hst]
    have h2 : p 1 * sin (t₁ + ε) ≤ (1 - cos ε) * sin (t₁ + ε) :=
      mul_le_mul_of_nonneg_right hp2 hst'
    rw [← hxs] at h2
    have : sin ε * (p 0 * -sin t₁ + p 1 * cos t₁) ≤ sin ε * (tan (ε / 2) * sin (t₁ + ε)) := by
      linarith
    exact le_of_mul_le_mul_left this hse
  -- the obstructing wall excludes `p` from its arm
  obtain ⟨r₁, hr₁, hr₁e⟩ := exists_supportFn_eq hF.compact hF.nonempty (be t₁)
  have hnβ1 : ¬ WB S p (-t₁) 1 := by
    intro h
    have := h r₁ hr₁
    rw [inner_sub_left, ← u_be_eq_nv, hr₁e, u_be_eq_nv] at this
    rw [bS] at hb
    linarith
  have hα1 : WB S p (θ - t₁) 1 :=
    ((exists_subset_hallAt_iff_wb hsθ hF.compact hF.nonempty).1
      (hF.fit hω0.le t₁ ⟨ht₁0.le, by linarith⟩) p hp).resolve_right hnβ1
  have hfloor : WB S p π (p 1) := by
    intro r' hr'
    rw [inner_sub_left, inner_nv_pi, inner_nv_pi]
    linarith [(hF.strip hr').1]
  have hint := WB.interp (a := θ - t₁) (x := θ - t) (b := π) (by linarith) (by linarith [ht.1])
    (by linarith) (by linarith) hα1 hfloor
  refine hα (hint.mono ?_)
  rw [sin_pi_sub, sin_pi_sub, show θ - t - (θ - t₁) = t₁ - t by ring]
  have hpos : 0 < sin (θ - t₁) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [div_le_one hpos]
  have htrig := back_trig hθ1 hε0 hθε ht.1 ht0 ht₁0 ht₁1
  have hs1 : 0 ≤ sin (t₁ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.1])
  have hp2' : p 1 ≤ sin ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hp2' hs1]

/-- Extending backward: rotating by `ε` gives a congruent copy of `S` in `S_I`. -/
theorem back_classI (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hθε : θ + ε ≤ π) (hF : Frame θ ε S) {t₁ : ℝ} (ht₁0 : 0 < t₁)
    (ht₁1 : t₁ < 2 * (θ - ε) - π) (hb : tan (ε / 2) * sin (t₁ + ε) < bS S t₁ - 1) :
    ∃ g : E(2), g '' S ∈ classI θ := by
  have hfit := back_fit hθ0 hθ1 hε0 hε1 hθε hF ht₁0 ht₁1 hb
  refine ⟨rotateTranslate ((ε : ℝ) : Real.Angle) 0, hF.compact.image (AffineIsometryEquiv.continuous _),
    ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : (rotateTranslate ((ε : ℝ) : Real.Angle) 0 x) 1 = ⟪x, nv ε⟫ := by
      rw [← inner_u_pi_div_two, inner_rotateTranslate_u, add_zero,
        show π / 2 - ε = be (-ε) by simp [be]; ring, u_be_eq_nv, neg_neg]
    simp only [Hstrip, mem_ofPred_eq, h1]
    exact hF.exit hx
  · intro τ hτ
    obtain ⟨y, hy⟩ := hfit (τ - ε) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨rotateTranslate ((ε : ℝ) : Real.Angle) 0 y, ?_⟩
    have := image_mono (f := rotateTranslate ((ε : ℝ) : Real.Angle) 0) hy
    rw [rotateTranslate_image_hallAt, show τ - ε + ε = τ by ring] at this
    exact this

end Back

end AngledSofa.Obtuse.PatternI.T1974
