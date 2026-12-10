import SofaProof.FivePhase.ClosedForm

/-!
# Step 3 of Section A.2.1: `T` is decreasing in `φ`

For fixed `0 < ψ < θ / 2`, the residual `φ ↦ T(φ, ψ)` is strictly decreasing on `[0, ψ]`
(`stepThree`).  We differentiate the closed form `Tres_eq_TC` of `T`, using the derivative
`hasDerivAt_dOf` of the offset `d`, and check the sign of each term of the derivative.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral Set

/-- The derivative of the closed form `TC` along a curve `d = A(φ)` with
`A' = k A + 1 + Q`. -/
theorem hasDerivAt_TC {θ ψ φ Q : ℝ} {A : ℝ → ℝ}
    (hA : HasDerivAt A (cos θ / sin θ * A φ + 1 + Q) φ) :
    HasDerivAt (fun φ => TC θ φ ψ (A φ))
      (Q * (exp (cos θ / sin θ * (ψ - φ)) * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) -
          sin θ / 2) +
        midArm θ φ (A φ) ψ * (-cos (θ - φ - ψ) - cos (θ + φ - ψ) / 2) -
        (cos θ / sin θ * A φ + 1) * sin θ / 2 +
        (sin (ψ - φ) / 2 - sin (θ - φ - ψ) + sin (ψ + φ) - sin (θ + φ - ψ) / 2)) φ := by
  set k := cos θ / sin θ
  have e : (fun φ => TC θ φ ψ (A φ)) = fun φ =>
      (exp (k * (ψ - φ)) * A φ + F0 θ φ ψ) * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) -
        A φ * sin θ / 2 + (cos (ψ - φ) / 2 - cos (θ - φ - ψ) - cos (ψ + φ) + 1 / 2 +
          cos θ / 2 + cos (θ + φ - ψ) / 2) := rfl
  rw [e]
  have l1 : HasDerivAt (fun φ => θ - φ - ψ) (-1) φ := by
    simpa using ((hasDerivAt_id' φ).const_sub θ).sub_const ψ
  have l2 : HasDerivAt (fun φ => θ + φ - ψ) 1 φ := by
    simpa using ((hasDerivAt_id' φ).const_add θ).sub_const ψ
  have l3 : HasDerivAt (fun φ => ψ - φ) (-1) φ := by
    simpa using (hasDerivAt_id' φ).const_sub ψ
  have l4 : HasDerivAt (fun φ => ψ + φ) 1 φ := by
    simpa using (hasDerivAt_id' φ).const_add ψ
  have hE : HasDerivAt (fun φ => exp (k * (ψ - φ))) (exp (k * (ψ - φ)) * (k * -1)) φ :=
    (l3.const_mul k).exp
  have hM := (hE.mul hA).add (hasDerivAt_F0_left θ ψ φ)
  have hS := l1.sin.sub (l2.sin.div_const 2)
  have hC := ((((l3.cos.div_const 2).sub l1.cos).sub l4.cos).add_const (1 / 2)).add_const
    (cos θ / 2) |>.add (l2.cos.div_const 2)
  refine (((hM.mul hS).sub ((hA.mul_const (sin θ)).div_const 2)).add hC).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, midArm, k]
  ring

/-- `e^{k (ψ - φ)} (sin (θ - φ - ψ) - ½ sin (θ + φ - ψ)) ≤ ½ sin θ`. -/
theorem exp_mul_S1_le {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ)
    (hψ : 2 * ψ ≤ θ) :
    exp (cos θ / sin θ * (ψ - φ)) * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) ≤ sin θ / 2 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  set k := cos θ / sin θ
  set h : ℝ → ℝ := fun t => exp (k * (t - φ)) * (sin (θ - φ - t) - sin (θ + φ - t) / 2) with hh
  have hd : ∀ t, HasDerivAt h (exp (k * (t - φ)) / sin θ * (-sin (t + φ) + sin (t - φ) / 2)) t := by
    intro t
    have l1 : HasDerivAt (fun t => θ - φ - t) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (θ - φ)
    have l2 : HasDerivAt (fun t => θ + φ - t) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (θ + φ)
    have hE : HasDerivAt (fun t => exp (k * (t - φ))) (exp (k * (t - φ)) * (k * 1)) t :=
      (((hasDerivAt_id' t).sub_const φ).const_mul k).exp
    refine (hE.mul (l1.sin.sub (l2.sin.div_const 2))).congr_deriv ?_
    have e1 : sin (t + φ) = sin θ * cos (θ - φ - t) - cos θ * sin (θ - φ - t) := by
      rw [← sin_sub]; ring_nf
    have e2 : sin (t - φ) = sin θ * cos (θ + φ - t) - cos θ * sin (θ + φ - t) := by
      rw [← sin_sub]; ring_nf
    simp only [Pi.sub_apply, k]
    rw [e1, e2]
    field_simp
    ring
  have hanti : AntitoneOn h (Icc φ ψ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc φ ψ)
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    have hcos : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
    have hsinφ : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ (by linarith [pi_pos])
    have hsin : 0 ≤ sin (t - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
      (by linarith [ht.2, pi_pos])
    have e : sin (t + φ) - sin (t - φ) = 2 * cos t * sin φ := by
      rw [sin_add, sin_sub]; ring
    have : 0 ≤ sin (t + φ) - sin (t - φ) / 2 := by nlinarith
    have : 0 < exp (k * (t - φ)) / sin θ := div_pos (exp_pos _) hs
    nlinarith
  have h1 := hanti ⟨le_rfl, hφψ⟩ ⟨hφψ, le_rfl⟩ hφψ
  simp only [hh, sub_self, mul_zero, exp_zero, one_mul] at h1
  have h2 : sin (θ - φ - φ) ≤ sin θ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθ (by linarith)
  have h3 : θ + φ - φ = θ := by ring
  rw [h3] at h1
  linarith

/-- The trigonometric part of the derivative is nonpositive. -/
theorem trig_deriv_nonpos {θ φ ψ : ℝ} (hθ : θ ≤ π / 2) (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ)
    (hψ : 2 * ψ ≤ θ) :
    -sin θ / 2 + (sin (ψ - φ) / 2 - sin (θ - φ - ψ) + sin (ψ + φ) - sin (θ + φ - ψ) / 2) ≤ 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, θ = 2 * u := ⟨θ / 2, by ring⟩
  obtain ⟨α, rfl⟩ : ∃ α, ψ = u - α := ⟨u - ψ, by ring⟩
  have e : -sin (2 * u) / 2 + (sin (u - α - φ) / 2 - sin (2 * u - φ - (u - α)) +
      sin (u - α + φ) - sin (2 * u + φ - (u - α)) / 2) =
      cos u * (sin φ * cos α - 3 * cos φ * sin α - sin u) := by
    have a1 : 2 * u - φ - (u - α) = u + α - φ := by ring
    have a2 : 2 * u + φ - (u - α) = u + α + φ := by ring
    rw [a1, a2]
    simp only [sin_two_mul, sin_add, sin_sub, cos_add, cos_sub]
    ring
  rw [e]
  have hu : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have h1 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ (by linarith [pi_pos])
  have h2 : cos α ≤ 1 := cos_le_one α
  have h3 : sin φ ≤ sin u := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith) (by linarith)
  have h4 : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have h5 : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  refine mul_nonpos_of_nonneg_of_nonpos hu ?_
  nlinarith [mul_nonneg h4 h5]

/-- **Step 3 of Section A.2.1**: for `0 < ψ < θ / 2`, `φ ↦ T(φ, ψ)` is strictly decreasing
on `[0, ψ]`. -/
theorem stepThree {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) : StepThree θ := by
  intro ψ hψ₀ hψ
  have hθπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 ψ) ?_ ?_
  · have hmaps : MapsTo (fun φ : ℝ => (φ, ψ)) (Icc 0 ψ) (Skeleton.tri (θ / 2)) :=
      fun φ hφ => ⟨hφ.1, hφ.2, hψ.le, by linarith [hφ.2]⟩
    have h := (continuousOn_Tres hθ₀ hθπ).comp
      (continuous_id.prodMk continuous_const).continuousOn hmaps
    exact h.congr fun φ _ => by simp only [Function.comp_apply, id]
  intro φ hφ
  rw [interior_Icc] at hφ
  obtain ⟨hφ0, hφψ⟩ := hφ
  have hmem : (φ, ψ) ∈ Skeleton.tri (θ / 2) := ⟨hφ0.le, hφψ.le, hψ.le, by linarith⟩
  have hm := slope_pos_tri hθ₀ hθπ hmem
  simp only at hm
  have hA := hasDerivAt_dOf (ψ := ψ) hs.ne' hm.ne'
  have hT := hasDerivAt_TC (ψ := ψ) hA
  have heq : (fun φ => Tres θ φ ψ) =ᶠ[nhds φ] fun φ => TC θ φ ψ (dOf θ φ ψ) := by
    filter_upwards [Iio_mem_nhds hφψ] with x hx
    exact Tres_eq_TC hs.ne' (le_of_lt hx) (by linarith)
  rw [(hT.congr_of_eventuallyEq heq).deriv]
  have hB := Bcoef_pos hs hφψ.le
  have hC := Ccoef_nonneg hs hφψ.le (by linarith)
  have hsφ : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ0.le (by linarith)
  have hsχ : 0 ≤ sin (θ - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have ha : 0 < dOf θ φ ψ := by
    rw [dOf]
    refine div_pos ?_ hm
    have h1 : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2 := cos_le_one φ
    have h3 := mul_nonneg hC hsφ
    linarith
  set a := dOf θ φ ψ
  have hQ : 0 ≤ (a * sin φ / 2 + (a * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) *
      sin (θ - φ)) / (sin θ * (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ)) := by
    refine div_nonneg ?_ (mul_pos hs hm).le
    have := mul_nonneg ha.le hsφ
    have := mul_nonneg (add_nonneg (mul_nonneg ha.le hB.le) hC) hsχ
    linarith
  have hS1 := exp_mul_S1_le hθ₀ hθ hφ0.le hφψ.le (by linarith)
  have hmid : 0 < midArm θ φ a ψ := by
    rw [midArm]
    have := F0_nonneg (θ := θ) hφψ.le
    have := mul_pos (exp_pos (cos θ / sin θ * (ψ - φ))) ha
    linarith
  have hS1' : -cos (θ - φ - ψ) - cos (θ + φ - ψ) / 2 < 0 := by
    have h1 : 0 < cos (θ - φ - ψ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2 : 0 ≤ cos (θ + φ - ψ) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    linarith
  have htrig := trig_deriv_nonpos hθ hφ0.le hφψ.le (by linarith)
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ⟩
  have hka : (cos θ / sin θ * a + 1) * sin θ / 2 = cos θ * a / 2 + sin θ / 2 := by
    field_simp
  have t1 := mul_nonpos_of_nonneg_of_nonpos hQ (sub_nonpos.mpr hS1)
  have t2 := mul_neg_of_pos_of_neg hmid hS1'
  have t3 : 0 ≤ cos θ * a := mul_nonneg hc ha.le
  rw [hka]
  linarith

end AngledSofa.FivePhase
