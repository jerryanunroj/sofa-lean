import SofaProof.Acute.PhaseCubic

/-!
# The bounds of Theorem 10.5.1

**Theorem 10.5.1** asserts, at the five-phase solution `(φ, ψ)` for `φ* < θ ≤ π/2`,
`sφ ≤ ψ²/4 (1 − c − 2ψ/3) ≤ (1 − c)³/12`, `sφ < (1 − c)/16` and `ψ + φ < θ/2` (V1).
This file proves the interface `AngledSofa.Acute.Thm1051Bounds`, which states these
four bounds together with the existence of the root (`GerverTypeRoot`).

The proof follows "A bound along `T = 0`" in Section A.3 and the estimate (A.7):

* (V1) and the existence of the root come from `PhaseCubic.lean` (`root_sum_lt`,
  `Skeleton.existsUnique`).
* **Response to moving the first cut**: `∂_φ T ≤ −s` (`hasDerivAt_Tres_le`). Integrating from
  `0` to the root gives `sφ ≤ T(0, ψ)`. The edge identity `T(0, ψ) = ½ ∫_0^ψ (1 − F₁) sin` and
  `F₁(t) ≥ c + t` give `T(0, ψ) ≤ ψ²/4 (1 − c − 2ψ/3)` (`Tres_zero_le_quartic`). This is the
  first bound, and `(1 − c − ψ)² (1 − c + 2ψ) ≥ 0` gives the second.
* **The bound `sφ < (1 − c)/16`** needs a larger response, `−∂_φ T > (3/2) ψ s`. This matters
  only when `3ψ/2 > 1`. The paper obtains `−T_φ/s > max{1, 3σ/2}` from the size of the term
  `κ_φ V_T`. Here we argue differently: for `ψ ≥ 2/3` the trigonometric part of the derivative
  already exceeds `(3/2) ψ s` (`trig_cut_three_halves`). This sharpens `trig_cut`, which gives
  only `s`. Then `(3/2) ψ sφ < T(0, ψ) ≤ ½ (1 − c) ∫_0^ψ (1 − t) t dt`, so
  `sφ < (1 − c) ψ/6 (1 − 2ψ/3) ≤ (1 − c)/16`, as in (A.7).

## Main results

* `AngledSofa.FivePhase.trig_cut_three_halves`: the sharpened trigonometric inequality.
* `AngledSofa.FivePhase.hasDerivAt_Tres_lt_three_halves`: `∂_φ T < −(3/2) ψ s` for `ψ ≥ 2/3`.
* `AngledSofa.Acute.thm1051Bounds`: **Theorem 10.5.1** (bounds), the interface
  `Thm1051Bounds`.
-/

noncomputable section

open Real Set

namespace AngledSofa.FivePhase


/-- The polynomial step of `trig_cut_three_halves`. -/
theorem poly_cut_step {u : ℝ} (h1 : 2 / 3 ≤ u) (h2 : u ≤ 0.7875) :
    0 < (u + 1 / 2) * (u - u ^ 3 / 6 - u ^ 5 / 100) - u ^ 3 / 4 - 3 * u / 2 + 1 / 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2),
    pow_nonneg (sub_nonneg.2 h1) 2, pow_nonneg (sub_nonneg.2 h1) 3]

/-- **The trigonometric part of the response to the first cut, sharpened.** For
`0 ≤ φ ≤ ψ`, `φ + ψ ≤ θ/2 ≤ π/4` and `ψ ≥ 2/3`, the part of `−∂_φ T` controlled in
`hasDerivAt_Tres_le` exceeds `(3/2) ψ s`. -/
theorem trig_cut_three_halves {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ)
    (hsum : φ + ψ ≤ θ / 2) (hψ : 2 / 3 ≤ ψ) :
    3 / 2 * ψ * sin θ < (ψ - φ) * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2) + sin θ / 2 -
      (sin (ψ - φ) / 2 - sin (θ - φ - ψ) + sin (ψ + φ) - sin (θ + φ - ψ) / 2) := by
  have hpi := pi_gt_d2
  have hpi' := pi_lt_d2
  set p := ψ - φ with hp
  set u := ψ + φ with hu
  have hp0 : 0 ≤ p := by linarith
  have hpu : p ≤ u := by linarith
  have hu0 : 2 / 3 ≤ u := by linarith
  have hu1 : u ≤ 0.7875 := by linarith
  have e1 : θ - φ - ψ = θ - u := by rw [hu]; ring
  have e2 : θ + φ - ψ = θ - p := by rw [hp]; ring
  have eψ : ψ = (p + u) / 2 := by rw [hp, hu]; ring
  rw [e1, e2, eψ]
  -- (a) `sin u ≤ sin (θ − u)`
  have ha : sin u ≤ sin (θ - u) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  -- (b) `sin u ≤ cos (θ − u)`
  have hb : sin u ≤ cos (θ - u) := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  -- (c) `p cos u + sin u ≤ p cos (θ − p) + sin (θ − p)`
  have hc : p * cos u + sin u ≤ p * cos (θ - p) + sin (θ - p) := by
    set β := θ - p
    have hβu : u ≤ β := by linarith
    have hβ : β ≤ π / 2 - p := by linarith
    have hd : p * cos β + sin β - (p * cos u + sin u) =
        2 * sin ((β - u) / 2) * (cos ((β + u) / 2) - p * sin ((β + u) / 2)) := by
      have h1 := cos_sub_cos β u
      have h2 := sin_sub_sin β u
      linear_combination p * h1 + h2
    have hs : 0 ≤ sin ((β - u) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hm1 : sin p ≤ cos ((β + u) / 2) := by
      rw [← cos_pi_div_two_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have hm2 : sin ((β + u) / 2) ≤ cos p := by
      rw [← sin_pi_div_two_sub]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hcp : 0 < cos p := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have htan : p ≤ tan p := le_tan hp0 (by linarith)
    have hpc : p * cos p ≤ sin p := by
      rw [tan_eq_sin_div_cos, le_div_iff₀ hcp] at htan; exact htan
    have : 0 ≤ cos ((β + u) / 2) - p * sin ((β + u) / 2) := by nlinarith
    nlinarith
  -- (d) `s ≤ 1`
  have hs1 := sin_le_one θ
  -- (e) Taylor bounds
  have hsu : u - u ^ 3 / 6 - u ^ 5 / 100 ≤ sin u := by
    have h := sin_bound (x := u) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)] at h
    linarith [(abs_le.1 h).1]
  have hcu : 1 - u ^ 2 / 2 ≤ cos u := one_sub_sq_div_two_le_cos
  have hsp : sin p ≤ p := sin_le hp0
  have hg := poly_cut_step hu0 hu1
  have hcoef : u - u ^ 3 / 6 - u ^ 5 / 100 - u ^ 2 / 4 - 3 / 4 < 0 := by
    have h1 : u - u ^ 2 / 4 - 3 / 4 < 0 := by nlinarith
    have h2 : 0 ≤ u ^ 3 / 6 + u ^ 5 / 100 := by positivity
    linarith
  -- assemble
  have hE : 0 < p * sin u + (p * cos u + sin u) / 2 - sin p / 2 + 1 / 2 - 3 / 4 * (p + u) := by
    have h1 : p * (u - u ^ 3 / 6 - u ^ 5 / 100) ≤ p * sin u := mul_le_mul_of_nonneg_left hsu hp0
    have h2 : p * (1 - u ^ 2 / 2) ≤ p * cos u := mul_le_mul_of_nonneg_left hcu hp0
    linarith [mul_nonneg (sub_nonneg.2 hpu) (neg_nonneg.2 hcoef.le)]
  have hpb : p * sin u ≤ p * cos (θ - u) := mul_le_mul_of_nonneg_left hb hp0
  have hd : 3 / 2 * ((p + u) / 2) * sin θ - sin θ / 2 ≤ 3 / 4 * (p + u) - 1 / 2 := by
    have h0 : 0 ≤ 3 / 4 * (p + u) - 1 / 2 := by linarith
    linarith [mul_nonneg h0 (sub_nonneg.2 hs1)]
  linarith

/-- **Response to moving the first cut, for `ψ ≥ 2/3`**: the derivative of `T(·, ψ)` at `φ` is
less than `−(3/2) ψ s`. The proof is that of `hasDerivAt_Tres_le`, with `trig_cut` replaced by
`trig_cut_three_halves`. -/
theorem hasDerivAt_Tres_lt_three_halves {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2)
    (hφ0 : 0 < φ) (hφψ : φ < ψ) (hsum : φ + ψ ≤ θ / 2) (hψ23 : 2 / 3 ≤ ψ) :
    ∃ D, HasDerivAt (fun φ => Tres θ φ ψ) D φ ∧ D < -(3 / 2 * ψ * sin θ) := by
  have hθπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  have hψ : ψ < θ / 2 := by linarith
  have hmem : (φ, ψ) ∈ Skeleton.tri (θ / 2) := ⟨hφ0.le, hφψ.le, hψ.le, by linarith⟩
  have hm := slope_pos_tri hθ₀ hθπ hmem
  simp only at hm
  have hA := hasDerivAt_dOf (ψ := ψ) hs.ne' hm.ne'
  have hT := hasDerivAt_TC (ψ := ψ) hA
  have heq : (fun φ => Tres θ φ ψ) =ᶠ[nhds φ] fun φ => TC θ φ ψ (dOf θ φ ψ) := by
    filter_upwards [Iio_mem_nhds hφψ] with x hx
    exact Tres_eq_TC hs.ne' (le_of_lt hx) (by linarith)
  refine ⟨_, hT.congr_of_eventuallyEq heq, ?_⟩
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
  have hmid : ψ - φ ≤ midArm θ φ a ψ := by
    rw [midArm]
    have := F0_ge hθ₀ hθ (φ := φ) hφψ.le
    have := mul_pos (exp_pos (cos θ / sin θ * (ψ - φ))) ha
    linarith
  have hX : 0 < cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2 := by
    have h1 : 0 < cos (θ - φ - ψ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2 : 0 ≤ cos (θ + φ - ψ) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    linarith
  have htrig := trig_cut_three_halves hθ₀ hθ hφ0.le hφψ.le hsum hψ23
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ⟩
  have hka : (cos θ / sin θ * a + 1) * sin θ / 2 = cos θ * a / 2 + sin θ / 2 := by
    field_simp
  have t1 := mul_nonpos_of_nonneg_of_nonpos hQ (sub_nonpos.mpr hS1)
  have t2 : midArm θ φ a ψ * (-cos (θ - φ - ψ) - cos (θ + φ - ψ) / 2) ≤
      -((ψ - φ) * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2)) := by
    nlinarith
  have t3 : 0 ≤ cos θ * a := mul_nonneg hc ha.le
  rw [hka]
  linarith

/-- `x ↦ T(x, ψ)` is continuous on `[0, φ]` when `φ ≤ ψ` and `φ + ψ ≤ θ/2`. -/
theorem continuousOn_Tres_cut {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφψ : φ ≤ ψ)
    (hsum : φ + ψ ≤ θ / 2) : ContinuousOn (fun x => Tres θ x ψ) (Icc 0 φ) := by
  have hθπ : θ < π := by linarith [pi_pos]
  have hmaps : MapsTo (fun x : ℝ => (x, ψ)) (Icc 0 φ) (Skeleton.tri (θ / 2)) :=
    fun x hx => ⟨hx.1, by linarith [hx.2], by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have h := (continuousOn_Tres hθ₀ hθπ).comp
    (continuous_id.prodMk continuous_const).continuousOn hmaps
  exact h.congr fun x _ => by simp only [Function.comp_apply, id]

/-- Integrating `∂_φ T ≤ −s` from `0` to `φ`: `sφ ≤ T(0, ψ) − T(φ, ψ)`. -/
theorem cut_mul_le_Tres_zero {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ0 : 0 < φ)
    (hφψ : φ < ψ) (hsum : φ + ψ < θ / 2) :
    sin θ * φ ≤ Tres θ 0 ψ - Tres θ φ ψ := by
  set g : ℝ → ℝ := fun x => Tres θ x ψ + sin θ * x with hg
  have hcont := continuousOn_Tres_cut hθ₀ hθ hφψ.le hsum.le
  have hder : ∀ x ∈ interior (Icc 0 φ), ∃ D, HasDerivAt g D x ∧ D ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨D, hD, hDle⟩ := hasDerivAt_Tres_le (φ := x) (ψ := ψ) hθ₀ hθ hx.1
      (by linarith [hx.2]) (by linarith [hx.2])
    exact ⟨D + sin θ * 1, hD.add ((hasDerivAt_id' x).const_mul _), by linarith⟩
  have hanti : AntitoneOn g (Icc 0 φ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 φ)
      (hcont.add (continuousOn_const.mul continuousOn_id)) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨D, hD, -⟩ := hder x hx
      exact hD.differentiableAt.differentiableWithinAt
    · obtain ⟨D, hD, hDle⟩ := hder x hx
      rw [hD.deriv]; exact hDle
  have h := hanti ⟨le_rfl, hφ0.le⟩ ⟨hφ0.le, le_rfl⟩ hφ0.le
  simp only [hg, mul_zero, add_zero] at h
  linarith

/-- Integrating `∂_φ T < −(3/2) ψ s` from `0` to `φ` when `ψ ≥ 2/3`:
`(3/2) ψ sφ < T(0, ψ) − T(φ, ψ)`. -/
theorem cut_mul_lt_Tres_zero {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ0 : 0 < φ)
    (hφψ : φ < ψ) (hsum : φ + ψ < θ / 2) (hψ23 : 2 / 3 ≤ ψ) :
    3 / 2 * ψ * sin θ * φ < Tres θ 0 ψ - Tres θ φ ψ := by
  set g : ℝ → ℝ := fun x => Tres θ x ψ + 3 / 2 * ψ * sin θ * x with hg
  have hcont := continuousOn_Tres_cut hθ₀ hθ hφψ.le hsum.le
  have hder : ∀ x ∈ interior (Icc 0 φ), ∃ D, HasDerivAt g D x ∧ D < 0 := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨D, hD, hDlt⟩ := hasDerivAt_Tres_lt_three_halves (φ := x) (ψ := ψ) hθ₀ hθ hx.1
      (by linarith [hx.2]) (by linarith [hx.2]) hψ23
    exact ⟨D + 3 / 2 * ψ * sin θ * 1, hD.add ((hasDerivAt_id' x).const_mul _), by linarith⟩
  have hanti : StrictAntiOn g (Icc 0 φ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 φ)
      (hcont.add (continuousOn_const.mul continuousOn_id)) (fun x hx => ?_)
    obtain ⟨D, hD, hDlt⟩ := hder x hx
    rw [hD.deriv]; exact hDlt
  have h := hanti ⟨le_rfl, hφ0.le⟩ ⟨hφ0.le, le_rfl⟩ hφ0
  simp only [hg, mul_zero, add_zero] at h
  linarith

/-- `T(0, ψ) ≤ ψ²/4 (1 − c − 2ψ/3)` for `0 ≤ ψ ≤ 1 − c`, `ψ ≤ θ/2`. -/
theorem Tres_zero_le_quartic {θ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hψ0 : 0 ≤ ψ)
    (hψ : ψ ≤ θ - ψ) (hA : ψ ≤ 1 - cos θ) :
    Tres θ 0 ψ ≤ ψ ^ 2 / 4 * (1 - cos θ - 2 * ψ / 3) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  rw [Tres_zero_eq hs.ne' hψ0 hψ]
  set A := 1 - cos θ
  have hle : ∫ y in (0 : ℝ)..ψ, (1 - F1 θ y) * sin y ≤ ∫ y in (0 : ℝ)..ψ, (A - y) * y := by
    refine intervalIntegral.integral_mono_on hψ0
      (Continuous.intervalIntegrable (by have := continuous_G1 θ; unfold F1; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => ?_
    have h1 := F1_ge hθ₀ hθ hy.1
    have h2 : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2, pi_pos])
    have h3 : sin y ≤ y := sin_le hy.1
    have h4 : 0 ≤ A - y := by linarith [hy.2]
    nlinarith
  have hint : ∫ y in (0 : ℝ)..ψ, (A - y) * y = A * ψ ^ 2 / 2 - ψ ^ 3 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => A * y ^ 2 / 2 - y ^ 3 / 3) (fun y _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · ring
    · have h2 := hasDerivAt_pow 2 y
      have h3 := hasDerivAt_pow 3 y
      refine (((h2.const_mul A).div_const 2).sub (h3.div_const 3)).congr_deriv ?_
      push_cast; ring
  rw [hint] at hle
  have : ψ ^ 2 / 4 * (A - 2 * ψ / 3) = (A * ψ ^ 2 / 2 - ψ ^ 3 / 3) / 2 := by ring
  rw [this]
  linarith

end AngledSofa.FivePhase

namespace AngledSofa.Acute

open FivePhase

/-- **Theorem 10.5.1** (the bounds). For `φ* < θ ≤ π/2` there is a five-phase root `(φ, ψ, λ)`
(`GerverTypeRoot`), and it satisfies `sφ ≤ ψ²/4 (1 − c − 2ψ/3) ≤ (1 − c)³/12`,
`sφ < (1 − c)/16` and `ψ + φ < θ/2` (V1). -/
theorem thm1051Bounds : Thm1051Bounds := by
  intro θ hθ h1
  have hθ₀ : 0 < θ := φStar_pos'.trans hθ
  obtain ⟨p, hp, -⟩ := Skeleton.existsUnique (skeletonHyp_of hθ h1)
  have hc : acuteTriple θ (p.1, p.2, lamOf θ p.1 p.2) :=
    (acuteTriple_iff h1 _).mpr ⟨(cutSystem_iff hθ₀ h1 _ _).mpr hp, rfl⟩
  have hroot : GerverTypeRoot θ p.1 p.2 (lamOf θ p.1 p.2) := hc
  refine ⟨p.1, p.2, lamOf θ p.1 p.2, hroot, ?_⟩
  set φ := p.1
  set ψ := p.2
  obtain ⟨hφ, hφψ, -, -, hT⟩ := hp
  have hsum : φ + ψ < θ / 2 := root_sum_lt hθ h1 hroot
  have hA := half_le_one_sub_cos hθ h1
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  have hψ0 : 0 < ψ := by linarith
  set A := 1 - cos θ with hAdef
  have hA1 : A ≤ 1 := by linarith
  have hT0 := cut_mul_le_Tres_zero hθ₀ h1 hφ hφψ hsum
  rw [hT, sub_zero] at hT0
  have hq := Tres_zero_le_quartic (ψ := ψ) hθ₀ h1 hψ0.le (by linarith) (by linarith)
  -- the first bound
  have b1 : sin θ * φ ≤ ψ ^ 2 / 4 * (A - 2 * ψ / 3) := hT0.trans hq
  -- the second bound
  have b2 : ψ ^ 2 / 4 * (A - 2 * ψ / 3) ≤ A ^ 3 / 12 := by
    nlinarith [mul_nonneg (sq_nonneg (A - ψ)) (by linarith : (0 : ℝ) ≤ A + 2 * ψ)]
  -- the third bound, (A.7)
  have hsφ : 0 < sin θ * φ := mul_pos hs hφ
  have h32 : 3 / 2 * ψ * (sin θ * φ) < Tres θ 0 ψ := by
    by_cases hψ23 : 2 / 3 ≤ ψ
    · have := cut_mul_lt_Tres_zero hθ₀ h1 hφ hφψ hsum hψ23
      rw [hT, sub_zero] at this
      linarith
    · push Not at hψ23
      have : 3 / 2 * ψ * (sin θ * φ) < sin θ * φ := by nlinarith
      linarith
  have b3 : sin θ * φ < A / 16 := by
    by_contra hcon
    push Not at hcon
    have hA0 : 0 ≤ A := by linarith
    -- `ψ²/4 (A − 2ψ/3) ≤ A ψ²/4 − A ψ³/6 ≤ (3/2) ψ (A/16)`
    have e1 : ψ ^ 2 / 4 * (A - 2 * ψ / 3) ≤ A * (ψ ^ 2 / 4 - ψ ^ 3 / 6) := by
      nlinarith [pow_pos hψ0 3]
    have e2 : A * (ψ ^ 2 / 4 - ψ ^ 3 / 6) ≤ 3 / 2 * ψ * (A / 16) := by
      have : 0 ≤ 3 / 2 * ψ * (1 / 16) - (ψ ^ 2 / 4 - ψ ^ 3 / 6) := by
        nlinarith [mul_nonneg hψ0.le (sq_nonneg (ψ - 3 / 4))]
      nlinarith [mul_nonneg hA0 this]
    have e3 : 3 / 2 * ψ * (A / 16) ≤ 3 / 2 * ψ * (sin θ * φ) :=
      mul_le_mul_of_nonneg_left hcon (by positivity)
    linarith
  exact ⟨b1, b2, b3, by linarith⟩

end AngledSofa.Acute
