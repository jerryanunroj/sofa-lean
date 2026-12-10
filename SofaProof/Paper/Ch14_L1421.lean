import SofaProof.Obtuse.PatternII.EdgeBound

/-!
# Lemma 14.2.1 (Normalized sine)

For `0 < y ≤ π/2` put `f_y(t) = sin (y t)/sin y` on `[0, 1]`.  Then `f_y(t) ≥ t`, and `f_y(t)`
increases with `y` for `0 < t < 1`.  For `z = cos y` and `M(z) = sin y / y`,
`∫_0^1 f_y² = (y - sin y cos y)/(2 y sin² y) = (1 - z M'(z)/M(z))/2 ≤ 1/(2 + z)`  (14.4).

As a function of `z` the paper's `M` is `M(z) = sin (arccos z)/arccos z`.  The inequality and the
first identity reuse `Obtuse.LossRescale.integral_sin_sq_le` and `integral_sin_sq`; the
monotonicity uses the Wronskian identity `Obtuse.LossRescale.wronskian` (the strict decrease of
`x cot x`).
-/

noncomputable section

namespace AngledSofa

namespace Ch14

open Real Set MeasureTheory Obtuse.LossRescale

/-- The normalized sine `f_y(t) = sin (y t)/sin y`. -/
def normSine (y t : ℝ) : ℝ := sin (y * t) / sin y

/-- The paper's `M(z) = sin y / y` for `z = cos y`, as a function of `z`. -/
def normSineM (z : ℝ) : ℝ := sin (arccos z) / arccos z

/-- `x cot x` strictly decreases on `(0, π)`: `r cos r sin y > y sin r cos y` for
`0 < r < y < π`, from the Wronskian identity. -/
theorem xcot_strict {r y : ℝ} (hr : 0 < r) (hry : r < y) (hy : y < π) :
    y * sin r * cos y < r * cos r * sin y := by
  have hpos : 0 < ∫ s in (0 : ℝ)..1, sin (r * s) * sin (y * s) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun s hs => ?_) zero_lt_one
    have h1 : 0 < r * s := mul_pos hr hs.1
    have h2 : 0 < y * s := mul_pos (hr.trans hry) hs.1
    have h3 : y * s < π := by nlinarith [hs.2]
    have h4 : r * s < π := by nlinarith [hs.2]
    exact mul_pos (sin_pos_of_pos_of_lt_pi h1 h4) (sin_pos_of_pos_of_lt_pi h2 h3)
  have hw := wronskian r y
  have : 0 < y ^ 2 - r ^ 2 := by nlinarith
  nlinarith [mul_pos this hpos]

/-- **Lemma 14.2.1**, lower bound: `f_y(t) ≥ t` on `[0, 1]` (the chord). -/
theorem normSine_ge {y t : ℝ} (hy0 : 0 < y) (hy1 : y ≤ π / 2) (ht : t ∈ Icc (0 : ℝ) 1) :
    t ≤ normSine y t := by
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  rw [normSine, le_div_iff₀ hs]
  -- concavity of `sin` on `[0, π]`
  have hc := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show y ∈ Icc 0 π from ⟨hy0.le, by linarith [pi_pos]⟩) (show 0 ≤ 1 - t by linarith [ht.2])
    ht.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hc
  rw [mul_comm y t]
  linarith

/-- The derivative of `y ↦ f_y(t)`. -/
theorem hasDerivAt_normSine_y {y t : ℝ} (hs : sin y ≠ 0) :
    HasDerivAt (fun y => normSine y t)
      ((t * cos (y * t) * sin y - sin (y * t) * cos y) / sin y ^ 2) y := by
  have h1 : HasDerivAt (fun y => y * t) t y := by simpa using (hasDerivAt_id y).mul_const t
  have := h1.sin.div (hasDerivAt_sin y) hs
  refine this.congr_deriv ?_
  ring

/-- **Lemma 14.2.1**, monotonicity: for `0 < t < 1`, `f_y(t)` strictly increases with
`y ∈ (0, π/2]`. -/
theorem normSine_strictMonoOn {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun y => normSine y t) (Ioc 0 (π / 2)) := by
  have hsin : ∀ y ∈ Ioc (0 : ℝ) (π / 2), sin y ≠ 0 := fun y hy =>
    (sin_pos_of_pos_of_lt_pi hy.1 (by linarith [pi_pos, hy.2])).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (π / 2))
    (fun y hy => (hasDerivAt_normSine_y (t := t) (hsin y hy)).continuousAt.continuousWithinAt)
    fun y hy => ?_
  rw [interior_Ioc] at hy
  have hy' : y ∈ Ioc (0 : ℝ) (π / 2) := ⟨hy.1, hy.2.le⟩
  rw [(hasDerivAt_normSine_y (t := t) (hsin y hy')).deriv]
  have hu0 : 0 < y * t := mul_pos hy.1 ht.1
  have hu1 : y * t < y := by nlinarith [ht.2, hy.1]
  have key := xcot_strict hu0 hu1 (by linarith [pi_pos, hy.2])
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy.1 (by linarith [pi_pos, hy.2])
  apply div_pos _ (by positivity)
  have : 0 < y * (t * cos (y * t) * sin y - sin (y * t) * cos y) := by nlinarith
  exact pos_of_mul_pos_right this hy.1.le

/-- **Lemma 14.2.1**, (14.4), first identity: `∫_0^1 f_y² = (y - sin y cos y)/(2 y sin² y)`. -/
theorem integral_normSine_sq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ π / 2) :
    ∫ t in (0 : ℝ)..1, normSine y t ^ 2 = (y - sin y * cos y) / (2 * y * sin y ^ 2) := by
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  have e : (fun t => normSine y t ^ 2) = fun t => (1 / sin y ^ 2) * sin (y * t) ^ 2 := by
    funext t; rw [normSine, div_pow]; ring
  rw [e, intervalIntegral.integral_const_mul, integral_sin_sq hy0.ne']
  field_simp

/-- The derivative of `M(z) = sin (arccos z)/arccos z` at `z = cos y`:
`M'(z) = (1 - y z / sin y)/y²`. -/
theorem hasDerivAt_normSineM {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ π / 2) :
    HasDerivAt normSineM ((1 - y * cos y / sin y) / y ^ 2) (cos y) := by
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  have hyπ : y ≤ π := by linarith [pi_pos]
  have hac : arccos (cos y) = y := arccos_cos hy0.le hyπ
  have hz1 : cos y ≠ 1 := fun h => by
    have := hac; rw [h, arccos_one] at this; exact hy0.ne' this.symm
  have hzm : cos y ≠ -1 := fun h => by
    have := hac; rw [h, arccos_neg_one] at this; linarith [pi_pos]
  have hsq : √(1 - cos y ^ 2) = sin y := by
    rw [← sin_arccos, hac]
  have ha := hasDerivAt_arccos hzm hz1
  have hsa := ha.sin
  have hM := hsa.div ha (by rw [hac]; exact hy0.ne')
  unfold normSineM
  refine hM.congr_deriv ?_
  rw [hac, ← sin_arccos, hac]
  field_simp
  ring

/-- **Lemma 14.2.1**, (14.4): with `z = cos y` and `M(z) = sin y/y`,
`∫_0^1 f_y² = (y - sin y cos y)/(2 y sin² y) = (1 - z M'(z)/M(z))/2 ≤ 1/(2 + z)`. -/
theorem lemma_14_2_1 {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ π / 2) :
    (∀ t ∈ Icc (0 : ℝ) 1, t ≤ normSine y t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, StrictMonoOn (fun y => normSine y t) (Ioc 0 (π / 2))) ∧
    normSineM (cos y) = sin y / y ∧
    HasDerivAt normSineM (deriv normSineM (cos y)) (cos y) ∧
    (∫ t in (0 : ℝ)..1, normSine y t ^ 2) = (y - sin y * cos y) / (2 * y * sin y ^ 2) ∧
    (∫ t in (0 : ℝ)..1, normSine y t ^ 2) =
      (1 - cos y * deriv normSineM (cos y) / normSineM (cos y)) / 2 ∧
    (∫ t in (0 : ℝ)..1, normSine y t ^ 2) ≤ 1 / (2 + cos y) := by
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  have hac : arccos (cos y) = y := arccos_cos hy0.le (by linarith [pi_pos])
  have hM : normSineM (cos y) = sin y / y := by rw [normSineM, hac]
  have hD := hasDerivAt_normSineM hy0 hy1
  have hI := integral_normSine_sq hy0 hy1
  refine ⟨fun t ht => normSine_ge hy0 hy1 ht, fun t ht => normSine_strictMonoOn ht, hM,
    hD.differentiableAt.hasDerivAt, hI, ?_, ?_⟩
  · rw [hI, hD.deriv, hM]
    field_simp
    linear_combination (-y) * sin_sq_add_cos_sq y
  · have hc : 0 ≤ cos y := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hy1⟩
    have hb := integral_sin_sq_le hy0 hy1
    have e : ∫ t in (0 : ℝ)..1, normSine y t ^ 2 =
        (1 / sin y ^ 2) * ∫ t in (0 : ℝ)..1, sin (y * t) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [normSine, div_pow]; ring
    rw [e]
    calc 1 / sin y ^ 2 * ∫ t in (0 : ℝ)..1, sin (y * t) ^ 2
        ≤ 1 / sin y ^ 2 * (sin y ^ 2 / (2 + cos y)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 1 / (2 + cos y) := by field_simp

end Ch14

end AngledSofa
