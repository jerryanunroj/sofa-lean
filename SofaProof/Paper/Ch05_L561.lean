import SofaProof.Acute.RotationBounds
import SofaProof.Acute.RotationHammersley
import SofaProof.Acute.RotationCornerReal
import SofaProof.Acute.PropA43

/-!
# Lemma 5.6.1 (The θ-Hammersley sofa), as printed

**Lemma 5.6.1** (The θ-Hammersley sofa). For `0 < θ ≤ π/2`,
`μ(θ) ≥ H(θ) := θ + cot θ + sin² θ / (θ − sin θ cos θ)`.
`H` is strictly decreasing and `sH(θ) > 2`, so `μ(θ) ≥ H(π/2) = π/2 + 2/π`. With `s = sin θ`,
`c = cos θ` and `z = θ − sc`, the gain over a niche of radius one is given by
`sH(θ) = 2 + c(2 − 2c − c²) + s(z − s)²/z`  (5.1).

## Formalization

`H` is `Acute.hammersleyH`, `μ(θ)` is `sofaConstant θ`. The bound `μ(θ) ≥ H(θ)` is
`Acute.lemma561_of Acute.lemma561Cap` (the cap-level construction `Acute.lemma561Cap` and
Theorem 5.5.5). This file adds the remaining sentences:

* `hammersleyH_strictAntiOn`: `H` is strictly decreasing on `(0, π/2]`;
* `two_lt_sin_mul_hammersleyH`: `sH(θ) > 2`;
* `hammersleyH_pi_div_two`: `H(π/2) = π/2 + 2/π`;
* `hammersleyH_pi_div_two_le_sofaConstant`: `μ(θ) ≥ H(π/2) = π/2 + 2/π`;
* `sin_mul_hammersleyH_eq`: (5.1) in the printed form;
* `lemma561_full`: all of it together.

## Proof (as printed)

`d/dθ (θ + cot θ) = 1 − csc² θ ≤ 0` and
`d/dθ (sin² θ / (θ − sin θ cos θ)) = 2 sin θ (θ cos θ − sin θ) / (θ − sin θ cos θ)² < 0`, since
`sin θ − θ cos θ = ∫₀^θ t sin t dt > 0` (here: `θ < tan θ` on `(0, π/2)`). For `sH > 2`:
`sH − 2 − (s³ − z)²/(z s³) = (1 + s²) c (s − θ c) / s³ ≥ 0`, with equality only at `θ = π/2`,
where `H(π/2) = π/2 + 2/π > 2`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory AngledSofa.Acute
open scoped ENNReal

/-- `θ cos θ < sin θ` for `0 < θ ≤ π/2` (the printed `s − θc = ∫₀^θ t sin t dt > 0`). -/
theorem l561_mul_cos_lt_sin {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : θ * cos θ < sin θ := by
  rcases hθ1.lt_or_eq with h | h
  · have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have ht := Real.lt_tan hθ0 h
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    exact ht
  · rw [h, cos_pi_div_two, sin_pi_div_two, mul_zero]; exact one_pos

/-- The derivative of `H`: `H'(θ) = 1 − 1/sin² θ + 2 sin θ (θ cos θ − sin θ)/(θ − sin θ cos θ)²`. -/
theorem l561_hasDerivAt_hammersleyH {θ : ℝ} (hs : sin θ ≠ 0) (hz : θ - sin θ * cos θ ≠ 0) :
    HasDerivAt hammersleyH (1 - 1 / sin θ ^ 2 +
      2 * sin θ * (θ * cos θ - sin θ) / (θ - sin θ * cos θ) ^ 2) θ := by
  have h1 : HasDerivAt (fun x => cos x / sin x) ((-sin θ * sin θ - cos θ * cos θ) / sin θ ^ 2) θ :=
    (hasDerivAt_cos θ).div (hasDerivAt_sin θ) hs
  have hz' : HasDerivAt (fun x => x - sin x * cos x)
      (1 - (cos θ * cos θ + sin θ * -sin θ)) θ :=
    (hasDerivAt_id θ).sub ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ))
  have hs2 : HasDerivAt (fun x => sin x * sin x) (cos θ * sin θ + sin θ * cos θ) θ :=
    (hasDerivAt_sin θ).mul (hasDerivAt_sin θ)
  have h2 := hs2.div hz' hz
  have h := ((hasDerivAt_id θ).add h1).add h2
  have hsc := sin_sq_add_cos_sq θ
  have e : hammersleyH = fun x => id x + cos x / sin x + sin x * sin x / (x - sin x * cos x) := by
    funext x; simp only [hammersleyH, id, sq]
  rw [e]
  refine h.congr_deriv ?_
  field_simp
  linear_combination ((θ - sin θ * cos θ) ^ 2 - 2 * cos θ ^ 2 * sin θ ^ 2 +
    4 * cos θ * sin θ * θ - sin θ ^ 4 - 2 * θ ^ 2) * hsc

/-- `H'(θ) < 0` for `0 < θ ≤ π/2`. -/
theorem l561_deriv_neg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    1 - 1 / sin θ ^ 2 + 2 * sin θ * (θ * cos θ - sin θ) / (θ - sin θ * cos θ) ^ 2 < 0 := by
  have hpi := pi_gt_three
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hz : 0 < θ - sin θ * cos θ := sub_pos.2 (sin_mul_cos_lt hθ0)
  have h1 : 1 - 1 / sin θ ^ 2 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : 2 * sin θ * (θ * cos θ - sin θ) / (θ - sin θ * cos θ) ^ 2 < 0 := by
    have := l561_mul_cos_lt_sin hθ0 hθ1
    apply div_neg_of_neg_of_pos _ (by positivity)
    nlinarith
  linarith

/-- **Lemma 5.6.1**: `H` is strictly decreasing on `(0, π/2]`. -/
theorem hammersleyH_strictAntiOn : StrictAntiOn hammersleyH (Ioc 0 (π / 2)) := by
  have hpi := pi_gt_three
  have hd : ∀ θ ∈ Ioc 0 (π / 2), HasDerivAt hammersleyH (1 - 1 / sin θ ^ 2 +
      2 * sin θ * (θ * cos θ - sin θ) / (θ - sin θ * cos θ) ^ 2) θ := fun θ hθ =>
    l561_hasDerivAt_hammersleyH (sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])).ne'
      (sub_pos.2 (sin_mul_cos_lt hθ.1)).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 (π / 2))
  · exact fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioc] at hθ
    rw [(hd θ ⟨hθ.1, hθ.2.le⟩).deriv]
    exact l561_deriv_neg hθ.1 hθ.2.le

/-- **Lemma 5.6.1**: `sH(θ) > 2` for `0 < θ ≤ π/2`. -/
theorem two_lt_sin_mul_hammersleyH {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    2 < sin θ * hammersleyH θ := by
  have hpi := pi_gt_three
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  rcases hθ1.lt_or_eq with hlt | heq
  · have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
    have hz : 0 < θ - sin θ * cos θ := by linarith [sin_mul_cos_lt hθ0]
    have hsc := sin_sq_add_cos_sq θ
    have hθc := l561_mul_cos_lt_sin hθ0 hθ1
    set s := sin θ
    set c := cos θ
    set z := θ - s * c
    have hq : 2 / s - z / s ^ 4 ≤ s ^ 2 / z := by
      rw [div_sub_div _ _ hs.ne' (by positivity), div_le_div_iff₀ (by positivity) hz]
      nlinarith [sq_nonneg (s ^ 3 - z), pow_pos hs 4, pow_pos hs 5]
    have hr : 0 < θ + c / s - z / s ^ 4 := by
      have e : θ + c / s - z / s ^ 4 = (1 + s ^ 2) * c * (s - θ * c) / s ^ 4 := by
        field_simp
        simp only [z]
        linear_combination (θ * s ^ 2 + θ) * hsc
      rw [e]
      have : 0 < s - θ * c := by linarith
      positivity
    have hH : hammersleyH θ = θ + c / s + s ^ 2 / z := rfl
    have h2 : 2 / s < hammersleyH θ := by rw [hH]; linarith
    rw [div_lt_iff₀ hs] at h2
    linarith
  · rw [heq, sin_pi_div_two, one_mul]
    exact two_lt_hammersleyH (by linarith) le_rfl

/-- `H(π/2) = π/2 + 2/π`. -/
theorem hammersleyH_pi_div_two : hammersleyH (π / 2) = π / 2 + 2 / π := by
  rw [hammersleyH, sin_pi_div_two, cos_pi_div_two]
  have : π ≠ 0 := pi_pos.ne'
  field_simp
  ring

/-- `H(π/2) ≤ H(θ)` for `0 < θ ≤ π/2`. -/
theorem hammersleyH_pi_div_two_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    hammersleyH (π / 2) ≤ hammersleyH θ :=
  hammersleyH_strictAntiOn.antitoneOn ⟨hθ0, hθ1⟩ ⟨by linarith [pi_pos], le_rfl⟩ hθ1

/-- **Lemma 5.6.1**: `μ(θ) ≥ H(θ)` for `0 < θ ≤ π/2` (from the cap-level construction
`lemma561Cap` and Theorem 5.5.5). -/
theorem hammersleyH_le_sofaConstant {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    ENNReal.ofReal (hammersleyH θ) ≤ sofaConstant θ :=
  lemma561_of lemma561Cap θ hθ0 hθ1

/-- **Lemma 5.6.1**: `μ(θ) ≥ H(π/2) = π/2 + 2/π` for `0 < θ ≤ π/2`. -/
theorem hammersleyH_pi_div_two_le_sofaConstant {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    ENNReal.ofReal (π / 2 + 2 / π) ≤ sofaConstant θ := by
  rw [← hammersleyH_pi_div_two]
  exact (ENNReal.ofReal_le_ofReal (hammersleyH_pi_div_two_le hθ0 hθ1)).trans
    (hammersleyH_le_sofaConstant hθ0 hθ1)

/-- **(5.1)** of Lemma 5.6.1, in the printed form: with `s = sin θ`, `c = cos θ`, `z = θ − sc`,
`sH(θ) = 2 + c(2 − 2c − c²) + s(z − s)²/z` (for `s ≠ 0`, `z ≠ 0`, which holds for
`0 < θ ≤ π/2`). -/
theorem sin_mul_hammersleyH_eq {θ : ℝ} (hs : sin θ ≠ 0) (hz : θ - sin θ * cos θ ≠ 0) :
    sin θ * hammersleyH θ = 2 + cos θ * (2 - 2 * cos θ - cos θ ^ 2) +
      sin θ * (θ - sin θ * cos θ - sin θ) ^ 2 / (θ - sin θ * cos θ) := by
  have := sin_mul_hammersleyH hs hz
  linear_combination this

/-- **Lemma 5.6.1** (The θ-Hammersley sofa), all statements, for `0 < θ ≤ π/2`:
`μ(θ) ≥ H(θ)`, `H` is strictly decreasing on `(0, π/2]`, `sH(θ) > 2`,
`μ(θ) ≥ H(π/2) = π/2 + 2/π`, and (5.1). -/
theorem lemma561_full {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    ENNReal.ofReal (hammersleyH θ) ≤ sofaConstant θ ∧
    StrictAntiOn hammersleyH (Ioc 0 (π / 2)) ∧
    2 < sin θ * hammersleyH θ ∧
    hammersleyH (π / 2) = π / 2 + 2 / π ∧
    ENNReal.ofReal (hammersleyH (π / 2)) ≤ sofaConstant θ ∧
    sin θ * hammersleyH θ = 2 + cos θ * (2 - 2 * cos θ - cos θ ^ 2) +
      sin θ * (θ - sin θ * cos θ - sin θ) ^ 2 / (θ - sin θ * cos θ) := by
  have hpi := pi_gt_three
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith)).ne'
  have hz : θ - sin θ * cos θ ≠ 0 := (sub_pos.2 (sin_mul_cos_lt hθ0)).ne'
  refine ⟨hammersleyH_le_sofaConstant hθ0 hθ1, hammersleyH_strictAntiOn,
    two_lt_sin_mul_hammersleyH hθ0 hθ1, hammersleyH_pi_div_two, ?_,
    sin_mul_hammersleyH_eq hs hz⟩
  rw [hammersleyH_pi_div_two]
  exact hammersleyH_pi_div_two_le_sofaConstant hθ0 hθ1

end AngledSofa.Paper
