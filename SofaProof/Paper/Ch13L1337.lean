import Mathlib

/-!
# Lemma 13.3.7: sharing the excess turn

The width condition (13.5) of Lemma 13.3.6 is `sin φ > C (χ − π/2)₊²` with `χ = θ − φ`. With the
excess turn `η = θ − π/2` this reads `sin φ > C (η − φ)₊²`. Lemma 13.3.7 gives a sufficient
condition: the tail takes at least one share `η/(1 + C)` of the excess turn.

* `sq_le_sin_mul_tan`: `η² ≤ sin η · tan η` for `0 ≤ η < π/2`. The paper uses Cauchy–Schwarz,
  `η² ≤ ∫₀^η cos · ∫₀^η sec ≤ sin η tan η`; here we prove it by monotonicity of
  `sin x tan x − x²`, whose derivative `sin x (1 + sec² x) − 2x ≥ 2 tan x − 2x ≥ 0`.
* `sin_div_le_sin`: concavity, `sin φ ≥ sin η/(1 + C)` for `η/(1 + C) ≤ φ ≤ π/2`.
* `lemma_13_3_7`: the statement.
-/

noncomputable section

namespace AngledSofa

namespace Ch13

open Real Set

/-- `η² ≤ sin η · tan η` for `0 ≤ η < π/2`. -/
theorem sq_le_sin_mul_tan {η : ℝ} (h0 : 0 ≤ η) (h1 : η < π / 2) : η ^ 2 ≤ sin η * tan η := by
  set f : ℝ → ℝ := fun x => sin x * (sin x / cos x) - x ^ 2 with hf
  have hcos : ∀ x ∈ Icc 0 η, 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  have hder : ∀ x ∈ Icc 0 η, HasDerivAt f
      (cos x * (sin x / cos x) + sin x * ((cos x * cos x - sin x * (-sin x)) / cos x ^ 2) - 2 * x) x := by
    intro x hx
    have := ((hasDerivAt_sin x).mul ((hasDerivAt_sin x).div (hasDerivAt_cos x) (hcos x hx).ne')).sub
      (hasDerivAt_pow 2 x)
    refine this.congr_deriv ?_
    simp only [Pi.div_apply]; push_cast; ring
  have hmono : MonotoneOn f (Icc 0 η) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 η)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have hc := hcos x (Ioo_subset_Icc_self hx)
    have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
    have htan : x < sin x / cos x := by
      rw [← tan_eq_sin_div_cos]; exact lt_tan hx.1 (by linarith [hx.2])
    have hsc := sin_sq_add_cos_sq x
    have e : cos x * (sin x / cos x) + sin x * ((cos x * cos x - sin x * (-sin x)) / cos x ^ 2) -
        2 * x = sin x * (1 - 1 / cos x) ^ 2 + 2 * (sin x / cos x - x) := by
      field_simp; linear_combination (-(sin x) * cos x ^ 2 + sin x * cos x ^ 2) * hsc + sin x * hsc
    rw [e]
    have : 0 ≤ sin x * (1 - 1 / cos x) ^ 2 := by positivity
    linarith
  have := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [hf] at this
  rw [tan_eq_sin_div_cos]
  simpa using this

/-- Concavity of the sine: `sin φ ≥ sin η/(1 + C)` when `η/(1 + C) ≤ φ ≤ π/2`, `0 ≤ η ≤ π`. -/
theorem sin_div_le_sin {η φ C : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ π) (hC : 0 ≤ C)
    (hφη : η / (1 + C) ≤ φ) (hφ : φ ≤ π / 2) : sin η / (1 + C) ≤ sin φ := by
  have h1C : 0 < 1 + C := by linarith
  set t := 1 / (1 + C)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one h1C]; linarith
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have h := hconc.2 (x := η) (y := 0) ⟨hη0, hη⟩ ⟨le_rfl, pi_pos.le⟩ ht0 (by linarith : 0 ≤ 1 - t)
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero] at h
  have hmono : sin (t * η) ≤ sin φ := by
    apply sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos]) hφ
    simp only [t]; rw [one_div_mul_eq_div]; exact hφη
  calc sin η / (1 + C) = t * sin η := by simp only [t]; ring
    _ ≤ sin (t * η) := h
    _ ≤ sin φ := hmono

/-- **Lemma 13.3.7** (sharing the excess turn): with `η = θ − π/2`, the width condition (13.5),
`sin φ > C (θ − φ − π/2)₊²`, holds if `φ ≥ η/(1 + C)`, `C³ tan η < 1 + C` and `C > 0`. -/
theorem lemma_13_3_7 {θ φ C : ℝ} (hη0 : 0 < θ - π / 2) (hη : θ - π / 2 < π / 2)
    (hφ0 : 0 < φ) (hφ : φ < π / 2) (hφη : (θ - π / 2) / (1 + C) ≤ φ)
    (hC3 : C ^ 3 * tan (θ - π / 2) < 1 + C) (hC : 0 < C) :
    C * (max (θ - φ - π / 2) 0) ^ 2 < sin φ := by
  set η := θ - π / 2 with hηdef
  have h1C : 0 < 1 + C := by linarith
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_pos])
  have hsin := sin_div_le_sin hη0.le (by linarith [pi_pos]) hC.le hφη hφ.le
  have hsη : 0 < sin η := sin_pos_of_pos_of_lt_pi hη0 (by linarith [pi_pos])
  have htη : 0 < tan η := tan_pos_of_pos_of_lt_pi_div_two hη0 hη
  have hsq := sq_le_sin_mul_tan hη0.le hη
  have e : θ - φ - π / 2 = η - φ := by rw [hηdef]; ring
  rw [e]
  rcases le_or_gt (η - φ) 0 with h | h
  · rw [max_eq_right h]; simpa using hsφ
  rw [max_eq_left h.le]
  -- `η − φ ≤ Cη/(1 + C)`
  have hle : η - φ ≤ C * η / (1 + C) := by
    have : η - η / (1 + C) = C * η / (1 + C) := by field_simp; ring
    linarith
  have h2 : C * (η - φ) ^ 2 ≤ C * (C * η / (1 + C)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le hle 2) hC.le
  have h3 : C * (C * η / (1 + C)) ^ 2 ≤ C ^ 3 * (sin η * tan η) / (1 + C) ^ 2 := by
    rw [div_pow, mul_pow]
    have : C ^ 3 * η ^ 2 ≤ C ^ 3 * (sin η * tan η) := mul_le_mul_of_nonneg_left hsq (by positivity)
    calc C * (C ^ 2 * η ^ 2 / (1 + C) ^ 2) = C ^ 3 * η ^ 2 / (1 + C) ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right this (by positivity)
  have h4 : C ^ 3 * (sin η * tan η) / (1 + C) ^ 2 < sin η / (1 + C) := by
    have e2 : C ^ 3 * (sin η * tan η) / (1 + C) ^ 2 =
        (C ^ 3 * tan η / (1 + C)) * (sin η / (1 + C)) := by field_simp
    rw [e2]
    have : C ^ 3 * tan η / (1 + C) < 1 := by rw [div_lt_one h1C]; exact hC3
    have : 0 < sin η / (1 + C) := by positivity
    nlinarith
  linarith

end Ch13

end AngledSofa
