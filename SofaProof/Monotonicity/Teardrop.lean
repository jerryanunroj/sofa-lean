import SofaProof.Teardrop.Basic

/-!
# The teardrop area grows with the angle (Lemma 14.3.2)

Lemma 14.3.2 states that for `π / 2 < θ < π`

  `T'(θ) = s ∫₀^γ ϱA ϱC dt > 0`,

so that the teardrop area `T` is strictly increasing on `[π / 2, π)`. The paper obtains the
formula from the area variation at balanced contacts (Lemma 9.6.7). Here we differentiate the
closed form `Tarea` of Theorem 14.1.3 directly and check that the result is the integral above,
evaluated in closed form. With `ϱA = r₀ + m φ(σ)`, `ϱC = r₀ + m φ(-σ)`,
`φ(σ) = cos νσ + χ sin νσ`, `σ = t - γ / 2` and `X = νγ / 2` (Definition 14.1.2),

  `∫₀^γ ϱA ϱC dt = γ r₀² + 4 r₀ m sin X / ν + m² ((1 - χ²) γ / 2 + (1 + χ²) sin X cos X / ν)`,

with `r₀ = 1 / (2 + c)`, `ν = σ̂ / s`, `χ = (2 + c) / σ̂` and
`m = -3c / (2 (2 + c) s² (cos X + χ sin X))`. Every term is nonnegative and the first is
positive, because `c ≤ 0`, `0 < X ≤ π / 2` (Lemma 14.1.4) and `χ ≤ 1`.

The identity between the derivative of the closed form and this expression is a polynomial
identity modulo `s² + c² = 1`, `σ̂² = 4 - c²` and `cos² X + sin² X = 1`; the certificate was
computed by reduction modulo these relations (which form a Gröbner basis).

Main results:
* `hasDerivAt_Tarea`: the derivative of `Tarea` on `[π / 2, π)`;
* `Tarea_strictMonoOn`: `Tarea` is strictly increasing on `[π / 2, π)` (Lemma 14.3.2);
* `Tarea_pos`: `Tarea > 0` on `[π / 2, π)`;
* `hT_of`: the teardrop branch of Corollary 22.2.1, `sofaConstant` strictly increasing on
  `[θc, π)`.
-/

noncomputable section

namespace AngledSofa.Monotonicity

open Real Set
open AngledSofa.Teardrop

/-- The amplitude `m` of Definition 14.1.2, written with `χ = (2 + c) / σ̂`:
`m = -3 c σ̂ / (2 (2 + c) s² (σ̂ cos X + (2 + c) sin X))`. -/
def mForm (c s σ C S : ℝ) : ℝ := -3 * c * σ / (2 * (2 + c) * s ^ 2 * (σ * C + (2 + c) * S))

/-- `s ∫₀^γ ϱA ϱC dt` in closed form, as a function of `c = cos θ`, `s = sin θ`, `σ = σ̂`,
`g = γ = π - θ`, `C = cos X`, `S = sin X`. -/
def tderivForm (c s σ g C S : ℝ) : ℝ :=
  s * (g / (2 + c) ^ 2 + 4 * mForm c s σ C S * S * s / ((2 + c) * σ) +
    mForm c s σ C S ^ 2 * ((1 - (2 + c) ^ 2 / σ ^ 2) * g / 2 +
      (1 + (2 + c) ^ 2 / σ ^ 2) * S * C * s / σ))

theorem tderivForm_pos {c s σ g C S : ℝ} (hs : 0 < s) (hc0 : c ≤ 0) (hc1 : -1 < c)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 = 4 - c ^ 2) (hg : 0 < g) (hC : 0 ≤ C) (hS : 0 < S) :
    0 < tderivForm c s σ g C S := by
  have hb : 0 < 2 + c := by linarith
  have hD : 0 < σ * C + (2 + c) * S := by positivity
  have hm : 0 ≤ mForm c s σ C S := by
    unfold mForm
    apply div_nonneg _ (by positivity)
    nlinarith
  have hχ : 0 ≤ 1 - (2 + c) ^ 2 / σ ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  unfold tderivForm
  apply mul_pos hs
  have t1 : 0 < g / (2 + c) ^ 2 := by positivity
  have t2 : 0 ≤ 4 * mForm c s σ C S * S * s / ((2 + c) * σ) := by
    apply div_nonneg _ (by positivity)
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hm) hS.le) hs.le
    exact this
  have t3 : 0 ≤ mForm c s σ C S ^ 2 * ((1 - (2 + c) ^ 2 / σ ^ 2) * g / 2 +
      (1 + (2 + c) ^ 2 / σ ^ 2) * S * C * s / σ) := by
    apply mul_nonneg (sq_nonneg _)
    apply add_nonneg (div_nonneg (mul_nonneg hχ hg.le) (by norm_num))
    positivity
  linarith

theorem hasDerivAt_sigmaHat {θ : ℝ} (h : Angle θ) :
    HasDerivAt sigmaHat (cos θ * sin θ / sigmaHat θ) θ := by
  have hf := ((hasDerivAt_cos θ).fun_pow 2).const_sub 4
  have := hf.sqrt (by
    have := h.sigmaHat_sq; have := h.sigmaHat_pos; unfold sigmaHat at *; nlinarith)
  refine this.congr_deriv ?_
  have := h.sigmaHat_pos
  unfold sigmaHat at *
  field_simp
  norm_num
  ring

theorem hasDerivAt_X {θ : ℝ} (h : Angle θ) :
    HasDerivAt X (-((4 - cos θ ^ 2) * sin θ + 3 * (π - θ) * cos θ) /
      (2 * sin θ ^ 2 * sigmaHat θ)) θ := by
  have := (((hasDerivAt_id' θ).const_sub π).fun_mul (hasDerivAt_sigmaHat h)).fun_div
    ((hasDerivAt_sin θ).const_mul 2) (mul_ne_zero two_ne_zero h.sin_ne)
  have e : X = fun i => (π - i) * sigmaHat i / (2 * sin i) := rfl
  rw [e]
  refine this.congr_deriv ?_
  have := h.sigmaHat_pos
  have hσ2 := h.sigmaHat_sq
  have := h.sin_pos
  have hsc := sin_sq_add_cos_sq θ
  field_simp
  linear_combination (-(sin θ) - (π - θ) * cos θ) * hσ2 + ((π - θ) * cos θ) * hsc

theorem denom_pos {θ : ℝ} (h : Angle θ) :
    0 < sigmaHat θ * cos (X θ) + (2 + cos θ) * sin (X θ) := by
  have := h.sigmaHat_pos
  have := h.cos_X_nonneg
  have := h.sin_X_pos
  have := two_add_cos_pos θ
  positivity

/-- The derivative of the closed-form teardrop area (Theorem 14.1.3) on `[π / 2, π)`:
`T'(θ) = s ∫₀^γ ϱA ϱC dt`, evaluated in closed form (Lemma 14.3.2). -/
theorem hasDerivAt_Tarea {θ : ℝ} (h : Angle θ) :
    HasDerivAt Tarea
      (tderivForm (cos θ) (sin θ) (sigmaHat θ) (π - θ) (cos (X θ)) (sin (X θ))) θ := by
  have hD := (denom_pos h).ne'
  have hb0 : 2 + cos θ ≠ 0 := (two_add_cos_pos θ).ne'
  have hsig := hasDerivAt_sigmaHat h
  have hX := hasDerivAt_X h
  have hg := (hasDerivAt_id' θ).const_sub π
  have hc := hasDerivAt_cos θ
  have hs := hasDerivAt_sin θ
  have hb := hc.const_add 2
  have hCX := hX.cos
  have hSX := hX.sin
  have hnum := (((hb.fun_mul ((hc.const_mul 2).const_sub 1)).fun_mul hsig).fun_mul hCX).fun_add
    (((((hc.const_mul 4).const_sub 4).fun_sub (hc.fun_pow 2)).fun_sub
      ((hc.fun_pow 3).const_mul 2)).fun_mul hSX)
  have hden := ((hs.const_mul 4).fun_mul hb).fun_mul ((hsig.fun_mul hCX).fun_add (hb.fun_mul hSX))
  have htot := (hg.fun_div hb hb0).fun_add (hnum.fun_div hden
    (mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero h.sin_ne) hb0) hD))
  refine htot.congr_deriv ?_
  have hσ := h.sigmaHat_pos
  have hσ2 := h.sigmaHat_sq
  have hsc := sin_sq_add_cos_sq θ
  have hCS := sin_sq_add_cos_sq (X θ)
  have hs0 := h.sin_ne
  unfold tderivForm mForm
  generalize cos θ = c at *
  generalize sin θ = s at *
  generalize sigmaHat θ = σ at *
  generalize cos (X θ) = C at *
  generalize sin (X θ) = S at *
  generalize π - θ = g at *
  norm_num
  field_simp
  linear_combination
    (-16 * c * s * (-C ^ 2 * c * σ ^ 3 - 2 * C ^ 2 * σ ^ 3 + 3 * C * S * c ^ 3 -
      2 * C * S * c ^ 2 * σ ^ 2 + 6 * C * S * c ^ 2 - 5 * C * S * c * σ ^ 2 - 8 * C * S * σ ^ 2 -
      S ^ 2 * c ^ 3 * σ - 6 * S ^ 2 * c ^ 2 * σ - 12 * S ^ 2 * c * σ - 8 * S ^ 2 * σ)) * hsc +
    (12 * c ^ 2 * (2 * C ^ 2 * c * s * σ + 4 * C ^ 2 * s * σ + 4 * C * S * c ^ 2 * s +
      8 * C * S * c * s + 6 * C * S * s - 3 * g * σ)) * hσ2 +
    (-72 * c ^ 3 * g * σ * (c + 2)) * hCS

/-- **Lemma 14.3.2** (The area grows with the angle): `T' > 0` on `[π / 2, π)`. -/
theorem Tarea_deriv_pos {θ : ℝ} (h : Angle θ) :
    0 < tderivForm (cos θ) (sin θ) (sigmaHat θ) (π - θ) (cos (X θ)) (sin (X θ)) :=
  tderivForm_pos h.sin_pos h.cos_nonpos h.neg_one_lt_cos h.sigmaHat_pos h.sigmaHat_sq
    h.gamma_pos h.cos_X_nonneg h.sin_X_pos

/-- **Lemma 14.3.2** (The area grows with the angle): the teardrop area `T` is strictly
increasing on `[π / 2, π)`. -/
theorem Tarea_strictMonoOn : StrictMonoOn Tarea (Ico (π / 2) π) := by
  have hA : ∀ θ ∈ Ico (π / 2) π, Angle θ := fun θ hθ => ⟨hθ.1, hθ.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun θ hθ => (hasDerivAt_Tarea (hA θ hθ)).continuousAt.continuousWithinAt) ?_
  intro θ hθ
  rw [interior_Ico] at hθ
  have h : Angle θ := ⟨hθ.1.le, hθ.2⟩
  rw [(hasDerivAt_Tarea h).deriv]
  exact Tarea_deriv_pos h

/-- `T(π / 2) = (1 + π) / 4` (Theorem 14.1.3). -/
theorem Tarea_pi_div_two : Tarea (π / 2) = (1 + π) / 4 := by
  have hσ : sigmaHat (π / 2) = 2 := by
    rw [sigmaHat, cos_pi_div_two, show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have hX : X (π / 2) = π / 2 := by
    rw [X, hσ, sin_pi_div_two]
    ring
  rw [Tarea, hX, hσ, cos_pi_div_two, sin_pi_div_two]
  ring

/-- The teardrop area is positive on `[π / 2, π)`. -/
theorem Tarea_pos {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ < π) : 0 < Tarea θ := by
  have hπ : (0 : ℝ) < (1 + π) / 4 := by linarith [pi_pos]
  rcases h0.lt_or_eq with h0 | h0
  · have := Tarea_strictMonoOn ⟨le_rfl, by linarith [pi_pos]⟩ ⟨h0.le, h1⟩ h0
    rw [Tarea_pi_div_two] at this
    linarith
  · rw [← h0, Tarea_pi_div_two]
    exact hπ

/-- Lemma 14.3.2 on the three-phase range `I₃ = [arccos (-1/3), arccos (-4/5)]`. -/
theorem Tarea_strictMonoOn_threePhaseRange : StrictMonoOn Tarea threePhaseRange := by
  refine Tarea_strictMonoOn.mono fun θ hθ => ⟨?_, ?_⟩
  · refine le_trans ?_ hθ.1
    rw [← arccos_zero]
    exact arccos_le_arccos (by norm_num)
  · exact lt_of_le_of_lt hθ.2 (arccos_lt_pi.2 (by norm_num))

/-- The teardrop branch of Corollary 22.2.1: the optimal area is strictly increasing on
`[θc, π)`, from Main Theorem (d) (`ObtuseBounds.tearOptimal`), the area formula of
Theorem 14.1.3 (`ObtuseBounds.tearArea`) and Lemma 14.3.2. -/
theorem hT_of (po : ObtuseParameters) (bo : ObtuseBounds) :
    StrictMonoOn sofaConstant (Ico θc π) := by
  have hc := pi_div_two_lt_θc po
  intro a ha b hb hab
  rw [bo.tearOptimal a ha.1 ha.2, bo.tearOptimal b hb.1 hb.2,
    bo.tearArea a (by linarith [ha.1]) ha.2, bo.tearArea b (by linarith [hb.1]) hb.2,
    ENNReal.ofReal_lt_ofReal_iff (Tarea_pos (by linarith [hb.1]) hb.2)]
  exact Tarea_strictMonoOn ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hb.1], hb.2⟩ hab

end AngledSofa.Monotonicity
