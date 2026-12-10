import SofaStatement.Challenge

/-!
# Monotonicity of the one-phase area (Corollary 22.2.1, one-phase branch)

On the one-phase branch `0 < θ ≤ φ*` the optimal area is
`A₁(θ) = (e^{θ cot θ} - sin² θ) / (sin θ cos² θ) - θ / cos θ` (Main Theorem (a)). The proof of
Corollary 22.2.1 obtains `µ'(θ) = -s ∫_I F G dt < 0` from the variation formula with the
contact coefficients of Proposition 8.4.1. Here we verify the sign directly from the closed form.
With `s = sin θ`, `c = cos θ` and `u = θ c / s`,

  `A₁'(θ) = (e^u (2 s³ - θ c) - s³ (2 + θ s c)) / (s³ c³)`,

and for `0 < θ < π / 2` (so `u > 0` and `0 < s² < 1`) the numerator is
`s (s² (e^u (2 - u) - 2 - u) - u (1 - s²) (e^u - s²)) < 0`, by the elementary inequality
`e^u (2 - u) < 2 + u` for `u > 0`. Hence `A₁` is strictly decreasing on all of `(0, π / 2)`.
It is also positive there, since `e^u ≥ 1 + u` gives `s c² A₁ ≥ c² (1 + u) > 0`.

Main results:
* `A₁_strictAntiOn`: `A₁` is strictly decreasing on `(0, π / 2)`;
* `A₁_pos`: `A₁ > 0` on `(0, π / 2)`;
* `h₁_of`: the optimal area is strictly decreasing on `(0, φ*]`.
-/

noncomputable section

namespace AngledSofa.Monotonicity

open Real Set

/-- The derivative of `A₁`, in simplified form. -/
def A₁deriv (θ : ℝ) : ℝ :=
  (exp (θ * (cos θ / sin θ)) * (2 * sin θ ^ 3 - θ * cos θ) -
    sin θ ^ 3 * (2 + θ * sin θ * cos θ)) / (sin θ ^ 3 * cos θ ^ 3)

theorem hasDerivAt_A₁ {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) :
    HasDerivAt A₁ (A₁deriv θ) θ := by
  have hu := (hasDerivAt_id' θ).fun_mul ((hasDerivAt_cos θ).fun_div (hasDerivAt_sin θ) hs)
  have h := ((hu.exp.fun_sub ((hasDerivAt_sin θ).fun_pow 2)).fun_div
    ((hasDerivAt_sin θ).fun_mul ((hasDerivAt_cos θ).fun_pow 2))
    (mul_ne_zero hs (pow_ne_zero 2 hc))).fun_sub
    ((hasDerivAt_id' θ).fun_div (hasDerivAt_cos θ) hc)
  have e : A₁ = fun i => (rexp (i * (cos i / sin i)) - sin i ^ 2) / (sin i * cos i ^ 2) -
      i / cos i := rfl
  rw [e]
  refine h.congr_deriv ?_
  have hsc := sin_sq_add_cos_sq θ
  unfold A₁deriv
  norm_num
  field_simp
  linear_combination (-(rexp (θ * cos θ / sin θ)) * cos θ * θ - 2 * sin θ ^ 3) * hsc

/-- The elementary inequality `e^u (2 - u) < 2 + u` for `u > 0`. -/
theorem exp_mul_two_sub_lt {u : ℝ} (hu : 0 < u) : exp u * (2 - u) < 2 + u := by
  let h : ℝ → ℝ := fun x => 2 + x - exp x * (2 - x)
  have hd : ∀ x, HasDerivAt h (1 - exp x * (1 - x)) x := by
    intro x
    have := ((hasDerivAt_id' x).const_add 2).fun_sub
      ((hasDerivAt_exp x).fun_mul ((hasDerivAt_id' x).const_sub 2))
    refine this.congr_deriv ?_
    ring
  have hmono : StrictMonoOn h (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have h1 : -x + 1 < exp (-x) := add_one_lt_exp (by linarith [mem_Ioi.1 hx])
    have h2 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    have h3 := exp_pos x
    nlinarith
  have := hmono (mem_Ici.2 le_rfl) (le_of_lt hu : (0 : ℝ) ≤ u) hu
  simp only [h] at this
  norm_num at this
  linarith

theorem A₁deriv_neg {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : A₁deriv θ < 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := sin_sq_add_cos_sq θ
  set u := θ * (cos θ / sin θ) with hu_def
  have hu : 0 < u := by positivity
  have hθc : θ * cos θ = u * sin θ := by rw [hu_def]; field_simp
  set E := exp u
  have hE : 1 < E := by have := add_one_lt_exp hu.ne'; linarith
  have hK := exp_mul_two_sub_lt hu
  have hnum : E * (2 * sin θ ^ 3 - θ * cos θ) - sin θ ^ 3 * (2 + θ * sin θ * cos θ) =
      sin θ * (sin θ ^ 2 * (E * (2 - u) - 2 - u) - u * cos θ ^ 2 * (E - sin θ ^ 2)) := by
    linear_combination (-(E + sin θ ^ 4)) * hθc + (u * sin θ * (E - sin θ ^ 2)) * hsc
  unfold A₁deriv
  rw [hnum]
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply mul_neg_of_pos_of_neg hs
  have hs2 : sin θ ^ 2 < E := by nlinarith
  have : 0 < u * cos θ ^ 2 * (E - sin θ ^ 2) := by
    have := sub_pos.2 hs2
    positivity
  have : sin θ ^ 2 * (E * (2 - u) - 2 - u) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- `A₁` is strictly decreasing on `(0, π / 2)`; this gives the one-phase branch of
Corollary 22.2.1. -/
theorem A₁_strictAntiOn : StrictAntiOn A₁ (Ioo 0 (π / 2)) := by
  have hd : ∀ θ ∈ Ioo 0 (π / 2), HasDerivAt A₁ (A₁deriv θ) θ := fun θ hθ =>
    hasDerivAt_A₁ (sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])).ne'
      (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (π / 2))
    (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt) ?_
  intro θ hθ
  rw [interior_Ioo] at hθ
  rw [(hd θ hθ).deriv]
  exact A₁deriv_neg hθ.1 hθ.2

/-- The one-phase area is positive on `(0, π / 2)`. -/
theorem A₁_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : 0 < A₁ θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := sin_sq_add_cos_sq θ
  set u := θ * (cos θ / sin θ) with hu_def
  have hu : 0 < u := by positivity
  have hθc : θ * cos θ = u * sin θ := by rw [hu_def]; field_simp
  have hE : u + 1 ≤ exp u := add_one_le_exp u
  have hA : A₁ θ = (exp u - sin θ ^ 2 - θ * sin θ * cos θ) / (sin θ * cos θ ^ 2) := by
    unfold A₁
    rw [← hu_def]
    field_simp
  rw [hA]
  apply div_pos _ (by positivity)
  have : θ * sin θ * cos θ = u * sin θ ^ 2 := by linear_combination sin θ * hθc
  rw [this]
  nlinarith [mul_pos hu (pow_pos hc 2)]

/-- The one-phase branch of Corollary 22.2.1: the optimal area is strictly decreasing on
`(0, φ*]`, from Main Theorem (a) (`AcuteBounds.one`) and `A₁_strictAntiOn`. -/
theorem h₁_of (pa : AcuteParameters) (ba : AcuteBounds) :
    StrictAntiOn sofaConstant (Ioc 0 φStar) := by
  have hφ := φStar_lt_pi_div_two pa
  intro a ha b hb hab
  rw [(ba.one a ha.1 ha.2).2.2, (ba.one b hb.1 hb.2).2.2,
    ENNReal.ofReal_lt_ofReal_iff (A₁_pos ha.1 (by linarith [ha.2]))]
  exact A₁_strictAntiOn ⟨ha.1, by linarith [ha.2]⟩ ⟨hb.1, by linarith [hb.2]⟩ hab

end AngledSofa.Monotonicity
