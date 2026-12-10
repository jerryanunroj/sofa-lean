import SofaProof.FiveSofa.Frame

/-!
# Lemma 13.2.4 (Kinematics) for an arbitrary arm-length function

Let `f` be an arm-length function (Definition 13.2.3): continuous, with `f(0) = 1/s`, and
piecewise real-analytic.  The derivative statements hold at every time `r` where `f` and
`g = f(θ - ·)` are differentiable, that is off the finitely many breaks.  We use the general
frame of `FiveSofa/Frame.lean`: the outer corner `y = (Y1, Y2)`, the inner corner
`q = (Q1, Q2)`, the contact points `c_α = (Ca1, Ca2)`, `c_β = (Cb1, Cb2)` and the offset curves
`E_B = (EB1, EB2)`, `E_D = (ED1, ED2)`.  With
`ρ_α = -f' + (g + c f)/s` and `ρ_β = g' + (f + c g)/s`:

* (a) `c_α' = ρ_α v_α`, `c_β' = ρ_β v_β` (`lemma_13_2_4_a`);
* (b) `q' = G v_α + F v_β` (`FiveSofa.hasDerivAt_Q1`, `hasDerivAt_Q2`), and `q(0)` is the
  origin (`lemma_13_2_4_b`);
* (c) `E_B = q - s F v_α`, `E_D = q + s G v_β`, `E_B' = (1 - ρ_α) u_{t-θ}`,
  `E_D' = (1 - ρ_β) u_t` (`lemma_13_2_4_c`);
* (d) the initial points and `y₂(θ) = 1` (`lemma_13_2_4_d`);
* (e) the symmetry under `σ(p) = (2x₀ - p₁, p₂)`, `x₀ = q₁(θ/2)` (`lemma_13_2_4_e`).

**Frame.** The specification normalizes `y(0) = (τ, 1)` instead of the paper's `(0, 1)`
(`outerCorner`).  Every point here is the paper's point translated by `(τ, 0)`.  So
`q(0) = (-τ, 0)` reads `q(0) = (0, 0)`, `c_α(0) = (c/s, 0)` reads `(τ + c/s, 0)`,
`c_β(0) = (-g(0), 1)` reads `(τ - g(0), 1)`, and `E_D(0) = (-g(0), 0)` reads `(τ - g(0), 0)`.
-/

noncomputable section

namespace AngledSofa

namespace Ch13

open Real Set FiveSofa

variable {θ : ℝ} {f : ℝ → ℝ}

/-- **Lemma 13.2.4(a)**: `c_α' = ρ_α v_α` and `c_β' = ρ_β v_β`, at any time `r` where `f` and
`g = f(θ - ·)` are differentiable.  Here `v_α = (-cos (θ - r), sin (θ - r))`,
`v_β = (-cos r, -sin r)`, `ρ_α = -f' + (g + c f)/s` and `ρ_β = g' + (f + c g)/s`. -/
theorem lemma_13_2_4_a (hs : sin θ ≠ 0) (hf : Continuous f) {r fa gb : ℝ}
    (hfa : HasDerivAt f fa r) (hgb : HasDerivAt (fun t => f (θ - t)) gb r) :
    HasDerivAt (Ca1 θ f) ((-fa + (f (θ - r) + cos θ * f r) / sin θ) * -cos (θ - r)) r ∧
    HasDerivAt (Ca2 θ f) ((-fa + (f (θ - r) + cos θ * f r) / sin θ) * sin (θ - r)) r ∧
    HasDerivAt (Cb1 θ f) ((gb + (f r + cos θ * f (θ - r)) / sin θ) * -cos r) r ∧
    HasDerivAt (Cb2 θ f) ((gb + (f r + cos θ * f (θ - r)) / sin θ) * -sin r) r := by
  have hcs : HasDerivAt (fun t => cos (θ - t)) (sin (θ - r)) r := by
    have := ((hasDerivAt_id r).const_sub θ).cos
    simpa using this
  have hsn : HasDerivAt (fun t => sin (θ - t)) (-cos (θ - r)) r := by
    have := ((hasDerivAt_id r).const_sub θ).sin
    simpa using this
  have e1 : cos θ * cos (θ - r) + sin θ * sin (θ - r) = cos r := by
    rw [← cos_sub, sub_sub_cancel]
  have e2 : sin θ * cos (θ - r) - cos θ * sin (θ - r) = sin r := by
    rw [← sin_sub, sub_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (hasDerivAt_Y1 (θ := θ) hf r).add (hfa.mul hcs)
    refine h.congr_deriv ?_
    field_simp
    linear_combination f r * e1
  · have h := (hasDerivAt_Y2 (θ := θ) hf r).sub (hfa.mul hsn)
    refine h.congr_deriv ?_
    field_simp
    linear_combination f r * e2
  · have h := (hasDerivAt_Y1 (θ := θ) hf r).sub (hgb.mul (hasDerivAt_cos r))
    refine h.congr_deriv ?_
    rw [cos_sub]
    field_simp
    ring
  · have h := (hasDerivAt_Y2 (θ := θ) hf r).sub (hgb.mul (hasDerivAt_sin r))
    refine h.congr_deriv ?_
    rw [sin_sub]
    field_simp
    linear_combination f (θ - r) * cos r * sin θ * sin_sq_add_cos_sq r -
      f (θ - r) * cos r * sin θ * sin_sq_add_cos_sq r

/-- **Lemma 13.2.4(b)**: `q' = G v_α + F v_β`, for every continuous `f` and every time, and
`q(0)` is the origin (the paper's `(-τ, 0)` in its frame). -/
theorem lemma_13_2_4_b (hs : sin θ ≠ 0) (hf : Continuous f) (r : ℝ) :
    HasDerivAt (Q1 θ f) (Ga θ f r * -cos (θ - r) + Fa θ f r * -cos r) r ∧
    HasDerivAt (Q2 θ f) (Ga θ f r * sin (θ - r) + Fa θ f r * -sin r) r ∧
    Q1 θ f 0 = 0 ∧ Q2 θ f 0 = 0 := by
  refine ⟨(hasDerivAt_Q1 hs hf r).congr_deriv (by ring),
    (hasDerivAt_Q2 hs hf r).congr_deriv (by ring), ?_, ?_⟩
  · simp [Q1, Y1_zero]
  · simp [Q2, Y2_zero]

/-- **Lemma 13.2.4(c)**: `E_B = q - s F v_α`, `E_D = q + s G v_β`, and, at any time `r` where
`f` and `g` are differentiable, `E_B' = (1 - ρ_α) u_{r-θ}` and `E_D' = (1 - ρ_β) u_r`, with
`u_γ = (cos γ, sin γ)`. -/
theorem lemma_13_2_4_c (hs : sin θ ≠ 0) (hf : Continuous f) :
    (∀ t, EB1 θ f t = Q1 θ f t - sin θ * Fa θ f t * -cos (θ - t) ∧
      EB2 θ f t = Q2 θ f t - sin θ * Fa θ f t * sin (θ - t)) ∧
    (∀ t, ED1 θ f t = Q1 θ f t + sin θ * Ga θ f t * -cos t ∧
      ED2 θ f t = Q2 θ f t + sin θ * Ga θ f t * -sin t) ∧
    ∀ {r fa gb : ℝ}, HasDerivAt f fa r → HasDerivAt (fun t => f (θ - t)) gb r →
      HasDerivAt (EB1 θ f) ((1 - (-fa + (f (θ - r) + cos θ * f r) / sin θ)) * cos (r - θ)) r ∧
      HasDerivAt (EB2 θ f) ((1 - (-fa + (f (θ - r) + cos θ * f r) / sin θ)) * sin (r - θ)) r ∧
      HasDerivAt (ED1 θ f) ((1 - (gb + (f r + cos θ * f (θ - r)) / sin θ)) * cos r) r ∧
      HasDerivAt (ED2 θ f) ((1 - (gb + (f r + cos θ * f (θ - r)) / sin θ)) * sin r) r := by
  have hτ := tan_half_eq hs
  refine ⟨fun t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩, fun {r fa gb} hfa hgb => ?_⟩
  · simp only [EB1, Ca1, Q1, Fa, hτ, sin_sub, cos_sub]
    field_simp
    linear_combination (-(cos t)) * sin_sq_add_cos_sq θ
  · simp only [EB2, Ca2, Q2, Fa, hτ, sin_sub, cos_sub]
    field_simp
    linear_combination (-(sin t)) * sin_sq_add_cos_sq θ
  · simp only [ED1, Cb1, Q1, Ga, hτ]
    field_simp
    ring
  · simp only [ED2, Cb2, Q2, Ga, hτ]
    field_simp
    ring
  obtain ⟨ha1, ha2, hb1, hb2⟩ := lemma_13_2_4_a hs hf hfa hgb
  have hsn : HasDerivAt (fun t => sin (θ - t)) (-cos (θ - r)) r := by
    have := ((hasDerivAt_id r).const_sub θ).sin
    simpa using this
  have hcs : HasDerivAt (fun t => cos (θ - t)) (sin (θ - r)) r := by
    have := ((hasDerivAt_id r).const_sub θ).cos
    simpa using this
  have c1 : cos (r - θ) = cos (θ - r) := by rw [← cos_neg, neg_sub]
  have s1 : sin (r - θ) = -sin (θ - r) := by rw [← sin_neg, neg_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ha1.sub hsn).congr_deriv (by rw [c1]; ring)
  · exact (ha2.sub hcs).congr_deriv (by rw [s1]; ring)
  · exact (hb1.add (hasDerivAt_sin r)).congr_deriv (by ring)
  · exact (hb2.sub (hasDerivAt_cos r)).congr_deriv (by ring)

/-- **Lemma 13.2.4(d)**: the initial points `c_α(0)`, `c_β(0)`, `E_D(0)` and `y₂(θ) = 1`, for an
arm-length function (`f(0) = 1/s`).  In the specification's frame these are the paper's
`(c/s, 0)`, `(-g(0), 1)`, `(-g(0), 0)` translated by `(τ, 0)`. -/
theorem lemma_13_2_4_d (hs : sin θ ≠ 0) (hf : Continuous f) (hf0 : f 0 = 1 / sin θ) :
    Ca1 θ f 0 = tan (θ / 2) + cos θ / sin θ ∧ Ca2 θ f 0 = 0 ∧
    Cb1 θ f 0 = tan (θ / 2) - f θ ∧ Cb2 θ f 0 = 1 ∧
    ED1 θ f 0 = tan (θ / 2) - f θ ∧ ED2 θ f 0 = 0 ∧ Y2 θ f θ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Y2_self hf⟩
  · simp only [Ca1, Y1_zero, sub_zero, hf0]; field_simp
  · simp only [Ca2, Y2_zero, sub_zero, hf0]; field_simp; ring
  · simp [Cb1, Y1_zero]
  · simp [Cb2, Y2_zero]
  · simp [ED1, Cb1, Y1_zero]
  · simp [ED2, Cb2, Y2_zero]

/-- **Lemma 13.2.4(e) (Symmetry)**: with `x₀ = q₁(θ/2)` and `σ(p) = (2x₀ - p₁, p₂)`,
`σq(t) = q(θ - t)`, `σy(t) = y(θ - t)`, `σc_β(t) = c_α(θ - t)` and `σE_D(t) = E_B(θ - t)`.
The linear part `σ₀(x, y) = (-x, y)` maps `u_β(t)`, `v_β(t)` to `u_α(θ - t)`, `-v_α(θ - t)`. -/
theorem lemma_13_2_4_e (hs : sin θ ≠ 0) (hf : Continuous f) :
    Mid θ f = 2 * Q1 θ f (θ / 2) ∧
    (∀ t, 2 * Q1 θ f (θ / 2) - Q1 θ f t = Q1 θ f (θ - t) ∧ Q2 θ f t = Q2 θ f (θ - t)) ∧
    (∀ t, 2 * Q1 θ f (θ / 2) - Y1 θ f t = Y1 θ f (θ - t) ∧ Y2 θ f t = Y2 θ f (θ - t)) ∧
    (∀ t, 2 * Q1 θ f (θ / 2) - Cb1 θ f t = Ca1 θ f (θ - t) ∧ Cb2 θ f t = Ca2 θ f (θ - t)) ∧
    (∀ t, 2 * Q1 θ f (θ / 2) - ED1 θ f t = EB1 θ f (θ - t) ∧ ED2 θ f t = EB2 θ f (θ - t)) ∧
    (∀ t, (-(-sin t), cos t) = (sin (θ - (θ - t)), cos (θ - (θ - t))) ∧
      (-(-cos t), -sin t) = (-(-cos (θ - (θ - t))), -sin (θ - (θ - t)))) := by
  have hm : Mid θ f = 2 * Q1 θ f (θ / 2) := by
    have := Q1_sub hs hf (θ := θ) (f := f) (θ / 2)
    rw [show θ - θ / 2 = θ / 2 by ring] at this
    linarith
  refine ⟨hm, fun t => ⟨?_, (Q2_sub hs hf t).symm⟩, fun t => ⟨?_, (Y2_sub hf t).symm⟩,
    fun t => ⟨?_, Cb2_eq hf t⟩, fun t => ⟨?_, ED2_eq hf t⟩, fun t => ?_⟩
  · rw [Q1_sub hs hf, hm]
  · rw [Y1_sub hf, hm]
  · rw [Cb1_eq hf, hm]; ring
  · rw [ED1_eq hf, hm]; ring
  · simp only [sub_sub_cancel, neg_neg, and_self]

end Ch13

end AngledSofa
