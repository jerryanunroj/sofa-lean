import SofaProof.Teardrop.Contact

/-!
# The area formula of the teardrop (Section 14.3, equations (14.9), (14.10))

The proof of the area formula in Theorem 14.1.3 computes `|T_θ| = ∫₀^γ ρA dt + ℓ / 2`
(equation (14.9)), where `ℓ = A(γ)ₓ - q₀ₓ = s ρA(0)` is the common length of the two
horizontal edges (Lemma 14.2.3), and then evaluates the right side with (14.10).  Here we
prove the evaluation: the right side equals `Tarea θ` of the specification
(`Tarea_eq_integral`), using the closed form `∫₀^γ ρA = γ / (2 + c) + 2 m sin X / ν`.

We also evaluate the boundary integral `∮ x dy` over the counterclockwise boundary
(`Angle.integral_xdy`): by the contact relations the shoelace integrand is `ρA + ρC` on the
three curves and the two edges contribute `ℓ`.  What remains is the geometric statement that
the area of the convex hull is this boundary integral, stated as `TeardropAreaIdentity θ`;
`tearArea_of_identity` derives the field `tearArea` of `ObtuseBounds` from it.
-/

noncomputable section

namespace AngledSofa.Teardrop

open Real MeasureTheory

set_option linter.unusedSectionVars false

/-- An antiderivative of `ρA`. -/
def ρAint (θ t : ℝ) : ℝ :=
  t / (2 + cos θ) + m θ * (sin (ν θ * (t - (π - θ) / 2)) -
    χ θ * cos (ν θ * (t - (π - θ) / 2))) / ν θ

theorem hasDerivAt_ρAint {θ : ℝ} (hν : ν θ ≠ 0) (t : ℝ) :
    HasDerivAt (ρAint θ) (ρA θ t) t := by
  have hτ : HasDerivAt (fun t : ℝ => ν θ * (t - (π - θ) / 2)) (ν θ) t := by
    simpa using ((hasDerivAt_id t).sub_const ((π - θ) / 2)).const_mul (ν θ)
  have h := (((hasDerivAt_id t).div_const (2 + cos θ)).add
    (((hτ.sin.sub (hτ.cos.const_mul (χ θ))).const_mul (m θ)).div_const (ν θ)))
  refine h.congr_deriv ?_
  rw [ρA]
  field_simp
  ring

/-- The integrand of `∫ x dy` along the counterclockwise boundary of the teardrop: the arcs
`A`, `C` and the corner path `q`, each for `u ∈ [0, γ]` (the horizontal edges contribute
nothing to `∫ x dy`). -/
def xdy (θ u : ℝ) : ℝ :=
  Ax θ u * (ρA θ u * sin (θ + u)) + Cx θ u * (ρC θ u * sin u) +
    qx θ u * (-(ρA θ u * sin (θ + u)) - ρC θ u * sin u)

namespace Angle

variable {θ : ℝ} (h : Angle θ)
include h

/-- `∫₀^γ ρA = γ / (2 + c) + 2 m sin X / ν` (the first equation of (14.10), integrated). -/
theorem integral_ρA :
    ∫ t in (0 : ℝ)..(π - θ), ρA θ t = (π - θ) / (2 + cos θ) + 2 * m θ * sin (X θ) / ν θ := by
  have hν := h.ν_pos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_ρAint hν t)
    ((continuous_ρA θ).intervalIntegrable _ _)]
  have e1 : ν θ * (π - θ - (π - θ) / 2) = X θ := by rw [← h.ν_mul_half_gamma]; ring
  have e2 : ν θ * (0 - (π - θ) / 2) = -X θ := by rw [← h.ν_mul_half_gamma]; ring
  rw [ρAint, ρAint, e1, e2, sin_neg, cos_neg]
  field_simp
  ring

/-- **The area formula, evaluated** ((14.9) and (14.10) of Theorem 14.1.3):
`∫₀^γ ρA + ℓ / 2 = Tarea θ`, with `ℓ = A(γ)ₓ - q₀ₓ = s ρA(0)`. -/
theorem Tarea_eq_integral :
    Tarea θ = (∫ t in (0 : ℝ)..(π - θ), ρA θ t) + (A θ (π - θ) 0 - q θ 0 0) / 2 := by
  rw [h.edge_length.1, h.integral_ρA, h.ρA_zero_eq, Tarea, m, ν]
  have hs := h.sin_pos
  have hσ := h.sigmaHat_pos
  have h2 := two_add_cos_pos θ
  have hΦ := h.Φ_pos
  have hχ : χ θ = (2 + cos θ) / sigmaHat θ := by
    rw [← sigmaHat_mul_χ θ]; field_simp
  have hD : 0 < sigmaHat θ * cos (X θ) + (2 + cos θ) * sin (X θ) := by
    have := mul_pos hσ hΦ
    rw [hχ] at this
    have e : sigmaHat θ * (cos (X θ) + (2 + cos θ) / sigmaHat θ * sin (X θ)) =
        sigmaHat θ * cos (X θ) + (2 + cos θ) * sin (X θ) := by field_simp
    linarith
  rw [hχ]
  field_simp
  have hsc := sin_sq_add_cos_sq θ
  have : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith
  rw [this]
  ring

/-- **Equation (14.1)** of Theorem 14.1.3: with `a = -c`, `b = 2 - a`, `n = b + σ̂ cot X`,
`s T(θ) = (1 + 2a) / 4 + γ s / b + 3 a² / (2 b n)`. -/
theorem sin_mul_Tarea :
    sin θ * Tarea θ = (1 + 2 * -cos θ) / 4 + (π - θ) * sin θ / (2 - -cos θ) +
      3 * (-cos θ) ^ 2 /
        (2 * (2 - -cos θ) * (2 - -cos θ + sigmaHat θ * (cos (X θ) / sin (X θ)))) := by
  have hs := h.sin_pos
  have hσ := h.sigmaHat_pos
  have h2 := two_add_cos_pos θ
  have hsX := h.sin_X_pos
  have hcX := h.cos_X_nonneg
  have hD : 0 < sigmaHat θ * cos (X θ) + (2 + cos θ) * sin (X θ) := by
    have := mul_nonneg hσ.le hcX
    have := mul_pos h2 hsX
    linarith
  have hn : 2 - -cos θ + sigmaHat θ * (cos (X θ) / sin (X θ)) =
      (sigmaHat θ * cos (X θ) + (2 + cos θ) * sin (X θ)) / sin (X θ) := by
    field_simp; ring
  rw [hn, Tarea]
  have : 2 - -cos θ = 2 + cos θ := by ring
  rw [this]
  field_simp
  ring

theorem integral_ρC :
    ∫ t in (0 : ℝ)..(π - θ), ρC θ t = ∫ t in (0 : ℝ)..(π - θ), ρA θ t := by
  simp only [ρC]
  rw [intervalIntegral.integral_comp_sub_left (ρA θ) (π - θ)]
  simp

/-- The shoelace integrand `z × z'` sums to `ρA + ρC` over the three curves: by the contact
relations, `(A - q) × A' = R₁ × ρA v₁ = ρA` and `(C - q) × C' = ρC`
(proof of the area formula in Theorem 14.1.3). -/
theorem xdy_eq (u : ℝ) :
    xdy θ u = (ρA θ u + ρC θ u) / 2 +
      (((ρA θ u * cos (θ + u)) * Ay θ u + Ax θ u * (ρA θ u * sin (θ + u)) +
         ((ρC θ u * cos u) * Cy θ u + Cx θ u * (ρC θ u * sin u)) +
         ((-(ρA θ u * cos (θ + u)) - ρC θ u * cos u) * qy θ u +
           qx θ u * (-(ρA θ u * sin (θ + u)) - ρC θ u * sin u)))) / 2 := by
  have h1 := h.Ax_sub_qx u
  have h2 := h.Ay_sub_qy u
  have h3 := h.Cx_sub_qx u
  have h4 := h.Cy_sub_qy u
  have k1 : R1x θ u * sin (θ + u) - R1y θ u * cos (θ + u) = 1 := by
    unfold R1x R1y; linear_combination sin_sq_add_cos_sq (θ + u)
  have k2 : R2x θ u * sin u - R2y θ u * cos u = 1 := by
    unfold R2x R2y; linear_combination sin_sq_add_cos_sq u
  unfold xdy
  linear_combination (ρA θ u / 2) * k1 + ρC θ u / 2 * k2 +
    (ρA θ u * sin (θ + u) / 2) * h1 - (ρA θ u * cos (θ + u) / 2) * h2 +
    (ρC θ u * sin u / 2) * h3 - (ρC θ u * cos u / 2) * h4

/-- **Green's formula for the teardrop, evaluated**: `∮ x dy = ∫₀^γ ρA + ℓ / 2 = Tarea θ`
over the counterclockwise boundary (the computation (14.9) in the proof of Theorem 14.1.3). -/
theorem integral_xdy : ∫ u in (0 : ℝ)..(π - θ), xdy θ u = Tarea θ := by
  have hP : ∀ u, HasDerivAt (fun u => Ax θ u * Ay θ u + Cx θ u * Cy θ u + qx θ u * qy θ u)
      ((ρA θ u * cos (θ + u)) * Ay θ u + Ax θ u * (ρA θ u * sin (θ + u)) +
         ((ρC θ u * cos u) * Cy θ u + Cx θ u * (ρC θ u * sin u)) +
         ((-(ρA θ u * cos (θ + u)) - ρC θ u * cos u) * qy θ u +
           qx θ u * (-(ρA θ u * sin (θ + u)) - ρC θ u * sin u))) u := fun u =>
    (((hasDerivAt_Ax θ u).mul (hasDerivAt_Ay θ u)).add
      ((hasDerivAt_Cx θ u).mul (hasDerivAt_Cy θ u))).add
      ((hasDerivAt_qx θ u).mul (hasDerivAt_qy θ u))
  have hcA : Continuous (Ax θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_Ax θ t).continuousAt
  have hcAy : Continuous (Ay θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_Ay θ t).continuousAt
  have hcC : Continuous (Cx θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_Cx θ t).continuousAt
  have hcCy : Continuous (Cy θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_Cy θ t).continuousAt
  have hcq : Continuous (qx θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_qx θ t).continuousAt
  have hcqy : Continuous (qy θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_qy θ t).continuousAt
  have hρA := continuous_ρA θ
  have hρC := continuous_ρC θ
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π - θ)
    (fun u _ => hP u)
    (by apply Continuous.intervalIntegrable; fun_prop)
  simp_rw [h.xdy_eq]
  rw [intervalIntegral.integral_add (by
      apply Continuous.intervalIntegrable; fun_prop) (by
      apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_add (hρA.intervalIntegrable _ _)
      (hρC.intervalIntegrable _ _), h.integral_ρC]
  rw [hint, h.Tarea_eq_integral, h.edge_length.1, h.Ax_end, h.Ay_end, Ax_zero, Ay_zero,
    Cx_end, Cy_end, h.Cx_zero, h.Cy_zero, h.qx_end, h.qy_end, qx_zero, qy_zero]
  ring

end Angle

/-- **The remaining geometric step of the area formula** (Theorem 14.1.3, the area argument
of Proposition 13.3.5 applied to the three contacts): the area of the teardrop is the boundary
integral `∮ x dy` over its counterclockwise boundary.  It is not yet formalized; the integral
itself is evaluated in `Angle.integral_xdy`. -/
def TeardropAreaIdentity (θ : ℝ) : Prop :=
  volume (teardrop θ) = ENNReal.ofReal (∫ u in (0 : ℝ)..(π - θ), xdy θ u)

/-- The field `tearArea` of `ObtuseBounds`, from the geometric identity. -/
theorem tearArea_of_identity (hId : ∀ θ : ℝ, π / 2 ≤ θ → θ < π → TeardropAreaIdentity θ) :
    ∀ θ : ℝ, π / 2 ≤ θ → θ < π → volume (teardrop θ) = ENNReal.ofReal (Tarea θ) := by
  intro θ h₀ h₁
  rw [← (⟨h₀, h₁⟩ : Angle θ).integral_xdy]
  exact hId θ h₀ h₁

end AngledSofa.Teardrop
