import SofaProof.Teardrop.AreaFormula
import SofaProof.Monotonicity.Teardrop

/-!
# The derivative of `sin θ · T(θ)` as an integral (proof of Lemma 14.3.3)

For `π/2 ≤ θ < π`, with `γ = π - θ`, `c = cos θ`, `s = sin θ`:

* `lem1433_xdy_formula`: by the contact relations of Lemma 14.1.7 the shoelace integrand
  is `ϱA sin²(θ+u) + ϱC sin² u + s ϱA ϱC (sin u cos u - sin(θ+u) cos(θ+u))`;
* `lem1433_integral_ρA_mul_ρC`, `lem1433_tderivForm_eq`: Lemma 14.3.2,
  `T'(θ) = s ∫₀^γ ϱA ϱC`, in the closed form `Monotonicity.tderivForm` of the
  derivative of `Tarea`;
* `lem1433_sinT_deriv_eq`: `c T + s T' = ∫₀^γ J`, with
  `J = s² ϱA ϱC (sin²(θ+t) + sin² t) + c (ϱA sin²(θ+t) + ϱC sin² t)`
  (the integrand used in the proof of Lemma 14.3.3).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set MeasureTheory AngledSofa.Teardrop

/-- The integrand of `(sin θ · T(θ))′` in the proof of Lemma 14.3.3. -/
def sinTIntegrand (θ t : ℝ) : ℝ :=
  sin θ ^ 2 * ρA θ t * ρC θ t * (sin (θ + t) ^ 2 + sin t ^ 2) +
    cos θ * (ρA θ t * sin (θ + t) ^ 2 + ρC θ t * sin t ^ 2)

theorem continuous_sinTIntegrand (θ : ℝ) : Continuous (sinTIntegrand θ) := by
  have := continuous_ρA θ
  have := continuous_ρC θ
  unfold sinTIntegrand
  fun_prop

/-- An antiderivative of `ϱA ϱC`. -/
def ρρint (θ t : ℝ) : ℝ :=
  (1 / (2 + cos θ)) ^ 2 * t +
    2 * (1 / (2 + cos θ)) * m θ * sin (ν θ * (t - (π - θ) / 2)) / ν θ +
    m θ ^ 2 * ((1 - χ θ ^ 2) * t / 2 +
      (1 + χ θ ^ 2) * (sin (ν θ * (t - (π - θ) / 2)) * cos (ν θ * (t - (π - θ) / 2))) /
        (2 * ν θ))

theorem ρA_eq (θ t : ℝ) : ρA θ t = 1 / (2 + cos θ) +
    m θ * (cos (ν θ * (t - (π - θ) / 2)) + χ θ * sin (ν θ * (t - (π - θ) / 2))) := rfl

theorem ρC_eq (θ t : ℝ) : ρC θ t = 1 / (2 + cos θ) +
    m θ * (cos (ν θ * (t - (π - θ) / 2)) - χ θ * sin (ν θ * (t - (π - θ) / 2))) := by
  rw [ρC, ρA]
  have : ν θ * (π - θ - t - (π - θ) / 2) = -(ν θ * (t - (π - θ) / 2)) := by ring
  rw [this, cos_neg, sin_neg]
  ring

theorem hasDerivAt_ρρint {θ : ℝ} (hν : ν θ ≠ 0) (t : ℝ) :
    HasDerivAt (ρρint θ) (ρA θ t * ρC θ t) t := by
  have hτ : HasDerivAt (fun t : ℝ => ν θ * (t - (π - θ) / 2)) (ν θ) t := by
    simpa using ((hasDerivAt_id t).sub_const ((π - θ) / 2)).const_mul (ν θ)
  have h1 := ((hasDerivAt_id t).const_mul ((1 / (2 + cos θ)) ^ 2))
  have h2 := ((hτ.sin.const_mul (2 * (1 / (2 + cos θ)) * m θ)).div_const (ν θ))
  have h3 := (((hasDerivAt_id t).const_mul (1 - χ θ ^ 2)).div_const 2).add
    (((hτ.sin.mul hτ.cos).const_mul (1 + χ θ ^ 2)).div_const (2 * ν θ))
  have h := (h1.add h2).add (h3.const_mul (m θ ^ 2))
  unfold ρρint
  refine h.congr_deriv ?_
  rw [ρA_eq, ρC_eq]
  have hs := sin_sq_add_cos_sq (ν θ * (t - (π - θ) / 2))
  generalize ν θ * (t - (π - θ) / 2) = φ at hs ⊢
  calc _ = (1 / (2 + cos θ)) ^ 2 + 2 * (1 / (2 + cos θ)) * m θ * cos φ +
        m θ ^ 2 * ((1 - χ θ ^ 2) / 2 + (1 + χ θ ^ 2) * (cos φ * cos φ - sin φ * sin φ) / 2) := by
          field_simp; ring
    _ = _ := by linear_combination (-(m θ ^ 2 * (1 - χ θ ^ 2) / 2)) * hs

variable {θ : ℝ} (h : Angle θ)
include h

/-- The shoelace integrand by the contact relations `A - q = R₁`, `C - q = R₂`
(Lemma 14.1.7). -/
theorem lem1433_xdy_formula (u : ℝ) : xdy θ u = ρA θ u * sin (θ + u) ^ 2 + ρC θ u * sin u ^ 2 +
    sin θ * ρA θ u * ρC θ u * (sin u * cos u - sin (θ + u) * cos (θ + u)) := by
  have h1 := h.Ax_sub_qx u
  have h2 := h.Cx_sub_qx u
  unfold R1x at h1
  unfold R2x at h2
  unfold xdy
  linear_combination (ρA θ u * sin (θ + u)) * h1 + (ρC θ u * sin u) * h2

/-- `∫₀^γ ϱA ϱC` in closed form. -/
theorem lem1433_integral_ρA_mul_ρC :
    ∫ t in (0 : ℝ)..(π - θ), ρA θ t * ρC θ t = ρρint θ (π - θ) - ρρint θ 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_ρρint h.ν_pos.ne' t)
    (((continuous_ρA θ).mul (continuous_ρC θ)).intervalIntegrable _ _)

/-- **Lemma 14.3.2** in the closed form of `hasDerivAt_Tarea`:
`T'(θ) = s ∫₀^γ ϱA ϱC`. -/
theorem lem1433_tderivForm_eq :
    Monotonicity.tderivForm (cos θ) (sin θ) (sigmaHat θ) (π - θ) (cos (X θ)) (sin (X θ)) =
      sin θ * ∫ t in (0 : ℝ)..(π - θ), ρA θ t * ρC θ t := by
  rw [lem1433_integral_ρA_mul_ρC h]
  have e1 : ν θ * (π - θ - (π - θ) / 2) = X θ := by rw [← h.ν_mul_half_gamma]; ring
  have e2 : ν θ * (0 - (π - θ) / 2) = -X θ := by rw [← h.ν_mul_half_gamma]; ring
  unfold ρρint
  rw [e1, e2, sin_neg, cos_neg]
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
  have hm : Monotonicity.mForm (cos θ) (sin θ) (sigmaHat θ) (cos (X θ)) (sin (X θ)) = m θ := by
    rw [Monotonicity.mForm, m, hχ]
    field_simp
  unfold Monotonicity.tderivForm
  rw [hm, ν, hχ]
  field_simp
  ring

omit h in
/-- The integrand identity `J = c · (x dy) + s² ϱA ϱC`. -/
theorem lem1433_integrand_eq (u : ℝ) : sinTIntegrand θ u =
    cos θ * (ρA θ u * sin (θ + u) ^ 2 + ρC θ u * sin u ^ 2 +
      sin θ * ρA θ u * ρC θ u * (sin u * cos u - sin (θ + u) * cos (θ + u))) +
    sin θ ^ 2 * (ρA θ u * ρC θ u) := by
  have hs1 := sin_sq_add_cos_sq θ
  have hs2 := sin_sq_add_cos_sq u
  unfold sinTIntegrand
  rw [sin_add, cos_add]
  linear_combination (sin θ * ρA θ u * ρC θ u * cos u * (cos u * sin θ + sin u * cos θ)) * hs1 +
    (sin θ ^ 2 * ρA θ u * ρC θ u) * hs2

/-- `(sin θ · T(θ))′ = c T + s T' = ∫₀^γ J` (the first step of the proof of Lemma 14.3.3). -/
theorem lem1433_sinT_deriv_eq :
    cos θ * Tarea θ + sin θ *
      Monotonicity.tderivForm (cos θ) (sin θ) (sigmaHat θ) (π - θ) (cos (X θ)) (sin (X θ)) =
      ∫ t in (0 : ℝ)..(π - θ), sinTIntegrand θ t := by
  rw [lem1433_tderivForm_eq h, ← h.integral_xdy]
  have hx : xdy θ = fun u => ρA θ u * sin (θ + u) ^ 2 + ρC θ u * sin u ^ 2 +
      sin θ * ρA θ u * ρC θ u * (sin u * cos u - sin (θ + u) * cos (θ + u)) :=
    funext (lem1433_xdy_formula h)
  have hJ : sinTIntegrand θ = fun u => cos θ * (ρA θ u * sin (θ + u) ^ 2 + ρC θ u * sin u ^ 2 +
      sin θ * ρA θ u * ρC θ u * (sin u * cos u - sin (θ + u) * cos (θ + u))) +
      sin θ ^ 2 * (ρA θ u * ρC θ u) :=
    funext lem1433_integrand_eq
  have hA := continuous_ρA θ
  have hC := continuous_ρC θ
  have e : ∫ t in (0 : ℝ)..(π - θ), sinTIntegrand θ t =
      cos θ * (∫ u in (0 : ℝ)..(π - θ), (ρA θ u * sin (θ + u) ^ 2 + ρC θ u * sin u ^ 2 +
        sin θ * ρA θ u * ρC θ u * (sin u * cos u - sin (θ + u) * cos (θ + u)))) +
      sin θ ^ 2 * ∫ u in (0 : ℝ)..(π - θ), ρA θ u * ρC θ u := by
    rw [hJ]
    simp only []
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [e, hx]
  ring

end AngledSofa.Obtuse.PatternI
