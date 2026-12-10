import SofaStatement.Tests
import SofaStatement.GerverFormula

/-!
# Right-angle matching equations

The continuity equation and the two coordinates of the matching equation give
Gerver's equations for the four constants. This implication needs no existence theorem.
-/

noncomputable section

namespace AngledSofa.Bridge

open AngledSofa MeasureTheory Real
open scoped unitInterval ENNReal

/-! ## Two integrals -/

theorem integral_quad_trig (p₀ p₁ p₂ q₀ q₁ q₂ a b : ℝ) :
    ∫ x in a..b, ((p₀ + p₁ * x + p₂ * x ^ 2) * sin x + (q₀ + q₁ * x + q₂ * x ^ 2) * cos x) =
      (-(p₀ + p₁ * b + p₂ * b ^ 2) * cos b + (p₁ + 2 * p₂ * b) * sin b + 2 * p₂ * cos b
        + (q₀ + q₁ * b + q₂ * b ^ 2) * sin b + (q₁ + 2 * q₂ * b) * cos b - 2 * q₂ * sin b) -
      (-(p₀ + p₁ * a + p₂ * a ^ 2) * cos a + (p₁ + 2 * p₂ * a) * sin a + 2 * p₂ * cos a
        + (q₀ + q₁ * a + q₂ * a ^ 2) * sin a + (q₁ + 2 * q₂ * a) * cos a - 2 * q₂ * sin a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -(p₀ + p₁ * x + p₂ * x ^ 2) * cos x + (p₁ + 2 * p₂ * x) * sin x + 2 * p₂ * cos x
        + (q₀ + q₁ * x + q₂ * x ^ 2) * sin x + (q₁ + 2 * q₂ * x) * cos x - 2 * q₂ * sin x)
    (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hP : ∀ c₀ c₁ c₂ : ℝ, HasDerivAt (fun x => c₀ + c₁ * x + c₂ * x ^ 2) (c₁ + 2 * c₂ * x) x := by
    intro c₀ c₁ c₂
    have h := (((hasDerivAt_id' x).const_mul c₁).const_add c₀).add
      ((hasDerivAt_pow 2 x).const_mul c₂)
    exact h.congr_deriv (by simp; ring)
  have hL : ∀ c₁ c₂ : ℝ, HasDerivAt (fun x => c₁ + 2 * c₂ * x) (2 * c₂) x := by
    intro c₁ c₂
    have h := ((hasDerivAt_id' x).const_mul (2 * c₂)).const_add c₁
    exact h.congr_deriv (by ring)
  have h := ((((((hP p₀ p₁ p₂).neg.mul (hasDerivAt_cos x)).add ((hL p₁ p₂).mul (hasDerivAt_sin x))).add
    ((hasDerivAt_cos x).const_mul (2 * p₂))).add ((hP q₀ q₁ q₂).mul (hasDerivAt_sin x))).add
    ((hL q₁ q₂).mul (hasDerivAt_cos x))).sub ((hasDerivAt_sin x).const_mul (2 * q₂))
  exact h.congr_deriv (by simp only [Pi.neg_apply]; ring)

theorem integral_affine (c₀ c₁ a b : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x) = c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => c₀ * x + c₁ * x ^ 2 / 2) (fun x _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (by ring)
  have h := ((hasDerivAt_id' x).const_mul c₀).add (((hasDerivAt_pow 2 x).const_mul c₁).div_const 2)
  exact h.congr_deriv (by simp; ring)


/-! ## The five-phase arm length at `θ = π / 2` -/

theorem tan_pi_div_two_div_two : tan (π / 2 / 2) = 1 := by
  rw [show π / 2 / 2 = π / 4 by ring, tan_pi_div_four]

theorem fI_pi_div_two (lam t : ℝ) : fI (π / 2) lam t = (1 + cos t) / 2 + lam * sin t := by
  simp [fI]

theorem gI_pi_div_two (lam t : ℝ) : gI (π / 2) lam t = -sin t / 2 + lam * cos t := by
  simp [gI, sin_pi_div_two_sub]

theorem fMid_pi_div_two (φ lam t : ℝ) :
    fMid (π / 2) φ lam t = fI (π / 2) lam φ + (t - φ) := by
  simp [fMid, linODE, tan_pi_div_two_div_two]

theorem fIV_pi_div_two (φ ψ lam t : ℝ) :
    fIV (π / 2) φ ψ lam t =
      fI (π / 2) lam φ + (π / 2 - ψ - φ) +
        ((fI (π / 2) lam φ + π / 2 - φ) * (t - (π / 2 - ψ)) - (t ^ 2 - (π / 2 - ψ) ^ 2) / 2) / 2 := by
  have hint : ∫ x in (π / 2 - ψ)..t, exp (cos (π / 2) / sin (π / 2) * (t - x)) *
        ((fMid (π / 2) φ lam (π / 2 - x) + tan (π / 2 / 2)) / (2 * sin (π / 2)) - 1 / 2) =
      ∫ x in (π / 2 - ψ)..t, ((fI (π / 2) lam φ + π / 2 - φ) / 2 + (-1 / 2) * x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [cos_pi_div_two, zero_div, zero_mul, exp_zero, one_mul, fMid_pi_div_two,
      tan_pi_div_two_div_two, sin_pi_div_two]
    ring
  rw [fIV, linODE, hint, integral_affine, cos_pi_div_two, zero_div, zero_mul, exp_zero, one_mul,
    fMid_pi_div_two]
  ring


/-! ## The spec at `θ = π / 2` implies the official spec -/

/-- **At `θ = π / 2`, `FivePhaseSpec` implies the official `ABφθSpec`** of formal-conjectures,
with `A = f(φ) - 1`, `B = f(π / 2 - φ) - 1` and the official `θ` equal to our `ψ`. -/
theorem abφθSpec_of_fivePhaseSpec {φ ψ lam : ℝ} (h : FivePhaseSpec (π / 2) φ ψ lam) :
    GerverFormula.ABφθSpec (fI (π / 2) lam φ - 1) (gI (π / 2) lam φ - 1) φ ψ := by
  have hcont := h.continuous_arm
  have hval := h.arm_values
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  rw [hval.1, tan_pi_div_two_div_two] at h3
  rw [hval.2, tan_pi_div_two_div_two] at h4
  have h2' : ψ < π / 4 := by linarith
  set f := fivePhaseArm (π / 2) φ ψ lam with hf
  set a := fI (π / 2) lam φ with ha
  -- the arm length on the three ranges that the matching equation uses
  have hfmid : ∀ x ∈ Set.Icc φ (π / 2 - ψ), f x = a + (x - φ) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · rw [hval.1]; ring
    · rw [hf, fivePhaseArm_of_mid hlt hx.2, fMid_pi_div_two]
  have hfIVr : ∀ x ∈ Set.Icc φ ψ, f (π / 2 - x) =
      (a + (π / 2 - ψ - φ) + ((a + π / 2 - φ) * ψ - (π ^ 2 / 4 - (π / 2 - ψ) ^ 2) / 2) / 2) +
        (-(a - φ) / 2) * x + (-1 / 4) * x ^ 2 := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [hf, fivePhaseArm_of_mid (by linarith) le_rfl, fMid_pi_div_two]
      ring
    · rw [hf, fivePhaseArm_of_IV (by linarith) (by linarith) (by linarith [hx.1]),
        fIV_pi_div_two]
      ring
  have hfmidr : ∀ x ∈ Set.Icc ψ (π / 2 - ψ), f (π / 2 - x) = a + (π / 2 - x - φ) := by
    intro x hx
    rw [hf, fivePhaseArm_of_mid (by linarith [hx.2]) (by linarith [hx.1]), fMid_pi_div_two]
  have hft1 : f (π / 2 - ψ) = a + (π / 2 - ψ - φ) := hfmid _ ⟨by linarith, le_rfl⟩
  -- the two integrals of the matching equation, in closed form
  have hG1 : Continuous fun x => f (π / 2 - x) * cos (π / 2 - x) + f x * cos x := by fun_prop
  have hG2 : Continuous fun x => f (π / 2 - x) * sin (π / 2 - x) - f x * sin x := by fun_prop
  have hI1 : (∫ x in (0 : ℝ)..(π / 2 - ψ), (f (π / 2 - x) * cos (π / 2 - x) + f x * cos x)) -
      ∫ x in (0 : ℝ)..φ, (f (π / 2 - x) * cos (π / 2 - x) + f x * cos x) =
      (∫ x in φ..ψ, (((a + (π / 2 - ψ - φ) +
          ((a + π / 2 - φ) * ψ - (π ^ 2 / 4 - (π / 2 - ψ) ^ 2) / 2) / 2) +
          (-(a - φ) / 2) * x + (-1 / 4) * x ^ 2) * sin x + ((a - φ) + 1 * x + 0 * x ^ 2) * cos x)) +
      ∫ x in ψ..(π / 2 - ψ), (((a + π / 2 - φ) + (-1) * x + 0 * x ^ 2) * sin x +
          ((a - φ) + 1 * x + 0 * x ^ 2) * cos x) := by
    rw [intervalIntegral.integral_interval_sub_left (hG1.intervalIntegrable _ _)
      (hG1.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hG1.intervalIntegrable φ ψ)
        (hG1.intervalIntegrable ψ (π / 2 - ψ))]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h1.le] at hx
      rw [hfIVr x hx, hfmid x ⟨hx.1, by linarith [hx.2]⟩, cos_pi_div_two_sub]
      ring
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [hfmidr x hx, hfmid x ⟨by linarith [hx.1], hx.2⟩, cos_pi_div_two_sub]
      ring
  have hI2 : (∫ x in (0 : ℝ)..(π / 2 - ψ), (f (π / 2 - x) * sin (π / 2 - x) - f x * sin x)) -
      ∫ x in (0 : ℝ)..φ, (f (π / 2 - x) * sin (π / 2 - x) - f x * sin x) =
      (∫ x in φ..ψ, ((-(a - φ) + (-1) * x + 0 * x ^ 2) * sin x + ((a + (π / 2 - ψ - φ) +
          ((a + π / 2 - φ) * ψ - (π ^ 2 / 4 - (π / 2 - ψ) ^ 2) / 2) / 2) +
          (-(a - φ) / 2) * x + (-1 / 4) * x ^ 2) * cos x)) +
      ∫ x in ψ..(π / 2 - ψ), ((-(a - φ) + (-1) * x + 0 * x ^ 2) * sin x +
          ((a + π / 2 - φ) + (-1) * x + 0 * x ^ 2) * cos x) := by
    rw [intervalIntegral.integral_interval_sub_left (hG2.intervalIntegrable _ _)
      (hG2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hG2.intervalIntegrable φ ψ)
        (hG2.intervalIntegrable ψ (π / 2 - ψ))]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h1.le] at hx
      rw [hfIVr x hx, hfmid x ⟨hx.1, by linarith [hx.2]⟩, sin_pi_div_two_sub]
      ring
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [hfmidr x hx, hfmid x ⟨by linarith [hx.1], hx.2⟩, sin_pi_div_two_sub]
      ring
  rw [integral_quad_trig, integral_quad_trig, sin_pi_div_two_sub, cos_pi_div_two_sub] at hI1 hI2
  -- coordinates of the matching equation
  have h60 := congrArg (fun v : ℝ² => v 0) h6
  have h61 := congrArg (fun v : ℝ² => v 1) h6
  simp only [innerCorner, tailB, outerCorner, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, tan_pi_div_two_div_two, sin_pi_div_two, div_one,
    one_mul, sub_sub_cancel, hft1] at h60 h61
  -- continuity at `π / 2 - φ`
  have hC := h5
  rw [fIV_pi_div_two] at hC
  -- everything in terms of `φ`, `ψ`, `lam`
  simp only [ha, fI_pi_div_two, gI_pi_div_two] at h3 h4 hI1 hI2 h60 h61 hC ⊢
  refine ⟨h0.le, h1.le, h2'.le, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · linear_combination (-2) * h61 + (-2) * hI2 + 2 * sin φ * hC
  · linear_combination (-2) * h60 + 2 * hI1 + 2 * cos φ * hC
  · linear_combination (1 / 2 : ℝ) * sin_sq_add_cos_sq φ
  · linear_combination hC

end AngledSofa.Bridge
