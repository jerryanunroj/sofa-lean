import SofaStatement.Tests

/-!
# Algebra of `linODE`

`linODE k r t₀ a` is the solution of `f' = k f + r` with `f t₀ = a`, written by variation of
constants.  This file proves that it is affine in the data `(r, a)`, that it is nonnegative for
nonnegative data, and how it changes when a constant is subtracted from the solution.  These are
the tools for the arm propagation of Proposition 10.2.2.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral

theorem linODE_def (k : ℝ) (r : ℝ → ℝ) (t₀ a t : ℝ) :
    linODE k r t₀ a t = exp (k * (t - t₀)) * a + ∫ x in t₀..t, exp (k * (t - x)) * r x :=
  rfl

/-- The initial value enters affinely. -/
theorem linODE_initial (k : ℝ) (r : ℝ → ℝ) (t₀ a t : ℝ) :
    linODE k r t₀ a t = exp (k * (t - t₀)) * a + linODE k r t₀ 0 t := by
  simp [linODE]

/-- Additivity in the data. -/
theorem linODE_add (k : ℝ) {r₁ r₂ : ℝ → ℝ} (h₁ : Continuous r₁) (h₂ : Continuous r₂)
    (t₀ a₁ a₂ t : ℝ) :
    linODE k (fun x => r₁ x + r₂ x) t₀ (a₁ + a₂) t =
      linODE k r₁ t₀ a₁ t + linODE k r₂ t₀ a₂ t := by
  unfold linODE
  have e : (fun x => exp (k * (t - x)) * (r₁ x + r₂ x)) =
      fun x => exp (k * (t - x)) * r₁ x + exp (k * (t - x)) * r₂ x := by
    funext x; ring
  rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Homogeneity in the data. -/
theorem linODE_const_mul (k c : ℝ) (r : ℝ → ℝ) (t₀ a t : ℝ) :
    linODE k (fun x => c * r x) t₀ (c * a) t = c * linODE k r t₀ a t := by
  unfold linODE
  have e : (fun x => exp (k * (t - x)) * (c * r x)) =
      fun x => c * (exp (k * (t - x)) * r x) := by
    funext x; ring
  rw [e, intervalIntegral.integral_const_mul]
  ring

/-- The solution with nonnegative data stays nonnegative forward in time. -/
theorem linODE_nonneg {k : ℝ} {r : ℝ → ℝ} {t₀ a t : ℝ} (ht : t₀ ≤ t) (ha : 0 ≤ a)
    (hr : ∀ x ∈ Set.Icc t₀ t, 0 ≤ r x) : 0 ≤ linODE k r t₀ a t := by
  unfold linODE
  have h1 : 0 ≤ ∫ x in t₀..t, exp (k * (t - x)) * r x :=
    intervalIntegral.integral_nonneg ht fun x hx => mul_nonneg (exp_pos _).le (hr x hx)
  have h2 : 0 ≤ exp (k * (t - t₀)) * a := mul_nonneg (exp_pos _).le ha
  linarith

/-- `k ∫_{t₀}^t e^{k (t - x)} dx = e^{k (t - t₀)} - 1`, valid also for `k = 0`. -/
theorem mul_integral_exp (k t₀ t : ℝ) :
    k * ∫ x in t₀..t, exp (k * (t - x)) = exp (k * (t - t₀)) - 1 := by
  rw [← intervalIntegral.integral_const_mul]
  have h : ∫ x in t₀..t, k * exp (k * (t - x)) =
      (-exp (k * (t - t))) - (-exp (k * (t - t₀))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -exp (k * (t - x))) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h := (((hasDerivAt_id' x).const_sub t).const_mul k).exp.neg
    refine h.congr_deriv ?_
    ring
  rw [h]
  simp only [sub_self, mul_zero, exp_zero]
  ring

/-- The solution with constant forcing `k b` and initial value `-b` is the constant `-b`. -/
theorem linODE_const_neg (k b t₀ t : ℝ) :
    linODE k (fun _ => k * b) t₀ (-b) t = -b := by
  unfold linODE
  rw [intervalIntegral.integral_mul_const]
  have := mul_integral_exp k t₀ t
  linear_combination b * this

/-- Subtracting a constant `b` from the solution of `f' = k f + r` gives the solution of
`h' = k h + (r + k b)`. -/
theorem linODE_sub_const (k : ℝ) {r : ℝ → ℝ} (hr : Continuous r) (t₀ a t b : ℝ) :
    linODE k r t₀ a t - b = linODE k (fun x => r x + k * b) t₀ (a - b) t := by
  rw [sub_eq_add_neg a b, linODE_add k hr continuous_const, linODE_const_neg]
  ring

/-- `linODE` is continuous in time for continuous forcing. -/
theorem continuous_linODE (k : ℝ) {r : ℝ → ℝ} (hr : Continuous r) (t₀ a : ℝ) :
    Continuous (linODE k r t₀ a) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_linODE k hr t₀ a t).continuousAt

end AngledSofa.FivePhase
