import SofaProof.FivePhase.Partials

/-!
# Differentiability of the residuals on the plane

The residuals `T` and `N` are (Fréchet) differentiable at every point of the open triangle.
We write `B(θ - φ)`, `C(θ - φ)` and `F₀` in terms of primitives of continuous functions of one
variable, and use the closed forms `Tres_eq_TC`, `Nres_eq_NC`.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral Set

/-- `linODE` through a primitive of its forcing. -/
theorem linODE_eq_prim (k : ℝ) {r : ℝ → ℝ} (hr : Continuous r) (t₀ a t : ℝ) :
    linODE k r t₀ a t = exp (k * (t - t₀)) * a + exp (k * t) *
      ((∫ x in (0 : ℝ)..t, exp (-(k * x)) * r x) - ∫ x in (0 : ℝ)..t₀, exp (-(k * x)) * r x) := by
  rw [linODE_def, intervalIntegral.integral_interval_sub_left
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← mul_assoc, ← exp_add]
  ring_nf

theorem differentiable_prim (k : ℝ) {r : ℝ → ℝ} (hr : Continuous r) :
    Differentiable ℝ (fun y => ∫ x in (0 : ℝ)..y, exp (-(k * x)) * r x) := fun y =>
  ((Continuous.integral_hasStrictDerivAt (by fun_prop) 0 y).hasDerivAt).differentiableAt

theorem differentiable_F0_zero (θ : ℝ) : Differentiable ℝ (F0 θ 0) := fun y =>
  (hasDerivAt_F0 θ 0 y).differentiableAt

theorem differentiable_Bdiag (θ : ℝ) :
    Differentiable ℝ (fun p : ℝ × ℝ => Bcoef θ p.1 p.2 (θ - p.1)) := by
  set k := cos θ / sin θ
  have hr : Continuous fun x => exp (k * (θ - x - 0)) / (2 * sin θ) := by fun_prop
  have hR := differentiable_prim k hr
  generalize hRdef : (fun y => ∫ x in (0 : ℝ)..y, exp (-(k * x)) *
    (exp (k * (θ - x - 0)) / (2 * sin θ))) = R at hR
  have e : (fun p : ℝ × ℝ => Bcoef θ p.1 p.2 (θ - p.1)) = fun p =>
      exp (-(k * p.1)) * (exp (k * ((θ - p.1) - (θ - p.2))) * exp (k * (θ - p.2 - 0)) +
        exp (k * (θ - p.1)) * (R (θ - p.1) - R (θ - p.2))) := by
    funext p
    rw [Bcoef_eq, Bcoef, linODE_eq_prim k hr, ← hRdef]
  rw [e]
  fun_prop

theorem differentiable_Cdiag (θ : ℝ) :
    Differentiable ℝ (fun p : ℝ × ℝ => Ccoef θ p.1 p.2 (θ - p.1)) := by
  set k := cos θ / sin θ
  have hr : Continuous fun x => F0 θ 0 (θ - x) / (2 * sin θ) + 1 / 2 := by
    have := continuous_F0 θ 0; fun_prop
  have hR := differentiable_prim k hr
  have hF := differentiable_F0_zero θ
  have hB := differentiable_Bdiag θ
  generalize hRdef : (fun y => ∫ x in (0 : ℝ)..y, exp (-(k * x)) *
    (F0 θ 0 (θ - x) / (2 * sin θ) + 1 / 2)) = R at hR
  have e : (fun p : ℝ × ℝ => Ccoef θ p.1 p.2 (θ - p.1)) = fun p =>
      (exp (k * ((θ - p.1) - (θ - p.2))) * F0 θ 0 (θ - p.2) +
        exp (k * (θ - p.1)) * (R (θ - p.1) - R (θ - p.2))) +
      -(exp (-(k * p.1)) * F0 θ 0 p.1) * (exp (k * p.1) * Bcoef θ p.1 p.2 (θ - p.1)) := by
    funext p
    rw [Ccoef_eq, Ccoef, linODE_eq_prim k hr, ← hRdef, Bcoef_eq θ p.1, ← mul_assoc
      (exp (k * p.1)), ← exp_add]
    simp only [k, add_neg_cancel, exp_zero, one_mul]
  rw [e]
  fun_prop

theorem differentiable_F0_two (θ : ℝ) :
    Differentiable ℝ (fun p : ℝ × ℝ => F0 θ p.1 p.2) := by
  have hF := differentiable_F0_zero θ
  have e : (fun p : ℝ × ℝ => F0 θ p.1 p.2) = fun p =>
      F0 θ 0 p.2 - exp (cos θ / sin θ * (p.2 - p.1)) * F0 θ 0 p.1 := by
    funext p; rw [F0_split θ 0 p.1 p.2]; ring
  rw [e]
  fun_prop

theorem differentiableAt_dOf {θ : ℝ} {p₀ : ℝ × ℝ}
    (hm : sin (θ - p₀.1) - Bcoef θ p₀.1 p₀.2 (θ - p₀.1) * sin p₀.1 ≠ 0) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => dOf θ p.1 p.2) p₀ := by
  have hB := differentiable_Bdiag θ
  have hC := differentiable_Cdiag θ
  have hB' := hB p₀
  have hC' := hC p₀
  unfold dOf
  fun_prop (disch := exact hm)

theorem differentiableAt_TC {θ : ℝ} {p₀ : ℝ × ℝ}
    (hm : sin (θ - p₀.1) - Bcoef θ p₀.1 p₀.2 (θ - p₀.1) * sin p₀.1 ≠ 0) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => TC θ p.1 p.2 (dOf θ p.1 p.2)) p₀ := by
  have hd := differentiableAt_dOf hm
  have hF := differentiable_F0_two θ
  unfold TC midArm
  fun_prop

theorem differentiableAt_NC {θ : ℝ} {p₀ : ℝ × ℝ}
    (hm : sin (θ - p₀.1) - Bcoef θ p₀.1 p₀.2 (θ - p₀.1) * sin p₀.1 ≠ 0) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => NC θ p.1 p.2 (dOf θ p.1 p.2)) p₀ := by
  have hd := differentiableAt_dOf hm
  have hF := differentiable_F0_two θ
  have hB := differentiable_Bdiag θ
  have hC := differentiable_Cdiag θ
  have hB' := hB p₀
  have hC' := hC p₀
  unfold NC midArm
  fun_prop

end AngledSofa.FivePhase
