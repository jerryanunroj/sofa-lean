import SofaStatement.GerverAlgebra

/-!
# Integrating the contact velocities

The radius in Gerver's parametrization has four cuts. We split at the exceptional
points, so the identities hold even when an endpoint is exactly a cut.
-/

noncomputable section
namespace AngledSofa.Bridge
open Real MeasureTheory Set Filter GerverFormula
open scoped Topology
local notation "L" => (Real.pi / 2)

theorem integral_off_cuts {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : ∀ a b, IntervalIntegrable g volume a b) (cuts : Finset ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Ioo a b, t ∉ cuts → HasDerivAt f (g t) t) :
    ∫ t in a..b, g t = f b - f a := by
  induction cuts using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf.continuousOn
      (fun t ht => hd t ht (by simp)) (hg a b)
  | @insert c s _ ih =>
    by_cases hc : c ∈ Ioo a b
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hg a c) (hg c b)]
      have left := ih hc.1.le (fun t ht hn =>
        hd t ⟨ht.1, ht.2.trans hc.2⟩ (by simp [ht.2.ne, hn]))
      have right := ih hc.2.le (fun t ht hn =>
        hd t ⟨hc.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', hn]))
      rw [left, right]
      ring
    · exact ih hab fun t ht hn =>
        hd t ht (by simp [show t ≠ c from fun he => hc (he ▸ ht), hn])

theorem radius_integrable (A B φ ψ a b : ℝ) : IntervalIntegrable (r A B φ ψ) volume a b := by
  have split {f g : ℝ → ℝ} (c : ℝ) (hf : IntervalIntegrable f volume a b)
      (hg : IntervalIntegrable g volume a b) :
      IntervalIntegrable (fun t => if t ≤ c then f t else g t) volume a b := by
    rw [intervalIntegrable_iff] at *
    have hp := Integrable.piecewise (s := Iic c) measurableSet_Iic
      (μ := volume.restrict (uIoc a b)) (f := f) (g := g)
      hf.integrable.integrableOn hg.integrable.integrableOn
    have he : (fun t => if t ≤ c then f t else g t) = (Iic c).piecewise f g := by
      funext t
      simp [Set.piecewise]
    rw [he]
    exact hp
  unfold r
  refine split φ (f := fun _ => 1 / 2) (g := fun t => if t ≤ ψ then (1 + A + t - φ) / 2
    else if t ≤ L - ψ then A + t - φ else if t ≤ L - φ then
    B - (L - t - φ) * (1 + A) / 2 - (L - t - φ) ^ 2 / 4 else 0)
    (Continuous.intervalIntegrable (by fun_prop) a b) ?_
  refine split ψ (f := fun t => (1 + A + t - φ) / 2) (g := fun t =>
    if t ≤ L - ψ then A + t - φ else if t ≤ L - φ then
    B - (L - t - φ) * (1 + A) / 2 - (L - t - φ) ^ 2 / 4 else 0)
    (Continuous.intervalIntegrable (by fun_prop) a b) ?_
  refine split (L - ψ) (f := fun t => A + t - φ) (g := fun t =>
    if t ≤ L - φ then B - (L - t - φ) * (1 + A) / 2 - (L - t - φ) ^ 2 / 4 else 0)
    (Continuous.intervalIntegrable (by fun_prop) a b) ?_
  exact split (L - φ) (f := fun t => B - (L - t - φ) * (1 + A) / 2 - (L - t - φ) ^ 2 / 4)
    (g := fun _ => 0) (Continuous.intervalIntegrable (by fun_prop) a b)
    (Continuous.intervalIntegrable (by fun_prop) a b)

theorem integral_congr_open {a b : ℝ} (h : a ≤ b) {f g : ℝ → ℝ}
    (he : ∀ t ∈ Ioo a b, f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => he t ht

variable {φ ψ lam : ℝ}
local notation "F" => fivePhaseArm L φ ψ lam
local notation "A₀" => (fI L lam φ - 1)
local notation "B₀" => (gI L lam φ - 1)
local notation "R" => r A₀ B₀ φ ψ

/-- On the fourth phase, use continuity at the last cut to integrate backward. -/
theorem fIV_as_radius (h : FivePhaseSpec L φ ψ lam) (t : ℝ) :
    fIV L φ ψ lam t - 1 =
      B₀ - (L - t - φ) * (1 + A₀) / 2 - (L - t - φ) ^ 2 / 4 := by
  have hc := h.2.2.2.2.2.1
  rw [fIV_pi_div_two] at hc ⊢
  linear_combination hc

/-- The reflected arm has derivative r(t) − f(t) between the four cuts. -/
theorem reflected_arm_deriv (h : FivePhaseSpec L φ ψ lam) (t : ℝ)
    (hn : t ∉ ({φ, ψ, L - ψ, L - φ} : Finset ℝ)) :
    HasDerivAt (fun u => F (L - u)) (R t - F t) t := by
  have hp := h.2.1
  have hq := h.2.2.1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rcases hn with ⟨n₁, n₂, n₃, n₄⟩
  have hsin : sin L ≠ 0 := by simp
  rcases lt_or_gt_of_ne n₁ with t₁ | t₁
  · have eq : (fun u => F (L - u)) =ᶠ[𝓝 t] gI L lam := by
      filter_upwards [gt_mem_nhds t₁] with u hu
      rw [fivePhaseArm_of_gt (by linarith) (by linarith) (by linarith), sub_sub_cancel]
    refine ((hasDerivAt_gI_ode hsin lam t).congr_of_eventuallyEq eq).congr_deriv ?_
    simp [r, t₁.le, fivePhaseArm_of_le t₁.le]
  rcases lt_or_gt_of_ne n₂ with t₂ | t₂
  · have eq : (fun u => F (L - u)) =ᶠ[𝓝 t] (fun u => fIV L φ ψ lam (L - u)) := by
      filter_upwards [Ioo_mem_nhds t₁ t₂] with u hu
      exact fivePhaseArm_of_IV (by linarith [hu.2]) (by linarith [hu.2]) (by linarith [hu.1])
    refine (((hasDerivAt_fIV L φ ψ lam (L - t)).comp_const_sub L t).congr_of_eventuallyEq
      eq).congr_deriv ?_
    simp only [cos_pi_div_two, sin_pi_div_two, tan_pi_div_two_div_two, sub_sub_cancel,
      r, if_neg (not_le.mpr t₁), if_pos t₂.le, fivePhaseArm_of_mid t₁ (show t ≤ L - ψ by linarith),
      fMid_pi_div_two]
    ring
  have mid (htu : t < L - φ) :
      HasDerivAt (fun u => F (L - u)) (-1) t := by
    have eq : (fun u => F (L - u)) =ᶠ[𝓝 t] (fun u => fMid L φ lam (L - u)) := by
      filter_upwards [Ioo_mem_nhds t₂ htu] with u hu
      exact fivePhaseArm_of_mid (by linarith [hu.2]) (by linarith [hu.1])
    refine (((hasDerivAt_fMid L φ lam (L - t)).comp_const_sub L t).congr_of_eventuallyEq
      eq).congr_deriv ?_
    simp [tan_pi_div_two_div_two]
  rcases lt_or_gt_of_ne n₃ with t₃ | t₃
  · refine (mid (by linarith)).congr_deriv ?_
    rw [r, if_neg (not_le.mpr t₁), if_neg (not_le.mpr t₂), if_pos t₃.le,
      fivePhaseArm_of_mid t₁ t₃.le, fMid_pi_div_two]
    ring
  rcases lt_or_gt_of_ne n₄ with t₄ | t₄
  · refine (mid t₄).congr_deriv ?_
    rw [r, if_neg (not_le.mpr t₁), if_neg (not_le.mpr t₂), if_neg (not_le.mpr t₃), if_pos t₄.le,
      fivePhaseArm_of_IV t₁ t₃ t₄.le, ← fIV_as_radius h t]
    ring
  · have eq : (fun u => F (L - u)) =ᶠ[𝓝 t] (fun u => fI L lam (L - u)) := by
      filter_upwards [lt_mem_nhds t₄] with u hu
      exact fivePhaseArm_of_le (by linarith)
    refine (((hasDerivAt_fI_ode hsin lam (L - t)).comp_const_sub L t).congr_of_eventuallyEq
      eq).congr_deriv ?_
    rw [r, if_neg (not_le.mpr t₁), if_neg (not_le.mpr t₂), if_neg (not_le.mpr t₃),
      if_neg (not_le.mpr t₄), fivePhaseArm_of_gt t₁ t₃ t₄]
    simp

end AngledSofa.Bridge
