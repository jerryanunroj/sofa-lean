import SofaStatement.GerverCalculus

/-!
# From the arm length to Gerver's outside contact curve

The point of contact at reflected time π/2 − t has velocity (r cos t, −r sin t).
Its terminal value is (1, 0). This determines both coordinates by integration.
-/

noncomputable section
namespace AngledSofa.Bridge
open MeasureTheory Real Set GerverFormula
local notation "L" => (Real.pi / 2)

def contactX (f : ℝ → ℝ) (t : ℝ) : ℝ := outerCorner L f (L - t) 0 + f (L - t) * cos t
def contactY (f : ℝ → ℝ) (t : ℝ) : ℝ := outerCorner L f (L - t) 1 - f (L - t) * sin t

/-- The last piece of the radius vanishes identically. -/
theorem radius_tail {A B φ ψ a : ℝ} (hp : φ ≤ ψ) (hq : ψ ≤ L / 2) (ha : L - φ ≤ a)
    (w : ℝ → ℝ) : ∫ t in (L - φ)..a, r A B φ ψ t * w t = 0 := by
  have h := integral_congr_open ha (f := fun t => r A B φ ψ t * w t) (g := fun _ => 0)
    (fun t ht => by
      simp only [r, if_neg (show ¬t ≤ φ by linarith [ht.1]),
        if_neg (show ¬t ≤ ψ by linarith [ht.1]), if_neg (show ¬t ≤ L - ψ by linarith [ht.1]),
        if_neg (not_le.mpr ht.1), zero_mul])
  simpa using h

theorem contact_tail {A B φ ψ a : ℝ} (hp : φ ≤ ψ) (hq : ψ ≤ L / 2) (ha : L - φ ≤ a) :
    x A B φ ψ a = 1 ∧ y A B φ ψ a = 0 := by
  unfold x y
  rw [intervalIntegral.integral_symm, radius_tail hp hq ha cos,
    intervalIntegral.integral_symm, radius_tail hp hq ha sin]
  simp

variable {φ ψ lam : ℝ}
local notation "F" => fivePhaseArm L φ ψ lam
local notation "A₀" => (fI L lam φ - 1)
local notation "B₀" => (gI L lam φ - 1)
local notation "R" => r A₀ B₀ φ ψ

theorem gerver_contact (h : FivePhaseSpec L φ ψ lam) (a : ℝ) (ha : a ≤ L) :
    contactX F a = x A₀ B₀ φ ψ a ∧ contactY F a = y A₀ B₀ φ ψ a := by
  have hf := h.continuous_arm
  have hx : Continuous (fun t => outerCorner L F t 0) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_outerCorner_fst L hf t).continuousAt
  have hy : Continuous (fun t => outerCorner L F t 1) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_outerCorner_snd L hf t).continuousAt
  have hcx : Continuous (contactX F) := by
    exact (hx.comp (continuous_const.sub continuous_id')).add
      ((hf.comp (continuous_const.sub continuous_id')).mul continuous_cos)
  have hcy : Continuous (contactY F) := by
    exact (hy.comp (continuous_const.sub continuous_id')).sub
      ((hf.comp (continuous_const.sub continuous_id')).mul continuous_sin)
  have hix : ∀ a b, IntervalIntegrable (fun t => R t * cos t) volume a b :=
    fun a b => (radius_integrable _ _ _ _ a b).mul_continuousOn continuous_cos.continuousOn
  have hiy : ∀ a b, IntervalIntegrable (fun t => R t * sin t) volume a b :=
    fun a b => (radius_integrable _ _ _ _ a b).mul_continuousOn continuous_sin.continuousOn
  have vx : ∫ t in a..L, R t * cos t = contactX F L - contactX F a := by
    refine integral_off_cuts hcx hix {φ, ψ, L - ψ, L - φ} ha ?_
    intro t _ hn
    have dx := (hasDerivAt_outerCorner_fst L hf (L - t)).comp_const_sub L t
    have dg := reflected_arm_deriv h t hn
    refine (dx.add (dg.mul (hasDerivAt_cos t))).congr_deriv ?_
    simp only [sub_sub_cancel, cos_pi_div_two_sub, sin_pi_div_two]
    ring
  have vy : ∫ t in a..L, -(R t * sin t) = contactY F L - contactY F a := by
    refine integral_off_cuts hcy (fun a b => (hiy a b).neg) {φ, ψ, L - ψ, L - φ} ha ?_
    intro t _ hn
    have dy := (hasDerivAt_outerCorner_snd L hf (L - t)).comp_const_sub L t
    have dg := reflected_arm_deriv h t hn
    refine (dy.sub (dg.mul (hasDerivAt_sin t))).congr_deriv ?_
    simp only [sub_sub_cancel, sin_pi_div_two_sub, sin_pi_div_two, Pi.neg_apply]
    ring
  have ex : contactX F L = 1 := by
    simp [contactX, outerCorner_zero, tan_pi_div_two_div_two]
  have ey : contactY F L = 0 := by
    simp [contactY, outerCorner_zero, fivePhaseArm_zero h.1.le]
  have ht : L - φ ≤ L := sub_le_self _ h.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hix a (L - φ)) (hix (L - φ) L),
    radius_tail h.2.1.le h.2.2.1.le ht cos, ex] at vx
  rw [intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add_adjacent_intervals (hiy a (L - φ)) (hiy (L - φ) L),
    radius_tail h.2.1.le h.2.2.1.le ht sin, ey] at vy
  unfold x y
  constructor <;> linarith

/-- Reflection of the corner path follows from the two velocity identities. -/
theorem corner_reflection {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    outerCorner L f t 0 + outerCorner L f (L - t) 0 = 1 + outerCorner L f L 0 ∧
    outerCorner L f t 1 = outerCorner L f (L - t) 1 := by
  have hc : outerCorner L f L 1 = 1 :=
    outerCorner_self_apply_one ((hf.mul continuous_sin).intervalIntegrable _ _)
  have aux (g : ℝ → ℝ) (hg : ∀ u, HasDerivAt g 0 u) : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt) (fun u => (hg u).deriv) t 0
  have hx := aux (fun u => outerCorner L f u 0 + outerCorner L f (L - u) 0) (by
    intro u
    refine ((hasDerivAt_outerCorner_fst L hf u).add
      ((hasDerivAt_outerCorner_fst L hf (L - u)).comp_const_sub L u)).congr_deriv ?_
    rw [sub_sub_cancel]
    ring)
  have hy := aux (fun u => outerCorner L f u 1 - outerCorner L f (L - u) 1) (by
    intro u
    refine ((hasDerivAt_outerCorner_snd L hf u).sub
      ((hasDerivAt_outerCorner_snd L hf (L - u)).comp_const_sub L u)).congr_deriv ?_
    rw [sub_sub_cancel]
    ring)
  simp only [sub_zero, outerCorner_zero, tan_pi_div_two_div_two, hc, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx hy
  exact ⟨hx, by linarith⟩

end AngledSofa.Bridge
