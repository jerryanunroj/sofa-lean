import SofaProof.Acute.FiveCapIsCap
import SofaProof.Acute.PhaseCubic

/-!
# The width condition (W-G) for the five-phase cap (Proposition A.4.3, first half)

`fiveWidth : FiveWidth`: at every five-phase root, `φ* < θ ≤ π/2`, the five-phase cap
satisfies (W), `a(φ) + b(χ) > 2 + 2 cos χ`.

* Proposition 10.3.1(c): `a(φ) + b(χ) = ℓ_bot sin χ` with
  `ℓ_bot = 2 c_α(φ)₁ − M = (2/s)(c + ∫_0^θ f cos)` (`width_sum`). The contact `c_α` stays
  at the floor point `c_α(0)` during phase I, and the outer corner satisfies
  `y₁(θ) − y₁(0) = −(2/s) ∫_0^θ f cos`.
* "Available width" in the proof of Proposition A.4.3: `f ≥ 1/s` on `[0, θ]`, and on phases
  II–III `f(t) ≥ 1/s + (t − φ)`. Since `φ + θ/2 ≤ θ − ψ` by (V1), this gives
  `∫_0^θ f cos ≥ 1 + cos(φ + θ/2) θ²/8` (`integral_arm_cos_ge`).
* "Cost of moving the switch": with the cubic bound `sφ ≤ (1 − c)³/12` (`Acute.root_cubic`),
  the elementary estimate `width_numeric` closes the gap.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

namespace Setup

open Real Set Sofa MeasureTheory FivePhase intervalIntegral
open scoped RealInnerProductSpace

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-- `y₁(θ) − y₁(0) = −(2/s) ∫_0^θ f cos`. -/
theorem Y1_self_sub_zero :
    Y1 θ 𝔣 θ - Y1 θ 𝔣 0 = -(2 / sin θ) * ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
  have hf := S.hf
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => 𝔣 t * cos t) volume a b :=
    fun a b => (hf.mul continuous_cos).intervalIntegrable a b
  have hsym : ∫ t in (0 : ℝ)..θ, 𝔣 (θ - t) * cos (θ - t) = ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
    have := intervalIntegral.integral_comp_sub_left (fun x => 𝔣 x * cos x) (a := 0) (b := θ) θ
    simpa using this
  have hc1 : Continuous fun x => 𝔣 (θ - x) * cos (θ - x) := by fun_prop
  have hc2 : Continuous fun x => 𝔣 x * cos x := by fun_prop
  have hsum2 : ∫ x in (0 : ℝ)..θ, (𝔣 (θ - x) * cos (θ - x) + 𝔣 x * cos x) =
      2 * ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      hsym]; ring
  have hd : ∫ x in (0 : ℝ)..θ, -(𝔣 (θ - x) * cos (θ - x) + 𝔣 x * cos x) / sin θ =
      Y1 θ 𝔣 θ - Y1 θ 𝔣 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Y1 (θ := θ) hf t)
      ((hc1.add hc2).neg.div_const _ |>.intervalIntegrable _ _)
  rw [← hd, intervalIntegral.integral_div, intervalIntegral.integral_neg, hsum2]
  ring

/-- **Proposition 10.3.1(c)**: `a(φ) + b(χ) = (2/s)(c + ∫_0^θ f cos) sin χ`. -/
theorem width_sum :
    supportFn (Acute.fiveCap θ φ ψ lam) (Acute.al θ φ) +
        supportFn (Acute.fiveCap θ φ ψ lam) (Acute.be (θ - φ)) =
      2 / sin θ * (cos θ + ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t) * sin (θ - φ) := by
  have hs := S.hs.ne'
  have hφ : φ ∈ Icc 0 θ := ⟨S.φpos.le, by linarith [S.φ_lt_θφ, S.φpos]⟩
  have hχ : θ - φ ∈ Icc 0 θ := ⟨by linarith [S.φ_lt_θφ, S.φpos], by linarith [S.φpos]⟩
  rw [S.supportFn_al hφ, S.supportFn_be hχ]
  have h1 := aval_Ca_self θ 𝔣 φ
  have h2 := bval_Cb_self θ 𝔣 (θ - φ)
  rw [Cb1_eq S.hf, Cb2_eq S.hf, sub_sub_cancel] at h2
  unfold aval at h1
  unfold bval at h2
  rw [S.Ca2_phi] at h1 h2
  have hC := (S.Ca_const ⟨S.φpos.le, le_rfl⟩).1
  have hC0 : Ca1 θ 𝔣 0 = tan (θ / 2) + cos θ / sin θ := by
    simp only [Ca1, Y1_zero, sub_zero, S.arm_zero]; ring
  have hY := S.Y1_self_sub_zero
  have hMid : Mid θ 𝔣 = Y1 θ 𝔣 0 + Y1 θ 𝔣 θ := rfl
  rw [hMid, Y1_zero] at h2
  rw [Y1_zero] at hY
  set I := ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t
  have e : 2 / sin θ * (cos θ + I) = 2 * Ca1 θ 𝔣 φ - (tan (θ / 2) + Y1 θ 𝔣 θ) := by
    rw [hC, hC0]
    have : Y1 θ 𝔣 θ = tan (θ / 2) - 2 / sin θ * I := by linarith
    rw [this]; field_simp; ring
  rw [e]
  linear_combination -h1 - h2

/-- `f ≥ 1/s` on `[0, θ]`. -/
theorem arm_ge_inv {t : ℝ} (ht : t ∈ Icc 0 θ) : 1 / sin θ ≤ 𝔣 t := by
  rw [← S.arm_zero]
  exact S.strictMonoOn_arm.monotoneOn ⟨le_rfl, S.h0.le⟩ ht ht.1

/-- On phases II–III, `f(t) ≥ 1/s + (t − φ)`. -/
theorem arm_ge_mid {t : ℝ} (ht : t ∈ Icc φ (θ - ψ)) : 1 / sin θ + (t - φ) ≤ 𝔣 t := by
  have hφ : φ ∈ Icc 0 θ := ⟨S.φpos.le, by linarith [S.φ_lt_θφ, S.φpos]⟩
  have hfφ := S.arm_ge_inv hφ
  rcases ht.1.lt_or_eq with h | h
  · rw [S.arm_mid h ht.2]
    have e := fMid_sub_tan_half S.hs.ne' φ lam t
    rw [S.arm_I le_rfl] at hfφ
    have hF0 := F0_ge S.h0 S.h1 (φ := φ) ht.1
    have hk : 0 ≤ cos θ / sin θ * (t - φ) := mul_nonneg (div_nonneg S.hc S.hs.le) (by linarith)
    have hex := one_le_exp hk
    have hd : 0 ≤ fI θ lam φ - tan (θ / 2) := by linarith [S.fI_phi_ge]
    nlinarith
  · subst h; linarith

/-- **Available width**: `∫_0^θ f cos ≥ 1 + cos(φ + θ/2) θ²/8` when `φ + θ/2 ≤ θ − ψ`. -/
theorem integral_arm_cos_ge (hsum : φ + θ / 2 ≤ θ - ψ) :
    1 + cos (φ + θ / 2) * θ ^ 2 / 8 ≤ ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
  have hs := S.hs
  have hf := S.hf
  have hφ0 := S.φpos
  have hb : φ + θ / 2 ≤ θ := by linarith [S.φ_lt_θψ, S.ψθ, S.φψ]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => 𝔣 t * cos t) volume a b :=
    fun a b => (hf.mul continuous_cos).intervalIntegrable a b
  have hφθ : φ < θ := by linarith [S.φ_lt_θφ]
  set m := φ + θ / 2
  have hm0 : 0 ≤ m := by show (0 : ℝ) ≤ φ + θ / 2; linarith [S.h0]
  have hφm : φ ≤ m := by show φ ≤ φ + θ / 2; linarith [S.h0]
  set C := cos m
  have hcont2 : Continuous fun t => 1 / sin θ * cos t + C * (t - φ) := by fun_prop
  have hC0 : 0 ≤ C := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [S.h1]⟩
  have hcos : ∀ t ∈ Icc 0 θ, 0 ≤ cos t := fun t ht =>
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, S.h1]⟩
  -- the three pieces
  have p1 : (1 / sin θ) * (sin φ - sin 0) ≤ ∫ t in (0 : ℝ)..φ, 𝔣 t * cos t := by
    rw [mul_sub, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 1 / sin θ * sin t) (fun t _ => (hasDerivAt_sin t).const_mul _)
      ((continuous_const.mul continuous_cos).intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on hφ0.le
      ((continuous_const.mul continuous_cos).intervalIntegrable _ _) (hint _ _) fun t ht => ?_
    have := S.arm_ge_inv ⟨ht.1, by linarith [ht.2]⟩
    exact mul_le_mul_of_nonneg_right this (hcos t ⟨ht.1, by linarith [ht.2]⟩)
  have p2 : (1 / sin θ) * (sin m - sin φ) + C * (θ / 2) ^ 2 / 2 ≤
      ∫ t in φ..m, 𝔣 t * cos t := by
    have e : (1 / sin θ) * (sin m - sin φ) + C * (θ / 2) ^ 2 / 2 =
        (1 / sin θ * sin m + C * (m - φ) ^ 2 / 2) - (1 / sin θ * sin φ + C * (φ - φ) ^ 2 / 2) := by
      simp only [m]; ring
    rw [e, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 1 / sin θ * sin t + C * (t - φ) ^ 2 / 2)
      (f' := fun t => 1 / sin θ * cos t + C * (t - φ)) (fun t _ => ?_)
      (hcont2.intervalIntegrable _ _)]
    · refine intervalIntegral.integral_mono_on hφm (hcont2.intervalIntegrable _ _)
        (hint _ _) fun t ht => ?_
      have hft := S.arm_ge_mid ⟨ht.1, by linarith [ht.2]⟩
      have hct : C ≤ cos t := cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [S.h1, pi_pos]) ht.2
      have hc0 := hcos t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htφ : 0 ≤ t - φ := by linarith [ht.1]
      have h1 : 0 < 1 / sin θ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hct htφ]
    · exact (((hasDerivAt_sin t).const_mul (1 / sin θ)).add
        ((((hasDerivAt_id' t).sub_const φ).pow 2).const_mul C |>.div_const 2)).congr_deriv
        (by push_cast; ring)
  have p3 : (1 / sin θ) * (sin θ - sin m) ≤ ∫ t in m..θ, 𝔣 t * cos t := by
    rw [mul_sub, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 1 / sin θ * sin t) (fun t _ => (hasDerivAt_sin t).const_mul _)
      ((continuous_const.mul continuous_cos).intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on hb
      ((continuous_const.mul continuous_cos).intervalIntegrable _ _) (hint _ _) fun t ht => ?_
    have := S.arm_ge_inv ⟨by linarith [ht.1], ht.2⟩
    exact mul_le_mul_of_nonneg_right this (hcos t ⟨by linarith [ht.1], ht.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 φ) (hint φ θ),
    ← intervalIntegral.integral_add_adjacent_intervals (hint φ m) (hint m θ)]
  have e : 1 / sin θ * sin θ = 1 := by field_simp
  rw [sin_zero] at p1
  nlinarith

end Setup

end RA

end FiveSofa

namespace Acute

open Real Set Sofa

/-- The elementary estimate closing (W-G): the available width covers the cost of moving the
switch from `0` to `φ`. -/
theorem width_numeric {θ φ c s I : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 0.366) (hs0 : 0 < s)
    (hsc : s ^ 2 + c ^ 2 = 1) (hθ0 : 1.197 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ)
    (hB : s * φ ≤ (1 - c) ^ 3 / 12) (hI : 1 + cos (φ + θ / 2) * θ ^ 2 / 8 ≤ I)
    (hsχ : sin (θ - φ) = s * cos φ - c * sin φ) (hcχ : cos (θ - φ) = c * cos φ + s * sin φ) :
    2 + 2 * cos (θ - φ) < 2 / s * (c + I) * sin (θ - φ) := by
  have hpi := pi_lt_d6
  have hs93 : 0.93 < s := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  have hB1 : (1 - c) ^ 3 / 12 ≤ 1 / 12 := by
    have : (1 - c) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hφ1 : φ < 0.0897 := by
    by_contra h
    push Not at h
    have : 0.93 * 0.0897 < s * φ := mul_lt_mul hs93 h (by norm_num) hs0.le
    linarith
  have hsinφ := sin_le hφ0.le
  have hsinφ0 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ0.le (by linarith)
  have hcosφ := one_sub_sq_div_two_le_cos (x := φ)
  have hcosφ1 := cos_le_one φ
  have hφsq : φ ^ 2 < 0.00805 := by nlinarith
  have hm : φ + θ / 2 < 0.8752 := by linarith
  have hm0 : 0 ≤ φ + θ / 2 := by linarith
  have hcm : 0.617 ≤ cos (φ + θ / 2) := by
    have h1 := one_sub_sq_div_two_le_cos (x := φ + θ / 2)
    have h2 : (φ + θ / 2) ^ 2 < 0.766 := by nlinarith
    linarith
  have hθ2 : 1.4328 < θ ^ 2 := by nlinarith
  have hδ : 0.1105 ≤ cos (φ + θ / 2) * θ ^ 2 / 8 := by
    have := mul_le_mul hcm hθ2.le (by norm_num) (by linarith)
    linarith
  have hsinχ : 0.8935 ≤ sin (θ - φ) := by
    rw [hsχ]
    have h1 : 0.93 * (1 - φ ^ 2 / 2) ≤ s * cos φ :=
      mul_le_mul hs93.le hcosφ (by nlinarith) hs0.le
    have h2 : c * sin φ ≤ 0.366 * φ := mul_le_mul hc1.le hsinφ hsinφ0 (by norm_num)
    nlinarith
  have hcφ : (1 + c) * φ ≤ 1 / 12 := by
    have h1 : (1 + c) * (s * φ) ≤ (1 + c) * ((1 - c) ^ 3 / 12) :=
      mul_le_mul_of_nonneg_left hB (by linarith)
    have h2 : (1 + c) * ((1 - c) ^ 3 / 12) = s ^ 2 * (1 - c) ^ 2 / 12 := by
      rw [show s ^ 2 = 1 - c ^ 2 by linarith]; ring
    have h3 : s ^ 2 * (1 - c) ^ 2 / 12 ≤ s / 12 := by
      have h4 : (1 - c) ^ 2 ≤ 1 := by
        have := mul_nonneg hc0 (show (0 : ℝ) ≤ 2 - c by linarith)
        have e : (1 - c) ^ 2 = 1 - c * (2 - c) := by ring
        linarith
      have h5 : s ^ 2 ≤ s := by
        have := mul_le_mul_of_nonneg_left hs1 hs0.le
        rw [sq]; linarith
      have h6 : s ^ 2 * (1 - c) ^ 2 ≤ s ^ 2 := by
        have := mul_le_mul_of_nonneg_left h4 (sq_nonneg s); linarith
      linarith
    have : s * ((1 + c) * φ) ≤ s * (1 / 12) := by
      have e : s * ((1 + c) * φ) = (1 + c) * (s * φ) := by ring
      linarith
    exact le_of_mul_le_mul_left this hs0
  have hcost : s * (1 - cos φ) + (1 + c) * sin φ ≤ 0.0875 := by
    have h1 : s * (1 - cos φ) ≤ 1 * (φ ^ 2 / 2) :=
      mul_le_mul hs1 (by linarith) (by linarith) (by norm_num)
    have h2 : (1 + c) * sin φ ≤ (1 + c) * φ := mul_le_mul_of_nonneg_left hsinφ (by linarith)
    linarith
  have hid : (c + I) * sin (θ - φ) - s * (1 + cos (θ - φ)) =
      (I - 1) * sin (θ - φ) - (s * (1 - cos φ) + (1 + c) * sin φ) := by
    rw [hsχ, hcχ]
    linear_combination (-(sin φ)) * hsc
  have hI1 : 0.1105 * 0.8935 ≤ (I - 1) * sin (θ - φ) :=
    mul_le_mul (by linarith) hsinχ (by norm_num) (by linarith)
  have hkey : s * (1 + cos (θ - φ)) < (c + I) * sin (θ - φ) := by linarith
  rw [show 2 / s * (c + I) * sin (θ - φ) = 2 * ((c + I) * sin (θ - φ)) / s by ring,
    lt_div_iff₀ hs0]
  linarith

/-- **(W-G)** (Proposition 10.3.1(c), the first half of Proposition A.4.3): the five-phase cap
satisfies the width condition (W) at every five-phase root. -/
theorem fiveWidth : FiveWidth := by
  intro θ hθ h1 φ ψ lam hs
  have S : FiveSofa.RA.Setup θ φ ψ lam := ⟨φStar_pos'.trans hθ, h1, hs⟩
  have hsum := root_sum_lt hθ h1 hs.root
  have hcub := root_cubic hθ h1 hs.root
  have hpi := pi_gt_d6
  have hx := x₀_lt_φStar
  unfold WidthCond
  rw [S.width_sum]
  refine width_numeric S.hc (cos_lt_of_φStar_lt hθ h1) S.hs (by nlinarith [sin_sq_add_cos_sq θ])
    (by linarith) h1 S.φpos hcub (S.integral_arm_cos_ge (by linarith)) ?_ ?_
  · rw [sin_sub]
  · rw [cos_sub]

end Acute

end AngledSofa
