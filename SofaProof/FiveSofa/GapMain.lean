import SofaProof.FiveSofa.MomentsLength
import SofaProof.FiveSofa.GapPoly
import SofaProof.ObtuseFive.TrigTaylor

/-!
# No Gerver root on `L = H_max` (Section 16.4.3)

Section 16.4.3, "Counting the solutions", shows that along the Gerver branch `dL/d𝗄 < 0` while
`L < H_max = θ₂/2`, by the moving-cut comparison (Lemma 16.3.1, second statement). The
continuation argument (`gerverLengthBound_of`) only uses the consequence `GerverLengthGap`:
no Gerver-type root has `L = θ₂/2`. We prove this consequence directly, by a quantitative
exclusion at a hypothetical root on `L = θ₂/2`. We do not use the derivative argument.

At such a root, `momentSetup_gerver` applies with `L = θ₂/2`. That needs only `L ≤ θ₂/2`, so
nothing derived from the gap is used. The moment bounds of Section 16.1 then give:

* `V > 2/3` (`V_gt`), and at a root `X(d) = V`, since both equal `(f(ψ) - τ)/s`;
* `v ≤ 1 + 0.644 (1 - 𝖺)/s` (`v_sharp`, `L ≤ 0.966`);
* `0 < u < 1/(6 (1 + 𝖺))` (`u_le`, `kL_lt`).

The phase-I equations at `φ` give the exact phase identity
`s u sin (θ - φ) = 1/2 - (1/2 + 𝖺) cos φ + s (1 + v) sin φ` (`phase_identity`), the form of
(16.4) used here. The cut is `d = θ - L - 2φ`, with `θ ≤ π/2 + 2 arctan r` for
`r = 𝖺/(1 + s)` and `L ≥ π/4 + 0.1699`.

`X` solves `X' = (1 - 𝖺 X)/s`, so it increases and lies below its third-order Taylor polynomial
(`X_le_P`). Together with Taylor bounds for `sin` and `cos`, everything comes down to the two
polynomial inequalities `M1_pos` and `P3_pos` of `GapPoly.lean`. The case split is on
`φ ≤ Tq r` against `φ > Tq r`.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set FivePhase ObtuseFive Moments Gap

/-- `arctan x ≤ x - x³/3 + x⁵/5` for `x ≥ 0`. -/
theorem arctan_le_five {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  have := nonneg_of_hasDerivAt (g := fun t => t - t ^ 3 / 3 + t ^ 5 / 5 - arctan t)
    (g' := fun t => t ^ 6 / (1 + t ^ 2))
    (fun t => by
      have := (((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 3)).fun_add
        ((hasDerivAt_pow 5 t).div_const 5)).fun_sub (hasDerivAt_arctan t)
      refine this.congr_deriv ?_
      have : (1 + t ^ 2) ≠ 0 := by positivity
      field_simp
      ring)
    (by simp) (fun t _ => by positivity) hx
  linarith


/-! ## The algebra of the parametrization `𝖺 = 2r/(1 + r²)`, `s = (1 - r²)/(1 + r²)` -/

/-- The case `φ ≤ Tq r` in the variables `(r, t, x)`: the cleared form is `M1`. -/
theorem M1_identity {a s r t x : ℝ} (hr : r ^ 2 < 1) (ha : a = 2 * r / (1 + r ^ 2))
    (hs : s = (1 - r ^ 2) / (1 + r ^ 2)) :
    (2 / 3 * (s * (s * (1 - t ^ 2 / 2) + a * (t - t ^ 3 / 6))) -
        ((1 / 2 + a) * t ^ 2 / 2 - a + (2 * s + 161 / 250 * (1 - a)) * S5 t) *
          (1 - a / s * x + (a / s) ^ 2 * x ^ 2 / 2) -
        s * (s * (1 - t ^ 2 / 2) + a * (t - t ^ 3 / 6)) *
          (x / s * (1 - a / s * x / 2 + (a / s) ^ 2 * x ^ 2 / 6))) *
      ((1 + r ^ 2) ^ 2 * (1 - r ^ 2) ^ 2) =
    2 / 3 * denq r t * S2 r ^ 3 - Np r t * Cp r x * A2 r - denq r t * Gp r x := by
  have h1 : (1 + r ^ 2) ≠ 0 := by positivity
  have h2 : (1 - r ^ 2) ≠ 0 := by intro e; nlinarith
  subst ha hs
  simp only [denq, S2, Np, Cp, A2, Gp]
  field_simp
  ring

/-- The case `φ > Tq r`: the cleared form of `2/3 - P(u_max, x)` is `P3`. -/
theorem P3_identity {a s r x : ℝ} (hr0 : 0 ≤ r) (hr : r ^ 2 < 1) (ha : a = 2 * r / (1 + r ^ 2))
    (hs : s = (1 - r ^ 2) / (1 + r ^ 2)) :
    (2 / 3 - 1 / (6 * (1 + a)) * (1 - a / s * x + (a / s) ^ 2 * x ^ 2 / 2) -
        x / s * (1 - a / s * x / 2 + (a / s) ^ 2 * x ^ 2 / 6)) *
      (6 * (1 + r) ^ 2 * (1 - r ^ 2) ^ 3) =
    4 * (1 + r) ^ 2 * S2 r ^ 3 - A2 r * Cp r x * S2 r - 6 * (1 + r) ^ 2 * Gp r x := by
  have h1 : (1 + r ^ 2) ≠ 0 := by positivity
  have h2 : (1 - r ^ 2) ≠ 0 := by intro e; nlinarith
  have h3 : (1 + r) ≠ 0 := by intro e; nlinarith
  have h4 : 1 + 2 * r / (1 + r ^ 2) = (1 + r) ^ 2 / (1 + r ^ 2) := by field_simp; ring
  subst ha hs
  rw [h4]
  simp only [S2, Cp, A2, Gp]
  field_simp
  ring

namespace Moments

variable {a s L d u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h : MomentSetup a s L d u X Y₁ Y₂)
include h

namespace MomentSetup

/-- The first-order lower bound `X x ≥ u (1 - w x) + (x/s)(1 - w x/2)`, `w = 𝖺/s`. -/
theorem X_ge_Q {x : ℝ} (hx : 0 ≤ x) :
    u * (1 - a / s * x) + x / s * (1 - a / s * x / 2) ≤ X x := by
  have hs := h.s_pos
  have ha := h.a_nonneg
  have key := nonneg_of_hasDerivAt
    (g := fun t => X t - (u + (1 / s - a / s * u) * t - a / (2 * s ^ 2) * t ^ 2))
    (g' := fun t => (1 - a * X t) / s - ((1 / s - a / s * u) - a / (2 * s ^ 2) * (2 * t)))
    (fun t => by
      have := (h.hX t).fun_sub ((((hasDerivAt_id t).const_mul (1 / s - a / s * u)).const_add u).fun_sub
        ((hasDerivAt_pow 2 t).const_mul (a / (2 * s ^ 2))))
      refine this.congr_deriv ?_
      simp)
    (by simp [h.X_zero])
    (fun t ht => by
      have hle := h.X_le ht
      have e : (1 - a * X t) / s - ((1 / s - a / s * u) - a / (2 * s ^ 2) * (2 * t)) =
          a / s * (u + t / s - X t) := by field_simp; ring
      rw [e]
      exact mul_nonneg (div_nonneg ha hs.le) (by linarith))
    hx
  have e : u * (1 - a / s * x) + x / s * (1 - a / s * x / 2) =
      u + (1 / s - a / s * u) * x - a / (2 * s ^ 2) * x ^ 2 := by field_simp; ring
  linarith

/-- The third-order upper bound `X x ≤ u (1 - w x + w² x²/2) + (x/s)(1 - w x/2 + w² x²/6)`. -/
theorem X_le_P {x : ℝ} (hx : 0 ≤ x) :
    X x ≤ u * (1 - a / s * x + (a / s) ^ 2 * x ^ 2 / 2) +
      x / s * (1 - a / s * x / 2 + (a / s) ^ 2 * x ^ 2 / 6) := by
  have hs := h.s_pos
  have ha := h.a_nonneg
  set w := a / s with hw
  have key := nonneg_of_hasDerivAt
    (g := fun t => (u + (1 / s - w * u) * t + (w ^ 2 * u / 2 - w / (2 * s)) * t ^ 2 +
      w ^ 2 / (6 * s) * t ^ 3) - X t)
    (g' := fun t => ((1 / s - w * u) + (w ^ 2 * u / 2 - w / (2 * s)) * (2 * t) +
      w ^ 2 / (6 * s) * (3 * t ^ 2)) - (1 - a * X t) / s)
    (fun t => by
      have := ((((hasDerivAt_id t).const_mul (1 / s - w * u)).const_add u).fun_add
        ((hasDerivAt_pow 2 t).const_mul (w ^ 2 * u / 2 - w / (2 * s)))).fun_add
        ((hasDerivAt_pow 3 t).const_mul (w ^ 2 / (6 * s)))
      refine (this.fun_sub (h.hX t)).congr_deriv ?_
      simp)
    (by simp [h.X_zero])
    (fun t ht => by
      have hle := h.X_ge_Q ht
      have e : ((1 / s - w * u) + (w ^ 2 * u / 2 - w / (2 * s)) * (2 * t) +
          w ^ 2 / (6 * s) * (3 * t ^ 2)) - (1 - a * X t) / s =
          a / s * (X t - (u * (1 - a / s * t) + t / s * (1 - a / s * t / 2))) := by
        rw [hw]; field_simp; ring
      rw [e]
      exact mul_nonneg (div_nonneg ha hs.le) (by linarith))
    hx
  have e : u * (1 - w * x + w ^ 2 * x ^ 2 / 2) + x / s * (1 - w * x / 2 + w ^ 2 * x ^ 2 / 6) =
      u + (1 / s - w * u) * x + (w ^ 2 * u / 2 - w / (2 * s)) * x ^ 2 +
        w ^ 2 / (6 * s) * x ^ 3 := by field_simp; ring
  linarith

/-- `X` increases on `[0, 1]`: there `𝖺 X < 1`. -/
theorem X_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : X x ≤ X y := by
  have hs := h.s_pos
  have hs1 := h.s_ge
  have ha := h.a_nonneg
  have ha1 := h.a_lt
  have hu := h.u_lt
  have hmono : MonotoneOn X (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) h.contX.continuousOn
      (fun t _ => (h.hX t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(h.hX t).deriv]
    have hX := h.X_le ht.1.le
    have h1s : t / s ≤ 100 / 93 := by
      rw [div_le_iff₀ hs]; nlinarith [ht.2]
    have : a * X t ≤ a * (u + t / s) := mul_le_mul_of_nonneg_left hX ha
    have : a * (u + t / s) ≤ 7 / 20 * (1 / 6 + 100 / 93) := by
      apply mul_le_mul ha1.le (by linarith) (by linarith [h.u_pos, div_nonneg ht.1.le hs.le])
        (by norm_num)
    exact div_nonneg (by nlinarith) hs.le
  exact hmono ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy


set_option maxHeartbeats 4000000 in
/-- **The quantitative exclusion** at the level of the moment problem. Take a `MomentSetup` whose
angle `θ ∈ [π/2, π)` has `cos θ = -𝖺`, `sin θ = s`, whose cut is `d = θ - L - 2φ` with
`L ≥ π/4 + 0.1699`, which satisfies `X(d) = V`, and which satisfies the phase identity at `φ`.
No such setup exists. -/
theorem gap_core {θ φ : ℝ}
    (hcos : cos θ = -a) (hsin : sin θ = s) (hθ0 : π / 2 ≤ θ) (hθ1 : θ < π)
    (hφ : 0 < φ) (hd : d = θ - L - 2 * φ) (hL : π / 4 + 1699 / 10000 ≤ L)
    (hXV : X d = pw d Y₁ Y₂ L)
    (hph : s * u * sin (θ - φ) = 1 / 2 - (1 / 2 + a) * cos φ + s * (1 + Y₁ 0) * sin φ) :
    False := by
  have hs := h.s_pos
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  have hsa := h.sa
  have hs93 := h.s_ge
  have hu0 := h.u_pos
  have hX2 : 2 / 3 < X d := hXV ▸ h.V_gt
  -- The bound on `v = Y₁ 0` (`v_sharp` with `L ≤ 0.966`).
  have hv : s * (1 + Y₁ 0) ≤ 2 * s + 161 / 250 * (1 - a) := by
    have h1 := h.v_sharp
    have h2 := h.L_le
    have h3 : 0 ≤ (1 - a) / s := div_nonneg (by linarith) hs.le
    have h4 : Y₁ 0 ≤ 1 + 161 / 250 * ((1 - a) / s) := by nlinarith
    calc s * (1 + Y₁ 0) ≤ s * (2 + 161 / 250 * ((1 - a) / s)) :=
          mul_le_mul_of_nonneg_left (by linarith) hs.le
      _ = 2 * s + 161 / 250 * (1 - a) := by field_simp
  -- The bound on `u` (`u_le`, `kL_lt`).
  have hu : u < 1 / (6 * (1 + a)) := by
    calc u ≤ kL L / (1 + a) := h.u_le
      _ < (1 / 6) / (1 + a) := div_lt_div_of_pos_right (kL_lt h.L_pos h.L_le) (by linarith)
      _ = 1 / (6 * (1 + a)) := by field_simp
  -- The parameter `r = 𝖺/(1 + s) = tan ((θ - π/2)/2)`.
  set r := a / (1 + s) with hr_def
  have hr0 : 0 ≤ r := div_nonneg ha0 (by linarith)
  have hrs : r * (1 + s) = a := div_mul_cancel₀ a (by linarith : (1 : ℝ) + s ≠ 0)
  have hra : r ≤ a := div_le_self ha0 (by linarith)
  have h1s : (1 + s) ^ 2 ≠ 0 := by positivity
  have e1 : a * (1 + r ^ 2) = 2 * r := by
    apply mul_right_cancel₀ h1s
    linear_combination (a * (r * (1 + s) + a) - 2 * (1 + s)) * hrs + a * hsa
  have e2 : s * (1 + r ^ 2) = 1 - r ^ 2 := by
    apply mul_right_cancel₀ h1s
    linear_combination ((1 + s) * (r * (1 + s) + a)) * hrs + (1 + s) * hsa
  have hr1 : r ^ 2 < 1 := by nlinarith
  have hA : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have ha_r : a = 2 * r / (1 + r ^ 2) := by rw [eq_div_iff hA.ne']; exact e1
  have hs_r : s = (1 - r ^ 2) / (1 + r ^ 2) := by rw [eq_div_iff hA.ne']; exact e2
  have hrmax : r ≤ 113 / 625 := by
    have h7 : 2 * r < 7 / 20 * (1 + r ^ 2) := by
      rw [← e1]; exact mul_lt_mul_of_pos_right ha1 hA
    by_contra hc
    push Not at hc
    have hp := mul_pos (sub_pos.2 hc) (sub_pos.2 (lt_of_le_of_lt hra ha1))
    linarith
  -- `θ ≤ π/2 + 2 arctan r ≤ π/2 + 2r - 0.65 r³`.
  have hθr : θ ≤ π / 2 + 2 * r - 13 / 20 * r ^ 3 := by
    have hsb : sin (θ - π / 2) = a := by rw [sin_sub_pi_div_two, hcos]; ring
    have hcb : cos (θ - π / 2) = s := by rw [cos_sub_pi_div_two, hsin]
    set β := θ - π / 2 with hβ
    have hc2 : 0 < cos (β / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have htan : tan (β / 2) = r := by
      have e3 : sin β = 2 * sin (β / 2) * cos (β / 2) := by
        rw [← sin_two_mul]; ring_nf
      have e4 : cos β = 2 * cos (β / 2) ^ 2 - 1 := by
        rw [← cos_two_mul]; ring_nf
      rw [tan_eq_sin_div_cos, hr_def, ← hsb, ← hcb, e3, e4]
      field_simp
      ring
    have hat : arctan r = β / 2 := by
      rw [← htan]; exact arctan_tan (by linarith) (by linarith)
    have h5 := arctan_le_five hr0
    have h6 : 2 * (r - r ^ 3 / 3 + r ^ 5 / 5) ≤ 2 * r - 13 / 20 * r ^ 3 := by
      have hr2 : r ^ 2 ≤ (113 / 625) ^ 2 := pow_le_pow_left₀ hr0 hrmax 2
      have := mul_nonneg (pow_nonneg hr0 3) (show 0 ≤ 1 / 60 - 2 / 5 * r ^ 2 by linarith)
      linarith
    linarith
  have hpi := pi_lt_d4
  have hdD : d ≤ Dm r - 2 * φ := by rw [hd]; unfold Dm; linarith
  have hd0 := h.d_nonneg
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0 3
  have hDm1 : Dm r ≤ 1 := by unfold Dm; linarith
  have hT : Tq r ≤ 99 / 500 := by unfold Tq; linarith
  have hC : ∀ x : ℝ, 0 < 1 - a / s * x + (a / s) ^ 2 * x ^ 2 / 2 := fun x => by
    nlinarith [sq_nonneg (a / s * x - 1)]
  by_cases hcase : φ ≤ Tq r
  · -- The phase angle is below the threshold: `M1_pos`.
    set x := Dm r - 2 * φ with hx
    have hx1 : x ≤ 1 := by linarith
    have hx0 : 0 ≤ x := le_trans hd0 hdD
    have hXx : 2 / 3 < X x := lt_of_lt_of_le hX2 (h.X_mono hd0 hdD hx1)
    have hP := h.X_le_P hx0
    have hcosφ : 1 - φ ^ 2 / 2 ≤ cos φ := one_sub_sq_div_two_le_cos
    have hsinφ : sin φ ≤ S5 φ := sin_le_five hφ.le
    have hsinφ' : φ - φ ^ 3 / 6 ≤ sin φ := sin_ge_sub_cube hφ.le
    have hsin0 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.le (by linarith [pi_gt_three])
    have hsub : sin (θ - φ) = s * cos φ + a * sin φ := by rw [sin_sub, hsin, hcos]; ring
    have hD₁ : s * (1 - φ ^ 2 / 2) + a * (φ - φ ^ 3 / 6) ≤ sin (θ - φ) := by
      rw [hsub]
      linarith [mul_le_mul_of_nonneg_left hcosφ hs.le, mul_le_mul_of_nonneg_left hsinφ' ha0]
    have hφ2 : φ ^ 2 ≤ 1 / 25 := by
      have := pow_le_pow_left₀ hφ.le (hcase.trans hT) 2
      norm_num at this ⊢; linarith
    have hφ3 : φ ^ 3 / 6 ≤ φ := by
      have e : φ ^ 3 = φ * φ ^ 2 := by ring
      have := mul_le_mul_of_nonneg_left (show φ ^ 2 ≤ 1 by linarith) hφ.le
      rw [e]; linarith
    have hD₁0 : 0 < s * (1 - φ ^ 2 / 2) + a * (φ - φ ^ 3 / 6) := by
      have : 0 ≤ a * (φ - φ ^ 3 / 6) := mul_nonneg ha0 (by linarith)
      have : 0 < s * (1 - φ ^ 2 / 2) := mul_pos hs (by linarith)
      linarith
    have hN : s * u * (s * (1 - φ ^ 2 / 2) + a * (φ - φ ^ 3 / 6)) ≤
        (1 / 2 + a) * φ ^ 2 / 2 - a + (2 * s + 161 / 250 * (1 - a)) * S5 φ := by
      have h1 : s * u * (s * (1 - φ ^ 2 / 2) + a * (φ - φ ^ 3 / 6)) ≤ s * u * sin (θ - φ) :=
        mul_le_mul_of_nonneg_left hD₁ (by positivity)
      have h2 : s * (1 + Y₁ 0) * sin φ ≤ (2 * s + 161 / 250 * (1 - a)) * S5 φ :=
        calc s * (1 + Y₁ 0) * sin φ ≤ (2 * s + 161 / 250 * (1 - a)) * sin φ :=
              mul_le_mul_of_nonneg_right hv hsin0
          _ ≤ _ := mul_le_mul_of_nonneg_left hsinφ (by linarith)
      have h3 : -((1 / 2 + a) * cos φ) ≤ -((1 / 2 + a) * (1 - φ ^ 2 / 2)) := by
        have := mul_le_mul_of_nonneg_left hcosφ (by linarith : (0 : ℝ) ≤ 1 / 2 + a)
        linarith
      linarith
    have hmain : 2 / 3 * (s * (s * (1 - φ ^ 2 / 2) + a * (φ - φ ^ 3 / 6))) -
        ((1 / 2 + a) * φ ^ 2 / 2 - a + (2 * s + 161 / 250 * (1 - a)) * S5 φ) *
          (1 - a / s * x + (a / s) ^ 2 * x ^ 2 / 2) -
        s * (s * (1 - φ ^ 2 / 2) + a * (φ - φ ^ 3 / 6)) *
          (x / s * (1 - a / s * x / 2 + (a / s) ^ 2 * x ^ 2 / 6)) < 0 := by
      have hC' := hC x
      have h1 : 2 / 3 * (s * (s * (1 - φ ^ 2 / 2) + a * (φ - φ ^ 3 / 6))) <
          s * (s * (1 - φ ^ 2 / 2) + a * (φ - φ ^ 3 / 6)) *
            (u * (1 - a / s * x + (a / s) ^ 2 * x ^ 2 / 2) +
              x / s * (1 - a / s * x / 2 + (a / s) ^ 2 * x ^ 2 / 6)) := by
        rw [mul_comm (2 / 3 : ℝ)]
        exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hXx hP) (mul_pos hs hD₁0)
      have key : ∀ S D N U C G : ℝ, 0 ≤ C → 2 / 3 * (S * D) < S * D * (U * C + G) →
          S * U * D ≤ N → 2 / 3 * (S * D) - N * C - S * D * G < 0 := by
        intro S D N U C G hC h2 h3
        linarith only [h2, mul_le_mul_of_nonneg_right h3 hC]
      exact key _ _ _ _ _ _ hC'.le h1 hN
    have hid := M1_identity (t := φ) (x := x) hr1 ha_r hs_r
    have hpos : 0 < M1 r φ := M1_pos hr0 hrmax hφ.le hcase
    have hk : 0 < (1 + r ^ 2) ^ 2 * (1 - r ^ 2) ^ 2 := by
      have : 0 < 1 - r ^ 2 := by linarith
      positivity
    have := mul_neg_of_neg_of_pos hmain hk
    rw [hid] at this
    exact absurd hpos (not_lt.mpr this.le)
  · -- The phase angle is above the threshold: `P3_pos`.
    push Not at hcase
    set x := Dm r - 2 * Tq r with hx
    have hdx : d ≤ x := by linarith
    have hT0 : 0 ≤ Tq r := by unfold Tq; linarith
    have hx1 : x ≤ 1 := by rw [hx]; linarith
    have hx0 : 0 ≤ x := le_trans hd0 hdx
    have hXx : 2 / 3 < X x := lt_of_lt_of_le hX2 (h.X_mono hd0 hdx hx1)
    have hP := h.X_le_P hx0
    have h1 := mul_le_mul_of_nonneg_right hu.le (hC x).le
    have hmain : 2 / 3 - 1 / (6 * (1 + a)) * (1 - a / s * x + (a / s) ^ 2 * x ^ 2 / 2) -
        x / s * (1 - a / s * x / 2 + (a / s) ^ 2 * x ^ 2 / 6) < 0 := by
      linarith only [h1, hXx, hP]
    have hid := P3_identity (x := x) hr0 hr1 ha_r hs_r
    have hpos : 0 < P3 r := P3_pos hr0 hrmax
    have hk : 0 < 6 * (1 + r) ^ 2 * (1 - r ^ 2) ^ 3 := by
      have : 0 < 1 - r ^ 2 := by linarith
      positivity
    have := mul_neg_of_neg_of_pos hmain hk
    rw [hid] at this
    exact absurd hpos (not_lt.mpr this.le)

end MomentSetup

end Moments

/-! ## The bridge to the Gerver-type roots -/

/-- `tan (θ/2) sin θ = 1 - cos θ` for `0 < θ < π`. -/
theorem tan_half_mul_sin_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    tan (θ / 2) * sin θ = 1 - cos θ := by
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e3 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; ring_nf
  have e4 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  rw [tan_eq_sin_div_cos, e3, e4]
  field_simp
  linear_combination 2 * sin_sq_add_cos_sq (θ / 2)

/-- **The phase identity** (the form of (16.4) used here): eliminating `λ` from the phase-I
values `f(φ) = τ + s u`, `g(φ) = τ + s v` gives
`s u sin (θ - φ) = 1/2 - (1/2 + 𝖺) cos φ + s (1 + v) sin φ`. -/
theorem phase_identity {θ φ lam : ℝ} (hs : sin θ ≠ 0) (hτ : tan (θ / 2) * sin θ = 1 - cos θ) :
    sin θ * ((fI θ lam φ - tan (θ / 2)) / sin θ) * sin (θ - φ) =
      1 / 2 - (1 / 2 + -cos θ) * cos φ +
        sin θ * (1 + (gI θ lam φ - tan (θ / 2)) / sin θ) * sin φ := by
  have hτ' : tan (θ / 2) = (1 - cos θ) / sin θ := by rw [eq_div_iff hs]; exact hτ
  simp only [fI, gI]
  rw [hτ', sin_sub]
  field_simp
  linear_combination sin θ * sin_sq_add_cos_sq φ - 2 * sin φ * sin_sq_add_cos_sq θ

/-- `θ₂/2 ≥ arccos (-1/3)/2 ≥ π/4 + 0.1699`: `arcsin (1/3) ≥ 0.3398`. -/
theorem θ₂_half_ge : π / 4 + 1699 / 10000 ≤ θ₂ / 2 := by
  have h := theta2Spec_θ₂'.1.1
  have e : arccos (-(1 / 3)) = π - arccos (1 / 3) := arccos_neg _
  have e2 : arccos (1 / 3) = π / 2 - arcsin (1 / 3) := arccos_eq_pi_div_two_sub_arcsin _
  have hpi := pi_gt_three
  have h3 : (3398 / 10000 : ℝ) ≤ arcsin (1 / 3) := by
    rw [le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩]
    have := sin_le_five (x := (3398 / 10000 : ℝ)) (by norm_num)
    norm_num at this ⊢
    linarith
  linarith

/-- **No Gerver-type root lies on `L = H_max = θ₂/2`** (Section 16.4.3). This is
`GerverLengthGap`, proved by the direct exclusion `gap_core`. -/
theorem gerverLengthGap : GerverLengthGap := by
  intro θ hθ φ ψ lam hG hL
  obtain ⟨M, -⟩ := momentSetup_gerver hθ hG hL.le
  obtain ⟨hs, -, -, -, hπ, -⟩ := trig_facts hθ
  obtain ⟨hφ, hφψ, hψ, -⟩ := hG
  have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
  refine M.gap_core (θ := θ) (φ := φ) (by ring) rfl hθ.1 hπ hφ (by ring)
    (by rw [hL]; exact θ₂_half_ge) ?_ ?_
  · have hlt : ¬ (θ - ψ - φ ≤ ψ - φ) := not_le.mpr (by linarith)
    simp only [pw, if_neg hlt, Xa, Za]
    rw [show φ + (ψ - φ) = ψ by ring, show θ - (φ + (θ - ψ - φ)) = ψ by ring]
  · rw [Y₁a_zero]
    exact phase_identity hs.ne' (tan_half_mul_sin_eq hθ0 hπ)

end FiveSofa

end AngledSofa
