import SofaStatement.TestsObtuse

/-!
# The three-phase arm length (Section 13.4)

Fix `π / 2 < θ < π` and a solution `t₁ ∈ (0, θ / 2)` of the matching equation (13.11)
(`ThreePhaseSpec θ t₁`), bundled as `Hyp θ t₁`.  Write `h = θ / 2 - t₁`, `λ = lam3 θ t₁`,
`τ = tan (θ / 2)`, `s = sin θ`, `c = cos θ`, `γ₁ = g_I(t₁)` and `G₁ = (γ₁ - τ) / s`
(Definition 13.4.3).  In the centered time `ξ = t - θ / 2` the middle arm is
`Am ξ = armMiddle θ h P₂ ξ`, and

* `Fm ξ = (Am ξ - τ) / s = F(θ / 2 + ξ)`, `Gm ξ = (Am (-ξ) - τ) / s = G(θ / 2 + ξ)`.

## Main statements

* The three pieces of the arm: `Hyp.arm_le`, `Hyp.arm_mid`, `Hyp.arm_ge`, with the junction
  values `Hyp.Am_neg_h` (`f(t₁) = τ`, i.e. `F(t₁) = 0`) and `Hyp.Am_h` (`f(θ - t₁) = γ₁`)
  (Lemma 13.4.4).
* Lemma 13.4.2 (reflection in the middle phase) for the three-phase datum, under (T1):
  the sum `F + G ≥ G₁` (`Hyp.sum_ge`), `G ≥ F` before the midpoint (`Hyp.diff_nonneg`),
  `F ≥ 0` on the middle phase (`Hyp.Fm_nonneg`, (13.12)), and, when `θ < 2π/3`, `G ≤ G₁`
  (`Hyp.Gm_le_of_lt`).
* (13.13): with (T1) and (T2), `0 ≤ F ≤ 1` on the middle phase (`Hyp.Fm_mem`), so
  `1/2 ≤ ρ_β ≤ 1` on `[0, θ - t₁]` (`Hyp.rho_mem`), where `ρ_β = rho θ t₁` is `1/2` on
  phase I and `(1 + F) / 2` on the middle phase.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

set_option linter.unusedSectionVars false

/-- The standing hypotheses: `π / 2 < θ < π` and `t₁` solves the matching equation. -/
structure Hyp (θ t₁ : ℝ) : Prop where
  gt : π / 2 < θ
  lt : θ < π
  spec : ThreePhaseSpec θ t₁

/-- The half-length `h = θ / 2 - t₁` of the middle phase. -/
def hh (θ t₁ : ℝ) : ℝ := θ / 2 - t₁

/-- `P₂ = (τ + γ₁) / 2`. -/
def P2 (θ t₁ : ℝ) : ℝ := (tan (θ / 2) + gI θ (lam3 θ t₁) t₁) / 2

/-- The middle arm in centered time. -/
def Am (θ t₁ ξ : ℝ) : ℝ := armMiddle θ (hh θ t₁) (P2 θ t₁) ξ

/-- `G₁ = (γ₁ - τ) / s`. -/
def G1 (θ t₁ : ℝ) : ℝ := (gI θ (lam3 θ t₁) t₁ - tan (θ / 2)) / sin θ

/-- `F` on the middle phase, in centered time. -/
def Fm (θ t₁ ξ : ℝ) : ℝ := (Am θ t₁ ξ - tan (θ / 2)) / sin θ

/-- `G` on the middle phase, in centered time. -/
def Gm (θ t₁ ξ : ℝ) : ℝ := (Am θ t₁ (-ξ) - tan (θ / 2)) / sin θ

/-- `F = (f - τ) / s` for the three-phase arm. -/
def FF (θ t₁ t : ℝ) : ℝ := (threePhaseArm θ t₁ t - tan (θ / 2)) / sin θ

/-- The radius `ρ_β` on `[0, θ - t₁]`: `1/2` on phase I, `(1 + F) / 2` on the middle phase
(Lemma 13.4.4).  It is continuous because `F(t₁) = 0`. -/
def rho (θ t₁ r : ℝ) : ℝ := if r ≤ t₁ then 1 / 2 else (1 + FF θ t₁ r) / 2

/-- Condition (T1) of Theorem 13.4.5: `0 < G₁ ≤ 1`. -/
def T1 (θ t₁ : ℝ) : Prop := 0 < G1 θ t₁ ∧ G1 θ t₁ ≤ 1

/-- Condition (T2) of Theorem 13.4.5: `θ < 2π/3`, or `G < 1` on `(t₁, θ - t₁]`. -/
def T2 (θ t₁ : ℝ) : Prop :=
  θ < 2 * π / 3 ∨ ∀ t ∈ Ioc t₁ (θ - t₁), FF θ t₁ (θ - t) < 1

/-- Condition (T3) of Theorem 13.4.5: `sin t₁ > (θ - t₁ - π/2)₊²`. -/
def T3 (θ t₁ : ℝ) : Prop := max (θ - t₁ - π / 2) 0 ^ 2 < sin t₁

theorem monotoneOn_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; rw [(hf x).deriv]; exact h x hx)

/-- `S₁ ≥ 0` on `[0, θ / 2]`. -/
theorem S₁_nonneg {θ ξ : ℝ} (hθ : θ < π) (h0 : 0 ≤ ξ) (h1 : ξ ≤ θ / 2) : 0 ≤ S₁ θ ξ := by
  unfold S₁
  refine intervalIntegral.integral_nonneg h0 fun x hx => (C₀_pos hθ ?_).le
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

/-- `S₁ > 0` on `(0, θ / 2]`. -/
theorem S₁_pos {θ ξ : ℝ} (hθ : θ < π) (h0 : 0 < ξ) (h1 : ξ ≤ θ / 2) : 0 < S₁ θ ξ := by
  unfold S₁
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_C₀ θ).intervalIntegrable _ _) (fun x hx => C₀_pos hθ ?_) h0
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

/-- `C₂` increases on `[0, θ / 2]`. -/
theorem C₂_le_C₂ {θ a b : ℝ} (hθ : θ < π) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ θ / 2) :
    C₂ θ a ≤ C₂ θ b := by
  have e : C₂ θ b - C₂ θ a = ∫ x in a..b, S₁ θ x := by
    unfold C₂
    rw [intervalIntegral.integral_interval_sub_left ((continuous_S₁ θ).intervalIntegrable _ _)
      ((continuous_S₁ θ).intervalIntegrable _ _)]
  have : 0 ≤ ∫ x in a..b, S₁ θ x :=
    intervalIntegral.integral_nonneg hab fun x hx => S₁_nonneg hθ (by linarith [hx.1])
      (by linarith [hx.2])
  linarith

/-- `C₂ ξ ≤ C₂ h` for `|ξ| ≤ h ≤ θ / 2`. -/
theorem C₂_le_of_abs {θ ξ h : ℝ} (hθ : θ < π) (hξ : |ξ| ≤ h) (hh : h ≤ θ / 2) :
    C₂ θ ξ ≤ C₂ θ h := by
  have : C₂ θ ξ = C₂ θ |ξ| := by
    rcases le_total 0 ξ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, C₂_neg]
  rw [this]
  exact C₂_le_C₂ hθ (abs_nonneg ξ) hξ hh

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

theorem t1_pos : 0 < t₁ := H.spec.1

theorem t1_lt : t₁ < θ / 2 := H.spec.2.1

theorem θ_pos : 0 < θ := by linarith [H.gt, pi_pos]

theorem sin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi H.θ_pos H.lt

theorem sin_ne : sin θ ≠ 0 := H.sin_pos.ne'

theorem cos_neg : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt H.gt (by linarith [pi_pos, H.lt])

theorem cos_ne_half : cos θ ≠ 1 / 2 := by linarith [H.cos_neg]

theorem hh_pos : 0 < hh θ t₁ := by unfold hh; linarith [H.t1_lt]

theorem hh_le : hh θ t₁ ≤ θ / 2 := by unfold hh; linarith [H.t1_pos]

theorem C0_ne : C₀ θ (hh θ t₁) ≠ 0 :=
  (C₀_pos H.lt (by rw [abs_of_pos H.hh_pos]; exact H.hh_le)).ne'

theorem sin_t1_ne : sin t₁ ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi H.t1_pos (by linarith [H.t1_lt, H.lt, pi_pos])).ne'

/-- The junctions (Lemma 13.4.4): `f(t₁) = τ` and `f(θ - t₁) = γ₁`. -/
theorem junction : Am θ t₁ (-hh θ t₁) = tan (θ / 2) ∧
    Am θ t₁ (hh θ t₁) = gI θ (lam3 θ t₁) t₁ := by
  obtain ⟨-, -, hM⟩ := H.spec
  have hJ : (tan (θ / 2) - gI θ (lam3 θ t₁) t₁) * sin θ * C₀ θ (hh θ t₁) +
      S₁ θ (hh θ t₁) * ((cos θ + 1 / 2) * (tan (θ / 2) + gI θ (lam3 θ t₁) t₁) +
        tan (θ / 2) - sin θ) = 0 := by
    unfold hh; linear_combination -hM
  exact armMiddle_of_junction H.sin_ne H.cos_ne_half H.C0_ne hJ

theorem Am_neg_h : Am θ t₁ (-hh θ t₁) = tan (θ / 2) := H.junction.1

theorem Am_h : Am θ t₁ (hh θ t₁) = gI θ (lam3 θ t₁) t₁ := H.junction.2

theorem fI_t1 : fI θ (lam3 θ t₁) t₁ = tan (θ / 2) := fI_lam3 H.sin_ne H.sin_t1_ne

theorem arm_le {t : ℝ} (ht : t ≤ t₁) : threePhaseArm θ t₁ t = fI θ (lam3 θ t₁) t := if_pos ht

theorem arm_mid {t : ℝ} (h1 : t₁ ≤ t) (h2 : t ≤ θ - t₁) :
    threePhaseArm θ t₁ t = Am θ t₁ (t - θ / 2) := by
  rcases h1.lt_or_eq with h1 | h1
  · rw [threePhaseArm, if_neg (not_le.2 h1), if_pos h2]; rfl
  · subst h1
    rw [threePhaseArm, if_pos le_rfl, H.fI_t1, ← H.Am_neg_h]
    congr 1; unfold hh; ring

theorem arm_ge {t : ℝ} (h : θ - t₁ ≤ t) :
    threePhaseArm θ t₁ t = gI θ (lam3 θ t₁) (θ - t) := by
  have ht1 : ¬ t ≤ t₁ := by linarith [H.t1_lt]
  rcases h.lt_or_eq with h | h
  · rw [threePhaseArm, if_neg ht1, if_neg (not_le.2 h)]
  · subst h
    rw [threePhaseArm, if_neg ht1, if_pos le_rfl, sub_sub_cancel,
      show θ - t₁ - θ / 2 = hh θ t₁ by unfold hh; ring]
    exact H.Am_h

theorem continuous_arm : Continuous (threePhaseArm θ t₁) :=
  H.spec.continuous_arm H.gt.le H.lt

theorem FF_t1 : FF θ t₁ t₁ = 0 := by
  rw [FF, H.arm_le le_rfl, H.fI_t1, sub_self, zero_div]

theorem continuous_FF : Continuous (FF θ t₁) := by
  have := H.continuous_arm
  unfold FF; fun_prop

theorem continuous_rho : Continuous (rho θ t₁) := by
  have hF := H.continuous_FF
  unfold rho
  refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  rw [hx, H.FF_t1]; norm_num

theorem FF_mid {t : ℝ} (h1 : t₁ ≤ t) (h2 : t ≤ θ - t₁) : FF θ t₁ t = Fm θ t₁ (t - θ / 2) := by
  rw [FF, H.arm_mid h1 h2, Fm]

/-! ## The closed form of the middle arm (13.10) -/

/-- The coefficient `E = s D / (c - 1/2)` of `S₁` in the middle arm. -/
def E3 (θ t₁ : ℝ) : ℝ :=
  sin θ * ((kappa3Sq θ * P2 θ t₁ + K₀ θ) / C₀ θ (hh θ t₁)) / (cos θ - 1 / 2)

/-- The coefficient `D` of `C₂` in the middle arm. -/
def D3 (θ t₁ : ℝ) : ℝ := (kappa3Sq θ * P2 θ t₁ + K₀ θ) / C₀ θ (hh θ t₁)

omit H in
theorem Am_sub_neg (ξ : ℝ) : Am θ t₁ ξ - Am θ t₁ (-ξ) = 2 * E3 θ t₁ * S₁ θ ξ := by
  simp only [Am, armMiddle, S₁_neg, C₂_neg, E3]; ring

omit H in
theorem Am_add_neg (ξ : ℝ) :
    Am θ t₁ ξ + Am θ t₁ (-ξ) - (Am θ t₁ (hh θ t₁) + Am θ t₁ (-hh θ t₁)) =
      2 * D3 θ t₁ * (C₂ θ ξ - C₂ θ (hh θ t₁)) := by
  simp only [Am, armMiddle, S₁_neg, C₂_neg, D3]; ring

theorem E3_mul : 2 * E3 θ t₁ * S₁ θ (hh θ t₁) = sin θ * G1 θ t₁ := by
  rw [← Am_sub_neg, H.Am_h, H.Am_neg_h, G1, mul_div_cancel₀ _ H.sin_ne]

theorem D3_eq : D3 θ t₁ = E3 θ t₁ * (cos θ - 1 / 2) / sin θ := by
  have hc : cos θ - 1 / 2 ≠ 0 := sub_ne_zero.2 H.cos_ne_half
  show D3 θ t₁ = sin θ * D3 θ t₁ / (cos θ - 1 / 2) * (cos θ - 1 / 2) / sin θ
  rw [div_mul_cancel₀ _ hc, mul_div_cancel_left₀ _ H.sin_ne]

variable (h1 : 0 < G1 θ t₁)
include h1

theorem E3_pos : 0 < E3 θ t₁ := by
  have hS := S₁_pos H.lt H.hh_pos H.hh_le
  have := H.E3_mul
  have hp : 0 < sin θ * G1 θ t₁ := mul_pos H.sin_pos h1
  by_contra hE
  push Not at hE
  nlinarith

theorem D3_neg : D3 θ t₁ < 0 := by
  rw [H.D3_eq]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (H.E3_pos h1) (by linarith [H.cos_neg]))
    H.sin_pos

/-- **The sum of the arms is at least `G₁`** on the middle phase (proof of Lemma 13.4.2). -/
theorem sum_ge {ξ : ℝ} (hξ : |ξ| ≤ hh θ t₁) : G1 θ t₁ ≤ Fm θ t₁ ξ + Gm θ t₁ ξ := by
  have e := Am_add_neg (θ := θ) (t₁ := t₁) ξ
  rw [H.Am_h, H.Am_neg_h] at e
  have hC := C₂_le_of_abs H.lt hξ H.hh_le
  have hD := H.D3_neg h1
  have : 0 ≤ 2 * D3 θ t₁ * (C₂ θ ξ - C₂ θ (hh θ t₁)) := by nlinarith
  rw [Fm, Gm, G1, ← add_div, div_le_div_iff_of_pos_right H.sin_pos]
  linarith

/-- **`G ≥ F` before the midpoint** (Lemma 13.4.2). -/
theorem diff_nonneg {ξ : ℝ} (h0 : -(θ / 2) ≤ ξ) (hξ : ξ ≤ 0) : Fm θ t₁ ξ ≤ Gm θ t₁ ξ := by
  have e := Am_sub_neg (θ := θ) (t₁ := t₁) ξ
  have hS : S₁ θ ξ ≤ 0 := by
    have := S₁_nonneg H.lt (neg_nonneg.2 hξ) (by linarith)
    rw [S₁_neg] at this; linarith
  have hE := H.E3_pos h1
  have : 2 * E3 θ t₁ * S₁ θ ξ ≤ 0 := by nlinarith
  rw [Fm, Gm, div_le_div_iff_of_pos_right H.sin_pos]
  linarith

theorem Gm_ge_half {ξ : ℝ} (h0 : -hh θ t₁ ≤ ξ) (hξ : ξ ≤ 0) : G1 θ t₁ / 2 ≤ Gm θ t₁ ξ := by
  have := H.sum_ge h1 (ξ := ξ) (by rw [abs_le]; constructor <;> linarith)
  have := H.diff_nonneg h1 (ξ := ξ) (by linarith [H.hh_le]) hξ
  linarith

omit h1 in
theorem hasDerivAt_Fm (ξ : ℝ) :
    HasDerivAt (Fm θ t₁) (((1 + Gm θ t₁ ξ) / 2 + cos θ * Fm θ t₁ ξ) / sin θ) ξ := by
  have h := (hasDerivAt_armMiddle H.sin_ne H.cos_ne_half H.C0_ne (P2 θ t₁) ξ).sub_const
    (tan (θ / 2)) |>.div_const (sin θ)
  refine h.congr_deriv ?_
  simp only [Fm, Gm, Am]
  rw [tan_half_eq H.sin_ne]
  have hs := H.sin_ne
  field_simp
  linear_combination (-(2 : ℝ)) * sin_sq_add_cos_sq θ

/-- **`F ≥ 0` on the middle phase** ((13.12), from Lemma 13.4.2). -/
theorem Fm_nonneg {ξ : ℝ} (hξ : |ξ| ≤ hh θ t₁) : 0 ≤ Fm θ t₁ ξ := by
  obtain ⟨hl, hr⟩ := abs_le.1 hξ
  rcases le_total ξ 0 with h0 | h0
  · -- `exp (k ξ) F` increases, `k = -c / s`
    set k := -(cos θ / sin θ)
    have hd : ∀ x, HasDerivAt (fun x => exp (k * x) * Fm θ t₁ x)
        (exp (k * x) * ((1 + Gm θ t₁ x) / (2 * sin θ))) x := by
      intro x
      have := ((((hasDerivAt_id x).const_mul k).exp).mul (H.hasDerivAt_Fm x))
      refine this.congr_deriv ?_
      simp only [id, mul_one, k]
      field_simp [H.sin_ne]
      ring
    have hmono := monotoneOn_of_hasDerivAt hd (a := -hh θ t₁) (b := 0) fun x hx => by
      have := H.Gm_ge_half h1 hx.1.le hx.2.le
      have : 0 < 1 + Gm θ t₁ x := by linarith
      have := H.sin_pos
      positivity
    have := hmono ⟨le_rfl, by linarith [H.hh_pos]⟩ ⟨hl, h0⟩ hl
    have e0 : Fm θ t₁ (-hh θ t₁) = 0 := by rw [Fm, H.Am_neg_h, sub_self, zero_div]
    simp only [e0, mul_zero] at this
    exact nonneg_of_mul_nonneg_right (by linarith) (exp_pos _)
  · have := H.Gm_ge_half h1 (ξ := -ξ) (by linarith) (by linarith)
    have e : Gm θ t₁ (-ξ) = Fm θ t₁ ξ := by rw [Gm, Fm, neg_neg]
    rw [e] at this
    linarith

theorem Fm_zero_pos : 0 < Fm θ t₁ 0 := by
  have := H.Gm_ge_half h1 (ξ := 0) (by linarith [H.hh_pos]) le_rfl
  have e : Gm θ t₁ 0 = Fm θ t₁ 0 := by rw [Gm, Fm, neg_zero]
  linarith

omit h1 in
theorem hasDerivAt_Gm (ξ : ℝ) :
    HasDerivAt (Gm θ t₁) (-(((1 + Fm θ t₁ ξ) / 2 + cos θ * Gm θ t₁ ξ) / sin θ)) ξ := by
  have h := (H.hasDerivAt_Fm (-ξ)).comp ξ (hasDerivAt_neg ξ)
  have e : Fm θ t₁ ∘ (fun x => -x) = Gm θ t₁ := by funext x; simp [Fm, Gm]
  rw [e] at h
  refine h.congr_deriv ?_
  simp only [Fm, Gm, neg_neg]
  ring

/-- **For `θ < 2π/3`, `G ≤ G₁` on the middle phase** (Lemma 13.4.2: `G` decreases wherever
`G ≤ 1`). -/
theorem Gm_le_of_lt (h1' : G1 θ t₁ ≤ 1) (hθ : θ < 2 * π / 3) {ξ : ℝ}
    (hξ : ξ ∈ Icc (-hh θ t₁) (hh θ t₁)) : Gm θ t₁ ξ ≤ G1 θ t₁ := by
  have hc : -(1 / 2) < cos θ := by
    have : cos (2 * π / 3) < cos θ :=
      cos_lt_cos_of_nonneg_of_le_pi H.θ_pos.le (by linarith [pi_pos]) hθ
    have e : cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    linarith
  have hG0 : Gm θ t₁ (-hh θ t₁) = G1 θ t₁ := by rw [Gm, neg_neg, H.Am_h, G1]
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := Gm θ t₁) (B := fun _ => G1 θ t₁)
    (B' := fun _ => 0) (fun x _ => (H.hasDerivAt_Gm x).continuousAt.continuousWithinAt)
    (fun x _ => (H.hasDerivAt_Gm x).hasDerivWithinAt) hG0.le continuousOn_const
    (fun x _ => hasDerivWithinAt_const _ _ _) (fun x hx hx' => ?_) hξ
  have hF := H.Fm_nonneg h1 (ξ := x) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  rw [hx']
  have hs := H.sin_pos
  have : (1 + Fm θ t₁ x) / 2 + cos θ * G1 θ t₁ > 0 := by nlinarith
  have : 0 < ((1 + Fm θ t₁ x) / 2 + cos θ * G1 θ t₁) / sin θ := div_pos this hs
  linarith

/-- **(13.13): `0 ≤ F ≤ 1` on the middle phase**, from (T1), (T2) and Lemma 13.4.2. -/
theorem Fm_mem (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) {ξ : ℝ} (hξ : |ξ| ≤ hh θ t₁) :
    0 ≤ Fm θ t₁ ξ ∧ Fm θ t₁ ξ ≤ 1 := by
  refine ⟨H.Fm_nonneg h1 hξ, ?_⟩
  obtain ⟨hl, hr⟩ := abs_le.1 hξ
  have e : Fm θ t₁ ξ = Gm θ t₁ (-ξ) := by rw [Gm, Fm, neg_neg]
  rcases h2 with h2 | h2
  · rw [e]; exact (H.Gm_le_of_lt h1 h1' h2 ⟨by linarith, by linarith⟩).trans h1'
  · rcases hr.lt_or_eq with hr | hr
    · have ht : θ / 2 - ξ ∈ Ioc t₁ (θ - t₁) := by
        unfold hh at hl hr; constructor <;> linarith
      have := h2 _ ht
      rw [show θ - (θ / 2 - ξ) = θ / 2 + ξ by ring] at this
      rw [H.FF_mid (by unfold hh at hl hr; linarith) (by unfold hh at hl hr; linarith),
        show θ / 2 + ξ - θ / 2 = ξ by ring] at this
      exact this.le
    · rw [hr, Fm, H.Am_h, ← G1]; exact h1'

/-- `1/2 ≤ ρ_β ≤ 1` on `[0, θ - t₁]`. -/
theorem rho_mem (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) {r : ℝ} (hr : r ≤ θ - t₁) :
    1 / 2 ≤ rho θ t₁ r ∧ rho θ t₁ r ≤ 1 := by
  unfold rho
  split_ifs with h
  · norm_num
  · push Not at h
    rw [H.FF_mid h.le hr]
    have := H.Fm_mem h1 h1' h2 (ξ := r - θ / 2) (by
      rw [abs_le]; unfold hh; constructor <;> linarith)
    constructor <;> linarith [this.1, this.2]

end Hyp

end AngledSofa.ThreeSofa
