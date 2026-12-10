import SofaProof.FivePhase.EdgeZero

/-!
# The half moment (Step 4 of Section A.2.1)

`HalfMoment θ` is the inequality `∫_0^{θ/2} (1 - F₁(x)) sin x dx > 0`.  Step 4 of
Section A.2.1 proves it by a chain of weighted means of `F₁`:

  `⟨F₁⟩_{sin x, θ/2} ≤ ⟨F₁⟩_{x, θ/2} ≤ ⟨F₁⟩_{θ - x, θ} ≤ ⟨F₁⟩_{sin (θ - x), θ} < 1`,

where `⟨F⟩_{w, a} = ∫_0^a F w / ∫_0^a w`.  The first and third steps use only that `F₁` is
increasing (the weight `sin` is front-loaded relative to the linear weight, by concavity of
`sin`); the second uses that `F₁` is convex; the last is `-s N₁(θ) > 0`, i.e. `N(0, 0) < 0`.

Each comparison is proved here by integration by parts against an explicit antiderivative of
the difference of the normalized weights.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral Set

/-! ## Generic tools -/

/-- Integration by parts with vanishing boundary term. -/
theorem integral_mul_eq_neg_of_boundary {F F' U u : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hU : ∀ x, HasDerivAt U (u x) x)
    (hF' : Continuous F') (hu : Continuous u) (hbd : F b * U b = F a * U a) :
    ∫ x in a..b, F x * u x = -∫ x in a..b, F' x * U x := by
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hF x) (fun x _ => hU x)
    (hF'.intervalIntegrable _ _) (hu.intervalIntegrable _ _), hbd]
  ring

/-- Concavity of `sin`: `(1 - cos x) / x²` is antitone on `[0, π]`, in the form
`v² (1 - cos w) ≤ w² (1 - cos v)` for `0 ≤ v ≤ w ≤ π`. -/
theorem sq_mul_one_sub_cos_le {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ π) :
    v ^ 2 * (1 - cos w) ≤ w ^ 2 * (1 - cos v) := by
  rcases hvw.eq_or_lt with h | hlt
  · rw [h]
  have hw₀ : 0 < w := lt_of_le_of_lt hv hlt
  have key : v * sin (w / 2) ≤ w * sin (v / 2) := by
    have h0m : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
    have hwm : w / 2 ∈ Icc 0 π := ⟨by linarith, by linarith [pi_pos]⟩
    have ha : (0 : ℝ) ≤ 1 - v / w := by rw [sub_nonneg, div_le_one hw₀]; exact hlt.le
    have hc := strictConcaveOn_sin_Icc.concaveOn.2 h0m hwm ha (div_nonneg hv hw₀.le)
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hc
    have e : v / w * (w / 2) = v / 2 := by field_simp
    rw [e] at hc
    have := mul_le_mul_of_nonneg_left hc hw₀.le
    calc v * sin (w / 2) = w * (v / w * sin (w / 2)) := by field_simp
      _ ≤ w * sin (v / 2) := this
  have hsw : 0 ≤ sin (w / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h1 : ∀ x : ℝ, 1 - cos x = 2 * sin (x / 2) ^ 2 := fun x => by
    have := cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    have := sin_sq_add_cos_sq (x / 2)
    linarith
  rw [h1 v, h1 w]
  have h0 : 0 ≤ v * sin (w / 2) := mul_nonneg hv hsw
  nlinarith [mul_le_mul key key h0 (le_trans h0 key)]

/-! ## The function `F₁` -/

/-- The derivative of `F₁`. -/
def F1d (θ y : ℝ) : ℝ := (cos θ / sin θ * G1 θ y + 1) / sin θ

/-- The second derivative of `F₁`. -/
def F1dd (θ y : ℝ) : ℝ := cos θ / sin θ * (cos θ / sin θ * G1 θ y + 1) / sin θ

theorem hasDerivAt_F1 (θ y : ℝ) : HasDerivAt (F1 θ) (F1d θ y) y :=
  (hasDerivAt_G1 θ y).div_const _

theorem hasDerivAt_F1d (θ y : ℝ) : HasDerivAt (F1d θ) (F1dd θ y) y := by
  have := (((hasDerivAt_G1 θ y).const_mul (cos θ / sin θ)).add_const 1).div_const (sin θ)
  unfold F1d F1dd
  exact this

theorem continuous_F1 (θ : ℝ) : Continuous (F1 θ) := by
  have := continuous_G1 θ; unfold F1; fun_prop

theorem continuous_F1d (θ : ℝ) : Continuous (F1d θ) := by
  have := continuous_G1 θ; unfold F1d; fun_prop

theorem continuous_F1dd (θ : ℝ) : Continuous (F1dd θ) := by
  have := continuous_G1 θ; unfold F1dd; fun_prop

theorem F1d_eq {θ : ℝ} (hs : sin θ ≠ 0) (y : ℝ) :
    F1d θ y = cos θ / sin θ * F1 θ y + 1 / sin θ := by
  rw [F1d, F1]; field_simp

theorem F1dd_eq (θ y : ℝ) : F1dd θ y = cos θ / sin θ * F1d θ y := by
  rw [F1dd, F1d]; ring

section Signs

variable {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2)
include hθ₀ hθ

theorem F1_nonneg_aux : 0 < sin θ ∧ 0 ≤ cos θ / sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hθ
  exact ⟨hs, div_nonneg hc hs.le⟩

theorem F1d_monotoneOn : MonotoneOn (F1d θ) (Ici 0) := by
  obtain ⟨hs, hk⟩ := F1_nonneg_aux hθ₀ hθ
  intro x hx y hy hxy
  rw [F1d_eq hs.ne', F1d_eq hs.ne']
  have := (F1_strictMonoOn hθ₀ hθ).monotoneOn hx hy hxy
  have := mul_le_mul_of_nonneg_left this hk
  linarith

theorem F1d_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ F1d θ y := by
  obtain ⟨hs, hk⟩ := F1_nonneg_aux hθ₀ hθ
  rw [F1d]
  have : 0 ≤ G1 θ y := by
    rw [G1]
    have := F0_nonneg (θ := θ) (φ := 0) (t := y) hy
    positivity
  positivity

theorem F1dd_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ F1dd θ y := by
  obtain ⟨hs, hk⟩ := F1_nonneg_aux hθ₀ hθ
  rw [F1dd_eq]
  exact mul_nonneg hk (F1d_nonneg hθ₀ hθ hy)

/-- Midpoint convexity of `F₁` about `θ / 2`. -/
theorem F1_midpoint {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ θ / 2) :
    2 * F1 θ (θ / 2) ≤ F1 θ x + F1 θ (θ - x) := by
  have hder : ∀ y, HasDerivAt (fun y => F1 θ y + F1 θ (θ - y))
      (F1d θ y - F1d θ (θ - y)) y := fun y => by
    have h2 := (hasDerivAt_F1 θ (θ - y)).comp y ((hasDerivAt_id' y).const_sub θ)
    exact ((hasDerivAt_F1 θ y).add h2).congr_deriv (by ring)
  have hanti : AntitoneOn (fun y => F1 θ y + F1 θ (θ - y)) (Icc 0 (θ / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun y => (hder y).continuousAt).continuousOn
    · exact fun y _ => (hder y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hder y).deriv, sub_nonpos]
      exact F1d_monotoneOn hθ₀ hθ (mem_Ici.mpr hy.1.le) (mem_Ici.mpr (by linarith [hy.2]))
        (by linarith [hy.2])
  have := hanti ⟨hx₀, hx⟩ ⟨by linarith, le_rfl⟩ hx
  simp only [show θ - θ / 2 = θ / 2 by ring] at this
  linarith

end Signs


/-! ## The four comparisons -/

section Chain

variable {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2)
include hθ₀ hθ

/-- First step: `⟨F₁⟩_{sin x, θ/2} ≤ ⟨F₁⟩_{x, θ/2}`. -/
theorem halfMoment_step_a :
    (∫ x in (0 : ℝ)..θ / 2, F1 θ x * sin x) / (1 - cos (θ / 2)) ≤
      2 / (θ / 2) ^ 2 * ∫ x in (0 : ℝ)..θ / 2, F1 θ x * x := by
  have hC : 0 < 1 - cos (θ / 2) := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) (half_pos hθ₀)
    rw [cos_zero] at this; linarith
  have hb : 0 < θ / 2 := half_pos hθ₀
  set U : ℝ → ℝ := fun x => (1 - cos x) / (1 - cos (θ / 2)) - x ^ 2 / (θ / 2) ^ 2 with hUdef
  have hU : ∀ x, HasDerivAt U (sin x / (1 - cos (θ / 2)) - 2 * x / (θ / 2) ^ 2) x := by
    intro x
    have h1 := (((hasDerivAt_cos x).const_sub 1).div_const (1 - cos (θ / 2)))
    have h2 := ((hasDerivAt_pow 2 x).div_const ((θ / 2) ^ 2))
    exact (h1.sub h2).congr_deriv (by push_cast; ring)
  have hbp := integral_mul_eq_neg_of_boundary (a := 0) (b := θ / 2) (hasDerivAt_F1 θ) hU
    (continuous_F1d θ) (by fun_prop) (by simp only [hUdef]; field_simp; simp)
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..θ / 2, F1d θ x * U x := by
    refine intervalIntegral.integral_nonneg hb.le fun x hx => ?_
    refine mul_nonneg (F1d_nonneg hθ₀ hθ hx.1) ?_
    simp only [hUdef, sub_nonneg]
    rw [div_le_div_iff₀ (by positivity) hC]
    have := sq_mul_one_sub_cos_le hx.1 hx.2 (by linarith [pi_pos])
    linarith
  have hsplit : ∫ x in (0 : ℝ)..θ / 2, F1 θ x * (sin x / (1 - cos (θ / 2)) - 2 * x / (θ / 2) ^ 2)
      = (∫ x in (0 : ℝ)..θ / 2, F1 θ x * sin x) / (1 - cos (θ / 2)) -
        2 / (θ / 2) ^ 2 * ∫ x in (0 : ℝ)..θ / 2, F1 θ x * x := by
    have hc := continuous_F1 θ
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    congr 1; ext x; ring
  linarith

/-- Third step: `⟨F₁⟩_{θ - x, θ} ≤ ⟨F₁⟩_{sin (θ - x), θ}`. -/
theorem halfMoment_step_c :
    2 / θ ^ 2 * (∫ x in (0 : ℝ)..θ, F1 θ x * (θ - x)) ≤
      (∫ x in (0 : ℝ)..θ, F1 θ x * sin (θ - x)) / (1 - cos θ) := by
  have hc : 0 < 1 - cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) hθ₀
    rw [cos_zero] at this; linarith
  set U : ℝ → ℝ := fun x => (2 * θ * x - x ^ 2) / θ ^ 2 - (cos (θ - x) - cos θ) / (1 - cos θ)
    with hUdef
  have hU : ∀ x, HasDerivAt U ((2 * θ - 2 * x) / θ ^ 2 - sin (θ - x) / (1 - cos θ)) x := by
    intro x
    have h0 := (hasDerivAt_cos (θ - x)).comp x ((hasDerivAt_id' x).const_sub θ)
    have h1 := ((h0.sub_const (cos θ)).div_const (1 - cos θ))
    have h2 := ((((hasDerivAt_id' x).const_mul (2 * θ)).sub (hasDerivAt_pow 2 x)).div_const
      (θ ^ 2))
    exact (h2.sub h1).congr_deriv (by push_cast; ring)
  have hbp := integral_mul_eq_neg_of_boundary (a := 0) (b := θ) (hasDerivAt_F1 θ) hU
    (continuous_F1d θ) (by fun_prop) (by
      have : U θ = 0 := by simp only [hUdef, sub_self, cos_zero]; field_simp; ring
      have h0 : U 0 = 0 := by simp only [hUdef, sub_zero]; field_simp; ring
      rw [this, h0, mul_zero, mul_zero])
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..θ, F1d θ x * U x := by
    refine intervalIntegral.integral_nonneg hθ₀.le fun x hx => ?_
    refine mul_nonneg (F1d_nonneg hθ₀ hθ hx.1) ?_
    have e : U x = (1 - cos (θ - x)) / (1 - cos θ) - (θ - x) ^ 2 / θ ^ 2 := by
      simp only [hUdef]; field_simp; ring
    rw [e, sub_nonneg, div_le_div_iff₀ (by positivity) hc]
    have := sq_mul_one_sub_cos_le (v := θ - x) (w := θ) (by linarith [hx.2]) (by linarith [hx.1])
      (by linarith [pi_pos])
    linarith
  have hsplit : ∫ x in (0 : ℝ)..θ, F1 θ x * ((2 * θ - 2 * x) / θ ^ 2 - sin (θ - x) / (1 - cos θ))
      = 2 / θ ^ 2 * (∫ x in (0 : ℝ)..θ, F1 θ x * (θ - x)) -
        (∫ x in (0 : ℝ)..θ, F1 θ x * sin (θ - x)) / (1 - cos θ) := by
    have hc := continuous_F1 θ
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    congr 1; ext x; ring
  linarith

/-- Last step: `∫_0^θ F₁(x) sin (θ - x) dx = s G₁(θ) - 1 - c`, and `s G₁(θ) = c + E_k(θ) / s`. -/
theorem halfMoment_step_d :
    ∫ x in (0 : ℝ)..θ, F1 θ x * sin (θ - x) = cos θ + F0 θ 0 θ / sin θ - 1 - cos θ := by
  obtain ⟨hs, -⟩ := F1_nonneg_aux hθ₀ hθ
  set Ψ : ℝ → ℝ := fun x => sin θ * G1 θ x * cos (θ - x) + cos θ * G1 θ x * sin (θ - x) +
    sin θ * sin (θ - x) - cos θ * cos (θ - x) with hΨ
  have hder : ∀ x, HasDerivAt Ψ (F1 θ x * sin (θ - x)) x := by
    intro x
    have hc0 := (hasDerivAt_cos (θ - x)).comp x ((hasDerivAt_id' x).const_sub θ)
    have hs0 := (hasDerivAt_sin (θ - x)).comp x ((hasDerivAt_id' x).const_sub θ)
    have hG := hasDerivAt_G1 θ x
    refine (((((hG.const_mul (sin θ)).mul hc0).add ((hG.const_mul (cos θ)).mul hs0)).add
      (hs0.const_mul (sin θ))).sub (hc0.const_mul (cos θ))).congr_deriv ?_
    simp only [Function.comp_apply, F1]
    field_simp
    linear_combination (G1 θ x * sin (θ - x)) * sin_sq_add_cos_sq θ
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    ((by have := continuous_F1 θ; fun_prop : Continuous fun x => F1 θ x * sin (θ - x)).intervalIntegrable _ _)]
  simp only [hΨ, sub_self, sub_zero, cos_zero, sin_zero, G1_zero]
  have hk := mul_F0 θ 0 θ
  simp only [sub_zero] at hk
  rw [G1]
  simp only [sub_zero]
  have hexp : exp (cos θ / sin θ * θ) = 1 + cos θ / sin θ * F0 θ 0 θ := by linarith
  rw [hexp]
  field_simp
  linear_combination (F0 θ 0 θ * sin θ - sin θ ^ 2) * sin_sq_add_cos_sq θ

/-- Second step: `⟨F₁⟩_{x, θ/2} ≤ ⟨F₁⟩_{θ - x, θ}`, by convexity of `F₁` (the two weights have
the same mean `θ / 3`). -/
theorem halfMoment_step_b :
    4 * ∫ x in (0 : ℝ)..θ / 2, F1 θ x * x ≤ ∫ x in (0 : ℝ)..θ, F1 θ x * (θ - x) := by
  have hb : 0 < θ / 2 := half_pos hθ₀
  have hcF := continuous_F1 θ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := 0) (b := θ / 2) (c := θ) (f := fun x => F1 θ x * (θ - x))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have hsub : ∫ x in θ / 2..θ, F1 θ x * (θ - x) = ∫ x in (0 : ℝ)..θ / 2, F1 θ (θ - x) * x := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := θ / 2)
      (fun x => F1 θ x * (θ - x)) θ
    simp only [sub_sub_cancel, sub_zero, show θ - θ / 2 = θ / 2 by ring] at this
    exact this.symm
  -- the combined integrand and its lower bound
  have hcomb : (∫ x in (0 : ℝ)..θ, F1 θ x * (θ - x)) - 4 * ∫ x in (0 : ℝ)..θ / 2, F1 θ x * x =
      ∫ x in (0 : ℝ)..θ / 2, (F1 θ x * (θ - x) + F1 θ (θ - x) * x - 4 * (F1 θ x * x)) := by
    rw [← hsplit, hsub, intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul] <;>
    · apply Continuous.intervalIntegrable; fun_prop
  have hlow : ∫ x in (0 : ℝ)..θ / 2,
        ((F1 θ x - F1 θ (θ / 2)) * (2 * (θ / 2) - 6 * x) + F1 θ (θ / 2) * (2 * (θ / 2) - 4 * x)) ≤
      ∫ x in (0 : ℝ)..θ / 2, (F1 θ x * (θ - x) + F1 θ (θ - x) * x - 4 * (F1 θ x * x)) := by
    refine intervalIntegral.integral_mono_on hb.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    have hm := F1_midpoint hθ₀ hθ hx.1 hx.2
    have := mul_le_mul_of_nonneg_right hm hx.1
    nlinarith
  -- the lower bound is nonnegative
  set b := θ / 2 with hbdef
  have hU1 : ∀ x, HasDerivAt (fun x => 2 * b * x - 3 * x ^ 2) (2 * b - 6 * x) x := fun x => by
    have := ((hasDerivAt_id' x).const_mul (2 * b)).sub ((hasDerivAt_pow 2 x).const_mul 3)
    exact this.congr_deriv (by push_cast; ring)
  have hU2 : ∀ x, HasDerivAt (fun x => b * x ^ 2 - x ^ 3) (2 * b * x - 3 * x ^ 2) x := fun x => by
    have := ((hasDerivAt_pow 2 x).const_mul b).sub (hasDerivAt_pow 3 x)
    exact this.congr_deriv (by push_cast; ring)
  have h1 := integral_mul_eq_neg_of_boundary (a := 0) (b := b)
    (fun x => (hasDerivAt_F1 θ x).sub_const (F1 θ b)) hU1 (continuous_F1d θ) (by fun_prop)
    (by simp)
  have h2 := integral_mul_eq_neg_of_boundary (a := 0) (b := b) (hasDerivAt_F1d θ) hU2
    (continuous_F1dd θ) (by fun_prop) (by ring)
  have h3 : 0 ≤ ∫ x in (0 : ℝ)..b, F1dd θ x * (b * x ^ 2 - x ^ 3) := by
    refine intervalIntegral.integral_nonneg hb.le fun x hx => ?_
    refine mul_nonneg (F1dd_nonneg hθ₀ hθ hx.1) ?_
    have : b * x ^ 2 - x ^ 3 = x ^ 2 * (b - x) := by ring
    rw [this]; exact mul_nonneg (sq_nonneg x) (by linarith [hx.2])
  have h4 : ∫ x in (0 : ℝ)..b, (2 * b - 4 * x) = 0 := by
    have hd : ∀ x ∈ uIcc 0 b, HasDerivAt (fun x => 2 * b * x - 2 * x ^ 2) (2 * b - 4 * x) x :=
      fun x _ => by
        have := ((hasDerivAt_id' x).const_mul (2 * b)).sub ((hasDerivAt_pow 2 x).const_mul 2)
        exact this.congr_deriv (by push_cast; ring)
    rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have h5 : ∫ x in (0 : ℝ)..b,
        ((F1 θ x - F1 θ b) * (2 * b - 6 * x) + F1 θ b * (2 * b - 4 * x)) =
      ∫ x in (0 : ℝ)..b, F1dd θ x * (b * x ^ 2 - x ^ 3) := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
      h4, h1, h2]
    ring
  linarith

end Chain

/-! ## `HalfMoment` -/

/-- **Step 4 of Section A.2.1** (the weighted-mean chain): `HalfMoment θ` follows from
`N(0, 0) < 0`, i.e. from `-s N₁(θ) > 0`. -/
theorem halfMoment_of_Nres_neg {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2)
    (hN : Nres θ 0 0 < 0) : HalfMoment θ := by
  obtain ⟨hs, -⟩ := F1_nonneg_aux hθ₀ hθ
  have hc : 0 < 1 - cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) hθ₀
    rw [cos_zero] at this; linarith
  have hC : 0 < 1 - cos (θ / 2) := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) (half_pos hθ₀)
    rw [cos_zero] at this; linarith
  have hN' : cos θ + F0 θ 0 θ / sin θ - 2 < 0 := by
    rw [Nres_origin hs.ne' hθ₀.le] at hN
    by_contra h
    exact absurd hN (not_lt.mpr (div_nonneg (not_lt.mp h) hs.le))
  have hd := halfMoment_step_d hθ₀ hθ
  have ha := halfMoment_step_a hθ₀ hθ
  have hb := halfMoment_step_b hθ₀ hθ
  have hcc := halfMoment_step_c hθ₀ hθ
  set Ia := ∫ x in (0 : ℝ)..θ / 2, F1 θ x * sin x
  set P := ∫ x in (0 : ℝ)..θ / 2, F1 θ x * x
  set Q := ∫ x in (0 : ℝ)..θ, F1 θ x * (θ - x)
  set Id := ∫ x in (0 : ℝ)..θ, F1 θ x * sin (θ - x)
  have hθ2 : 0 < θ ^ 2 := by positivity
  have e8 : 2 / (θ / 2) ^ 2 * P = 2 / θ ^ 2 * (4 * P) := by
    rw [div_pow, div_div_eq_mul_div]; ring
  have hPQ : 2 / θ ^ 2 * (4 * P) ≤ 2 / θ ^ 2 * Q :=
    mul_le_mul_of_nonneg_left hb (div_nonneg zero_le_two hθ2.le)
  have hId : Id / (1 - cos θ) < 1 := by
    rw [div_lt_one hc, hd]; linarith only [hN']
  have hIa : Ia / (1 - cos (θ / 2)) < 1 := by linarith only [ha, e8, hPQ, hcc, hId]
  rw [div_lt_one hC] at hIa
  unfold HalfMoment
  have hcF := continuous_F1 θ
  have e : ∫ y in (0 : ℝ)..θ / 2, (1 - F1 θ y) * sin y =
      (∫ y in (0 : ℝ)..θ / 2, sin y) - Ia := by
    rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    congr 1; ext y; ring
  rw [e, integral_sin, cos_zero]
  linarith only [hIa]

/-- **`HalfMoment θ`** for `0 < θ ≤ π / 2`, given the sign `ζ(θ) < 0` of Lemma 8.6.1 (used only
for `θ < π / 2`), through `N(0, 0) < 0` (Lemma A.1.2). -/
theorem halfMoment {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2)
    (hζ : θ < π / 2 → θ * (cos θ / sin θ) - log (1 + 2 * cos θ - cos θ ^ 2) < 0) :
    HalfMoment θ :=
  halfMoment_of_Nres_neg hθ₀ hθ (Nres_origin_neg hθ₀ hθ hζ)

/-- The hypothesis `h4` of `acuteParameters_of_appendixA'`, from the hypothesis `hζ` there. -/
theorem halfMoment_of_phiStar (hφ : ∃! x : ℝ, PhiStarSpec x)
    (hζ : ∀ θ : ℝ, φStar < θ → θ < π / 2 →
      θ * (cos θ / sin θ) - log (1 + 2 * cos θ - cos θ ^ 2) < 0) :
    ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → HalfMoment θ := by
  intro θ h₀ h₁
  have hpos : 0 < φStar := (Classical.epsilon_spec hφ.exists : PhiStarSpec φStar).1
  exact halfMoment (by linarith) h₁ (hζ θ h₀)

end AngledSofa.FivePhase
