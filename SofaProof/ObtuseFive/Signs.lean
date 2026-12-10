import SofaProof.ObtuseFive.Reduce
import SofaProof.ObtuseFive.Centered
import SofaProof.ThreePhase.Theta2
import SofaProof.ObtuseFive.Numeric

/-!
# The signs of the phase-I offsets at an obtuse-type root (Lemma 16.1.1, `d = L`)

At a root of obtuse type (`θ / 2 ≤ ψ < θ - φ`) with `π/2 ≤ θ < 2π/3` we prove
`τ < f(φ)` and `τ < g(φ)`, i.e. `u > 0` and `v > 1 > 0` in the notation of Section 16.1.

The proof follows Lemma 16.1.1 in elementary form.  With `y = G - 1` the reflected arm on
`[φ, θ - ψ]` and `w = e^{k (t - φ)} y`, the arm equations give
`w' = -(1/s) e^{k (t - φ)} ((1 + F)/2 + c)`, and `F = e^{k (t - φ)} u + F₀ / s` is affine in `u`.
Thus `w = α̃ + u β̃` with `α̃`, `β̃` strictly decreasing and of vanishing sine moment (the sine
moment (I) fixes the constant).  The cosine moment (R) reads `s u = P + u Q` with
`P = ⟨α̃⟩_cos > 0` (`centered_cos_pos`) and `|Q| ≤ e^{-k L} L² / (4 s) < s`
(`centered_cos_le`; this is the slope bound `1 - D* < 1` of Lemma 16.1.1).  Hence `u > 0`, then
`w` decreases strictly, and the sine moment forces `w(φ) = v - 1 > 0`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set intervalIntegral MeasureTheory
open AngledSofa.FivePhase

/-- The derivative of the weighted reflected arm `w = e^{k (t - φ)} (G - 1)` on phase II. -/
theorem hasDerivAt_wO {θ φ lam : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => exp (cos θ / sin θ * (t - φ)) *
        ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1))
      (-(1 / sin θ) * exp (cos θ / sin θ * (t - φ)) *
          ((1 + F0 θ φ t / sin θ) / 2 + cos θ) +
        (fI θ lam φ - tan (θ / 2)) / sin θ *
          (-(1 / (2 * sin θ)) *
            (exp (cos θ / sin θ * (t - φ)) * exp (cos θ / sin θ * (t - φ))))) t := by
  have h1 : HasDerivAt (fun t => exp (cos θ / sin θ * (t - φ)))
      (exp (cos θ / sin θ * (t - φ)) * (cos θ / sin θ)) t := by
    have := ((hasDerivAt_id t).sub_const φ).const_mul (cos θ / sin θ)
    simpa using this.exp
  have h2 := ((hasDerivAt_gII θ φ lam t).sub_const (tan (θ / 2))).div_const (sin θ)
  have h3 := h1.mul (h2.sub_const 1)
  refine h3.congr_deriv ?_
  have hfm := fMid_sub_tan_half hs φ lam t
  have hfm' : fMid θ φ lam t = tan (θ / 2) +
      exp (cos θ / sin θ * (t - φ)) * (fI θ lam φ - tan (θ / 2)) + F0 θ φ t := by linarith
  rw [hfm', tan_half_eq hs]
  field_simp
  ring_nf
  linear_combination 2 * sin_sq_add_cos_sq θ

/-- The numerical slope bound: `e^{-k L} L² < 4 s²` for `L < θ / 2`, `π/2 ≤ θ < 2π/3`. -/
theorem slope_bound {θ L : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) (hL0 : 0 ≤ L)
    (hL : L < θ / 2) : exp (-(cos θ / sin θ) * L) * L ^ 2 < 4 * sin θ ^ 2 := by
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
  have hc1 : -(1 / 2) < cos θ :=
    ThreePhaseMatch.cos_gt_of_lt_two_pi_div_three (by linarith [pi_pos]) hθ₁
  have hsc := sin_sq_add_cos_sq θ
  have hL1 : L < 1.05 := by linarith [pi_lt_d2]
  set x := -(cos θ / sin θ) * L with hx
  have hx0 : 0 ≤ x := by
    rw [hx]; exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hc0 hs.le)) hL0
  have hxs : x * sin θ = -cos θ * L := by rw [hx]; field_simp
  have hx2 : 3 * x ^ 2 < L ^ 2 + 0.0001 := by
    have h1 : x ^ 2 * sin θ ^ 2 = cos θ ^ 2 * L ^ 2 := by rw [← mul_pow, hxs]; ring
    have hc2 : cos θ ^ 2 < 1 / 4 := by nlinarith
    have hs2 : 3 / 4 < sin θ ^ 2 := by nlinarith
    have h2 : x ^ 2 * sin θ ^ 2 ≤ L ^ 2 / 4 := by rw [h1]; nlinarith [sq_nonneg L]
    have h3 : 3 / 4 * x ^ 2 ≤ x ^ 2 * sin θ ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith
  have hxlt : x < 0.62 := by nlinarith
  have hexp : exp x ≤ 1 + x + x ^ 2 := by
    have := abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; linarith)
    linarith [le_abs_self (exp x - 1 - x)]
  have hs2 : 3 / 4 < sin θ ^ 2 := by nlinarith
  have hE : exp x < 2 := by nlinarith
  have hL2 : L ^ 2 < 1.1025 := by nlinarith
  nlinarith [exp_pos x, sq_nonneg L]

/-- The numerical slope bound with a margin: `e^{-k L} L² < 2.21` for `L < θ / 2`. -/
theorem slope_bound_margin {θ L : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) (hL0 : 0 ≤ L)
    (hL : L < θ / 2) : exp (-(cos θ / sin θ) * L) * L ^ 2 < 2.21 := by
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
  have hc1 : -(1 / 2) < cos θ :=
    ThreePhaseMatch.cos_gt_of_lt_two_pi_div_three (by linarith [pi_pos]) hθ₁
  have hsc := sin_sq_add_cos_sq θ
  have hL1 : L < 1.05 := by linarith [pi_lt_d2]
  set x := -(cos θ / sin θ) * L with hx
  have hx0 : 0 ≤ x := by
    rw [hx]; exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hc0 hs.le)) hL0
  have hxs : x * sin θ = -cos θ * L := by rw [hx]; field_simp
  have hx2 : 3 * x ^ 2 < L ^ 2 + 0.0001 := by
    have h1 : x ^ 2 * sin θ ^ 2 = cos θ ^ 2 * L ^ 2 := by rw [← mul_pow, hxs]; ring
    have hc2 : cos θ ^ 2 < 1 / 4 := by nlinarith
    have hs2 : 3 / 4 < sin θ ^ 2 := by nlinarith
    have h2 : x ^ 2 * sin θ ^ 2 ≤ L ^ 2 / 4 := by rw [h1]; nlinarith [sq_nonneg L]
    have h3 : 3 / 4 * x ^ 2 ≤ x ^ 2 * sin θ ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith
  have hxlt : x < 0.62 := by nlinarith
  have hexp : exp x ≤ 1 + x + x ^ 2 := by
    have := abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; linarith)
    linarith [le_abs_self (exp x - 1 - x)]
  have hs2 : 3 / 4 < sin θ ^ 2 := by nlinarith
  have hE : exp x < 2 := by nlinarith
  have hL2 : L ^ 2 < 1.1025 := by nlinarith
  nlinarith [exp_pos x, sq_nonneg L]

set_option maxHeartbeats 4000000 in
/-- **The signs and crude bounds of the phase-I offsets at an obtuse-type root** (Lemma 16.1.1 for `d = L`,
Theorem 13.6.3(e)): `τ < f(φ)` and `τ < g(φ)`. -/
theorem obtuse_signs_bounds {θ φ ψ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3)
    (h : ObtuseTypeRoot θ φ ψ lam) :
    tan (θ / 2) < fI θ lam φ ∧ tan (θ / 2) < gI θ lam φ ∧
      fI θ lam φ - tan (θ / 2) ≤ 600 ∧ gI θ lam φ - tan (θ / 2) ≤ 1300 := by
  obtain ⟨hφ, h1, h2, hM⟩ := h
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
  have hc1 : -(1 / 2) < cos θ :=
    ThreePhaseMatch.cos_gt_of_lt_two_pi_div_three (by linarith [pi_pos]) hθ₁
  have hk0 : cos θ / sin θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc0 hs.le
  obtain ⟨-, hI, hR⟩ :=
    (obtuseTypeMatch_iff hθ₀ hπ hφ.le (by linarith) h1 (by linarith)).mp hM
  set b := θ - ψ with hb
  have hφb : φ < b := by rw [hb]; linarith
  have hLθ : b - φ < θ / 2 := by rw [hb]; linarith
  have hbπ : b - φ < π := by linarith
  set k := cos θ / sin θ with hk
  set τ := tan (θ / 2) with hτ
  set u := (fI θ lam φ - τ) / sin θ with hu
  set e : ℝ → ℝ := fun t => exp (-k * (t - φ)) with he
  set w : ℝ → ℝ := fun t => exp (k * (t - φ)) * ((gII θ φ lam t - τ) / sin θ - 1) with hw
  set A₀ : ℝ → ℝ := fun t => -(1 / sin θ) * exp (k * (t - φ)) *
    ((1 + F0 θ φ t / sin θ) / 2 + cos θ) with hA₀
  set B₀ : ℝ → ℝ := fun t => -(1 / (2 * sin θ)) * (exp (k * (t - φ)) * exp (k * (t - φ)))
    with hB₀
  have hF0 := continuous_F0 θ φ
  have hA₀c : Continuous A₀ := by rw [hA₀]; fun_prop
  have hB₀c : Continuous B₀ := by rw [hB₀]; fun_prop
  have hec : Continuous e := by rw [he]; fun_prop
  have hepos : ∀ t, 0 < e t := fun t => exp_pos _
  have hwd : ∀ t, HasDerivAt w (A₀ t + u * B₀ t) t := fun t => hasDerivAt_wO hs.ne' t
  have hwc : Continuous w :=
    continuous_iff_continuousAt.mpr fun t => (hwd t).continuousAt
  -- the two primitives
  set α : ℝ → ℝ := fun t => ∫ x in φ..t, A₀ x with hα
  set β : ℝ → ℝ := fun t => ∫ x in φ..t, B₀ x with hβ
  have hαd : ∀ t, HasDerivAt α (A₀ t) t := fun t =>
    (hA₀c.integral_hasStrictDerivAt φ t).hasDerivAt
  have hβd : ∀ t, HasDerivAt β (B₀ t) t := fun t =>
    (hB₀c.integral_hasStrictDerivAt φ t).hasDerivAt
  have hαc : Continuous α := continuous_iff_continuousAt.mpr fun t => (hαd t).continuousAt
  have hβc : Continuous β := continuous_iff_continuousAt.mpr fun t => (hβd t).continuousAt
  have hdec : ∀ t, w t = w φ + α t + u * β t := by
    have hD : ∀ t, HasDerivAt (fun t => w t - α t - u * β t) 0 t := fun t => by
      have := ((hwd t).sub (hαd t)).sub ((hβd t).const_mul u)
      refine this.congr_deriv ?_; ring
    intro t
    have := is_const_of_deriv_eq_zero (fun y => (hD y).differentiableAt) (fun y => (hD y).deriv)
      t φ
    simp only [hα, hβ, intervalIntegral.integral_same, mul_zero, sub_zero] at this
    linarith
  -- the moments in terms of `w`
  have hyw : ∀ t, (gII θ φ lam t - τ) / sin θ - 1 = e t * w t := by
    intro t
    simp only [he, hw]
    rw [← mul_assoc, ← exp_add, show -k * (t - φ) + k * (t - φ) = 0 by ring, exp_zero, one_mul]
  have hS : ∫ t in φ..b, w t * (e t * sin (t - φ)) = 0 := by
    rw [← hI, momentIO]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hyw t]; ring
  have hC : ∫ t in φ..b, w t * (e t * cos (t - φ)) = sin θ * u := by
    have : momentRO θ φ ψ lam = 0 := hR
    rw [momentRO, sub_eq_zero] at this
    rw [hu, mul_div_cancel₀ _ hs.ne', ← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hyw t]; ring
  -- centering
  set σ := ∫ t in φ..b, e t * sin (t - φ) with hσ
  have hσpos : 0 < σ := integral_pos_of_pos_Ioo (by fun_prop) hφb fun t ht =>
    mul_pos (hepos t) (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
  set Sα := ∫ t in φ..b, α t * (e t * sin (t - φ))
  set Sβ := ∫ t in φ..b, β t * (e t * sin (t - φ))
  set α' : ℝ → ℝ := fun t => α t - Sα / σ with hα'
  set β' : ℝ → ℝ := fun t => β t - Sβ / σ with hβ'
  have hint : ∀ (g : ℝ → ℝ) (c : ℝ), Continuous g →
      ∫ t in φ..b, (g t - c) * (e t * sin (t - φ)) =
        (∫ t in φ..b, g t * (e t * sin (t - φ))) - c * σ := by
    intro g c hg
    have e1 : (fun t => (g t - c) * (e t * sin (t - φ))) =
        fun t => g t * (e t * sin (t - φ)) - c * (e t * sin (t - φ)) := by funext t; ring
    rw [e1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
  have hα'0 : ∫ t in φ..b, α' t * (e t * sin (t - φ)) = 0 := by
    rw [hα', hint α _ hαc, div_mul_cancel₀ _ hσpos.ne', sub_self]
  have hβ'0 : ∫ t in φ..b, β' t * (e t * sin (t - φ)) = 0 := by
    rw [hβ', hint β _ hβc, div_mul_cancel₀ _ hσpos.ne', sub_self]
  have hwφ : w φ * σ + Sα + u * Sβ = 0 := by
    have e1 : (fun t => w t * (e t * sin (t - φ))) = fun t =>
        w φ * (e t * sin (t - φ)) + α t * (e t * sin (t - φ)) +
          u * (β t * (e t * sin (t - φ))) := by
      funext t; rw [hdec t]; ring
    rw [e1, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hS
    linarith
  have hwsplit : ∀ t, w t = α' t + u * β' t := by
    intro t
    rw [hdec t, hα', hβ']
    have : w φ = -(Sα + u * Sβ) / σ := by field_simp; linarith
    rw [this]; field_simp; ring
  have hα'c : Continuous α' := by rw [hα']; fun_prop
  have hβ'c : Continuous β' := by rw [hβ']; fun_prop
  -- the cosine moment
  set P := ∫ t in φ..b, α' t * (e t * cos (t - φ))
  set Q := ∫ t in φ..b, β' t * (e t * cos (t - φ))
  have hPQ : sin θ * u = P + u * Q := by
    rw [← hC]
    have e1 : (fun t => w t * (e t * cos (t - φ))) = fun t =>
        α' t * (e t * cos (t - φ)) + u * (β' t * (e t * cos (t - φ))) := by
      funext t; rw [hwsplit t]; ring
    rw [e1, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
  -- the signs of the derivatives
  have hA₀neg : ∀ t, φ ≤ t → A₀ t < 0 := by
    intro t ht
    have h0 := F0_nonneg (θ := θ) ht
    have : 0 < (1 + F0 θ φ t / sin θ) / 2 + cos θ := by
      have := div_nonneg h0 hs.le; linarith
    simp only [hA₀]
    have := exp_pos (k * (t - φ))
    have h1s : 0 < 1 / sin θ := by positivity
    nlinarith [mul_pos (mul_pos h1s this) ‹0 < (1 + F0 θ φ t / sin θ) / 2 + cos θ›]
  have hB₀neg : ∀ t, B₀ t < 0 := by
    intro t
    simp only [hB₀]
    have := mul_pos (exp_pos (k * (t - φ))) (exp_pos (k * (t - φ)))
    have h1s : 0 < 1 / (2 * sin θ) := by positivity
    nlinarith
  have hα'anti : StrictAntiOn α' (Icc φ b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc φ b) hα'c.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    have : HasDerivAt α' (A₀ x) x := (hαd x).sub_const _
    rw [this.deriv]; exact hA₀neg x hx.1.le
  have hβ'anti : StrictAntiOn β' (Icc φ b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc φ b) hβ'c.continuousOn fun x hx => ?_
    have : HasDerivAt β' (B₀ x) x := (hβd x).sub_const _
    rw [this.deriv]; exact hB₀neg x
  have hP : 0 < P := centered_cos_pos hφb hbπ hepos hec hα'c hα'anti hα'0
  -- the slope bound
  have hEb : ∀ t ∈ Icc φ b, e t ≤ exp (-k * (b - φ)) := by
    intro t ht
    simp only [he]
    apply exp_le_exp.mpr
    have : 0 ≤ -k := by linarith
    nlinarith [ht.1, ht.2]
  have hB₀bd : ∀ x, φ ≤ x → |B₀ x| ≤ 1 / (2 * sin θ) := by
    intro x hx'
    have hle : exp (k * (x - φ)) ≤ 1 := by
      rw [← exp_zero]; apply exp_le_exp.mpr
      exact mul_nonpos_of_nonpos_of_nonneg hk0 (by linarith)
    have hpos := exp_pos (k * (x - φ))
    have hEE : exp (k * (x - φ)) * exp (k * (x - φ)) ≤ 1 := mul_le_one₀ hle hpos.le hle
    have h1s : 0 < 1 / (2 * sin θ) := by positivity
    rw [abs_of_neg (hB₀neg x)]
    calc -B₀ x = 1 / (2 * sin θ) * (exp (k * (x - φ)) * exp (k * (x - φ))) := by
          rw [hB₀]; ring
      _ ≤ 1 / (2 * sin θ) * 1 := mul_le_mul_of_nonneg_left hEE h1s.le
      _ = 1 / (2 * sin θ) := mul_one _
  have hKb : ∀ t ∈ Icc φ b, ∀ t' ∈ Icc φ b, |β' t - β' t'| ≤ 1 / (2 * sin θ) * |t - t'| := by
    intro t ht t' ht'
    have e1 : β' t - β' t' = ∫ x in t'..t, B₀ x := by
      simp only [hβ', hβ]
      rw [sub_sub_sub_cancel_right,
        intervalIntegral.integral_interval_sub_left (hB₀c.intervalIntegrable _ _)
          (hB₀c.intervalIntegrable _ _)]
    rw [e1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t') (b := t) (f := B₀)
      (C := 1 / (2 * sin θ)) (fun x hx => by
        have hx' : φ ≤ x := by
          rcases le_total t' t with h | h
          · rw [uIoc_of_le h] at hx; linarith [hx.1, ht'.1]
          · rw [uIoc_of_ge h] at hx; linarith [hx.1, ht.1]
        rw [Real.norm_eq_abs]
        exact hB₀bd x hx')
    rw [Real.norm_eq_abs] at this
    exact this
  have hQ := centered_cos_le hφb hbπ hepos hec hβ'c hEb hKb hβ'0
  have hnum := slope_bound hθ₀ hθ₁ (by linarith) hLθ
  have hQs : Q < sin θ := by
    have h1 : exp (-k * (b - φ)) * (1 / (2 * sin θ)) * (b - φ) ^ 2 / 2 < sin θ := by
      rw [show exp (-k * (b - φ)) * (1 / (2 * sin θ)) * (b - φ) ^ 2 / 2 =
        exp (-(cos θ / sin θ) * (b - φ)) * (b - φ) ^ 2 / (4 * sin θ) by rw [hk]; field_simp; ring]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [le_abs_self Q]
  have hQm : Q ≤ sin θ - 0.19 := by
    have hm := slope_bound_margin hθ₀ hθ₁ (by linarith) hLθ
    have h1 : exp (-k * (b - φ)) * (1 / (2 * sin θ)) * (b - φ) ^ 2 / 2 ≤ sin θ - 0.19 := by
      rw [show exp (-k * (b - φ)) * (1 / (2 * sin θ)) * (b - φ) ^ 2 / 2 =
        exp (-(cos θ / sin θ) * (b - φ)) * (b - φ) ^ 2 / (4 * sin θ) by rw [hk]; field_simp; ring]
      rw [div_le_iff₀ (by positivity)]
      obtain ⟨hs86, -⟩ := obtuse_trig hθ₀ hθ₁
      nlinarith
    linarith [le_abs_self Q]
  -- `u > 0`
  have hupos : 0 < u := by
    have : u * (sin θ - Q) = P := by linarith
    by_contra hn
    push Not at hn
    have : u * (sin θ - Q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn (by linarith)
    linarith
  -- the crude bound on `u`
  have hL1 : b - φ < 1.05 := by linarith [pi_lt_d2]
  have hαb : |α b| ≤ 3 * (b - φ) :=
    abs_primitive_le hφb.le fun t ht => abs_A₀_le hθ₀ hθ₁ ht.1 (by linarith [ht.2])
  have hβb : |β b| ≤ 0.59 * (b - φ) :=
    abs_primitive_le hφb.le fun t ht => abs_B₀_le hθ₀ hθ₁ ht.1
  have hαφ0 : α φ = 0 := intervalIntegral.integral_same
  have hβφ0 : β φ = 0 := intervalIntegral.integral_same
  obtain ⟨-, -, hα'abs⟩ := abs_le_drop hφb hbπ hepos hec hα'c hα'anti hα'0
  have hdropα : α' φ - α' b = -α b := by simp only [hα', hαφ0]; ring
  have hPb : |P| ≤ 3 * (b - φ) * 8 * (b - φ) := by
    refine abs_moment_le hφb.le (fun t ht => ?_) (fun t ht => ?_) (fun t => abs_cos_le_one _)
    · have := hα'abs t ht
      rw [hdropα] at this
      linarith [neg_le_abs (α b)]
    · rw [abs_of_pos (hepos t)]
      exact weight_le hθ₀ hθ₁ ht.1 (by linarith [ht.2])
  have hub : u ≤ 600 := by
    have h1 : u * (sin θ - Q) = P := by linarith
    have h2 : u * 0.19 ≤ u * (sin θ - Q) := mul_le_mul_of_nonneg_left (by linarith) hupos.le
    have h3 : 3 * (b - φ) * 8 * (b - φ) ≤ 3 * 1.05 * 8 * 1.05 := by
      have : 0 ≤ b - φ := by linarith
      nlinarith
    linarith [le_abs_self P]
  -- `v > 1`
  have hwanti : StrictAntiOn w (Icc φ b) := by
    intro x hx y hy hxy
    rw [hwsplit x, hwsplit y]
    have := hα'anti hx hy hxy
    have := hβ'anti hx hy hxy
    nlinarith
  obtain ⟨x₀, hx₀, hpos, hneg⟩ := centered_sign hφb hbπ hepos hec hwc hwanti hS
  have hwφpos : 0 < w φ := hpos φ ⟨le_rfl, hx₀.1⟩
  have hwbneg : w b < 0 := hneg b ⟨hx₀.2, le_rfl⟩
  have hwφb : w φ ≤ 400 := by
    have e1 : w φ - w b = (α' φ - α' b) + u * (β' φ - β' b) := by
      rw [hwsplit φ, hwsplit b]; ring
    have e2 : β' φ - β' b = -β b := by simp only [hβ', hβφ0]; ring
    rw [hdropα, e2] at e1
    have h1 : -β b ≤ 0.59 * (b - φ) := by linarith [neg_le_abs (β b)]
    have h2 : u * -β b ≤ u * (0.59 * (b - φ)) := mul_le_mul_of_nonneg_left h1 hupos.le
    have h3 : u * (0.59 * (b - φ)) ≤ 600 * (0.59 * 1.05) := by
      have : 0 ≤ b - φ := by linarith
      nlinarith
    linarith [neg_le_abs (α b)]
  have hyφ : (gII θ φ lam φ - τ) / sin θ - 1 = w φ := by
    rw [hyw φ]; simp [he]
  rw [gII_self] at hyφ
  obtain ⟨-, hs1, -⟩ := obtuse_trig hθ₀ hθ₁
  have hfI : fI θ lam φ - τ = sin θ * u := by rw [hu, mul_div_cancel₀ _ hs.ne']
  have hgI : gI θ lam φ - τ = sin θ * (1 + w φ) := by
    have : (gI θ lam φ - τ) / sin θ = 1 + w φ := by linarith
    rw [← this, mul_div_cancel₀ _ hs.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_pos hs hupos
    linarith
  · have := mul_pos hs (by linarith : (0:ℝ) < 1 + w φ)
    linarith
  · rw [hfI]; nlinarith
  · rw [hgI]; nlinarith

/-- **The signs of the phase-I offsets at an obtuse-type root** (Lemma 16.1.1 for `d = L`,
Theorem 13.6.3(e)): `τ < f(φ)` and `τ < g(φ)`. -/
theorem obtuse_signs {θ φ ψ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3)
    (h : ObtuseTypeRoot θ φ ψ lam) :
    tan (θ / 2) < fI θ lam φ ∧ tan (θ / 2) < gI θ lam φ :=
  ⟨(obtuse_signs_bounds hθ₀ hθ₁ h).1, (obtuse_signs_bounds hθ₀ hθ₁ h).2.1⟩

end AngledSofa.ObtuseFive
