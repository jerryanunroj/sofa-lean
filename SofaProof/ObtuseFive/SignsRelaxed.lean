import SofaProof.ObtuseFive.SignsGerver

/-!
# The sign argument of Lemma 16.1.1 on the closed parameter domain

`obtuse_signs_bounds` and `gerver_signs_bounds` assume a root in the open domain.  For the
boundary exclusions of Section 16.4.3 ("Excluding additional solutions": "The global moment
formula gives `u > 0` and `v > 1 > V` at every positive length, including limits at the edges")
we need the same argument for the relaxed systems, with `0 ≤ φ`, and its quantitative form
`u ≤ C L²`, `v - 1 ≤ C' L` in the length `L` of the matching interval.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set intervalIntegral MeasureTheory
open AngledSofa.FivePhase

/-- The numerical slope bound with a margin: `e^{-k L} L² < 2.21` for `L ≤ θ / 2`. -/
theorem slope_bound_margin' {θ L : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) (hL0 : 0 ≤ L)
    (hL : L ≤ θ / 2) : exp (-(cos θ / sin θ) * L) * L ^ 2 < 2.21 := by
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
/-- **Lemma 16.1.1 for the relaxed obtuse system** (`0 ≤ φ`, positive length): `u > 0`,
`v > 1`, and `u ≤ C L²`, `v - 1 ≤ 3 L + 0.59 u L`. -/
theorem obtuse_relaxed {θ φ ψ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3)
    (hφ : 0 ≤ φ) (h1 : θ / 2 ≤ ψ) (h2 : ψ < θ - φ)
    (hI : momentIO θ φ ψ lam = 0) (hR : momentRO θ φ ψ lam = 0) :
    0 < (fI θ lam φ - tan (θ / 2)) / sin θ ∧ 0 < (gI θ lam φ - tan (θ / 2)) / sin θ - 1 ∧
      (fI θ lam φ - tan (θ / 2)) / sin θ * 0.19 ≤ 24 * (θ - ψ - φ) ^ 2 ∧
      (gI θ lam φ - tan (θ / 2)) / sin θ - 1 ≤
        3 * (θ - ψ - φ) + (fI θ lam φ - tan (θ / 2)) / sin θ * (0.59 * (θ - ψ - φ)) := by
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
  have hc1 : -(1 / 2) < cos θ :=
    ThreePhaseMatch.cos_gt_of_lt_two_pi_div_three (by linarith [pi_pos]) hθ₁
  have hk0 : cos θ / sin θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc0 hs.le
  set b := θ - ψ with hb
  have hφb : φ < b := by rw [hb]; linarith
  have hLθ : b - φ ≤ θ / 2 := by rw [hb]; linarith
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
  have hQm : Q ≤ sin θ - 0.19 := by
    have hm := slope_bound_margin' hθ₀ hθ₁ (by linarith) hLθ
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
  have hub : u * 0.19 ≤ 24 * (b - φ) ^ 2 := by
    have h1 : u * (sin θ - Q) = P := by linarith
    have h2 : u * 0.19 ≤ u * (sin θ - Q) := mul_le_mul_of_nonneg_left (by linarith) hupos.le
    have h3 : 3 * (b - φ) * 8 * (b - φ) = 24 * (b - φ) ^ 2 := by ring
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
  have hwφb : w φ ≤ 3 * (b - φ) + u * (0.59 * (b - φ)) := by
    have e1 : w φ - w b = (α' φ - α' b) + u * (β' φ - β' b) := by
      rw [hwsplit φ, hwsplit b]; ring
    have e2 : β' φ - β' b = -β b := by simp only [hβ', hβφ0]; ring
    rw [hdropα, e2] at e1
    have h1 : -β b ≤ 0.59 * (b - φ) := by linarith [neg_le_abs (β b)]
    have h2 : u * -β b ≤ u * (0.59 * (b - φ)) := mul_le_mul_of_nonneg_left h1 hupos.le
    linarith [neg_le_abs (α b)]
  have hyφ : (gII θ φ lam φ - τ) / sin θ - 1 = w φ := by
    rw [hyw φ]; simp [he]
  rw [gII_self] at hyφ
  exact ⟨hupos, by rw [hyφ]; exact hwφpos, hub, by rw [hyφ]; exact hwφb⟩

/-- The Gerver slope bound on the closed domain: `d tan (L / 2) < 1.05` for `0 ≤ d`,
`L + d ≤ θ`. -/
theorem gerver_slope_bound' {θ d L : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) (hd0 : 0 ≤ d)
    (hd : d < θ / 2) (hL0 : 0 < L) (hLd : L + d ≤ θ) :
    d * ((1 - cos L) / sin L) < 1.05 := by
  have hsL : sin L ≠ 0 := (sin_pos_of_pos_of_lt_pi hL0 (by linarith [pi_pos])).ne'
  rw [← tan_half_eq hsL]
  have htpos : 0 < tan (L / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith)
    (by linarith [pi_pos])
  rcases le_or_gt d 0.6 with h | h
  · have ht : tan (L / 2) < √3 := by
      rw [← tan_pi_div_three]
      exact strictMonoOn_tan ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith [pi_pos])
    have h3 : √3 < 1.7321 := by
      rw [sqrt_lt' (by norm_num)]; norm_num
    have := mul_le_mul_of_nonneg_right h htpos.le
    nlinarith
  · have ht : tan (L / 2) < 1 := by
      rw [← tan_pi_div_four]
      exact strictMonoOn_tan ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith [pi_pos, pi_lt_d2])
    have : d < 1.0472 := by linarith [pi_lt_d4]
    nlinarith

set_option maxHeartbeats 8000000 in
/-- **Lemma 16.1.1 for the relaxed Gerver system** (`0 ≤ φ ≤ ψ < θ / 2`): `u > 0`, `v > 1`,
and `u ≤ C L²`, `v - 1 ≤ 3 L + 0.59 u L`. -/
theorem gerver_relaxed {θ φ ψ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3)
    (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ) (hψ : ψ < θ / 2) (hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ)
    (hI : momentI θ φ ψ lam = 0) (hR : momentR θ φ ψ lam = 0) :
    0 < (fI θ lam φ - tan (θ / 2)) / sin θ ∧ 0 < (gI θ lam φ - tan (θ / 2)) / sin θ - 1 ∧
      (fI θ lam φ - tan (θ / 2)) / sin θ * 0.2 ≤ 24 * (θ - ψ - φ) ^ 2 ∧
      (gI θ lam φ - tan (θ / 2)) / sin θ - 1 ≤
        3 * (θ - ψ - φ) + (fI θ lam φ - tan (θ / 2)) / sin θ * (0.59 * (θ - ψ - φ)) := by
  have hπ : θ < π := by linarith [pi_pos]
  have hθpos : 0 < θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos hπ
  have hc0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
  have hc1 : -(1 / 2) < cos θ :=
    ThreePhaseMatch.cos_gt_of_lt_two_pi_div_three (by linarith [pi_pos]) hθ₁
  have hk0 : cos θ / sin θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc0 hs.le
  have hψb : ψ < θ - ψ := by linarith
  have hφb : φ < θ - ψ := by linarith
  set k := cos θ / sin θ with hk
  set τ := tan (θ / 2) with hτ
  set u := (fI θ lam φ - τ) / sin θ with hu
  set e : ℝ → ℝ := fun t => exp (-k * (t - φ)) with he
  set wII : ℝ → ℝ := fun t => exp (k * (t - φ)) * ((gII θ φ lam t - τ) / sin θ - 1) with hwII
  set wM : ℝ → ℝ := fun t => exp (k * (t - φ)) * ((fMid θ φ lam (θ - t) - τ) / sin θ - 1)
    with hwM
  set A₀ : ℝ → ℝ := fun t => -(1 / sin θ) * exp (k * (t - φ)) *
    ((1 + F0 θ φ t / sin θ) / 2 + cos θ) with hA₀
  set B₀ : ℝ → ℝ := fun t => -(1 / (2 * sin θ)) * (exp (k * (t - φ)) * exp (k * (t - φ)))
    with hB₀
  set AM : ℝ → ℝ := fun t => -(1 / sin θ) * exp (k * (t - φ)) * (1 + cos θ) with hAM
  have hF0 := continuous_F0 θ φ
  have hA₀c : Continuous A₀ := by rw [hA₀]; fun_prop
  have hB₀c : Continuous B₀ := by rw [hB₀]; fun_prop
  have hAMc : Continuous AM := by rw [hAM]; fun_prop
  have hec : Continuous e := by rw [he]; fun_prop
  have hepos : ∀ t, 0 < e t := fun t => exp_pos _
  have hee : ∀ t, e t * exp (k * (t - φ)) = 1 := fun t => by
    simp only [he]
    rw [← exp_add, show -k * (t - φ) + k * (t - φ) = 0 by ring, exp_zero]
  have hwIId : ∀ t, HasDerivAt wII (A₀ t + u * B₀ t) t := fun t => hasDerivAt_wO hs.ne' t
  have hwMd : ∀ t, HasDerivAt wM (AM t) t := fun t => hasDerivAt_wM hs.ne' t
  -- the primitives
  set αI : ℝ → ℝ := fun t => ∫ x in φ..t, A₀ x with hαI
  set βI : ℝ → ℝ := fun t => ∫ x in φ..t, B₀ x with hβI
  set αM : ℝ → ℝ := fun t => ∫ x in ψ..t, AM x with hαM
  have hαId : ∀ t, HasDerivAt αI (A₀ t) t := fun t =>
    (hA₀c.integral_hasStrictDerivAt φ t).hasDerivAt
  have hβId : ∀ t, HasDerivAt βI (B₀ t) t := fun t =>
    (hB₀c.integral_hasStrictDerivAt φ t).hasDerivAt
  have hαMd : ∀ t, HasDerivAt αM (AM t) t := fun t =>
    (hAMc.integral_hasStrictDerivAt ψ t).hasDerivAt
  have hαIc : Continuous αI := continuous_iff_continuousAt.mpr fun t => (hαId t).continuousAt
  have hβIc : Continuous βI := continuous_iff_continuousAt.mpr fun t => (hβId t).continuousAt
  have hαMc : Continuous αM := continuous_iff_continuousAt.mpr fun t => (hαMd t).continuousAt
  have hαIφ : αI φ = 0 := intervalIntegral.integral_same
  have hβIφ : βI φ = 0 := intervalIntegral.integral_same
  have hαMψ : αM ψ = 0 := intervalIntegral.integral_same
  have hdecII : ∀ t, wII t = wII φ + αI t + u * βI t := by
    have hD : ∀ t, HasDerivAt (fun t => wII t - αI t - u * βI t) 0 t := fun t => by
      have := ((hwIId t).sub (hαId t)).sub ((hβId t).const_mul u)
      refine this.congr_deriv ?_; ring
    intro t
    have := is_const_of_deriv_eq_zero (fun y => (hD y).differentiableAt) (fun y => (hD y).deriv)
      t φ
    simp only [hαIφ, hβIφ, mul_zero, sub_zero] at this
    linarith
  have hdecM : ∀ t, wM t = wM ψ + αM t := by
    have hD : ∀ t, HasDerivAt (fun t => wM t - αM t) 0 t := fun t => by
      have := (hwMd t).sub (hαMd t)
      refine this.congr_deriv ?_; ring
    intro t
    have := is_const_of_deriv_eq_zero (fun y => (hD y).differentiableAt) (fun y => (hD y).deriv)
      t ψ
    simp only [hαMψ, sub_zero] at this
    linarith
  have hgψ : fMid θ φ lam (θ - ψ) = gII θ φ lam ψ := by
    have := fIV_reflect_sub_gII θ φ ψ lam ψ
    rw [hJ, sub_self, mul_zero, sub_eq_zero, fIV_self] at this
    exact this
  have hψeq : wM ψ = wII ψ := by simp only [hwM, hwII]; rw [hgψ]
  -- the glued decomposition
  set α : ℝ → ℝ := fun t => αI (min t ψ) + αM (max t ψ) with hα
  set β : ℝ → ℝ := fun t => βI (min t ψ) with hβ
  set w : ℝ → ℝ := fun t => wII φ + α t + u * β t with hw
  have hαc : Continuous α :=
    (hαIc.comp (continuous_id.min continuous_const)).add
      (hαMc.comp (continuous_id.max continuous_const))
  have hβc : Continuous β := hβIc.comp (continuous_id.min continuous_const)
  have hwc : Continuous w := by rw [hw]; fun_prop
  have hαφ : α φ = 0 := by
    simp only [hα, min_eq_left hφψ, max_eq_right hφψ, hαIφ, hαMψ, add_zero]
  have hβφ : β φ = 0 := by simp only [hβ, min_eq_left hφψ, hβIφ]
  have hwφ' : w φ = wII φ := by simp only [hw, hαφ, hβφ, mul_zero, add_zero]
  have harm : ∀ t ∈ Icc φ (θ - ψ), armG θ φ ψ lam t - 1 = e t * w t := by
    intro t ht
    rcases lt_or_ge t ψ with h | h
    · have hw' : w t = wII t := by
        simp only [hw, hα, hβ, min_eq_left h.le, max_eq_right h.le, hαMψ, add_zero]
        rw [hdecII t]
      have harmt : armG θ φ ψ lam t = (gII θ φ lam t - τ) / sin θ := by
        rw [armG, fivePhaseArm_of_IV (by linarith [ht.1]) (by linarith) (by linarith [ht.1])]
        have := fIV_reflect_sub_gII θ φ ψ lam t
        rw [hJ, sub_self, mul_zero, sub_eq_zero] at this
        rw [this]
      rw [harmt, hw']
      simp only [hwII]
      rw [← mul_assoc, hee t, one_mul]
    · have hw' : w t = wM t := by
        simp only [hw, hα, hβ, min_eq_right h, max_eq_left h]
        rw [hdecM t, hψeq, hdecII ψ]; ring
      have harmt : armG θ φ ψ lam t = (fMid θ φ lam (θ - t) - τ) / sin θ := by
        rcases lt_or_ge φ (θ - t) with h' | h'
        · rw [armG, fivePhaseArm_of_mid h' (by linarith)]
        · have e : θ - t = φ := by linarith [ht.2]
          rw [armG, e, fivePhaseArm_of_le le_rfl, fMid_self]
      rw [harmt, hw']
      simp only [hwM]
      rw [← mul_assoc, hee t, one_mul]
  -- the moments in terms of `w`
  have hS : ∫ t in φ..θ - ψ, w t * (e t * sin (t - φ)) = 0 := by
    rw [← hI, momentI]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hφb.le] at ht
    rw [harm t ht]; ring
  have hC : ∫ t in φ..θ - ψ, w t * (e t * cos (t - φ)) = sin θ * u := by
    have : momentR θ φ ψ lam = 0 := hR
    rw [momentR, sub_eq_zero] at this
    rw [hu, mul_div_cancel₀ _ hs.ne', ← this]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hφb.le] at ht
    rw [harm t ht]; ring
  set b := θ - ψ with hb
  have hbπ : b - φ < π := by rw [hb]; linarith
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
  have hdec : ∀ t, w t = w φ + α t + u * β t := fun t => by rw [hwφ']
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
  have hAMneg : ∀ t, AM t < 0 := by
    intro t
    simp only [hAM]
    have := exp_pos (k * (t - φ))
    have h1s : 0 < 1 / sin θ := by positivity
    have : 0 < 1 + cos θ := by linarith
    nlinarith [mul_pos (mul_pos h1s ‹0 < exp (k * (t - φ))›) this]
  have hB₀neg : ∀ t, B₀ t < 0 := by
    intro t
    simp only [hB₀]
    have := mul_pos (exp_pos (k * (t - φ))) (exp_pos (k * (t - φ)))
    have h1s : 0 < 1 / (2 * sin θ) := by positivity
    nlinarith
  have hαIanti : StrictAntiOn αI (Ici φ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici φ) hαIc.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hαId x).deriv]; exact hA₀neg x (le_of_lt hx)
  have hβIanti : StrictAntiOn βI (Ici φ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici φ) hβIc.continuousOn fun x _ => ?_
    rw [(hβId x).deriv]; exact hB₀neg x
  have hαManti : StrictAnti αM :=
    strictAnti_of_deriv_neg fun x => by rw [(hαMd x).deriv]; exact hAMneg x
  have hαanti : StrictAntiOn α (Icc φ b) := by
    intro x hx y hy hxy
    simp only [hα]
    have hmx : min x ψ ∈ Ici φ := le_min hx.1 hφψ
    have hmy : min y ψ ∈ Ici φ := le_min hy.1 hφψ
    rcases lt_or_ge x ψ with h | h
    · have h1 : αI (min y ψ) < αI (min x ψ) := hαIanti hmx hmy (by
        rw [min_eq_left h.le]; exact lt_min hxy h)
      have h2 : αM (max y ψ) ≤ αM (max x ψ) :=
        hαManti.antitone (max_le_max hxy.le le_rfl)
      linarith
    · have h1 : αI (min y ψ) = αI (min x ψ) := by
        rw [min_eq_right h, min_eq_right (h.trans hxy.le)]
      have h2 : αM (max y ψ) < αM (max x ψ) := hαManti (by
        rw [max_eq_left h, max_eq_left (h.trans hxy.le)]; exact hxy)
      linarith
  have hβmono : ∀ x ∈ Icc φ b, ∀ y ∈ Icc φ b, x ≤ y → β y ≤ β x := by
    intro x hx y hy hxy
    exact hβIanti.antitoneOn (le_min hx.1 hφψ) (le_min hy.1 hφψ)
      (min_le_min hxy le_rfl)
  have hα'anti : StrictAntiOn α' (Icc φ b) := by
    intro x hx y hy hxy
    have := hαanti hx hy hxy
    simp only [hα']; linarith
  have hP : 0 < P := centered_cos_pos hφb hbπ hepos hec hα'c hα'anti hα'0
  -- the kernel and the integration by parts for `Q`
  have hemono : MonotoneOn e (Icc φ b) := by
    intro x _ y _ hxy
    simp only [he]
    apply exp_le_exp.mpr
    have : 0 ≤ -k := by linarith
    nlinarith
  obtain ⟨cK, hK0, hKb⟩ := kernel_bound hφb hbπ hepos hec hemono
  set T := (1 - cos (b - φ)) / sin (b - φ) with hT
  have hTpos : 0 ≤ T := div_nonneg (by linarith [cos_le_one (b - φ)])
    (sin_pos_of_pos_of_lt_pi (by linarith) hbπ).le
  set gk : ℝ → ℝ := fun t => e t * (cos (t - φ) - cK * sin (t - φ)) with hgk
  have hgkc : Continuous gk := by rw [hgk]; fun_prop
  set K : ℝ → ℝ := fun t => ∫ x in φ..t, gk x with hK
  have hKd : ∀ t, HasDerivAt K (gk t) t := fun t =>
    (hgkc.integral_hasStrictDerivAt φ t).hasDerivAt
  have hKc : Continuous K := continuous_iff_continuousAt.mpr fun t => (hKd t).continuousAt
  have hKφ : K φ = 0 := intervalIntegral.integral_same
  have hKbz : K b = 0 := hK0
  have hQ1 : Q = ∫ t in φ..b, β' t * gk t := by
    have e1 : (fun t => β' t * gk t) = fun t =>
        β' t * (e t * cos (t - φ)) - cK * (β' t * (e t * sin (t - φ))) := by
      funext t; simp only [hgk]; ring
    rw [e1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      hβ'0, mul_zero, sub_zero]
  have hβ'gk : Continuous fun t => β' t * gk t := hβ'c.mul hgkc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hβ'gk.intervalIntegrable (μ := volume) φ ψ) (hβ'gk.intervalIntegrable (μ := volume) ψ b)
  have hright : ∫ t in ψ..b, β' t * gk t = β' ψ * (K b - K ψ) := by
    have e1 : ∫ t in ψ..b, β' t * gk t = ∫ t in ψ..b, β' ψ * gk t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hψb.le] at ht
      simp only [hβ', hβ, min_eq_right ht.1, min_self]
    rw [e1, intervalIntegral.integral_const_mul, hK,
      intervalIntegral.integral_interval_sub_left (hgkc.intervalIntegrable _ _)
        (hgkc.intervalIntegrable _ _)]
  set βs : ℝ → ℝ := fun t => βI t - Sβ / σ with hβs
  have hleft : ∫ t in φ..ψ, β' t * gk t =
      βs ψ * K ψ - βs φ * K φ - ∫ t in φ..ψ, B₀ t * K t := by
    have e1 : ∫ t in φ..ψ, β' t * gk t = ∫ t in φ..ψ, βs t * gk t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hφψ] at ht
      simp only [hβ', hβ, hβs, min_eq_left ht.2]
    rw [e1]
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => (hβId x).sub_const _) (fun x _ => hKd x)
      (hB₀c.intervalIntegrable _ _) (hgkc.intervalIntegrable _ _)
  have hβ'ψ : β' ψ = βs ψ := by simp only [hβ', hβ, hβs, min_self]
  have hQ2 : Q = -∫ t in φ..ψ, B₀ t * K t := by
    rw [hQ1, ← hsplit, hleft, hright, hKφ, hKbz, hβ'ψ]; ring
  -- the bound on `Q`
  have hQb : |Q| ≤ T / (2 * sin θ) * (ψ - φ) := by
    rw [hQ2, abs_neg]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := φ) (b := ψ)
      (f := fun t => B₀ t * K t) (C := T / (2 * sin θ)) (fun x hx => by
        rw [uIoc_of_le hφψ] at hx
        have hxb : x ∈ Icc φ b := ⟨hx.1.le, by linarith [hx.2]⟩
        set E := exp (k * (x - φ)) with hE
        have hE1 : E ≤ 1 := by
          rw [hE, ← exp_zero]; apply exp_le_exp.mpr
          exact mul_nonpos_of_nonpos_of_nonneg hk0 (by linarith [hx.1])
        have hEpos : 0 < E := exp_pos _
        have hB : |B₀ x| = 1 / (2 * sin θ) * (E * E) := by
          rw [abs_of_neg (hB₀neg x)]; simp only [hB₀, hE]; ring
        have hKx := hKb x hxb
        have h1s : 0 < 1 / (2 * sin θ) := by positivity
        rw [Real.norm_eq_abs, abs_mul, hB]
        calc 1 / (2 * sin θ) * (E * E) * |K x| ≤ 1 / (2 * sin θ) * (E * E) * (e x * T) :=
              mul_le_mul_of_nonneg_left hKx (by positivity)
          _ = 1 / (2 * sin θ) * E * (e x * E) * T := by ring
          _ = 1 / (2 * sin θ) * E * T := by rw [hE, hee x]; ring
          _ ≤ 1 / (2 * sin θ) * 1 * T := by gcongr
          _ = T / (2 * sin θ) := by ring)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ ψ - φ)] at this
    exact this
  have hnum := gerver_slope_bound' hθ₀ hθ₁ (by linarith : 0 ≤ ψ - φ) (by linarith)
    (by rw [hb]; linarith : 0 < b - φ) (by rw [hb]; linarith)
  obtain ⟨hs86, hs1, -⟩ := obtuse_trig hθ₀ hθ₁
  have hQm : Q ≤ sin θ - 0.2 := by
    have h1 : T / (2 * sin θ) * (ψ - φ) ≤ sin θ - 0.2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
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
  have hL1 : b - φ < 2.1 := by rw [hb]; linarith [pi_lt_d2]
  have hαIψ : |αI ψ| ≤ 3 * (ψ - φ) :=
    abs_primitive_le hφψ fun t ht => abs_A₀_le hθ₀ hθ₁ ht.1 (by linarith [ht.2])
  have hαMb : |αM b| ≤ 3 * (b - ψ) :=
    abs_primitive_le hψb.le fun t ht => abs_AM_le hθ₀ hθ₁ (by linarith [ht.1])
  have hβIψ : |βI ψ| ≤ 0.59 * (ψ - φ) :=
    abs_primitive_le hφψ fun t ht => abs_B₀_le hθ₀ hθ₁ ht.1
  have hαb : α b = αI ψ + αM b := by
    simp only [hα, min_eq_right hψb.le, max_eq_left hψb.le]
  have hβb : β b = βI ψ := by simp only [hβ, min_eq_right hψb.le]
  have hαbb : |α b| ≤ 3 * (b - φ) := by
    rw [hαb]
    calc |αI ψ + αM b| ≤ |αI ψ| + |αM b| := abs_add_le _ _
      _ ≤ 3 * (ψ - φ) + 3 * (b - ψ) := add_le_add hαIψ hαMb
      _ = 3 * (b - φ) := by ring
  obtain ⟨-, -, hα'abs⟩ := abs_le_drop hφb hbπ hepos hec hα'c hα'anti hα'0
  have hdropα : α' φ - α' b = -α b := by simp only [hα', hαφ]; ring
  have hPb : |P| ≤ 3 * (b - φ) * 8 * (b - φ) := by
    refine abs_moment_le hφb.le (fun t ht => ?_) (fun t ht => ?_) (fun t => abs_cos_le_one _)
    · have := hα'abs t ht
      rw [hdropα] at this
      linarith [neg_le_abs (α b)]
    · rw [abs_of_pos (hepos t)]
      exact weight_le hθ₀ hθ₁ ht.1 (by linarith [ht.2])
  have hub : u * 0.2 ≤ 24 * (b - φ) ^ 2 := by
    have h1 : u * (sin θ - Q) = P := by linarith
    have h2 : u * 0.2 ≤ u * (sin θ - Q) := mul_le_mul_of_nonneg_left (by linarith) hupos.le
    have h3 : 3 * (b - φ) * 8 * (b - φ) = 24 * (b - φ) ^ 2 := by ring
    linarith [le_abs_self P]
  -- `v > 1`
  have hwanti : StrictAntiOn w (Icc φ b) := by
    intro x hx y hy hxy
    rw [hwsplit x, hwsplit y]
    have h1 := hα'anti hx hy hxy
    have h2 : β' y ≤ β' x := by simp only [hβ']; linarith [hβmono x hx y hy hxy.le]
    nlinarith
  obtain ⟨x₀, hx₀, hpos, hneg⟩ := centered_sign hφb hbπ hepos hec hwc hwanti hS
  have hwφpos : 0 < w φ := hpos φ ⟨le_rfl, hx₀.1⟩
  have hwbneg : w b < 0 := hneg b ⟨hx₀.2, le_rfl⟩
  have hwφb : w φ ≤ 3 * (b - φ) + u * (0.59 * (b - φ)) := by
    have e1 : w φ - w b = (α' φ - α' b) + u * (β' φ - β' b) := by
      rw [hwsplit φ, hwsplit b]; ring
    have e2 : β' φ - β' b = -βI ψ := by simp only [hβ', hβφ, hβb]; ring
    rw [hdropα, e2] at e1
    have h1 : -βI ψ ≤ 0.59 * (b - φ) := by
      have : ψ - φ ≤ b - φ := by linarith
      linarith [neg_le_abs (βI ψ)]
    have h2 : u * -βI ψ ≤ u * (0.59 * (b - φ)) := mul_le_mul_of_nonneg_left h1 hupos.le
    linarith [neg_le_abs (α b)]
  have hyφ : (gI θ lam φ - τ) / sin θ - 1 = w φ := by
    rw [hwφ']; simp [hwII, gII_self]
  exact ⟨hupos, by rw [hyφ]; exact hwφpos, hub, by rw [hyφ]; exact hwφb⟩

end AngledSofa.ObtuseFive
