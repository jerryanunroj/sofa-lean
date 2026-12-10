import SofaProof.ObtuseFive.PivotMoment
import SofaProof.ObtuseFive.PivotCrossNum

/-!
# The linearized moment equations (proof of Lemma 16.4.1)

Along the direction `(δL, δu, δv) = (1, u_L, v_L)` that keeps both moments fixed, the arm `Y`
varies by `h(x) = v_L e^{-k x} - u_L E(x)/(2 s)`, and the two linearized moment equations read
`∫₀ᴸ h sin = Z sin L` and `∫₀ᴸ h cos = Z cos L + s u_L`, with `Z = 1 - V = -Y(L) > 0`.
Write `g_* = h(L)`. Then `h(x) = e^{k(L-x)} g_* + u_L B(x)` with
`0 ≤ 2 s B(x) = ∫ₓᴸ e^{t(x - 2y)} dy ≤ L - x`, and the combination
`∫₀ᴸ h(x) sin(L - x) dx = s u_L sin L` gives `u_L (s sin L - ∫ B sin(L - ·)) = g_* Q` with
`Q = ∫₀ᴸ e^{k y} sin y dy > 0`. From these (`lin_bounds`): `g_* > 0`,
`r₁ g_* ≤ u_L ≤ r₂ g_*`, `Z ≤ q₂ g_*` and `0 ≤ v_L ≤ κ_B g_*`, with the explicit `r₂`, `q₂`,
`κ_B` of `PivotCrossNum`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set intervalIntegral AngledSofa.PivotNum

theorem int_sin_sub (L : ℝ) : ∫ x in (0 : ℝ)..L, sin (L - x) = 1 - cos L := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => sin x) L, sub_self, sub_zero,
    integral_sin, cos_zero]

theorem int_sq_sub (L c : ℝ) : ∫ x in (0 : ℝ)..L, (L - x) / c * (L - x) = L ^ 3 / (3 * c) := by
  have hF : ∀ x, HasDerivAt (fun x : ℝ => -(L - x) ^ 3 / (3 * c)) ((L - x) / c * (L - x)) x := by
    intro x
    have h := (((hasDerivAt_id' x).const_sub L).pow 3).neg.div_const (3 * c)
    refine h.congr_deriv ?_
    by_cases hc : c = 0
    · simp [hc]
    · field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

theorem int_sub_mul (L c : ℝ) : ∫ x in (0 : ℝ)..L, (L - x) / c * x = L ^ 3 / (6 * c) := by
  have hF : ∀ x, HasDerivAt (fun x : ℝ => (L * x ^ 2 / 2 - x ^ 3 / 3) / c) ((L - x) / c * x) x := by
    intro x
    have h := ((((hasDerivAt_pow 2 x).const_mul L).div_const 2).sub
      ((hasDerivAt_pow 3 x).div_const 3)).div_const c
    refine h.congr_deriv ?_
    by_cases hc : c = 0
    · simp [hc]
    · field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp; ring

/-- The algebraic part of `lin_bounds`. -/
theorem lin_alg {s k L uL vL Z gs Q Q1 Bs B1 EL : ℝ} (hs0 : 0 < s) (hk0 : k ≤ 0)
    (hk1 : -k ≤ 3 / 8) (hL0 : 0 < L) (hL1 : L ≤ 1) (hD : 0 < Dr L s) (hZ : 0 < Z)
    (eqA : gs * Q + uL * Bs = s * uL * sin L) (eqB : gs * Q1 + uL * B1 = Z * sin L)
    (hQle : Q ≤ 1 - cos L) (hQge : (1 + k * L) * (1 - cos L) ≤ Q) (hQ10 : 0 ≤ Q1)
    (hQ1le : Q1 ≤ 1 - cos L) (hBs0 : 0 ≤ Bs) (hBsle : Bs ≤ L ^ 3 / (6 * s)) (hB10 : 0 ≤ B1)
    (hB1le : B1 ≤ L ^ 3 / (12 * s)) (hcos1 : 1 - cos L ≤ L ^ 2 / 2)
    (hcos2 : L ^ 2 / 2 - 5 * L ^ 3 / 96 * L ≤ 1 - cos L)
    (hgs : gs = vL * exp (-k * L) - uL * EL / (2 * s)) (hE0 : 0 ≤ EL) (hM : EL ≤ MB L (-k)) :
    0 < gs ∧ 0 ≤ uL ∧ (1 + k * L) * (L / 2 - 5 * L ^ 3 / 96) / s * gs ≤ uL ∧
      uL ≤ r2B L s * gs ∧ Z ≤ q2B L s * gs ∧ 0 ≤ vL ∧ vL ≤ kBB L s (-k) * gs := by
  -- algebra
  have hsinL : L - L ^ 3 / 6 ≤ sin L := sin_ge_sub_cube hL0.le
  have hsinL' : sin L ≤ L := sin_le hL0.le
  have hDr : L * Dr L s = s * (L - L ^ 3 / 6) - L ^ 3 / (6 * s) := by
    unfold Dr; field_simp
  have hDpos : L * Dr L s ≤ s * sin L - Bs := by
    rw [hDr]; linarith [mul_le_mul_of_nonneg_left hsinL hs0.le]
  have hLD : 0 < L * Dr L s := mul_pos hL0 hD
  have hcpos : 0 < 1 - cos L := by
    have : 0 < L ^ 2 / 2 - 5 * L ^ 3 / 96 * L := by nlinarith
    linarith
  have hkL : 0 < 1 + k * L := by nlinarith
  have hQpos : 0 < Q := lt_of_lt_of_le (mul_pos hkL hcpos) hQge
  have eqA' : uL * (s * sin L - Bs) = gs * Q := by linarith
  have hsinpos : 0 < sin L := by
    have : 0 < L - L ^ 3 / 6 := by nlinarith
    linarith
  have hgs0 : 0 < gs := by
    by_contra hneg
    have hneg := not_lt.mp hneg
    have hu : uL ≤ 0 := by
      by_contra hu
      have hu := not_le.mp hu
      have : 0 < uL * (s * sin L - Bs) := mul_pos hu (by linarith)
      have : gs * Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hQpos.le
      linarith
    have e1 : gs * Q1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hQ10
    have e2 : uL * B1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu hB10
    have e3 : 0 < Z * sin L := mul_pos hZ hsinpos
    linarith
  have huL0 : 0 ≤ uL := by
    by_contra hu
    have hu := not_le.mp hu
    have : uL * (s * sin L - Bs) < 0 := mul_neg_of_neg_of_pos hu (by linarith)
    linarith [mul_pos hgs0 hQpos]
  have hr2 : uL ≤ r2B L s * gs := by
    have h3 : uL * (L * Dr L s) ≤ gs * (L ^ 2 / 2) := by
      have : uL * (L * Dr L s) ≤ uL * (s * sin L - Bs) := mul_le_mul_of_nonneg_left hDpos huL0
      have : gs * Q ≤ gs * (L ^ 2 / 2) := mul_le_mul_of_nonneg_left (hQle.trans hcos1) hgs0.le
      linarith
    have h4 : L * (uL * Dr L s) ≤ L * (L / 2 * gs) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hL0
    rw [r2B, div_mul_eq_mul_div, le_div_iff₀ hD]
    linarith
  have hr20 : 0 ≤ r2B L s := div_nonneg (by linarith) hD.le
  refine ⟨hgs0, huL0, ?_, hr2, ?_, ?_, ?_⟩
  · have h3 : gs * ((1 + k * L) * (L ^ 2 / 2 - 5 * L ^ 3 / 96 * L)) ≤ uL * (s * L) := by
      have e1 : gs * ((1 + k * L) * (L ^ 2 / 2 - 5 * L ^ 3 / 96 * L)) ≤ gs * Q := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hQge) hgs0.le
        exact mul_le_mul_of_nonneg_left hcos2 hkL.le
      have e2 : uL * (s * sin L - Bs) ≤ uL * (s * L) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hsinL' hs0.le]) huL0
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
    have : L * ((1 + k * L) * (L / 2 - 5 * L ^ 3 / 96) * gs) ≤ L * (uL * s) := by
      linarith
    exact le_of_mul_le_mul_left this hL0
  · -- `Z ≤ q₂ g_*`
    have h3 : Z * (L - L ^ 3 / 6) ≤ gs * (L ^ 2 / 2) + r2B L s * gs * (L ^ 3 / (12 * s)) := by
      have e1 : Z * (L - L ^ 3 / 6) ≤ Z * sin L := mul_le_mul_of_nonneg_left hsinL hZ.le
      have e2 : gs * Q1 ≤ gs * (L ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (hQ1le.trans hcos1) hgs0.le
      have e3 : uL * B1 ≤ r2B L s * gs * (L ^ 3 / (12 * s)) :=
        mul_le_mul hr2 hB1le hB10 (mul_nonneg hr20 hgs0.le)
      linarith
    have hL6 : 0 < 1 - L ^ 2 / 6 := by
      have : L ^ 2 ≤ 1 := by nlinarith
      linarith
    rw [q2B, div_mul_eq_mul_div, le_div_iff₀ hL6]
    have e : L * (Z * (1 - L ^ 2 / 6)) ≤ L * ((L / 2 + r2B L s * L ^ 2 / (12 * s)) * gs) := by
      have : L * ((L / 2 + r2B L s * L ^ 2 / (12 * s)) * gs) =
          gs * (L ^ 2 / 2) + r2B L s * gs * (L ^ 3 / (12 * s)) := by
        field_simp
      rw [this]
      linarith
    exact le_of_mul_le_mul_left e hL0
  · -- `v_L ≥ 0`
    have hv : vL * exp (-k * L) = gs + uL * EL / (2 * s) := by linarith
    have h0 : 0 ≤ gs + uL * EL / (2 * s) :=
      add_nonneg hgs0.le (div_nonneg (mul_nonneg huL0 hE0) (by positivity))
    rw [← hv] at h0
    exact nonneg_of_mul_nonneg_left h0 (exp_pos _)
  · -- `v_L ≤ κ_B g_*`
    have hv : vL * exp (-k * L) = gs + uL * EL / (2 * s) := by linarith
    have hb : gs + uL * EL / (2 * s) ≤ kBB L s (-k) * gs := by
      have : uL * EL ≤ r2B L s * gs * MB L (-k) :=
        mul_le_mul hr2 hM hE0 (mul_nonneg hr20 hgs0.le)
      have : uL * EL / (2 * s) ≤ r2B L s * gs * MB L (-k) / (2 * s) :=
        div_le_div_of_nonneg_right this (by positivity)
      have e : kBB L s (-k) * gs = gs + r2B L s * gs * MB L (-k) / (2 * s) := by
        unfold kBB; ring
      linarith
    have hex : 1 ≤ exp (-k * L) := one_le_exp (mul_nonneg (by linarith) hL0.le)
    have h0 : 0 ≤ gs + uL * EL / (2 * s) :=
      add_nonneg hgs0.le (div_nonneg (mul_nonneg huL0 hE0) (by positivity))
    have hv0 : 0 ≤ vL := by
      rw [← hv] at h0
      exact nonneg_of_mul_nonneg_left h0 (exp_pos _)
    have : vL ≤ vL * exp (-k * L) := le_mul_of_one_le_right hv0 hex
    linarith


/-- **The bounds from the linearized moment equations.** -/
theorem lin_bounds {θ k L uL vL Z gs : ℝ} (hs0 : 0 < sin θ)
    (hk : cos θ / sin θ = k) (hk0 : k ≤ 0) (hk1 : -k ≤ 3 / 8) (hL0 : 0 < L) (hL1 : L ≤ 1)
    (hD : 0 < Dr L (sin θ)) (hZ : 0 < Z)
    (h1 : vL * Ivw θ L - uL / (2 * sin θ) * Iuw θ L = Z * sin L)
    (h2 : vL * Jvw θ L - uL / (2 * sin θ) * Juw θ L = Z * cos L + sin θ * uL)
    (hgs : gs = vL * exp (-k * L) - uL * Ew θ L / (2 * sin θ)) :
    0 < gs ∧ 0 ≤ uL ∧ (1 + k * L) * (L / 2 - 5 * L ^ 3 / 96) / sin θ * gs ≤ uL ∧
      uL ≤ r2B L (sin θ) * gs ∧ Z ≤ q2B L (sin θ) * gs ∧ 0 ≤ vL ∧
      vL ≤ kBB L (sin θ) (-k) * gs := by
  have hs : sin θ ≠ 0 := hs0.ne'
  have hE : Continuous (Ew θ) := continuous_Ew hs
  set s := sin θ with hsdef
  set B : ℝ → ℝ := fun x => (exp (k * (L - x)) * Ew θ L - Ew θ x) / (2 * s) with hB
  have hBc : Continuous B := by simp only [hB]; fun_prop
  set H : ℝ → ℝ := fun x => exp (k * (L - x)) * gs + uL * B x with hH
  have hHc : Continuous H := by simp only [hH]; fun_prop
  have hh : ∀ x, vL * exp (-k * x) - uL / (2 * s) * Ew θ x = H x := by
    intro x
    have e : exp (k * (L - x)) * exp (-k * L) = exp (-k * x) := by rw [← exp_add]; ring_nf
    simp only [hH, hB, hgs]
    rw [← e]
    field_simp
    ring
  -- the two moment equations in terms of `H`
  have hmom : ∀ T : ℝ → ℝ, Continuous T →
      (∫ x in (0 : ℝ)..L, H x * T x) =
        vL * (∫ x in (0 : ℝ)..L, exp (-k * x) * T x) -
          uL / (2 * s) * ∫ x in (0 : ℝ)..L, Ew θ x * T x := by
    intro T hT
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [← hh x]
    ring
  have hS : (∫ x in (0 : ℝ)..L, H x * sin x) = Z * sin L := by
    rw [hmom sin continuous_sin, ← h1, Ivw, Iuw, hk]
  have hC : (∫ x in (0 : ℝ)..L, H x * cos x) = Z * cos L + s * uL := by
    rw [hmom cos continuous_cos, ← h2, Jvw, Juw, hk]
  have hSL : (∫ x in (0 : ℝ)..L, H x * sin (L - x)) = s * uL * sin L := by
    have e : (∫ x in (0 : ℝ)..L, H x * sin (L - x)) =
        sin L * (∫ x in (0 : ℝ)..L, H x * cos x) - cos L * ∫ x in (0 : ℝ)..L, H x * sin x := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [sin_sub]
      ring
    rw [e, hS, hC]
    ring
  -- splitting `H`
  have hsplit : ∀ T : ℝ → ℝ, Continuous T →
      (∫ x in (0 : ℝ)..L, H x * T x) =
        gs * (∫ x in (0 : ℝ)..L, exp (k * (L - x)) * T x) +
          uL * ∫ x in (0 : ℝ)..L, B x * T x := by
    intro T hT
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hH]
    ring
  set Q := ∫ x in (0 : ℝ)..L, exp (k * (L - x)) * sin (L - x) with hQ
  set Q1 := ∫ x in (0 : ℝ)..L, exp (k * (L - x)) * sin x with hQ1
  set Bs := ∫ x in (0 : ℝ)..L, B x * sin (L - x) with hBs
  set B1 := ∫ x in (0 : ℝ)..L, B x * sin x with hB1
  have eqA : gs * Q + uL * Bs = s * uL * sin L := by
    rw [← hSL, hsplit (fun x => sin (L - x)) (by fun_prop)]
  have eqB : gs * Q1 + uL * B1 = Z * sin L := by
    rw [← hS, hsplit sin continuous_sin]
  -- pointwise facts
  have hsin : ∀ x, 0 ≤ x → x ≤ L → 0 ≤ sin x := fun x hx hxL =>
    sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_gt_three])
  have hexp1 : ∀ x, x ≤ L → exp (k * (L - x)) ≤ 1 := fun x hxL =>
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hk0 (by linarith))
  have hBrep : ∀ x, 0 ≤ x → x ≤ L →
      exp (k * (L - x)) * Ew θ L - Ew θ x = ∫ y in x..L, exp (-k * (x - 2 * y)) := by
    intro x hx hxL
    rw [Ew_eq, Ew_eq, hk, ← intervalIntegral.integral_const_mul]
    have e : (∫ y in (0 : ℝ)..L, exp (k * (L - x)) * exp (-k * (L - 2 * y))) =
        ∫ y in (0 : ℝ)..L, exp (-k * (x - 2 * y)) :=
      intervalIntegral.integral_congr fun y _ => by rw [← exp_add]; ring_nf
    rw [e, intervalIntegral.integral_interval_sub_left
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  have hB0 : ∀ x, 0 ≤ x → x ≤ L → 0 ≤ B x := by
    intro x hx hxL
    simp only [hB]
    rw [hBrep x hx hxL]
    exact div_nonneg (intervalIntegral.integral_nonneg hxL fun y _ => (exp_pos _).le)
      (by positivity)
  have hBle : ∀ x, 0 ≤ x → x ≤ L → B x ≤ (L - x) / (2 * s) := by
    intro x hx hxL
    simp only [hB]
    rw [hBrep x hx hxL]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have e : (∫ _ in x..L, (1 : ℝ)) = L - x := by simp
    rw [← e]
    refine intervalIntegral.integral_mono_on hxL
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun y hy => ?_
    exact exp_le_one_iff.mpr (by nlinarith [hy.1])
  -- integral bounds
  have hcos1 : 1 - cos L ≤ L ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := L)]
  have hcos2 : L ^ 2 / 2 - 5 * L ^ 3 / 96 * L ≤ 1 - cos L := by
    have h := Real.cos_bound (x := L) (by rw [abs_of_pos hL0]; exact hL1)
    rw [abs_le, abs_of_pos hL0] at h
    nlinarith [h.2]
  have hQle : Q ≤ 1 - cos L := by
    rw [← int_sin_sub L, hQ]
    refine intervalIntegral.integral_mono_on hL0.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    have := hsin (L - x) (by linarith [hx.2]) (by linarith [hx.1])
    nlinarith [hexp1 x hx.2]
  have hQge : (1 + k * L) * (1 - cos L) ≤ Q := by
    rw [← int_sin_sub L, ← intervalIntegral.integral_const_mul, hQ]
    refine intervalIntegral.integral_mono_on hL0.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    have h0 := hsin (L - x) (by linarith [hx.2]) (by linarith [hx.1])
    have h1 : 1 + k * L ≤ exp (k * (L - x)) := by
      have := add_one_le_exp (k * (L - x))
      nlinarith [hx.1]
    exact mul_le_mul_of_nonneg_right h1 h0
  have hQ10 : 0 ≤ Q1 :=
    intervalIntegral.integral_nonneg hL0.le fun x hx =>
      mul_nonneg (exp_pos _).le (hsin x hx.1 hx.2)
  have hQ1le : Q1 ≤ 1 - cos L := by
    have e : (∫ x in (0 : ℝ)..L, sin x) = 1 - cos L := by rw [integral_sin, cos_zero]
    rw [← e, hQ1]
    refine intervalIntegral.integral_mono_on hL0.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    nlinarith [hexp1 x hx.2, hsin x hx.1 hx.2]
  have hBs0 : 0 ≤ Bs :=
    intervalIntegral.integral_nonneg hL0.le fun x hx =>
      mul_nonneg (hB0 x hx.1 hx.2) (hsin (L - x) (by linarith [hx.2]) (by linarith [hx.1]))
  have hBsle : Bs ≤ L ^ 3 / (6 * s) := by
    have e := int_sq_sub L (2 * s)
    rw [show 3 * (2 * s) = 6 * s by ring] at e
    rw [← e, hBs]
    refine intervalIntegral.integral_mono_on hL0.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    have h0 := hB0 x hx.1 hx.2
    exact mul_le_mul (hBle x hx.1 hx.2) (sin_le (by linarith [hx.2]))
      (hsin (L - x) (by linarith [hx.2]) (by linarith [hx.1])) (h0.trans (hBle x hx.1 hx.2))
  have hB10 : 0 ≤ B1 :=
    intervalIntegral.integral_nonneg hL0.le fun x hx => mul_nonneg (hB0 x hx.1 hx.2) (hsin x hx.1 hx.2)
  have hB1le : B1 ≤ L ^ 3 / (12 * s) := by
    have e := int_sub_mul L (2 * s)
    rw [show 6 * (2 * s) = 12 * s by ring] at e
    rw [← e, hB1]
    refine intervalIntegral.integral_mono_on hL0.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    have h0 := hB0 x hx.1 hx.2
    exact mul_le_mul (hBle x hx.1 hx.2) (sin_le hx.1) (hsin x hx.1 hx.2)
      (h0.trans (hBle x hx.1 hx.2))
  exact lin_alg hs0 hk0 hk1 hL0 hL1 hD hZ eqA eqB hQle hQge hQ10 hQ1le hBs0 hBsle hB10 hB1le
    hcos1 hcos2 hgs (Ew_nonneg θ hL0.le)
    (Ew_le (t := -k) (by rw [hk]) (by linarith) (by linarith) hL0.le hL1)

end AngledSofa.ObtuseFive
