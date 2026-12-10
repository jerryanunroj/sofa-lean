import SofaProof.ObtuseFive.PivotCrossBound

/-!
# An upper bound for `g∗` (Lemma 16.2.3, from the sine moment)

Lemma 16.2.3, second equation of (16.15): `1 - V = ∫ g(x) sin x/sin L dx` with
`g(x) = e^{-k(L-x)} g∗ + B_x u_L`. With `B_x ≥ 0` and `u_L ≥ 0` this gives
`g∗ ∫ e^{-k(L-x)} sin x ≤ (1 - V) sin L` (`lin_gs_upper`), in the coordinates of `lin_bounds`.
The setup is that of `lin_bounds`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1623

open Real Set AngledSofa.ObtuseFive AngledSofa.PivotNum

theorem lin_gs_upper {θ k L uL vL Z gs : ℝ} (hs0 : 0 < sin θ)
    (hk : cos θ / sin θ = k) (hk0 : k ≤ 0) (hL0 : 0 < L) (hL1 : L ≤ 1)
    (huL : 0 ≤ uL)
    (h1 : vL * Ivw θ L - uL / (2 * sin θ) * Iuw θ L = Z * sin L)
    (h2 : vL * Jvw θ L - uL / (2 * sin θ) * Juw θ L = Z * cos L + sin θ * uL)
    (hgs : gs = vL * exp (-k * L) - uL * Ew θ L / (2 * sin θ)) :
    gs * ∫ x in (0 : ℝ)..L, exp (k * (L - x)) * sin x ≤ Z * sin L ∧
      (1 + k * L) * (1 - cos L) ≤ ∫ x in (0 : ℝ)..L, exp (k * (L - x)) * sin x := by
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
  have hB10 : 0 ≤ B1 :=
    intervalIntegral.integral_nonneg hL0.le fun x hx => mul_nonneg (hB0 x hx.1 hx.2) (hsin x hx.1 hx.2)
  have hQ1ge : (1 + k * L) * (1 - cos L) ≤ Q1 := by
    have e : (∫ x in (0 : ℝ)..L, sin x) = 1 - cos L := by rw [integral_sin, cos_zero]
    rw [← e, ← intervalIntegral.integral_const_mul, hQ1]
    refine intervalIntegral.integral_mono_on hL0.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    have h0 := hsin x hx.1 hx.2
    have h1 : 1 + k * L ≤ exp (k * (L - x)) := by
      have := add_one_le_exp (k * (L - x))
      nlinarith [hx.1]
    exact mul_le_mul_of_nonneg_right h1 h0
  refine ⟨?_, hQ1ge⟩
  have := mul_nonneg huL hB10
  linarith

end AngledSofa.FiveSofa.L1623
