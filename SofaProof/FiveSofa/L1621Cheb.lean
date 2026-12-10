import SofaProof.FiveSofa.L1621Defs

/-!
# The bound (16.13) on `j`

`cheb1613 : Cheb1613`: `r² j(L) ≥ (X(L)² - u²)/2` for the first arm `X' = (1 - aX)/s`, `X(0) = u`.

We do not use Chebyshev's inequality. With `Q = r² j` (`Q' = (X - aQ)/s`) and
`R = (X² - u²)/2`, the difference `Δ = Q - R` satisfies the linear equation
`Δ' + (a/s) Δ = (a/s)(X² + u²)/2 ≥ 0` with `Δ(0) = 0`, so `Δ ≥ 0`. In the code,
`Ψ = e^{(a/s)x} Δ = I/s - e^{(a/s)x} R`, where `I = ∫₀^x e^{(a/s)t} X(t) dt`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set AngledSofa.ObtuseFive

theorem cheb1613 : Cheb1613 := by
  intro θ hθ u L _ _ hL0 _
  obtain ⟨hs, hk0, -, -⟩ := trig_bounds_Ico hθ
  have hsne := hs.ne'
  have hτs : tan (θ / 2) * sin θ = 1 - cos θ := FiveSofa.tau_eq hsne
  have hsc := sin_sq_add_cos_sq θ
  have hτ1 : tan (θ / 2) * (1 + cos θ) = sin θ := by
    have : tan (θ / 2) * (1 + cos θ) * sin θ = sin θ * sin θ := by
      linear_combination (1 + cos θ) * hτs - hsc
    exact mul_right_cancel₀ hsne this
  set X : ℝ → ℝ := fun x => (fw θ u x - tan (θ / 2)) / sin θ with hX
  set k := cos θ / sin θ with hk
  have hXd : ∀ x, HasDerivAt X (1 / sin θ + k * X x) x := by
    intro x
    have h := ((hasDerivAt_fw θ u x).sub_const (tan (θ / 2))).div_const (sin θ)
    refine h.congr_deriv ?_
    simp only [hX, hk]
    field_simp
    linear_combination hτ1
  have hXc : Continuous X := by
    simp only [hX]
    exact ((continuous_fw θ u).sub continuous_const).div_const (sin θ)
  have hX0 : X 0 = u := by
    simp only [hX]
    rw [show fw θ u 0 = tan (θ / 2) + sin θ * u from linODE_self _ _ _ _]
    field_simp; ring
  set I : ℝ → ℝ := fun L => ∫ x in (0 : ℝ)..L, exp (-k * x) * X x with hI
  have hic : Continuous fun x => exp (-k * x) * X x := by fun_prop
  have hId : ∀ y, HasDerivAt I (exp (-k * y) * X y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hic.intervalIntegrable _ _)
      (hic.stronglyMeasurableAtFilter _ _) hic.continuousAt
  have he : ∀ y, HasDerivAt (fun y => exp (-k * y)) (exp (-k * y) * (-k)) y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul (-k)).exp
  set Ψ : ℝ → ℝ := fun y => I y / sin θ - exp (-k * y) * ((X y) ^ 2 - u ^ 2) / 2 with hΨ
  have hΨd : ∀ y, HasDerivAt Ψ (exp (-k * y) * (-k) * ((X y) ^ 2 + u ^ 2) / 2) y := by
    intro y
    have h := ((hId y).div_const (sin θ)).sub
      (((he y).mul (((hXd y).pow 2).sub_const (u ^ 2))).div_const 2)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hΨ0 : Ψ 0 = 0 := by
    simp only [hΨ, hI, intervalIntegral.integral_same, hX0, zero_div, sub_self, mul_zero]
  have hΨL := nonneg_of_hasDerivAt hΨd hΨ0 (fun y _ => by
    have : 0 ≤ -k := hk0
    positivity) hL0
  -- back to `j`
  have hj : jI θ u L = exp (k * L) * I L := by
    simp only [jI, hI]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hX]
    rw [show k * (L - x) = k * L + -k * x by ring, exp_add]
    ring
  rw [hj]
  have e1 : exp (k * L) * exp (-k * L) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have hEp : 0 < exp (k * L) := exp_pos _
  simp only [hΨ] at hΨL
  have h2 := mul_le_mul_of_nonneg_left hΨL hEp.le
  have e2 : exp (k * L) * (I L / sin θ - exp (-k * L) * ((X L) ^ 2 - u ^ 2) / 2) =
      exp (k * L) * I L / sin θ - (exp (k * L) * exp (-k * L)) * (((X L) ^ 2 - u ^ 2) / 2) := by
    ring
  rw [e1, one_mul] at e2
  rw [mul_zero, e2] at h2
  show ((X L) ^ 2 - u ^ 2) / 2 ≤ exp (k * L) * I L / sin θ
  linarith

end AngledSofa.FiveSofa.L1621
