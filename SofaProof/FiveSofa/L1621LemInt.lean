import SofaProof.FiveSofa.L1621LemSetup

/-!
# Kernel integrals for the initial and final responses (proof of Lemma 16.3.1)

* `antitoneOn_expWL`: `e^{-κx} W_L` decreases on `[0, L]`.
* `integral_expWL_ge`: `∫₀^L e^{-κx} W_L ≥ (1 - κL/2)(L - m_L)`. This uses the tangent bound
  `e^{-κx} ≥ 1 - κx` and the fact that the decreasing weight `W_L` has mean position at most
  `L/2` ("Both ends of the reflected arm").
* `chord_integral`: `∫₀^L (1 - W_L)(A + B(1 - x/L)) ≥ m_L (A + B/4)` for `B ≥ 0`. It uses the
  centroid bound (16.9) for `1 - W_L`, as in (16.22).
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set intervalIntegral AngledSofa.FiveSofa.Moments

theorem antitoneOn_expWL {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L) (hLπ : L ≤ π) :
    AntitoneOn (fun x => exp (-κ * x) * WL L x) (Icc 0 L) := by
  intro x hx y hy hxy
  have h1 : exp (-κ * y) ≤ exp (-κ * x) := exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul h1 (WL_anti hL hLπ hx hy hxy) (WL_nonneg hL hLπ hy) (exp_pos _).le

/-- **`∫₀^L e^{-κx} W_L ≥ (1 - κL/2)(L - m_L)`** (proof of Lemma 16.3.1). -/
theorem integral_expWL_ge {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L) (hLπ : L ≤ π) :
    (1 - κ * L / 2) * (L - mL L) ≤ ∫ x in (0 : ℝ)..L, exp (-κ * x) * WL L x := by
  have hWc := continuous_WL L
  have hW0 := fun x (hx : x ∈ Icc 0 L) => WL_nonneg hL hLπ hx
  have hanti := WL_anti hL hLπ
  -- the mean position of `W_L` is at most `L/2`
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hA : ∫ x in (0 : ℝ)..L, (x - L / 2) * WL L x ≤ 0 := by
    have h1 : ∫ x in (0 : ℝ)..L, (x - L / 2) * WL L x ≤
        ∫ x in (0 : ℝ)..L, (x - L / 2) * WL L (L / 2) :=
      intervalIntegral.integral_mono_on hL.le (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => by
          rcases le_total x (L / 2) with h | h
          · exact mul_le_mul_of_nonpos_left (hanti hx hmid h) (by linarith)
          · exact mul_le_mul_of_nonneg_left (hanti hmid hx h) (by linarith)
    have h2 : ∫ x in (0 : ℝ)..L, (x - L / 2) * WL L (L / 2) = 0 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
        intervalIntegrable_id intervalIntegrable_const, integral_id, integral_const]
      simp only [smul_eq_mul]
      ring
    linarith
  have eA : ∫ x in (0 : ℝ)..L, (x - L / 2) * WL L x =
      (∫ x in (0 : ℝ)..L, x * WL L x) - L / 2 * ∫ x in (0 : ℝ)..L, WL L x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; ring
  -- the tangent bound
  have hB : ∫ x in (0 : ℝ)..L, (1 - κ * x) * WL L x ≤
      ∫ x in (0 : ℝ)..L, exp (-κ * x) * WL L x :=
    intervalIntegral.integral_mono_on hL.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => by
        have := add_one_le_exp (-κ * x)
        exact mul_le_mul_of_nonneg_right (by linarith) (hW0 x hx)
  have eB : ∫ x in (0 : ℝ)..L, (1 - κ * x) * WL L x =
      (∫ x in (0 : ℝ)..L, WL L x) - κ * ∫ x in (0 : ℝ)..L, x * WL L x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; ring
  rw [eA] at hA
  rw [eB] at hB
  rw [integral_WL hL hLπ] at hA hB
  have : κ * ∫ x in (0 : ℝ)..L, x * WL L x ≤ κ * (L / 2 * (L - mL L)) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ
  nlinarith

/-- **The chord integral** ((16.22)): for `B ≥ 0`,
`m_L (A + B/4) ≤ ∫₀^L (1 - W_L)(A + B(1 - x/L))`, by the centroid bound (16.9). -/
theorem chord_integral {L A B : ℝ} (hL : 0 < L) (hLπ : L ≤ π) (hB : 0 ≤ B) :
    mL L * (A + B / 4) ≤ ∫ x in (0 : ℝ)..L, (1 - WL L x) * (A + B * (1 - x / L)) := by
  have hWc := continuous_WL L
  have hc := centroid (q := fun x => 1 - WL L x) (d := L) (L := L) (by fun_prop) hL.le le_rfl
    (ratioSq_one_sub_WL hL hLπ)
  rw [integral_one_sub_WL hL hLπ] at hc
  have e : ∫ x in (0 : ℝ)..L, (1 - WL L x) * (A + B * (1 - x / L)) =
      (A + B) * (∫ x in (0 : ℝ)..L, (1 - WL L x)) -
        B / L * ∫ x in (0 : ℝ)..L, x * (1 - WL L x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; field_simp; ring
  rw [e, integral_one_sub_WL hL hLπ]
  have hBL : 0 ≤ B / L := div_nonneg hB hL.le
  have := mul_le_mul_of_nonneg_left hc hBL
  have e2 : B / L * (3 * L / 4 * mL L) = 3 / 4 * B * mL L := by field_simp
  linarith

end AngledSofa.FiveSofa.L1621
