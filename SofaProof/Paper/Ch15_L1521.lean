import SofaProof.Theta3.Speed
import SofaProof.Paper.Ch13_L1342

/-!
# Lemma 15.2.1 (Time until the middle arms meet), as printed

Let `π/2 ≤ θ < π`, `s = sin θ`, `d = |c| − 1/2` and `Q(z) = 1 + d − d z²`. Start the middle
equations (13.8) at `(U, V)`. Use the speed at equal arms to normalize the actual speed,

  `Z(F, G) = 2 s F' / (1 − 2 d F) = 1 + (G − F)/(1 − 2 d F)`.        (15.9)

Let `Z_*(x)` solve `Z_*' = Q(Z_*)`, `Z_*(0) = 1`. It is finite and strictly increasing for
`0 ≤ x ≤ θ/(2s)`. When `1 − 2dU > 0`, the sign of `G(h) − F(h)` for `0 ≤ h ≤ θ/2` is the sign of
`Z(U, V) − Z_*(h/s)`. In particular, if `Q > 0` between `1` and `Z(U, V)`, the arms meet at time
`h` exactly when `h = s J₃(Z(U, V))`, `J₃(z) = ∫₁^z dw/Q(w)` (15.10).

The arms are any solution `F, G` of (13.8) on `[0, T]` (`Ch13.MidSolOn θ 1 0 T F G`), and
`0 ≤ h ≤ min(T, θ/2)`.

## Main results

* `L1521.Zspeed`: `Z(U, V)`; `L1521.speed_ratio`: the two forms of (15.9).
* `L1521.Zstar`: `Z_*(x) = 1 + S₁(sx)/(s C₀(sx) + d S₁(sx))` (the propagation backward from
  equal arms in the printed proof); `L1521.Zstar_solves`: it solves the initial value problem on
  `[0, θ/(2s)]` and is strictly increasing there; `L1521.Zstar_unique`: every solution of the
  initial value problem on a subinterval `[0, X]` agrees with it.
* `L1521.fact1511`: the factorization (15.11)
  `Δ_mid(h; U, V) = (1 − 2dU) (C₀(h) + d S₁(h)/s) (Z(U, V) − Z_*(h/s))`.
* `L1521.lemma_15_2_1`: the full statement.

The endpoint `θ = π/2` is included (`Dm_pos'`, `J3_Zm'` extend `ThreePhaseMatch.Dm_pos` and
`Theta3.J3_Zm` to `π/2 ≤ θ`).
-/

noncomputable section

namespace AngledSofa.Theta3.L1521

open Real Set Filter Topology AngledSofa.ThreePhaseMatch

/-- `d = |c| − 1/2`. -/
def dQ (θ : ℝ) : ℝ := |cos θ| - 1 / 2

/-- `Q(z) = 1 + d − d z²`. -/
def Qp (θ z : ℝ) : ℝ := 1 + dQ θ - dQ θ * z ^ 2

/-- `J₃(z) = ∫₁^z dw / Q(w)` (15.10). -/
def J3p (θ z : ℝ) : ℝ := ∫ w in (1 : ℝ)..z, 1 / Qp θ w

/-- The normalized initial speed `Z(U, V) = 1 + (V − U)/(1 − 2dU)` (15.9). -/
def Zspeed (θ U V : ℝ) : ℝ := 1 + (V - U) / (1 - 2 * dQ θ * U)

/-- `Z_*(x) = 1 + S₁(sx)/(s C₀(sx) + d S₁(sx))`. -/
def Zstar (θ x : ℝ) : ℝ := Zm θ (sin θ * x)

section Range

variable {θ : ℝ} (hθ1 : π / 2 ≤ θ) (hθ2 : θ < π)
include hθ1 hθ2

theorem sin_pos₀ : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ2

theorem cos_nonpos₀ : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ1 (by linarith [pi_pos])

theorem dQ_eq : dQ θ = dd θ := by
  unfold dQ dd; rw [abs_of_nonpos (cos_nonpos₀ hθ1 hθ2)]

theorem Qp_eq (z : ℝ) : Qp θ z = Theta3.Q3 θ z := by
  unfold Qp Theta3.Q3; rw [dQ_eq hθ1 hθ2]; unfold dd bb; ring

theorem J3p_eq (z : ℝ) : J3p θ z = Theta3.J3 θ z := by
  unfold J3p Theta3.J3; simp only [Qp_eq hθ1 hθ2]

theorem bb_pos₀ : 0 < bb θ := by unfold bb; linarith [cos_nonpos₀ hθ1 hθ2]

/-- `D(h) = s C₀(h) + d S₁(h) ≠ 0` on `[0, θ/2]`, for `π/2 ≤ θ < π`. -/
theorem Dm_ne_zero' {h : ℝ} (hh : h ∈ Icc 0 (θ / 2)) : Dm θ h ≠ 0 := by
  have hs := sin_pos₀ hθ1 hθ2
  intro h0
  have hid := Dm_identity hs.ne' h
  rw [h0] at hid
  have hsc := sin_sq_add_cos_sq θ
  rcases le_or_gt (dd θ) 0 with hd | hd
  · rcases hd.eq_or_lt with hd | hd
    · rw [hd] at hid; nlinarith
    have hc' : -(1 / 2) < cos θ := by unfold dd at hd; linarith
    have hK : kappa3Sq θ < 0 := by
      have := kappa3Sq_mul θ hs.ne'
      have h3 : 0 < sin θ ^ 2 := by positivity
      have hc0 := cos_nonpos₀ hθ1 hθ2
      nlinarith
    have hθ3 := lt_two_pi_div_three hθ2.le hc'
    have hS0 := S₁_nonneg hs.ne' hh.1 (by linarith [hh.2])
    have hS1 := S₁_le_of_neg hK hh.1
    have hpi := pi_lt_d2
    have hSb : S₁ θ h < 1.05 := by linarith [hh.2]
    have hSsq : S₁ θ h ^ 2 < 1.1025 := by nlinarith
    unfold dd at hd hid
    have hc0 := cos_nonpos₀ hθ1 hθ2
    have hc2 : cos θ ^ 2 ≤ 1 / 4 := by nlinarith
    have hp : 0 ≤ (0 - cos θ) * S₁ θ h ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  · have : 0 ≤ dd θ * (0 + S₁ θ h) ^ 2 := by positivity
    have : 0 < sin θ ^ 2 := by positivity
    nlinarith

theorem Dm_pos' {h : ℝ} (hh : h ∈ Icc 0 (θ / 2)) : 0 < Dm θ h := by
  have hs := sin_pos₀ hθ1 hθ2
  by_contra hle
  push Not at hle
  have h0 : Dm θ 0 = sin θ := by simp [Dm, C₀_zero, S₁_zero]
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hh.1 (continuous_Dm θ).continuousOn
    (show (0 : ℝ) ∈ Icc (Dm θ h) (Dm θ 0) from ⟨hle, by rw [h0]; exact hs.le⟩)
  exact Dm_ne_zero' hθ1 hθ2 ⟨hx.1, hx.2.trans hh.2⟩ hx0

theorem one_le_Zm' {h : ℝ} (hh : h ∈ Icc 0 (θ / 2)) : 1 ≤ Theta3.Zm θ h := by
  have hD := Dm_pos' hθ1 hθ2 hh
  have hS := S₁_nonneg (sin_pos₀ hθ1 hθ2).ne' hh.1 (by linarith [hh.2])
  unfold Theta3.Zm
  have := div_nonneg hS hD.le
  linarith

theorem Q3_Zm_pos' {h : ℝ} (hh : h ∈ Icc 0 (θ / 2)) : 0 < Theta3.Q3 θ (Theta3.Zm θ h) := by
  rw [Theta3.Q3_Zm (sin_pos₀ hθ1 hθ2).ne' (Dm_pos' hθ1 hθ2 hh).ne']
  have := sin_pos₀ hθ1 hθ2
  have := Dm_pos' hθ1 hθ2 hh
  positivity

/-- `s J₃(Z_*(h/s)) = h` for `0 ≤ h ≤ θ/2`, `π/2 ≤ θ < π`. -/
theorem J3_Zm' {h : ℝ} (hh : h ∈ Icc 0 (θ / 2)) : sin θ * Theta3.J3 θ (Theta3.Zm θ h) = h := by
  have hs := sin_pos₀ hθ1 hθ2
  have hD : ∀ x ∈ Icc 0 h, 0 < Dm θ x := fun x hx =>
    Dm_pos' hθ1 hθ2 ⟨hx.1, hx.2.trans hh.2⟩
  have hcont : ContinuousOn (Theta3.Zm θ) (uIcc 0 h) := by
    rw [uIcc_of_le hh.1]
    intro x hx
    exact (Theta3.hasDerivAt_Zm (hD x hx).ne').continuousAt.continuousWithinAt
  have key := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun w => 1 / Theta3.Q3 θ w)
    hcont (f' := fun x => sin θ / Dm θ x ^ 2)
    (fun x hx => by
      rw [min_eq_left hh.1, max_eq_right hh.1] at hx
      exact Theta3.hasDerivAt_Zm (hD x (Ioo_subset_Icc_self hx)).ne')
    (fun x _ => by positivity)
  rw [Theta3.Zm_zero] at key
  unfold Theta3.J3
  rw [← key]
  have : ∀ x ∈ uIcc 0 h, ((fun w => 1 / Theta3.Q3 θ w) ∘ Theta3.Zm θ) x * (sin θ / Dm θ x ^ 2) =
      1 / sin θ := by
    intro x hx
    rw [uIcc_of_le hh.1] at hx
    simp only [Function.comp]
    rw [Theta3.Q3_Zm hs.ne' (hD x hx).ne']
    have := (hD x hx).ne'
    field_simp
  rw [intervalIntegral.integral_congr this]
  simp
  field_simp

theorem Zstar_div {h : ℝ} : Zstar θ (h / sin θ) = Theta3.Zm θ h := by
  unfold Zstar
  rw [mul_div_cancel₀ _ (sin_pos₀ hθ1 hθ2).ne']

/-- **`Z_*` solves the initial value problem and is strictly increasing on `[0, θ/(2s)]`.** -/
theorem Zstar_solves :
    Zstar θ 0 = 1 ∧
    (∀ x ∈ Icc 0 (θ / (2 * sin θ)), HasDerivAt (Zstar θ) (Qp θ (Zstar θ x)) x) ∧
    StrictMonoOn (Zstar θ) (Icc 0 (θ / (2 * sin θ))) := by
  have hs := sin_pos₀ hθ1 hθ2
  have hmap : ∀ x ∈ Icc 0 (θ / (2 * sin θ)), sin θ * x ∈ Icc 0 (θ / 2) := by
    intro x hx
    refine ⟨mul_nonneg hs.le hx.1, ?_⟩
    have := mul_le_mul_of_nonneg_left hx.2 hs.le
    rwa [show sin θ * (θ / (2 * sin θ)) = θ / 2 by field_simp] at this
  have hder : ∀ x ∈ Icc 0 (θ / (2 * sin θ)), HasDerivAt (Zstar θ) (Qp θ (Zstar θ x)) x := by
    intro x hx
    have hD := Dm_pos' hθ1 hθ2 (hmap x hx)
    have H := (Theta3.hasDerivAt_Zm hD.ne').comp x ((hasDerivAt_id x).const_mul (sin θ))
    unfold Zstar
    refine H.congr_deriv ?_
    rw [Qp_eq hθ1 hθ2, Theta3.Q3_Zm hs.ne' hD.ne']
    simp only [mul_one]
    field_simp
  refine ⟨by simp [Zstar, Theta3.Zm_zero], hder, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  have hx' := Ioo_subset_Icc_self hx
  rw [(hder x hx').deriv, Qp_eq hθ1 hθ2]
  unfold Zstar
  exact Q3_Zm_pos' hθ1 hθ2 (hmap x hx')

/-- **Uniqueness** for `Z' = Q(Z)`, `Z(0) = 1`: on any `[0, X]` with `X ≤ θ/(2s)`, a solution
(continuous, with right derivatives `Q(Z)`) agrees with `Z_*`. -/
theorem Zstar_unique {X : ℝ} (hX : X ≤ θ / (2 * sin θ)) {Z : ℝ → ℝ}
    (hc : ContinuousOn Z (Icc 0 X))
    (hd : ∀ x ∈ Ico 0 X, HasDerivWithinAt Z (Qp θ (Z x)) (Ici x) x) (h0 : Z 0 = 1) :
    EqOn Z (Zstar θ) (Icc 0 X) := by
  obtain ⟨h1, h2, -⟩ := Zstar_solves hθ1 hθ2
  have hsub : Icc 0 X ⊆ Icc 0 (θ / (2 * sin θ)) := Icc_subset_Icc le_rfl hX
  have hc' : ContinuousOn (Zstar θ) (Icc 0 X) := fun x hx =>
    (h2 x (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  set R := max (max R₁ R₂) 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hK : 0 ≤ 2 * |dQ θ| * R := by positivity
  have hL : LipschitzOnWith (Real.toNNReal (2 * |dQ θ| * R)) (Qp θ) (Icc (-R) R) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq]
    have e : Qp θ x - Qp θ y = -(dQ θ) * (x + y) * (x - y) := by unfold Qp; ring
    rw [e, abs_mul, abs_mul, abs_neg]
    have hxy : |x + y| ≤ 2 * R := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have := abs_nonneg (dQ θ)
    have := abs_nonneg (x - y)
    calc |dQ θ| * |x + y| * |x - y| ≤ |dQ θ| * (2 * R) * |x - y| := by gcongr
      _ = 2 * |dQ θ| * R * |x - y| := by ring
  have hmem : ∀ f : ℝ → ℝ, ∀ C : ℝ, C ≤ R → (∀ x ∈ Icc 0 X, ‖f x‖ ≤ C) →
      ∀ x ∈ Ico 0 X, f x ∈ Icc (-R) R := by
    intro f C hC hf x hx
    have := (hf x (Ico_subset_Icc_self hx)).trans hC
    rw [Real.norm_eq_abs, abs_le] at this
    exact this
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => Qp θ) (s := fun _ => Icc (-R) R)
    (fun _ _ => hL) hc hd (hmem Z R₁ ((le_max_left _ _).trans (le_max_left _ _)) hR₁) hc'
    (fun x hx => (h2 x (hsub (Ico_subset_Icc_self hx))).hasDerivWithinAt)
    (hmem _ R₂ ((le_max_right _ _).trans (le_max_left _ _)) hR₂) (by rw [h0, h1])

/-- **The factorization (15.11)**: for `1 − 2dU ≠ 0` and `0 ≤ h ≤ θ/2`,
`Δ_mid(h; U, V) = (1 − 2dU) (C₀(h) + d S₁(h)/s) (Z(U, V) − Z_*(h/s))`. -/
theorem fact1511 {h U V : ℝ} (hh : h ∈ Icc 0 (θ / 2)) (hU : 1 - 2 * dQ θ * U ≠ 0) :
    Ch13.deltaMid θ h U V = (1 - 2 * dQ θ * U) * (C₀ θ h + dQ θ * S₁ θ h / sin θ) *
      (Zspeed θ U V - Zstar θ (h / sin θ)) := by
  have hs := sin_pos₀ hθ1 hθ2
  have hD := Dm_pos' hθ1 hθ2 hh
  rw [Zstar_div hθ1 hθ2]
  have hd := dQ_eq hθ1 hθ2
  unfold Ch13.deltaMid Zspeed Theta3.Zm
  rw [show |cos θ| - 1 / 2 = dQ θ from rfl, hd]
  rw [hd] at hU
  unfold Dm at hD ⊢
  have hD' := hD.ne'
  have hs' := hs.ne'
  have e1 : C₀ θ h + dd θ * S₁ θ h / sin θ = (sin θ * C₀ θ h + dd θ * S₁ θ h) / sin θ := by
    field_simp
  have e2 : 1 + (V - U) / (1 - 2 * dd θ * U) - (1 + S₁ θ h / (sin θ * C₀ θ h + dd θ * S₁ θ h)) =
      (V - U) / (1 - 2 * dd θ * U) - S₁ θ h / (sin θ * C₀ θ h + dd θ * S₁ θ h) := by ring
  rw [e1, e2]
  have key : ∀ A D : ℝ, A ≠ 0 → D ≠ 0 →
      A * (D / sin θ) * ((V - U) / A - S₁ θ h / D) = (D * (V - U) - A * S₁ θ h) / sin θ := by
    intro A D hA hD0
    field_simp
  rw [key _ _ hU hD']
  field_simp
  ring

end Range

/-- The two forms of (15.9): `2 s F'/(1 − 2dF) = 1 + (G − F)/(1 − 2dF)` along (13.8). -/
theorem speed_ratio {θ U V : ℝ} (hs : sin θ ≠ 0) (hU : 1 - 2 * dQ θ * U ≠ 0) :
    2 * sin θ * (((1 + V) / 2 - |cos θ| * U) / sin θ) / (1 - 2 * dQ θ * U) = Zspeed θ U V := by
  have e : 2 * sin θ * (((1 + V) / 2 - |cos θ| * U) / sin θ) = (1 - 2 * dQ θ * U) + (V - U) := by
    unfold dQ; field_simp; ring
  rw [e, add_div, div_self hU, Zspeed]

/-- `J₃` is strictly increasing on the set of `z` with `Q > 0` between `1` and `z`. -/
theorem J3p_strictMonoOn (θ : ℝ) :
    StrictMonoOn (J3p θ) {w | ∀ x ∈ uIcc 1 w, 0 < Qp θ x} := by
  intro w₁ hw₁ w₂ hw₂ h12
  have hQc : Continuous (Qp θ) := by unfold Qp; fun_prop
  have hint : ∀ a b, (∀ x ∈ uIcc a b, 0 < Qp θ x) →
      IntervalIntegrable (fun w => 1 / Qp θ w) MeasureTheory.volume a b := fun a b hab =>
    (ContinuousOn.div continuousOn_const hQc.continuousOn fun x hx => (hab x hx).ne').intervalIntegrable
  have h12' : ∀ x ∈ uIcc w₁ w₂, 0 < Qp θ x := by
    intro x hx
    rw [uIcc_of_le h12.le] at hx
    rcases le_or_gt 1 x with h1 | h1
    · exact hw₂ x ⟨by simp only [inf_le_iff]; left; exact h1,
        by simp only [le_sup_iff]; right; exact hx.2⟩
    · exact hw₁ x ⟨by simp only [inf_le_iff]; right; exact hx.1,
        by simp only [le_sup_iff]; left; exact h1.le⟩
  unfold J3p
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 1 w₁ hw₁) (hint w₁ w₂ h12')]
  have : 0 < ∫ w in w₁..w₂, 1 / Qp θ w := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hint w₁ w₂ h12')
    · intro x hx
      refine one_div_pos.2 (h12' x ?_)
      rw [uIcc_of_le h12.le]
      exact Ioo_subset_Icc_self hx
    · exact h12
  linarith

/-- **Lemma 15.2.1 (Time until the middle arms meet).** Let `π/2 ≤ θ < π`, `d = |c| − 1/2`,
`Q(z) = 1 + d − d z²`, and let `F, G` solve the middle equations (13.8) on `[0, T]`, started at
`(U, V) = (F(0), G(0))`.

* (15.9) With `F'(0)` the (one-sided) derivative of `F` at `0`, the normalized speed is
  `Z(U, V) = 2 s F'(0)/(1 − 2dU) = 1 + (V − U)/(1 − 2dU)` (when `1 − 2dU ≠ 0`).
* `Z_*` solves `Z_*' = Q(Z_*)`, `Z_*(0) = 1` on `[0, θ/(2s)]` and is strictly increasing there;
  every solution of this initial value problem on a subinterval `[0, X]` agrees with `Z_*`.
* When `1 − 2dU > 0`, for `0 ≤ h ≤ θ/2` with `h ≤ T`, the sign of `G(h) − F(h)` is the sign of
  `Z(U, V) − Z_*(h/s)`, and (15.11) holds.
* (15.10) If moreover `Q > 0` between `1` and `Z(U, V)`, then `G(h) = F(h)` exactly when
  `h = s J₃(Z(U, V))`. -/
theorem lemma_15_2_1 {θ T : ℝ} (hθ1 : π / 2 ≤ θ) (hθ2 : θ < π) {F G : ℝ → ℝ}
    (hsol : Ch13.MidSolOn θ 1 0 T F G) (hT : 0 ≤ T) :
    (1 - 2 * dQ θ * F 0 ≠ 0 →
      HasDerivWithinAt F (((1 + G 0) / 2 - |cos θ| * F 0) / sin θ) (Icc 0 T) 0 ∧
      2 * sin θ * (((1 + G 0) / 2 - |cos θ| * F 0) / sin θ) / (1 - 2 * dQ θ * F 0) =
        Zspeed θ (F 0) (G 0)) ∧
    (Zstar θ 0 = 1 ∧
      (∀ x ∈ Icc 0 (θ / (2 * sin θ)), HasDerivAt (Zstar θ) (Qp θ (Zstar θ x)) x) ∧
      StrictMonoOn (Zstar θ) (Icc 0 (θ / (2 * sin θ))) ∧
      ∀ X ≤ θ / (2 * sin θ), ∀ Z : ℝ → ℝ, ContinuousOn Z (Icc 0 X) →
        (∀ x ∈ Ico 0 X, HasDerivWithinAt Z (Qp θ (Z x)) (Ici x) x) → Z 0 = 1 →
        EqOn Z (Zstar θ) (Icc 0 X)) ∧
    (0 < 1 - 2 * dQ θ * F 0 → ∀ h ∈ Icc 0 T, h ≤ θ / 2 →
      G h - F h = (1 - 2 * dQ θ * F 0) * (C₀ θ h + dQ θ * S₁ θ h / sin θ) *
        (Zspeed θ (F 0) (G 0) - Zstar θ (h / sin θ)) ∧
      SignType.sign (G h - F h) = SignType.sign (Zspeed θ (F 0) (G 0) - Zstar θ (h / sin θ)) ∧
      ((∀ w ∈ uIcc 1 (Zspeed θ (F 0) (G 0)), 0 < Qp θ w) →
        (G h = F h ↔ h = sin θ * J3p θ (Zspeed θ (F 0) (G 0))))) := by
  have hs := sin_pos₀ hθ1 hθ2
  obtain ⟨hZ0, hZd, hZm⟩ := Zstar_solves hθ1 hθ2
  refine ⟨fun hU => ⟨?_, speed_ratio hs.ne' hU⟩, ⟨hZ0, hZd, hZm,
    fun X hX Z hc hd h0 => Zstar_unique hθ1 hθ2 hX hc hd h0⟩, ?_⟩
  · have := (hsol 0 ⟨le_rfl, hT⟩).1
    simpa [add_comm] using this
  intro hU h hh hhθ
  have hh' : h ∈ Icc 0 (θ / 2) := ⟨hh.1, hhθ⟩
  have hfac : G h - F h = (1 - 2 * dQ θ * F 0) * (C₀ θ h + dQ θ * S₁ θ h / sin θ) *
      (Zspeed θ (F 0) (G 0) - Zstar θ (h / sin θ)) := by
    rw [Ch13.mid_diff_eq hs.ne' hsol hh, fact1511 hθ1 hθ2 hh' hU.ne']
  have hP : 0 < (1 - 2 * dQ θ * F 0) * (C₀ θ h + dQ θ * S₁ θ h / sin θ) := by
    refine mul_pos hU ?_
    have hD := Dm_pos' hθ1 hθ2 hh'
    rw [dQ_eq hθ1 hθ2]
    unfold Dm at hD
    have : C₀ θ h + dd θ * S₁ θ h / sin θ = (sin θ * C₀ θ h + dd θ * S₁ θ h) / sin θ := by
      field_simp
    rw [this]; positivity
  refine ⟨hfac, by rw [hfac, sign_mul, sign_pos hP, one_mul], fun hQ => ?_⟩
  have heq : G h = F h ↔ Zspeed θ (F 0) (G 0) = Theta3.Zm θ h := by
    rw [← Zstar_div hθ1 hθ2 (h := h), ← sub_eq_zero, hfac, ← sub_eq_zero (a := Zspeed θ _ _)]
    exact ⟨fun h0 => (mul_eq_zero.1 h0).resolve_left hP.ne', fun h0 => by rw [h0, mul_zero]⟩
  have hJ := J3_Zm' hθ1 hθ2 hh'
  rw [← J3p_eq hθ1 hθ2] at hJ
  rw [heq]
  constructor
  · intro he; rw [he, hJ]
  · intro he
    have hW : Theta3.Zm θ h ∈ {w | ∀ x ∈ uIcc 1 w, 0 < Qp θ x} := by
      intro x hx
      have h1 := one_le_Zm' hθ1 hθ2 hh'
      rw [uIcc_of_le h1] at hx
      rw [Qp_eq hθ1 hθ2]
      exact Theta3.Q3_pos_of_le (Q3_Zm_pos' hθ1 hθ2 hh') hx.1 hx.2 (bb_pos₀ hθ1 hθ2)
    refine (J3p_strictMonoOn θ).injOn hQ hW ?_
    have : sin θ * J3p θ (Zspeed θ (F 0) (G 0)) = sin θ * J3p θ (Theta3.Zm θ h) := by
      rw [← he, hJ]
    exact mul_left_cancel₀ hs.ne' this

end AngledSofa.Theta3.L1521
