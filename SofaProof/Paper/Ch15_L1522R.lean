import SofaProof.Paper.Ch15L1522

/-!
# Lemma 15.2.2 at the right angle (`a = 0`), with the right derivative

**Lemma 15.2.2** (Variation of the matching time). For the time difference
`H₃ = φ + s J₃ − θ/2`, `∂θ H₃(θ, u) > 0` for `0 ≤ a ≤ 4/5`, `u ≥ √3`, `Q(u) > 0`. Here
`θ ≥ π/2` and at the right angle we use the right derivative.

`L1522.lemma_15_2_2` covers `0 < a ≤ 4/5` (`π/2 < θ ≤ θR`) for `H3`, whose switch
`trialSwitch` is the root of the incoming equation in the open interval `(0, θ/2)`; at
`θ = π/2` that root is `φ = 0`, outside the open interval, so `H3 (π/2) u` is not the paper's
value. This file uses the closed form of the switch, `L1522.phic` (the paper's
`φ = 2 arctan(a/(s(W + u)))` in another form), which is defined at the right angle:

* `H3c θ u = phic θ u + s J₃(u) − θ/2`; `H3c_eq_H3`: it equals `H3` for `π/2 < θ < π`, `u ≥ 1`;
  `switch_right_angle`: at `θ = π/2`, `φ = 0`, the unique root in `[0, π/2]` of the incoming
  equation; `tendsto_H3_right_angle`: `H3c (π/2) u` is the right limit of `H3 · u`.
* `lemma_15_2_2_right_angle`: the case `a = 0`. The right derivative of `H3c · u` at `π/2` is
  `φ_θ + I(u) − 1/2` with `φ_θ = 1/u` (`hasDerivAt_phic_right_angle`, by differentiating the
  incoming equation) and `I(u) = ∫₁ᵘ 4(z² − 1)/(z² + 1)² dz = 2 − 4u/(u² + 1)`
  (`integral_gJ_right_angle`); it is positive since `u(u² + 1)` times it is
  `(3/2) u (u − 1)² + 1`.
* `lemma_15_2_2_full`: Lemma 15.2.2 on the whole printed range `π/2 ≤ θ ≤ θR`
  (`0 ≤ a ≤ 4/5`): the derivative is positive; it is the two-sided derivative of `H3` for
  `θ > π/2`, and the right derivative of `H3c` in every case (at `π/2` the printed right
  derivative).
-/

noncomputable section
namespace AngledSofa
open Real Set Filter Topology
namespace Theta3
namespace L1522R
open ThreePhaseMatch L1522

/-- The excess time `H₃(θ, u) = φ(θ, u) + s J₃(u) − θ/2` with the closed-form switch
`φ = phic θ u`, defined also at the right angle (where `φ = 0`). -/
def H3c (θ u : ℝ) : ℝ := phic θ u + sin θ * J3 θ u - θ / 2

lemma cos_arctan_eq' {θ u : ℝ} (hb0 : 0 < bb θ) :
    cos (arctan (u * sin θ / bb θ)) = bb θ / rho θ u := by
  have hρ := bb_le_rho θ u
  have h2 := rho_sq θ u
  rw [cos_arctan, show 1 + (u * sin θ / bb θ) ^ 2 = (rho θ u / bb θ) ^ 2 by
    field_simp; rw [h2]; ring, sqrt_sq (div_nonneg (rho_nonneg θ u) hb0.le)]
  field_simp

lemma sin_arctan_eq' {θ u : ℝ} (hb0 : 0 < bb θ) :
    sin (arctan (u * sin θ / bb θ)) = u * sin θ / rho θ u := by
  have hρ := bb_le_rho θ u
  have h2 := rho_sq θ u
  rw [sin_arctan, show 1 + (u * sin θ / bb θ) ^ 2 = (rho θ u / bb θ) ^ 2 by
    field_simp; rw [h2]; ring, sqrt_sq (div_nonneg (rho_nonneg θ u) hb0.le)]
  field_simp

lemma Fu_phic' {θ u : ℝ} (hb0 : 0 < bb θ) (hρ : 1 / 2 ≤ rho θ u) :
    Fu u θ (phic θ u) = 0 := by
  have h2 := rho_sq θ u
  have hρ0 : 0 < rho θ u := by linarith
  have h1 : 1 / (2 * rho θ u) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h1' : -1 ≤ 1 / (2 * rho θ u) := by
    have : 0 ≤ 1 / (2 * rho θ u) := by positivity
    linarith
  unfold Fu phic
  rw [cos_sub, sin_sub, cos_arccos h1' h1, sin_arccos, cos_arctan_eq' hb0, sin_arctan_eq' hb0]
  field_simp
  linear_combination (-1 : ℝ) * h2

lemma differentiableAt_phic' {θ u : ℝ} (hb0 : 0 < bb θ) (hρ : 1 / 2 < rho θ u) :
    DifferentiableAt ℝ (fun x => phic x u) θ := by
  have hρ0 : 0 < rho θ u := by linarith
  have d1 : DifferentiableAt ℝ (fun x => bb x ^ 2 + (u * sin x) ^ 2) θ := by unfold bb; fun_prop
  have hpos : bb θ ^ 2 + (u * sin θ) ^ 2 ≠ 0 := by
    have := rho_sq θ u; nlinarith
  have d2 : DifferentiableAt ℝ (fun x => rho x u) θ := d1.sqrt hpos
  have d3 : DifferentiableAt ℝ (fun x => 1 / (2 * rho x u)) θ :=
    (differentiableAt_const _).div (d2.const_mul 2) (by positivity)
  have hlt : 1 / (2 * rho θ u) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hgt : 0 < 1 / (2 * rho θ u) := by positivity
  have d4 : DifferentiableAt ℝ (fun x => arccos (1 / (2 * rho x u))) θ :=
    DifferentiableAt.comp (g := arccos) (f := fun x => 1 / (2 * rho x u)) θ
      (differentiableAt_arccos.2 ⟨by linarith, hlt.ne⟩) d3
  have d5 : DifferentiableAt ℝ (fun x => arctan (u * sin x / bb x)) θ := by
    apply DifferentiableAt.arctan
    apply DifferentiableAt.div (by fun_prop) (by unfold bb; fun_prop) hb0.ne'
  exact d4.sub d5

lemma continuous_rho (u : ℝ) : Continuous fun x => rho x u := by
  unfold rho bb; fun_prop

/-- The closed-form switch at the right angle is `0`. -/
lemma phic_right_angle (u : ℝ) (hu : 0 ≤ u) : phic (π / 2) u = 0 := by
  have hb : bb (π / 2) = 1 / 2 := by simp [bb]
  have hr : 2 * rho (π / 2) u = √(1 + (2 * u) ^ 2) := by
    unfold rho
    rw [hb, sin_pi_div_two, show (2 : ℝ) = √4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)], ← sqrt_mul (by norm_num)]
    congr 1; ring
  unfold phic
  rw [hb, sin_pi_div_two, hr, arctan_eq_arccos (by linarith), one_div]
  ring_nf

/-- The angular derivative of the closed-form switch at the right angle: `φ_θ = 1/u`. -/
lemma hasDerivAt_phic_right_angle {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x => phic x u) (1 / u) (π / 2) := by
  have hb : bb (π / 2) = 1 / 2 := by simp [bb]
  have hρ2 : rho (π / 2) u ^ 2 = 1 / 4 + u ^ 2 := by rw [rho_sq, hb, sin_pi_div_two]; ring
  have hρ : 1 / 2 < rho (π / 2) u := by
    have := rho_nonneg (π / 2) u
    nlinarith
  have hbc : Continuous bb := by unfold bb; fun_prop
  have hev : ∀ᶠ x in 𝓝 (π / 2), 0 < bb x ∧ 1 / 2 < rho x u :=
    (continuousAt_const.eventually_lt hbc.continuousAt (by rw [hb]; norm_num)).and
      (continuousAt_const.eventually_lt (continuous_rho u).continuousAt hρ)
  have hφ := (differentiableAt_phic' (u := u) (by rw [hb]; norm_num) hρ).hasDerivAt
  set φ' := deriv (fun x => phic x u) (π / 2)
  have hbb : HasDerivAt (fun x => 1 / 2 - cos x) (sin (π / 2)) (π / 2) := by
    have := (hasDerivAt_cos (π / 2)).const_sub (1 / 2)
    simpa using this
  have hA := hbb.mul ((hasDerivAt_cos (phic (π / 2) u)).comp (π / 2) hφ)
  have hB := ((hasDerivAt_sin (π / 2)).const_mul u).mul
    ((hasDerivAt_sin (phic (π / 2) u)).comp (π / 2) hφ)
  have hF := (hA.sub hB).sub_const (1 / 2)
  have hF0 : HasDerivAt (fun x => Fu u x (phic x u)) 0 (π / 2) := by
    apply (hasDerivAt_const (π / 2) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hev] with x hx
    exact Fu_phic' hx.1 hx.2.le
  have huniq := hF0.unique (hF.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl))
  have h0 := phic_right_angle u hu.le
  simp only [Function.comp, h0, sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero] at huniq
  have : φ' = 1 / u := by
    field_simp
    linarith
  exact this ▸ hφ

lemma Q3_right_angle (z : ℝ) : Q3 (π / 2) z = (1 + z ^ 2) / 2 := by
  rw [Q3_eq, cos_pi_div_two]; ring

lemma gJ_right_angle (z : ℝ) : gJ (π / 2) z = 4 * (z ^ 2 - 1) / (z ^ 2 + 1) ^ 2 := by
  unfold gJ
  rw [Q3_right_angle, cos_pi_div_two]
  field_simp
  ring

/-- At the right angle, `I(u) = ∫₁ᵘ 4(z² − 1)/(z² + 1)² dz = 2 − 4u/(u² + 1)`. -/
lemma integral_gJ_right_angle (u : ℝ) :
    ∫ z in (1 : ℝ)..u, gJ (π / 2) z = 2 - 4 * u / (u ^ 2 + 1) := by
  have hder : ∀ z ∈ uIcc 1 u, HasDerivAt (fun z => -(4 * z) / (z ^ 2 + 1)) (gJ (π / 2) z) z := by
    intro z _
    have hz : z ^ 2 + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2 + 1) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).add_const 1
    have h2 := ((hasDerivAt_id z).const_mul (4 : ℝ)).neg.div h1 hz
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [id])
    rw [gJ_right_angle]
    simp only [Pi.neg_apply, id]
    field_simp
    ring
  have hcont : Continuous (gJ (π / 2)) := by
    have : gJ (π / 2) = fun z => 4 * (z ^ 2 - 1) / (z ^ 2 + 1) ^ 2 := funext gJ_right_angle
    rw [this]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun z => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  norm_num
  ring

lemma Fθ_div_wI_right_angle (u : ℝ) (hu : 0 ≤ u) : Fθ (π / 2) u / wI (π / 2) u = 1 / u := by
  unfold Fθ wI
  rw [phic_right_angle u hu]
  simp

/-- The derivative at the right angle is positive: `1/u + 2 − 4u/(u² + 1) − 1/2 > 0` for every
`u > 0`, since `u(u² + 1)` times it is `(3/2) u (u − 1)² + 1`. -/
lemma right_angle_deriv_pos {u : ℝ} (hu : 0 < u) :
    0 < 1 / u + (2 - 4 * u / (u ^ 2 + 1)) - 1 / 2 := by
  have hu2 : 0 < u ^ 2 + 1 := by positivity
  have e : 1 / u + (2 - 4 * u / (u ^ 2 + 1)) - 1 / 2 =
      (3 / 2 * u * (u - 1) ^ 2 + 1) / (u * (u ^ 2 + 1)) := by
    field_simp; ring
  rw [e]
  apply div_pos _ (by positivity)
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hu.le) (sq_nonneg (u - 1))
  linarith

/-- `H₃` with the closed-form switch agrees with `H3` (whose switch is the root in `(0, θ/2)`)
on the open obtuse range. -/
lemma H3c_eq_H3 {θ u : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hu : 1 ≤ u) : H3c θ u = H3 θ u := by
  unfold H3c H3; rw [trialSwitch_eq hθ1 hθ2 hu]

/-- The derivative of `H₃` at the right angle (two-sided, for the closed-form extension). -/
lemma hasDerivAt_H3c_right_angle {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun x => H3c x u)
      (Fθ (π / 2) u / wI (π / 2) u + (∫ z in (1 : ℝ)..u, gJ (π / 2) z) - 1 / 2) (π / 2) := by
  have hQ : 0 < Q3 (π / 2) u := by rw [Q3_right_angle]; positivity
  have h := ((hasDerivAt_phic_right_angle (u := u) (by linarith)).add (hasDerivAt_sJ3 hu hQ)).sub
    ((hasDerivAt_id (π / 2)).div_const 2)
  rw [Fθ_div_wI_right_angle u (by linarith)]
  refine (h.congr_deriv (by simp)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x => by simp only [H3c, id, Pi.add_apply, Pi.sub_apply]

/-- At the right angle the switch is the root `φ = 0` of the incoming equation
`b cos φ − s u sin φ = 1/2`, and it is the only root in `[0, π/2]`. -/
theorem switch_right_angle {u : ℝ} (hu : 0 ≤ u) :
    phic (π / 2) u = 0 ∧ Fu u (π / 2) 0 = 0 ∧
      ∀ t ∈ Icc 0 (π / 2), Fu u (π / 2) t = 0 → t = 0 := by
  have hF0 : Fu u (π / 2) 0 = 0 := by simp [Fu, bb]
  refine ⟨phic_right_angle u hu, hF0, fun t ht hF => ?_⟩
  have hb : 0 < bb (π / 2) := by simp [bb]
  exact (Fu_strictAntiOn (by rw [sin_pi_div_two]; norm_num) hb hu).injOn ht
    ⟨le_rfl, by linarith [pi_pos]⟩ (hF.trans hF0.symm)

/-- `H₃(π/2, u)` (with `φ = 0`) is the limit from the right of `H₃(θ, u)`: the closed-form
excess time is the continuous extension of `H3` to the right angle. -/
theorem tendsto_H3_right_angle {u : ℝ} (hu : 1 < u) :
    Tendsto (fun x => H3 x u) (𝓝[>] (π / 2)) (𝓝 (H3c (π / 2) u)) := by
  have hc := (hasDerivAt_H3c_right_angle hu).continuousAt
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith [pi_pos] : π / 2 < π)] with x hx
  exact H3c_eq_H3 hx.1 hx.2 hu.le

/-- **Lemma 15.2.2 at the right angle** (`a = 0`), with the right derivative: for `u ≥ √3`
(the hypothesis `Q(u) > 0` is automatic here: `Q(u) = (1 + u²)/2`, `Q3_right_angle`), the right derivative of `θ ↦ H₃(θ, u)` at `θ = π/2` is
`φ_θ + I(u) − 1/2 = 1/u + (2 − 4u/(u² + 1)) − 1/2 > 0`. Here `H₃` uses the switch `φ = 0` at the
right angle (`switch_right_angle`), which is the right limit of `H3` (`tendsto_H3_right_angle`). -/
theorem lemma_15_2_2_right_angle {u : ℝ} (hu : sqrt 3 ≤ u) :
    HasDerivWithinAt (fun x => H3c x u)
      (Fθ (π / 2) u / wI (π / 2) u + (∫ z in (1 : ℝ)..u, gJ (π / 2) z) - 1 / 2)
      (Ici (π / 2)) (π / 2) ∧
    Fθ (π / 2) u / wI (π / 2) u + (∫ z in (1 : ℝ)..u, gJ (π / 2) z) - 1 / 2 =
      1 / u + (2 - 4 * u / (u ^ 2 + 1)) - 1 / 2 ∧
    0 < Fθ (π / 2) u / wI (π / 2) u + (∫ z in (1 : ℝ)..u, gJ (π / 2) z) - 1 / 2 := by
  have hu1 : 1 < u := one_lt_sqrt3.trans_le hu
  have e : Fθ (π / 2) u / wI (π / 2) u + (∫ z in (1 : ℝ)..u, gJ (π / 2) z) - 1 / 2 =
      1 / u + (2 - 4 * u / (u ^ 2 + 1)) - 1 / 2 := by
    rw [Fθ_div_wI_right_angle u (by linarith), integral_gJ_right_angle]
  exact ⟨(hasDerivAt_H3c_right_angle hu1).hasDerivWithinAt, e,
    e ▸ right_angle_deriv_pos (by linarith)⟩

/-- **Lemma 15.2.2** (Variation of the matching time), on the printed range `0 ≤ a ≤ 4/5`, i.e.
`π/2 ≤ θ ≤ Θ(4/5) = θR`, for `u ≥ √3` with `Q(u) > 0`: `∂θ H₃(θ, u) > 0`, where at the right
angle the derivative is the right derivative. For `θ > π/2` the derivative is the two-sided
derivative of `H3`; in every case it is the right derivative of the closed-form `H₃` (`H3c`,
equal to `H3` for `θ > π/2`, `H3c_eq_H3`, and with switch `φ = 0` at `θ = π/2`). -/
theorem lemma_15_2_2_full {θ u : ℝ} (hθ1 : π / 2 ≤ θ) (hθR : θ ≤ θR) (hu : sqrt 3 ≤ u)
    (hQ : 0 < Q3 θ u) :
    (π / 2 < θ → HasDerivAt (fun x => H3 x u)
      (Fθ θ u / wI θ u + (∫ z in (1 : ℝ)..u, gJ θ z) - 1 / 2) θ) ∧
    HasDerivWithinAt (fun x => H3c x u)
      (Fθ θ u / wI θ u + (∫ z in (1 : ℝ)..u, gJ θ z) - 1 / 2) (Ici θ) θ ∧
    0 < Fθ θ u / wI θ u + (∫ z in (1 : ℝ)..u, gJ θ z) - 1 / 2 := by
  rcases hθ1.lt_or_eq with hθ1 | rfl
  · obtain ⟨hd, hpos⟩ := lemma_15_2_2 hθ1 hθR hu hQ
    obtain ⟨-, hR2⟩ := θR_obtuse
    have hθ2 : θ < π := hθR.trans_lt hR2
    have hu1 : 1 ≤ u := one_lt_sqrt3.le.trans hu
    refine ⟨fun _ => hd, ?_, hpos⟩
    refine (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Ioo_mem_nhds hθ1 hθ2] with x hx
    exact H3c_eq_H3 hx.1 hx.2 hu1
  · obtain ⟨h1, -, h3⟩ := lemma_15_2_2_right_angle hu
    exact ⟨fun h => absurd h (lt_irrefl _), h1, h3⟩

end L1522R
end Theta3
end AngledSofa
