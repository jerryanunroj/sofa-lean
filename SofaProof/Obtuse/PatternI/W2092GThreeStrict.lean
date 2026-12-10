import SofaProof.Obtuse.PatternI.W2092GThree

/-!
# Strict width and height bounds for the three-phase sofa

For the three-phase datum on `[θ₂, θc]` we sharpen two bounds of `ThreeSofa`.

* `Hyp.halfWidth_pos`: the half-width `ℓ = ∫₀^ψ ρ_β cos` of Lemma 13.3.2 is positive, for
  `θ ≤ 5π/6` (the strict form of `Hyp.halfWidth_nonneg`; here `ψ = θ − t₁ < 5π/6`, so
  `sin ψ > 1/2`).
* `Hyp.Hn_lt_one`: the niche height `H = q₂(θ/2)` is below the ceiling, the case of (N1) of
  Definition 13.3.4 at the apex (the strict form of `Hyp.Hn_le_one`; `ρ_β > 1/2` at `θ/2`).

From these, `three_strict` gives `c_β₁(θ) < c_β₁(0)` and `q₂(θ/2) < 1` for the three-phase arm.
-/

noncomputable section

namespace AngledSofa.ThreeSofa.Hyp

open Real Set MeasureTheory

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
  (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
include H h1 h1' h2

/-- **The half-width is positive** (Lemma 13.3.2): `ℓ = ∫₀^ψ ρ_β cos > 0` for `θ ≤ 5π/6`. -/
theorem halfWidth_pos (hθ : θ ≤ 5 * π / 6) :
    0 < ∫ r in (0 : ℝ)..(θ - t₁), rho θ t₁ r * cos r := by
  have hψ := H.psi_gt h1
  have hrc : Continuous fun r => rho θ t₁ r * cos r := H.continuous_rho.mul continuous_cos
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    (hrc.intervalIntegrable _ _) (hrc.intervalIntegrable _ _)]
  have hA : ∫ r in (0 : ℝ)..(π / 2), 1 / 2 * cos r ≤
      ∫ r in (0 : ℝ)..(π / 2), rho θ t₁ r * cos r := by
    refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
      ((continuous_const.mul continuous_cos).intervalIntegrable _ _)
      (hrc.intervalIntegrable _ _) fun r hr => ?_
    have := H.rho_ge_half h1 h1' h2 (hr.2.trans hψ.le)
    have : 0 ≤ cos r := cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, pi_pos], hr.2⟩
    nlinarith
  have hB : ∫ r in (π / 2)..(θ - t₁), cos r ≤
      ∫ r in (π / 2)..(θ - t₁), rho θ t₁ r * cos r := by
    refine intervalIntegral.integral_mono_on hψ.le (continuous_cos.intervalIntegrable _ _)
      (hrc.intervalIntegrable _ _) fun r hr => ?_
    have := H.rho_le_one h1 h1' h2 hr.2
    have : cos r ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le hr.1 (by linarith [hr.2, H.lt, pi_pos, H.t1_pos])
    nlinarith
  rw [intervalIntegral.integral_const_mul, integral_cos, sin_pi_div_two, sin_zero] at hA
  rw [integral_cos, sin_pi_div_two] at hB
  have hs : 1 / 2 < sin (θ - t₁) := by
    rw [← sin_pi_sub, ← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
      (by linarith [H.t1_pos])
  linarith

/-- **The niche lies below the ceiling**: `H = q₂(θ/2) < 1` ((N1) at the apex). -/
theorem Hn_lt_one : Hn θ t₁ < 1 := by
  have hm0 : 0 ≤ θ / 2 := by linarith [H.θ_pos]
  have hmψ : θ / 2 ≤ θ - t₁ := by linarith [H.t1_lt]
  have hm1 : t₁ ≤ θ / 2 := by linarith [H.t1_lt]
  rw [Hn, H.qy_eq hm0 hmψ, ey, cy]
  have hrs : Continuous fun r => rho θ t₁ r * sin r := H.continuous_rho.mul continuous_sin
  have hI : ∫ r in (0 : ℝ)..(θ / 2), 1 / 2 * sin r < ∫ r in (0 : ℝ)..(θ / 2), rho θ t₁ r * sin r := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith [H.θ_pos]) (by fun_prop) hrs.continuousOn (fun r hr => ?_) ⟨θ / 2, ⟨hm0, le_rfl⟩, ?_⟩
    · have := H.rho_ge_half h1 h1' h2 (hr.2.trans hmψ)
      have := sin_nonneg_of_nonneg_of_le_pi hr.1.le (by linarith [hr.2, H.lt])
      nlinarith
    · rw [H.rho_core hm1]
      have hF := H.FF_right_pos h1 le_rfl hmψ
      have := sin_pos_of_pos_of_lt_pi (by linarith [H.θ_pos]) (by linarith [H.lt, pi_pos] :
        θ / 2 < π)
      nlinarith
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero] at hI
  have hG := (H.GG_core h1 h1' h2 (t := θ / 2) hm1 hmψ).2
  have hG0 := (H.GG_core h1 h1' h2 (t := θ / 2) hm1 hmψ).1
  have hsθ : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; ring_nf
  have hS : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi hm0 (by linarith [H.lt, pi_pos])
  have hC : 0 ≤ cos (θ / 2) := cos_nonneg_of hm0 (by linarith [H.lt])
  have hSC := sin_sq_add_cos_sq (θ / 2)
  rw [hsθ]
  have h3 : 2 * sin (θ / 2) * cos (θ / 2) * GG θ t₁ (θ / 2) * sin (θ / 2) ≤
      2 * sin (θ / 2) ^ 2 * cos (θ / 2) := by
    have : 0 ≤ 2 * sin (θ / 2) ^ 2 * cos (θ / 2) := by positivity
    nlinarith
  nlinarith [sq_nonneg (2 * cos (θ / 2) - 1)]

end AngledSofa.ThreeSofa.Hyp

namespace AngledSofa.Obtuse.PatternI

open Real Set
open AngledSofa.FiveSofa (Q2 Cb1)

/-- The strict inequalities of `ApexStrict2092` on the three-phase range `[θ₂, θc]`. -/
theorem three_strict {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) :
    Cb1 θ (threePhaseArm θ (threePhaseAngle θ)) θ < Cb1 θ (threePhaseArm θ (threePhaseAngle θ)) 0 ∧
      Q2 θ (threePhaseArm θ (threePhaseAngle θ)) (θ / 2) < 1 := by
  obtain ⟨H, h1, h1', hT2, -, -, -⟩ := three_hyp h2 hc
  have hβ : θ ≤ Theta3.β := hc.trans (Theta3.θc_lt_β' ThreePhaseMatch.g3StrictAnti).le
  have h56 : θ ≤ 5 * π / 6 := by linarith [Theta3.β_le, pi_lt_d2]
  have hψ0 : 0 ≤ θ - threePhaseAngle θ := H.psi_pos.le
  refine ⟨?_, H.Hn_lt_one h1 h1' hT2⟩
  change ThreeSofa.Cb0 θ _ θ < ThreeSofa.Cb0 θ _ 0
  rw [(H.Cb_const (le_of_lt (by linarith [H.t1_pos]))).1, ← H.cx_eq hψ0 le_rfl, ← H.cx_zero,
    ThreeSofa.cx, ThreeSofa.cx, intervalIntegral.integral_same]
  linarith [H.halfWidth_pos h1 h1' hT2 h56]

end AngledSofa.Obtuse.PatternI
