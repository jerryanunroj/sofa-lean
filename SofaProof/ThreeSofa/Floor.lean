import SofaProof.ThreeSofa.Contact

/-!
# The base of the niche and the non-convexity of the three-phase sofa

Under (T1), (T2) and `θ ≤ 5π/6`, the left end `E_D(0) = (τ - g(0), 0)` of the base `b` of the
niche (Definition 13.3.4) lies in the three-phase sofa (`Hyp.ED_mem`), and the inner corner is
above the floor at `t = θ / 2` (`Hyp.Q1_half_pos`).  Hence (`Frame.not_convex_of_floor`) the
three-phase sofa is not convex (`Hyp.not_convex`): the floor segment between `E_D(0)` and its
mirror image `E_B(θ)` contains the open base `b°`, which the wedges remove
(Proposition 13.3.5).  This is the argument at the end of the proof of Theorem 21.2.1.

The three facts used about `E_D(0)` are the clearances of Theorem 13.4.5 and Lemma 13.3.3:

* `-1 ≤ bW`: `B_{E_D(0)}(t) = ∫₀ᵗ (1 - ρ_β(r)) sin (t - r) dr ≥ 0` (Lemma 13.2.5, with
  `ρ_β ≤ 1`, (13.13));
* `bW ≤ 0`: `E_D(0)` lies inside the `β`-wall, since `bW = -ℓ sin t + ∫_t^ψ ρ_β sin (t - r)`
  with the half-width `ℓ = ∫₀^ψ ρ_β cos ≥ 0` (Lemmas 13.3.2 and 13.3.3);
* `aW ≤ 0`: by reflection, `aW(t) = bW(θ - t) - 2 m sin (θ - t)` with `m = x₀ - E_D(0)₁ ≥ 0`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

set_option linter.unusedSectionVars false

theorem integral_sin_sub (t a : ℝ) :
    ∫ r in (0 : ℝ)..a, sin (t - r) = cos (t - a) - cos t := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => sin x) t, integral_sin, sub_zero]

theorem integral_cos' (a : ℝ) : ∫ r in (0 : ℝ)..a, cos r = sin a := by
  rw [integral_cos, sin_zero, sub_zero]

theorem bW_eq_Cb (θ : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    bW θ f t x 0 = -((x - Cb0 θ f t) * sin t) - Cb1 θ f t * cos t := by
  rw [bW, Cb0, Cb1]; ring

theorem aW_eq_reflect {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (t x : ℝ) :
    aW θ f t x 0 = bW θ f (θ - t) x 0 - 2 * (mid θ f - x) * sin (θ - t) := by
  have e := aW_reflect (θ := θ) hf (θ - t) x 0
  rw [sub_sub_cancel] at e
  rw [← e, aW, aW]; ring

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

/-- The product formula `X(a) sin t - Z(a) cos t = ∫₀^a ρ_β sin (t - r)`. -/
theorem integral_rho_sin_sub {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ θ - t₁) (t : ℝ) :
    (Cb0 θ (threePhaseArm θ t₁) 0 - Cb0 θ (threePhaseArm θ t₁) a) * sin t -
      (Cb1 θ (threePhaseArm θ t₁) 0 - Cb1 θ (threePhaseArm θ t₁) a) * cos t =
      ∫ r in (0 : ℝ)..a, rho θ t₁ r * sin (t - r) := by
  rw [H.Cb0_sub h0 ha, H.Cb1_sub h0 ha]
  have hc := H.continuous_rho
  have e : (fun r => rho θ t₁ r * sin (t - r)) =
      fun r => sin t * (rho θ t₁ r * cos r) - cos t * (rho θ t₁ r * sin r) := by
    funext r; rw [sin_sub]; ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · ring
  · exact ((hc.mul continuous_cos).const_smul (sin t)).intervalIntegrable _ _
  · exact ((hc.mul continuous_sin).const_smul (cos t)).intervalIntegrable _ _

variable (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
include h1 h1' h2

theorem rho_le_one {r : ℝ} (hr : r ≤ θ - t₁) : rho θ t₁ r ≤ 1 := (H.rho_mem h1 h1' h2 hr).2

theorem rho_ge_half {r : ℝ} (hr : r ≤ θ - t₁) : 1 / 2 ≤ rho θ t₁ r := (H.rho_mem h1 h1' h2 hr).1

/-- **The clearance `B_{E_D(0)}(t) ≥ 0`** (Lemma 13.2.5 and the proof of Theorem 13.4.5). -/
theorem bW_ED_ge {t : ℝ} (ht : t ∈ Icc 0 θ) :
    -1 ≤ bW θ (threePhaseArm θ t₁) t (Cb0 θ (threePhaseArm θ t₁) 0) 0 := by
  set ψ := θ - t₁
  have hψ0 : 0 ≤ ψ := by simp only [ψ]; linarith [H.t1_lt, H.θ_pos]
  set u := min t ψ
  have hu0 : 0 ≤ u := le_min ht.1 hψ0
  have hut : u ≤ t := min_le_left _ _
  have huψ : u ≤ ψ := min_le_right _ _
  have hCb : Cb0 θ (threePhaseArm θ t₁) t = Cb0 θ (threePhaseArm θ t₁) u ∧
      Cb1 θ (threePhaseArm θ t₁) t = Cb1 θ (threePhaseArm θ t₁) u := by
    rcases le_total t ψ with h | h
    · have : u = t := min_eq_left h
      rw [this]; exact ⟨rfl, rfl⟩
    · have : u = ψ := min_eq_right h
      rw [this]; exact H.Cb_const h
  have key := H.integral_rho_sin_sub hu0 huψ t
  rw [bW_eq_Cb, hCb.1, hCb.2]
  have hZ := H.Cb1_zero
  -- `∫₀^u ρ sin (t - r) ≤ ∫₀^u sin (t - r) ≤ ∫₀ᵗ sin (t - r) = 1 - cos t`
  have hsin : ∀ r ∈ Icc 0 t, 0 ≤ sin (t - r) := fun r hr =>
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.2]) (by linarith [hr.1, ht.2, H.lt])
  have hI1 : ∫ r in (0 : ℝ)..u, rho θ t₁ r * sin (t - r) ≤ ∫ r in (0 : ℝ)..u, sin (t - r) := by
    refine intervalIntegral.integral_mono_on hu0
      ((H.continuous_rho.mul (by fun_prop)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r => sin (t - r)).intervalIntegrable _ _) fun r hr => ?_
    have := H.rho_le_one h1 h1' h2 (hr.2.trans huψ)
    have := hsin r ⟨hr.1, hr.2.trans hut⟩
    nlinarith
  have hI2 : ∫ r in (0 : ℝ)..u, sin (t - r) ≤ ∫ r in (0 : ℝ)..t, sin (t - r) := by
    have := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := u)
      (c := t)
      ((by fun_prop : Continuous fun r => sin (t - r)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r => sin (t - r)).intervalIntegrable _ _)
    have : 0 ≤ ∫ r in u..t, sin (t - r) :=
      intervalIntegral.integral_nonneg hut fun r hr => hsin r ⟨hu0.trans hr.1, hr.2⟩
    linarith
  have e := integral_sin_sub t t
  rw [sub_self, cos_zero] at e
  rw [e] at hI2
  rw [hZ] at key
  linarith

/-- The half-width `ℓ = ∫₀^ψ ρ_β cos ≥ 0` (Lemmas 13.3.2 and 13.3.6), for `θ ≤ 5π/6`. -/
theorem halfWidth_nonneg (hθ : θ ≤ 5 * π / 6) :
    0 ≤ ∫ r in (0 : ℝ)..(θ - t₁), rho θ t₁ r * cos r := by
  have hψ0 : 0 ≤ θ - t₁ := by linarith [H.t1_lt, H.θ_pos]
  have hc := H.continuous_rho
  have hrc : Continuous fun r => rho θ t₁ r * cos r := hc.mul continuous_cos
  rcases le_total (θ - t₁) (π / 2) with hψ | hψ
  · refine intervalIntegral.integral_nonneg hψ0 fun r hr => ?_
    have := H.rho_ge_half h1 h1' h2 hr.2
    have : 0 ≤ cos r := cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, pi_pos], hr.2.trans hψ⟩
    nlinarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hrc.intervalIntegrable _ _) (hrc.intervalIntegrable _ _)]
    have hA : ∫ r in (0 : ℝ)..(π / 2), 1 / 2 * cos r ≤
        ∫ r in (0 : ℝ)..(π / 2), rho θ t₁ r * cos r := by
      refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
        ((continuous_const.mul continuous_cos).intervalIntegrable _ _)
        (hrc.intervalIntegrable _ _) fun r hr => ?_
      have := H.rho_ge_half h1 h1' h2 (hr.2.trans hψ)
      have : 0 ≤ cos r := cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, pi_pos], hr.2⟩
      nlinarith
    have hB : ∫ r in (π / 2)..(θ - t₁), cos r ≤
        ∫ r in (π / 2)..(θ - t₁), rho θ t₁ r * cos r := by
      refine intervalIntegral.integral_mono_on hψ (continuous_cos.intervalIntegrable _ _)
        (hrc.intervalIntegrable _ _) fun r hr => ?_
      have := H.rho_le_one h1 h1' h2 hr.2
      have : cos r ≤ 0 :=
        cos_nonpos_of_pi_div_two_le_of_le hr.1 (by linarith [hr.2, H.lt, pi_pos, H.t1_pos])
      nlinarith
    rw [intervalIntegral.integral_const_mul, integral_cos', sin_pi_div_two, integral_cos,
      sin_pi_div_two] at *
    have hs : 1 / 2 ≤ sin (θ - t₁) := by
      rw [← sin_pi_sub, ← sin_pi_div_six]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
        (by linarith [H.t1_pos])
    linarith

/-- **`E_D(0)` lies inside the `β`-wall** (Lemma 13.3.3). -/
theorem bW_ED_le (hθ : θ ≤ 5 * π / 6) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    bW θ (threePhaseArm θ t₁) t (Cb0 θ (threePhaseArm θ t₁) 0) 0 ≤ 0 := by
  set ψ := θ - t₁
  have hψ0 : 0 ≤ ψ := by simp only [ψ]; linarith [H.t1_lt, H.θ_pos]
  have hℓ := H.halfWidth_nonneg h1 h1' h2 hθ
  have hψ := H.integral_rho_sin_sub hψ0 le_rfl t
  have hsinψ := H.integral_rho_sin
  rw [← H.Cb0_sub hψ0 le_rfl] at hℓ
  have hsin_t : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, H.lt])
  have hZ := H.Cb1_zero
  rw [bW_eq_Cb]
  have hCbψ := (H.Cb_const (t := θ) (by linarith [H.t1_pos])).2
  rw [H.Cb1_self] at hCbψ
  have hℓt := mul_nonneg hℓ hsin_t
  rcases le_total t ψ with h | h
  · have key := H.integral_rho_sin_sub ht.1 h t
    have hrs : Continuous fun r => rho θ t₁ r * sin (t - r) :=
      H.continuous_rho.mul (by fun_prop)
    -- `∫_t^ψ ρ sin (t - r) ≤ 0`
    have hneg : 0 ≤ ∫ r in t..ψ, -(rho θ t₁ r * sin (t - r)) := by
      refine intervalIntegral.integral_nonneg h fun r hr => ?_
      have := H.rho_ge_half h1 h1' h2 hr.2
      have : sin (t - r) ≤ 0 :=
        sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.1])
          (by have : ψ = θ - t₁ := rfl; linarith [hr.2, ht.1, H.lt, H.t1_pos])
      nlinarith
    rw [intervalIntegral.integral_neg] at hneg
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0)
      (b := t) (c := ψ) (hrs.intervalIntegrable _ _) (hrs.intervalIntegrable _ _)
    rw [← hCbψ, hZ] at hψ
    rw [hZ] at key
    linarith
  · obtain ⟨e0, e1⟩ := H.Cb_const h
    rw [e0, e1, ← hCbψ]
    nlinarith

theorem arm_half_ge : tan (θ / 2) ≤ threePhaseArm θ t₁ (θ / 2) := by
  rw [H.arm_mid (by linarith [H.t1_lt]) (by linarith [H.t1_lt]), sub_self]
  have := H.Fm_zero_pos h1
  rw [Fm, div_pos_iff_of_pos_right H.sin_pos] at this
  linarith

theorem integral_rho_cos_half :
    ∫ r in (0 : ℝ)..(θ / 2), rho θ t₁ r * cos r ≤ sin (θ / 2) := by
  rw [← integral_cos']
  refine intervalIntegral.integral_mono_on (by linarith [H.θ_pos])
    ((H.continuous_rho.mul continuous_cos).intervalIntegrable _ _)
    (continuous_cos.intervalIntegrable _ _) fun r hr => ?_
  have := H.rho_le_one h1 h1' h2 (r := r) (by linarith [hr.2, H.t1_lt])
  have : 0 ≤ cos r := cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, pi_pos], by linarith [hr.2, H.lt]⟩
  nlinarith

/-- `m = x₀ - E_D(0)₁ ≥ 0`: the base of the niche lies to the left of the axis. -/
theorem mid_sub_ED_nonneg : 0 ≤ mid θ (threePhaseArm θ t₁) - Cb0 θ (threePhaseArm θ t₁) 0 := by
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [H.θ_pos, pi_pos],
    by linarith [H.lt]⟩
  have hY := Y0_half H.continuous_arm (θ := θ)
  have hX := H.Cb0_sub (t := θ / 2) (by linarith [H.θ_pos]) (by linarith [H.t1_lt])
  have hI := H.integral_rho_cos_half h1 h1' h2
  have hf := H.arm_half_ge h1 h1' h2
  have e : Cb0 θ (threePhaseArm θ t₁) (θ / 2) =
      Y0 θ (threePhaseArm θ t₁) (θ / 2) - threePhaseArm θ t₁ (θ / 2) * cos (θ / 2) := by
    rw [Cb0, show θ - θ / 2 = θ / 2 by ring]
  have hτ : tan (θ / 2) * cos (θ / 2) = sin (θ / 2) := by
    rw [tan_eq_sin_div_cos, div_mul_cancel₀ _ hc.ne']
  have : tan (θ / 2) * cos (θ / 2) ≤ threePhaseArm θ t₁ (θ / 2) * cos (θ / 2) :=
    mul_le_mul_of_nonneg_right hf hc.le
  linarith

/-- **`E_D(0)` lies inside the `α`-wall** (Lemma 13.3.3), by reflection. -/
theorem aW_ED_le (hθ : θ ≤ 5 * π / 6) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    aW θ (threePhaseArm θ t₁) t (Cb0 θ (threePhaseArm θ t₁) 0) 0 ≤ 0 := by
  rw [aW_eq_reflect H.continuous_arm]
  have hb := H.bW_ED_le h1 h1' h2 hθ (t := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hm := H.mid_sub_ED_nonneg h1 h1' h2
  have : 0 ≤ sin (θ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
    (by linarith [ht.1, H.lt])
  nlinarith

/-- **The left end `E_D(0)` of the base lies in the three-phase sofa.** -/
theorem ED_mem (hθ : θ ≤ 5 * π / 6) :
    !₂[Cb0 θ (threePhaseArm θ t₁) 0, 0] ∈ threePhaseSofa θ t₁ := by
  rw [threePhaseSofa, mem_sofaOfArm_iff' H.θ_pos.le H.sin_ne H.continuous_arm]
  exact ⟨⟨le_rfl, zero_le_one⟩, fun t ht => ⟨H.aW_ED_le h1 h1' h2 hθ ht,
    H.bW_ED_le h1 h1' h2 hθ ht, Or.inl (H.bW_ED_ge h1 h1' h2 ht)⟩⟩

/-- **The inner corner is above the floor at `t = θ / 2`** (proof of Lemma 13.3.6). -/
theorem Q1_half_pos : 0 < Q1 θ (threePhaseArm θ t₁) (θ / 2) := by
  have hs2 : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [H.θ_pos])
    (by linarith [H.lt, pi_pos])
  have hf := H.arm_half_ge h1 h1' h2
  have hZ := H.Cb1_sub (t := θ / 2) (by linarith [H.θ_pos]) (by linarith [H.t1_lt])
  rw [H.Cb1_zero] at hZ
  have e : Cb1 θ (threePhaseArm θ t₁) (θ / 2) =
      Y1 θ (threePhaseArm θ t₁) (θ / 2) - threePhaseArm θ t₁ (θ / 2) * sin (θ / 2) := by
    rw [Cb1, show θ - θ / 2 = θ / 2 by ring]
  have hc := H.continuous_rho
  have hrs : Continuous fun r => rho θ t₁ r * sin r := hc.mul continuous_sin
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0)
    (b := t₁) (c := θ / 2) (hrs.intervalIntegrable _ _) (hrs.intervalIntegrable _ _)
  have hA : ∫ r in (0 : ℝ)..t₁, rho θ t₁ r * sin r = ∫ r in (0 : ℝ)..t₁, 1 / 2 * sin r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le H.t1_pos.le] at hr
    simp only [rho, if_pos hr.2]
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero] at hA
  have hB : ∫ r in t₁..(θ / 2), rho θ t₁ r * sin r ≤ ∫ r in t₁..(θ / 2), sin r := by
    refine intervalIntegral.integral_mono_on H.t1_lt.le (hrs.intervalIntegrable _ _)
      (continuous_sin.intervalIntegrable _ _) fun r hr => ?_
    have := H.rho_le_one h1 h1' h2 (r := r) (by linarith [hr.2, H.t1_lt])
    have : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1, H.t1_pos])
      (by linarith [hr.2, H.lt, pi_pos])
    nlinarith
  rw [integral_sin] at hB
  have hct : cos t₁ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [H.t1_lt, H.lt, pi_pos]) H.t1_pos
    rwa [cos_zero] at this
  have : tan (θ / 2) * sin (θ / 2) ≤ threePhaseArm θ t₁ (θ / 2) * sin (θ / 2) :=
    mul_le_mul_of_nonneg_right hf hs2
  rw [Q1]
  linarith

/-- **The three-phase sofa is not convex** (Proposition 13.3.5: the open base `b°` is removed,
while its two ends remain). -/
theorem not_convex (hθ : θ ≤ 5 * π / 6) : ¬ Convex ℝ (threePhaseSofa θ t₁) :=
  not_convex_of_floor H.θ_pos H.lt H.continuous_arm (H.Q1_half_pos h1 h1' h2)
    (H.ED_mem h1 h1' h2 hθ)

end Hyp

end AngledSofa.ThreeSofa
