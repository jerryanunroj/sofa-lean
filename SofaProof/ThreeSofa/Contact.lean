import SofaProof.ThreeSofa.Frame
import SofaProof.ThreeSofa.Arm

/-!
# The contact point of the `β`-wall (Lemma 13.2.4(a)) for the three-phase arm

For an arm length `f` the contact point of the outer wall with normal `u_β` is
`c_β(t) = y(t) + g(t) v_β(t)`, `g(t) = f(θ - t)`, `v_β(t) = (-cos t, -sin t)`; in coordinates
`Cb0 = y₁ - g cos t`, `Cb1 = y₂ - g sin t`.  Lemma 13.2.4(a) says `c_β' = ρ_β v_β` with
`ρ_β = g' + (f + c g) / s` (`hasDerivAt_Cb0`, `hasDerivAt_Cb1`, for any `f`).

For the three-phase arm (Lemma 13.4.4) `ρ_β = 1/2` on phase I, `(1 + F) / 2` on the middle
phase and `0` on the last phase, so with `ψ = θ - t₁`:

* `Hyp.Cb0_sub`, `Hyp.Cb1_sub`: `c_β(0) - c_β(t) = ∫₀ᵗ ρ_β (cos, sin)` for `0 ≤ t ≤ ψ`;
* `Hyp.Cb0_const`, `Hyp.Cb1_const`: `c_β` is constant on `[ψ, θ]`;
* `Hyp.Cb0_zero`, `Hyp.Cb1_zero`, `Hyp.Cb1_self`: `c_β(0) = (τ - g(0), 1)`, `c_β(θ)₂ = 0`
  (Lemma 13.2.4(d)).
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

/-- First coordinate of the contact point `c_β(t)`. -/
def Cb0 (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := Y0 θ f t - f (θ - t) * cos t

/-- Second coordinate of the contact point `c_β(t)`. -/
def Cb1 (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := Y1 θ f t - f (θ - t) * sin t

theorem hasDerivAt_Y0 (θ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Y0 θ f) (-(f (θ - t) * cos (θ - t) + f t * cos t) / sin θ) t :=
  hasDerivAt_outerCorner_fst θ hf t

theorem hasDerivAt_Y1 (θ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Y1 θ f) ((f (θ - t) * sin (θ - t) - f t * sin t) / sin θ) t :=
  hasDerivAt_outerCorner_snd θ hf t

theorem continuous_Y0 (θ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (Y0 θ f) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Y0 θ hf t).continuousAt

theorem continuous_Y1 (θ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (Y1 θ f) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Y1 θ hf t).continuousAt

theorem continuous_Cb0 (θ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (Cb0 θ f) := by
  have := continuous_Y0 θ hf
  unfold Cb0; fun_prop

theorem continuous_Cb1 (θ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (Cb1 θ f) := by
  have := continuous_Y1 θ hf
  unfold Cb1; fun_prop

/-- **Lemma 13.2.4(a)**, first coordinate: `c_β' = ρ_β v_β`. -/
theorem hasDerivAt_Cb0 {θ : ℝ} (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) {g' r : ℝ}
    (hg : HasDerivAt (fun t => f (θ - t)) g' r) :
    HasDerivAt (Cb0 θ f) (-((g' + (f r + cos θ * f (θ - r)) / sin θ) * cos r)) r := by
  have h := (hasDerivAt_Y0 θ hf r).sub (hg.mul (hasDerivAt_cos r))
  refine h.congr_deriv ?_
  rw [cos_sub]
  field_simp
  ring

/-- **Lemma 13.2.4(a)**, second coordinate. -/
theorem hasDerivAt_Cb1 {θ : ℝ} (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) {g' r : ℝ}
    (hg : HasDerivAt (fun t => f (θ - t)) g' r) :
    HasDerivAt (Cb1 θ f) (-((g' + (f r + cos θ * f (θ - r)) / sin θ) * sin r)) r := by
  have h := (hasDerivAt_Y1 θ hf r).sub (hg.mul (hasDerivAt_sin r))
  refine h.congr_deriv ?_
  rw [sin_sub]
  field_simp
  linear_combination f (θ - r) * cos r * sin θ * sin_sq_add_cos_sq r -
    f (θ - r) * cos r * sin θ * sin_sq_add_cos_sq r

theorem hasDerivAt_gI (θ lam t : ℝ) :
    HasDerivAt (gI θ lam) (-cos t / 2 + cos θ * sin t / (2 * sin θ) - lam * cos (θ - t)) t := by
  have h := (((hasDerivAt_sin t).neg.div_const 2).sub
    ((((hasDerivAt_cos t).const_add 1).const_mul (cos θ)).div_const (2 * sin θ))).add
    (((hasDerivAt_id' t).const_sub θ).sin.const_mul lam)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_fI (θ lam t : ℝ) :
    HasDerivAt (fI θ lam) (-sin t / (2 * sin θ) + lam * cos t) t := by
  have h := (((hasDerivAt_cos t).const_add 1).div_const (2 * sin θ)).add
    ((hasDerivAt_sin t).const_mul lam)
  exact h.congr_deriv (by ring)

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

/-- `ρ_β = 1/2` on phase I. -/
theorem rhoβ_I {r : ℝ} (hr : r < t₁) : ∃ g', HasDerivAt (fun t => threePhaseArm θ t₁ (θ - t)) g' r ∧
    g' + (threePhaseArm θ t₁ r + cos θ * threePhaseArm θ t₁ (θ - r)) / sin θ = 1 / 2 := by
  refine ⟨_, (hasDerivAt_gI θ (lam3 θ t₁) r).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Iio_mem_nhds hr] with t ht
    rw [H.arm_ge (by linarith [mem_Iio.1 ht]), sub_sub_cancel]
  rw [H.arm_le hr.le, H.arm_ge (by linarith), sub_sub_cancel, fI, gI, cos_sub, sin_sub]
  have hs := H.sin_ne
  field_simp
  linear_combination -(1 + cos r + 2 * lam3 θ t₁ * sin θ * sin r) * sin_sq_add_cos_sq θ

/-- `ρ_β = (1 + F) / 2` on the middle phase. -/
theorem rhoβ_mid {r : ℝ} (h1 : t₁ < r) (h2 : r < θ - t₁) :
    ∃ g', HasDerivAt (fun t => threePhaseArm θ t₁ (θ - t)) g' r ∧
    g' + (threePhaseArm θ t₁ r + cos θ * threePhaseArm θ t₁ (θ - r)) / sin θ = rho θ t₁ r := by
  have hG := (H.hasDerivAt_Gm (r - θ / 2)).comp r ((hasDerivAt_id' r).sub_const (θ / 2))
  have hG' := (hG.const_mul (sin θ)).add_const (tan (θ / 2))
  refine ⟨_, hG'.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds h1 h2] with t ht
    rw [H.arm_mid (by linarith [ht.2]) (by linarith [ht.1])]
    simp only [Function.comp, Gm]
    rw [mul_div_cancel₀ _ H.sin_ne]
    ring_nf
  rw [rho, if_neg (not_le.2 h1), FF, H.arm_mid h1.le h2.le,
    H.arm_mid (by linarith) (by linarith)]
  have e1 : Am θ t₁ (θ - r - θ / 2) = sin θ * Gm θ t₁ (r - θ / 2) + tan (θ / 2) := by
    rw [Gm, mul_div_cancel₀ _ H.sin_ne]; ring_nf
  have e2 : Am θ t₁ (r - θ / 2) = sin θ * Fm θ t₁ (r - θ / 2) + tan (θ / 2) := by
    rw [Fm, mul_div_cancel₀ _ H.sin_ne]; ring
  rw [e1, e2]
  have hτ := tan_half_mul_sin_add_cos H.sin_ne
  have hs := H.sin_ne
  simp only [mul_one]
  field_simp
  have hτ' : tan (θ / 2) * (1 + cos θ) = sin θ := by
    rw [tan_half_eq hs]; field_simp; linear_combination -sin_sq_add_cos_sq θ
  linear_combination (2 : ℝ) * hτ'

/-- `ρ_β = 0` on the last phase. -/
theorem rhoβ_V {r : ℝ} (hr : θ - t₁ < r) :
    ∃ g', HasDerivAt (fun t => threePhaseArm θ t₁ (θ - t)) g' r ∧
    g' + (threePhaseArm θ t₁ r + cos θ * threePhaseArm θ t₁ (θ - r)) / sin θ = 0 := by
  have h := (hasDerivAt_fI θ (lam3 θ t₁) (θ - r)).comp r ((hasDerivAt_id' r).const_sub θ)
  refine ⟨_, h.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [H.arm_le (by linarith [mem_Ioi.1 ht])]; rfl
  rw [H.arm_ge hr.le, H.arm_le (by linarith), fI, gI, cos_sub, sin_sub, sin_sub, cos_sub]
  have hs := H.sin_ne
  field_simp
  rw [sin_sub]
  ring

theorem hasDerivAt_Cb {r : ℝ} (hr : r ∈ Ioo 0 (θ - t₁) \ {t₁}) :
    HasDerivAt (Cb0 θ (threePhaseArm θ t₁)) (-(rho θ t₁ r * cos r)) r ∧
      HasDerivAt (Cb1 θ (threePhaseArm θ t₁)) (-(rho θ t₁ r * sin r)) r := by
  have hne : r ≠ t₁ := hr.2
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨g', hg, he⟩ := H.rhoβ_I h
    have hρ : rho θ t₁ r = 1 / 2 := if_pos h.le
    rw [hρ, ← he]
    exact ⟨hasDerivAt_Cb0 H.sin_ne H.continuous_arm hg, hasDerivAt_Cb1 H.sin_ne H.continuous_arm hg⟩
  · obtain ⟨g', hg, he⟩ := H.rhoβ_mid h hr.1.2
    rw [← he]
    exact ⟨hasDerivAt_Cb0 H.sin_ne H.continuous_arm hg, hasDerivAt_Cb1 H.sin_ne H.continuous_arm hg⟩

/-- `c_β(0)₁ - c_β(t)₁ = ∫₀ᵗ ρ_β cos` on `[0, θ - t₁]`. -/
theorem Cb0_sub {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ θ - t₁) :
    Cb0 θ (threePhaseArm θ t₁) 0 - Cb0 θ (threePhaseArm θ t₁) t =
      ∫ r in (0 : ℝ)..t, rho θ t₁ r * cos r := by
  have h := integral_eq_of_hasDerivAt_off_countable_of_le (Cb0 θ (threePhaseArm θ t₁))
    (fun r => -(rho θ t₁ r * cos r)) h0 (countable_singleton t₁)
    (continuous_Cb0 θ H.continuous_arm).continuousOn
    (fun r hr => (H.hasDerivAt_Cb ⟨⟨hr.1.1, hr.1.2.trans_le ht⟩, hr.2⟩).1)
    ((H.continuous_rho.mul continuous_cos).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- `c_β(0)₂ - c_β(t)₂ = ∫₀ᵗ ρ_β sin` on `[0, θ - t₁]`. -/
theorem Cb1_sub {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ θ - t₁) :
    Cb1 θ (threePhaseArm θ t₁) 0 - Cb1 θ (threePhaseArm θ t₁) t =
      ∫ r in (0 : ℝ)..t, rho θ t₁ r * sin r := by
  have h := integral_eq_of_hasDerivAt_off_countable_of_le (Cb1 θ (threePhaseArm θ t₁))
    (fun r => -(rho θ t₁ r * sin r)) h0 (countable_singleton t₁)
    (continuous_Cb1 θ H.continuous_arm).continuousOn
    (fun r hr => (H.hasDerivAt_Cb ⟨⟨hr.1.1, hr.1.2.trans_le ht⟩, hr.2⟩).2)
    ((H.continuous_rho.mul continuous_sin).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- `c_β` is constant on the last phase. -/
theorem Cb_const {t : ℝ} (ht : θ - t₁ ≤ t) :
    Cb0 θ (threePhaseArm θ t₁) t = Cb0 θ (threePhaseArm θ t₁) (θ - t₁) ∧
      Cb1 θ (threePhaseArm θ t₁) t = Cb1 θ (threePhaseArm θ t₁) (θ - t₁) := by
  have hd : ∀ r ∈ Ioo (θ - t₁) t, HasDerivAt (Cb0 θ (threePhaseArm θ t₁)) 0 r ∧
      HasDerivAt (Cb1 θ (threePhaseArm θ t₁)) 0 r := by
    intro r hr
    obtain ⟨g', hg, he⟩ := H.rhoβ_V hr.1
    have h0 := hasDerivAt_Cb0 H.sin_ne H.continuous_arm hg
    have h1 := hasDerivAt_Cb1 H.sin_ne H.continuous_arm hg
    rw [he, zero_mul, neg_zero] at h0 h1
    exact ⟨h0, h1⟩
  have e0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (continuous_Cb0 θ H.continuous_arm).continuousOn (fun r hr => (hd r hr).1)
    (intervalIntegrable_const (c := (0 : ℝ)))
  have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (continuous_Cb1 θ H.continuous_arm).continuousOn (fun r hr => (hd r hr).2)
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero] at e0 e1
  constructor <;> linarith

theorem Cb0_zero : Cb0 θ (threePhaseArm θ t₁) 0 = tan (θ / 2) - threePhaseArm θ t₁ θ := by
  rw [Cb0, Y0_zero, sub_zero, cos_zero, mul_one]

theorem Cb1_zero : Cb1 θ (threePhaseArm θ t₁) 0 = 1 := by
  rw [Cb1, Y1_zero, sin_zero, mul_zero, sub_zero]

theorem Cb1_self : Cb1 θ (threePhaseArm θ t₁) θ = 0 := by
  rw [Cb1, Y1_self H.continuous_arm, sub_self, threePhaseArm_zero H.t1_pos.le,
    one_div_mul_cancel H.sin_ne, sub_self]

/-- `∫₀^{θ - t₁} ρ_β sin = 1`: the cap reaches the floor (Lemma 13.3.2). -/
theorem integral_rho_sin : ∫ r in (0 : ℝ)..(θ - t₁), rho θ t₁ r * sin r = 1 := by
  have h := H.Cb1_sub (t := θ - t₁) (by linarith [H.t1_lt, H.θ_pos]) le_rfl
  have h' := (H.Cb_const (t := θ) (by linarith [H.t1_pos])).2
  rw [H.Cb1_self] at h'
  rw [H.Cb1_zero, ← h'] at h
  linarith

end Hyp

end AngledSofa.ThreeSofa
