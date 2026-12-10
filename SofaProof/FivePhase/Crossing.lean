import SofaProof.FivePhase.Smooth
import SofaProof.FivePhase.Linearize

/-!
# Step 5 of Section A.2.1: every common zero is an upward crossing

At a common zero of `N` and `T` in the open triangle, the derivative of `N` along the curve
`T = 0` is positive (Lemma A.2.1 together with the projection of Lemma A.2.2).  With the
linearization lemma `crossing_of_hasFDerivAt` this gives `UpwardCrossing θ`.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral Set

/-! ## Monotonicity of the arm on `[ψ, χ]` -/

theorem Fx_of_le {θ φ ψ d x : ℝ} (hx : x ≤ θ - ψ) :
    Fx θ φ ψ d x = midArm θ φ d x / sin θ := by
  rw [Fx, if_pos hx]; rfl

theorem Fx_of_ge {θ φ ψ d x : ℝ} (hx : θ - ψ ≤ x) :
    Fx θ φ ψ d x = (d * Bcoef θ φ ψ x + Ccoef θ φ ψ x) / sin θ := by
  rcases hx.lt_or_eq with hlt | heq
  · rw [Fx, if_neg (not_le.mpr hlt)]
  · rw [← heq, Fx_of_le le_rfl, Bcoef, Ccoef, linODE_self, linODE_self, midArm]
    ring_nf

theorem midArm_nonneg {θ φ d x : ℝ} (hd : 0 ≤ d) (hx : φ ≤ x) : 0 ≤ midArm θ φ d x := by
  rw [midArm]
  have := F0_nonneg (θ := θ) hx
  positivity

/-- The arm `F` is strictly increasing on `[ψ, χ]` (Lemma 8.1.1 for the formal arm). -/
theorem Fx_strictMonoOn {θ φ ψ d : ℝ} (hs : 0 < sin θ) (hc : 0 ≤ cos θ) (hd : 0 ≤ d)
    (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) : StrictMonoOn (Fx θ φ ψ d) (Icc ψ (θ - φ)) := by
  have hk : 0 ≤ cos θ / sin θ := div_nonneg hc hs.le
  -- phase II–III
  have h1 : StrictMonoOn (fun x => midArm θ φ d x / sin θ) (Icc ψ (θ - ψ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_midArm θ φ d |>.div_const _).continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [((hasDerivAt_midArm θ φ d x).div_const (sin θ)).deriv]
    have := mul_nonneg hk (midArm_nonneg (θ := θ) hd (by linarith [hx.1] : φ ≤ x))
    positivity
  -- phase IV
  set G4 : ℝ → ℝ := fun x => d * Bcoef θ φ ψ x + Ccoef θ φ ψ x with hG4
  have hG4' : ∀ x, HasDerivAt G4 (cos θ / sin θ * G4 x +
      (midArm θ φ d (θ - x) / (2 * sin θ) + 1 / 2)) x := by
    intro x
    have hB := hasDerivAt_linODE (cos θ / sin θ)
      (r := fun x => exp (cos θ / sin θ * (θ - x - φ)) / (2 * sin θ))
      (by fun_prop) (θ - ψ) (exp (cos θ / sin θ * (θ - ψ - φ))) x
    have hC := hasDerivAt_linODE (cos θ / sin θ)
      (r := fun x => F0 θ φ (θ - x) / (2 * sin θ) + 1 / 2)
      (by have := continuous_F0 θ φ; fun_prop) (θ - ψ) (F0 θ φ (θ - ψ)) x
    refine ((hB.const_mul d).add hC).congr_deriv ?_
    simp only [hG4, Bcoef, Ccoef, midArm]
    ring
  have h4 : StrictMonoOn (fun x => G4 x / sin θ) (Icc (θ - ψ) (θ - φ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuous_iff_continuousAt.mpr fun x => (hG4' x).continuousAt).div_const _).continuousOn
      fun x hx => ?_
    rw [interior_Icc] at hx
    rw [((hG4' x).div_const (sin θ)).deriv]
    have hB : 0 ≤ Bcoef θ φ ψ x :=
      linODE_nonneg hx.1.le (exp_pos _).le fun y _ => by positivity
    have hC : 0 ≤ Ccoef θ φ ψ x :=
      linODE_nonneg hx.1.le (F0_nonneg (by linarith)) fun y hy => by
        have := F0_nonneg (θ := θ) (φ := φ) (t := θ - y) (by linarith [hy.2, hx.2])
        positivity
    have hG : 0 ≤ G4 x := by simp only [hG4]; positivity
    have := mul_nonneg hk hG
    have := midArm_nonneg (θ := θ) (φ := φ) (x := θ - x) hd (by linarith [hx.2])
    positivity
  intro x hx y hy hxy
  by_cases hyl : y ≤ θ - ψ
  · rw [Fx_of_le hyl, Fx_of_le (hxy.le.trans hyl)]
    exact h1 ⟨hx.1, hxy.le.trans hyl⟩ ⟨hy.1, hyl⟩ hxy
  push Not at hyl
  by_cases hxl : θ - ψ ≤ x
  · rw [Fx_of_ge hxl, Fx_of_ge (hxl.trans hxy.le)]
    exact h4 ⟨hxl, hx.2⟩ ⟨hxl.trans hxy.le, hy.2⟩ hxy
  push Not at hxl
  have e1 : Fx θ φ ψ d x < Fx θ φ ψ d (θ - ψ) := by
    rw [Fx_of_le hxl.le, Fx_of_le le_rfl]
    exact h1 ⟨hx.1, hxl.le⟩ ⟨hψ, le_rfl⟩ hxl
  have e2 : Fx θ φ ψ d (θ - ψ) < Fx θ φ ψ d y := by
    rw [Fx_of_ge le_rfl, Fx_of_ge hyl.le]
    exact h4 ⟨le_rfl, by linarith⟩ ⟨hyl.le, hy.2⟩ hyl
  exact e1.trans e2

/-! ## Signs at a common zero -/

/-- Standing hypotheses: a point of the open triangle. -/
structure Tri (θ φ ψ : ℝ) : Prop where
  θpos : 0 < θ
  θle : θ ≤ π / 2
  φpos : 0 < φ
  φψ : φ < ψ
  ψlt : ψ < θ / 2

namespace Tri

variable {θ φ ψ : ℝ} (h : Tri θ φ ψ)
include h

theorem hθπ : θ < π := by linarith [h.θle, pi_pos]
theorem hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h.θpos h.hθπ
theorem hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [h.θpos, pi_pos], h.θle⟩
theorem hslope : 0 < sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ := by
  have := slope_pos_tri h.θpos h.hθπ (p := (φ, ψ))
    ⟨h.φpos.le, h.φψ.le, h.ψlt.le, by linarith [h.φψ, h.ψlt]⟩
  simpa using this
theorem hB : 0 < Bcoef θ φ ψ (θ - φ) := Bcoef_pos h.hs h.φψ.le
theorem hC : 0 ≤ Ccoef θ φ ψ (θ - φ) := Ccoef_nonneg h.hs h.φψ.le (by linarith [h.ψlt])
theorem hsφ : 0 < sin φ :=
  sin_pos_of_pos_of_lt_pi h.φpos (by linarith [h.φψ, h.ψlt, h.θle, pi_pos])
theorem hsχ : 0 < sin (θ - φ) :=
  sin_pos_of_pos_of_lt_pi (by linarith [h.φψ, h.ψlt, h.θpos]) (by linarith [h.φpos, h.hθπ])
theorem hd : 0 < dOf θ φ ψ := by
  rw [dOf]
  refine div_pos ?_ h.hslope
  have h1 : 0 < cos (θ - φ) :=
    cos_pos_of_mem_Ioo ⟨by linarith [h.φψ, h.ψlt, h.θpos, pi_pos], by linarith [h.φpos, h.θle]⟩
  have h2 := cos_le_one φ
  have h3 := mul_nonneg h.hC h.hsφ.le
  linarith
theorem hb : 0 < dOf θ φ ψ * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ) := by
  have := mul_pos h.hd h.hB
  linarith [h.hC]

end Tri

/-- `c T - s N = -∫ (F - 1) sin (χ - x)`. -/
theorem cT_sub_sN (θ φ ψ : ℝ) :
    cos θ * Tres θ φ ψ - sin θ * Nres θ φ ψ =
      -∫ x in ψ..θ - φ, (Fx θ φ ψ (dOf θ φ ψ) x - 1) * sin (θ - φ - x) := by
  have hF := continuous_Fx θ φ ψ (dOf θ φ ψ)
  rw [Tres, Nres, mul_sub, mul_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  have e : (∫ x in ψ..θ - φ, cos θ * ((Fx θ φ ψ (dOf θ φ ψ) x - 1) * sin (x + φ))) -
      ∫ x in ψ..θ - φ, sin θ * ((Fx θ φ ψ (dOf θ φ ψ) x - 1) * cos (x + φ)) =
      ∫ x in ψ..θ - φ, -((Fx θ φ ψ (dOf θ φ ψ) x - 1) * sin (θ - φ - x)) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have : sin (θ - φ - x) = sin θ * cos (x + φ) - cos θ * sin (x + φ) := by
      rw [← sin_sub]; ring_nf
    simp only [this]
    ring
  linear_combination e

/-- `cos σ T - sin σ N = ∫ (F - 1) sin (x - ψ) - d sin (θ - σ)`. -/
theorem proj_TN (θ φ ψ : ℝ) :
    cos (φ + ψ) * Tres θ φ ψ - sin (φ + ψ) * Nres θ φ ψ =
      (∫ x in ψ..θ - φ, (Fx θ φ ψ (dOf θ φ ψ) x - 1) * sin (x - ψ)) -
        dOf θ φ ψ * sin (θ - (φ + ψ)) := by
  have hF := continuous_Fx θ φ ψ (dOf θ φ ψ)
  rw [Tres, Nres, mul_sub, mul_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have e : (∫ x in ψ..θ - φ, cos (φ + ψ) * ((Fx θ φ ψ (dOf θ φ ψ) x - 1) * sin (x + φ))) -
      ∫ x in ψ..θ - φ, sin (φ + ψ) * ((Fx θ φ ψ (dOf θ φ ψ) x - 1) * cos (x + φ)) =
      ∫ x in ψ..θ - φ, (Fx θ φ ψ (dOf θ φ ψ) x - 1) * sin (x - ψ) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have : sin (x - ψ) = sin (x + φ) * cos (φ + ψ) - cos (x + φ) * sin (φ + ψ) := by
      rw [← sin_sub]; ring_nf
    simp only [this]
    ring
  have e2 : sin (θ - (φ + ψ)) = sin θ * cos (φ + ψ) - cos θ * sin (φ + ψ) := sin_sub _ _
  rw [e2]
  linear_combination e

/-- **Contact signs** (8.3): at a common zero, `F(ψ) < 1`. -/
theorem contact_h {θ φ ψ : ℝ} (h : Tri θ φ ψ) (hT : Tres θ φ ψ = 0) (hN : Nres θ φ ψ = 0) :
    midArm θ φ (dOf θ φ ψ) ψ < sin θ := by
  have hW := cT_sub_sN θ φ ψ
  rw [hT, hN, mul_zero, mul_zero, sub_zero, zero_eq_neg] at hW
  have hmono := Fx_strictMonoOn h.hs h.hc h.hd.le h.φψ.le (by linarith [h.ψlt])
  by_contra hcon
  push Not at hcon
  have hFψ : 1 ≤ Fx θ φ ψ (dOf θ φ ψ) ψ := by
    rw [Fx_of_le (by linarith [h.ψlt]), le_div_iff₀ h.hs]; linarith
  have hpos : 0 < ∫ x in ψ..θ - φ, (Fx θ φ ψ (dOf θ φ ψ) x - 1) * sin (θ - φ - x) := by
    refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable
      (by have := continuous_Fx θ φ ψ (dOf θ φ ψ); fun_prop) _ _) (fun x hx => ?_)
      (by linarith [h.φψ, h.ψlt])
    have h1 : Fx θ φ ψ (dOf θ φ ψ) ψ < Fx θ φ ψ (dOf θ φ ψ) x :=
      hmono ⟨le_rfl, by linarith [h.φψ, h.ψlt]⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have h2 : 0 < sin (θ - φ - x) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, h.hθπ, h.φpos, h.φψ])
    have : 0 < Fx θ φ ψ (dOf θ φ ψ) x - 1 := by linarith
    positivity
  linarith

/-- **Projection of the matching vector** (Lemma A.2.2): at a common zero,
`d sin σ < b sin L` with `L = θ - σ`. -/
theorem projection {θ φ ψ : ℝ} (h : Tri θ φ ψ) (hT : Tres θ φ ψ = 0) (hN : Nres θ φ ψ = 0) :
    dOf θ φ ψ * sin (φ + ψ) <
      (dOf θ φ ψ * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) * sin (θ - (φ + ψ)) := by
  have hP := proj_TN θ φ ψ
  rw [hT, hN, mul_zero, mul_zero, sub_zero] at hP
  have hmono := Fx_strictMonoOn h.hs h.hc h.hd.le h.φψ.le (by linarith [h.ψlt])
  have hd0 := h.hd
  have hs0 := h.hs.ne'
  set d := dOf θ φ ψ
  set b := d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ) with hb_def
  set L := θ - (φ + ψ) with hL
  have hFχ : Fx θ φ ψ d (θ - φ) = b / sin θ := by
    rw [Fx_of_ge (by linarith [h.φψ])]
  set v := b / sin θ with hv
  have hF := continuous_Fx θ φ ψ d
  -- `∫ (F - 1) sin (x - ψ) < (v - 1) (1 - cos L)`
  have hlt : 0 < ∫ x in ψ..θ - φ, (v - Fx θ φ ψ d x) * sin (x - ψ) := by
    refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun x hx => ?_) (by linarith [h.φψ, h.ψlt])
    have h1 : Fx θ φ ψ d x < Fx θ φ ψ d (θ - φ) :=
      hmono ⟨hx.1.le, hx.2.le⟩ ⟨by linarith [h.φψ, h.ψlt], le_rfl⟩ hx.2
    have h2 : 0 < sin (x - ψ) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, h.hθπ, h.φpos, h.φψ])
    have : 0 < v - Fx θ φ ψ d x := by rw [← hFχ]; linarith
    positivity
  have hsplit : (∫ x in ψ..θ - φ, (v - Fx θ φ ψ d x) * sin (x - ψ)) =
      (∫ x in ψ..θ - φ, (v - 1) * sin (x - ψ)) -
        ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x - ψ) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; ring
  have hconst : (∫ x in ψ..θ - φ, (v - 1) * sin (x - ψ)) = (v - 1) * (1 - cos L) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun x => sin x), integral_sin, sub_self, cos_zero]
    rw [hL]; ring_nf
  rw [hsplit, hconst] at hlt
  -- `d sin L < (v - 1)(1 - cos L)`
  have hL0 : 0 < L := by rw [hL]; linarith [h.φψ, h.ψlt]
  have hLπ : L < π / 2 := by rw [hL]; linarith [h.φpos, h.θle, h.φψ]
  have hsL : 0 < sin L := sin_pos_of_pos_of_lt_pi hL0 (by linarith [pi_pos])
  have hcL : 0 < cos L := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hLπ⟩
  have hsq : sin L ^ 2 = (1 - cos L) * (1 + cos L) := by nlinarith [sin_sq_add_cos_sq L]
  have hlt' : d * sin L < (v - 1) * (1 - cos L) := by linarith
  have h1 : d * sin L * (1 + cos L) < (v - 1) * sin L ^ 2 := by
    rw [hsq]; nlinarith
  have h2 : d * (1 + cos L) < (v - 1) * sin L := by nlinarith
  have h3 : d * sin θ * (1 + cos L) < (b - sin θ) * sin L := by
    have := mul_lt_mul_of_pos_right h2 h.hs
    have e : (v - 1) * sin L * sin θ = (b - sin θ) * sin L := by
      rw [hv]; field_simp
    nlinarith
  have hσ : sin (φ + ψ) = sin θ * cos L - cos θ * sin L := by
    rw [hL, ← sin_sub]; ring_nf
  have h4 : d * sin (φ + ψ) ≤ d * sin θ * (1 + cos L) := by
    rw [hσ]
    have := mul_nonneg h.hc hsL.le
    have := h.hs
    nlinarith
  have := mul_pos h.hs hsL
  linarith

/-! ## Trigonometric and exponential inequalities -/

/-- Strict form of `exp_mul_S1_le` (`𝒱_T < 0` in Step 2 of Section A.2.1). -/
theorem exp_mul_S1_lt {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ : 0 < φ) (hφψ : φ ≤ ψ)
    (hψ : 2 * ψ ≤ θ) :
    exp (cos θ / sin θ * (ψ - φ)) * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) < sin θ / 2 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  set k := cos θ / sin θ
  set h : ℝ → ℝ := fun t => exp (k * (t - φ)) * (sin (θ - φ - t) - sin (θ + φ - t) / 2) with hh
  have hd : ∀ t, HasDerivAt h (exp (k * (t - φ)) / sin θ * (-sin (t + φ) + sin (t - φ) / 2)) t := by
    intro t
    have l1 : HasDerivAt (fun t => θ - φ - t) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (θ - φ)
    have l2 : HasDerivAt (fun t => θ + φ - t) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (θ + φ)
    have hE : HasDerivAt (fun t => exp (k * (t - φ))) (exp (k * (t - φ)) * (k * 1)) t :=
      (((hasDerivAt_id' t).sub_const φ).const_mul k).exp
    refine (hE.mul (l1.sin.sub (l2.sin.div_const 2))).congr_deriv ?_
    have e1 : sin (t + φ) = sin θ * cos (θ - φ - t) - cos θ * sin (θ - φ - t) := by
      rw [← sin_sub]; ring_nf
    have e2 : sin (t - φ) = sin θ * cos (θ + φ - t) - cos θ * sin (θ + φ - t) := by
      rw [← sin_sub]; ring_nf
    simp only [Pi.sub_apply, k]
    rw [e1, e2]
    field_simp
    ring
  have hanti : AntitoneOn h (Icc φ ψ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc φ ψ)
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    have hcos : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
    have hsinφ : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.le (by linarith [pi_pos])
    have hsin : 0 ≤ sin (t - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
      (by linarith [ht.2, pi_pos])
    have e : sin (t + φ) - sin (t - φ) = 2 * cos t * sin φ := by
      rw [sin_add, sin_sub]; ring
    have : 0 ≤ sin (t + φ) - sin (t - φ) / 2 := by nlinarith
    have : 0 < exp (k * (t - φ)) / sin θ := div_pos (exp_pos _) hs
    nlinarith
  have h1 := hanti ⟨le_rfl, hφψ⟩ ⟨hφψ, le_rfl⟩ hφψ
  simp only [hh, sub_self, mul_zero, exp_zero, one_mul] at h1
  have h2 : sin (θ - φ - φ) < sin θ :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hθ (by linarith)
  have h3 : θ + φ - φ = θ := by ring
  rw [h3] at h1
  linarith

/-- `t ↦ e^{-k t} sin t` is increasing on `[0, θ]`. -/
theorem monotoneOn_exp_sin {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) :
    MonotoneOn (fun t => exp (-(cos θ / sin θ * t)) * sin t) (Icc 0 θ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hθ
  have hd : ∀ t, HasDerivAt (fun t => exp (-(cos θ / sin θ * t)) * sin t)
      (exp (-(cos θ / sin θ * t)) * sin (θ - t) / sin θ) t := by
    intro t
    have h1 : HasDerivAt (fun t => exp (-(cos θ / sin θ * t)))
        (exp (-(cos θ / sin θ * t)) * -(cos θ / sin θ * 1)) t :=
      ((hasDerivAt_id' t).const_mul _).neg.exp
    refine (h1.mul (hasDerivAt_sin t)).congr_deriv ?_
    rw [sin_sub]
    field_simp
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hd t).deriv]
  have := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2] : 0 ≤ θ - t) (by linarith [ht.1])
  positivity

/-- `e^{k (b - a)} sin a ≤ sin b` for `0 ≤ a ≤ b ≤ θ`. -/
theorem exp_mul_sin_le {θ a b : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ θ) : exp (cos θ / sin θ * (b - a)) * sin a ≤ sin b := by
  have h := monotoneOn_exp_sin hθ₀ hθ ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  simp only at h
  have e : exp (cos θ / sin θ * (b - a)) = exp (cos θ / sin θ * b) * exp (-(cos θ / sin θ * a)) := by
    rw [← exp_add]; ring_nf
  have e2 : exp (cos θ / sin θ * b) * exp (-(cos θ / sin θ * b)) = 1 := by
    rw [← exp_add]; simp
  rw [e, mul_assoc]
  calc exp (cos θ / sin θ * b) * (exp (-(cos θ / sin θ * a)) * sin a)
      ≤ exp (cos θ / sin θ * b) * (exp (-(cos θ / sin θ * b)) * sin b) := by gcongr
    _ = sin b := by rw [← mul_assoc, e2, one_mul]

/-- `𝒱_D < 0`: `s B > e^{kℓ} (sin (2θ - σ) + ½ sin ℓ)`. -/
theorem VD_neg {θ φ ψ : ℝ} (h : Tri θ φ ψ) :
    exp (cos θ / sin θ * (ψ - φ)) * (sin (θ + (θ - φ - ψ)) + sin (ψ - φ) / 2) <
      sin θ * Bcoef θ φ ψ (θ - φ) := by
  have hs := h.hs
  have hc := h.hc
  set k := cos θ / sin θ with hk
  have hk0 : 0 ≤ k := div_nonneg hc hs.le
  set e := exp (k * (ψ - φ))
  set ℓ := ψ - φ with hℓ
  set L := θ - φ - ψ with hL
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith [h.φψ]
  have hL0 : 0 ≤ L := by rw [hL]; linarith [h.φψ, h.ψlt]
  rw [Bcoef, linODE_def]
  have e1 : exp (k * (θ - φ - (θ - ψ))) * exp (k * (θ - ψ - φ)) = e * exp (k * L) := by
    simp only [e, hL]; ring_nf
  -- the integral part
  set f : ℝ → ℝ := fun x => exp (k * (θ - φ - x)) * (exp (k * (θ - x - φ)) / (2 * sin θ))
  set g : ℝ → ℝ := fun x => e * (1 + k * (2 * (θ - φ - x) - ℓ)) / (2 * sin θ)
  have hfg : ∀ x ∈ Icc (θ - ψ) (θ - φ), g x ≤ f x := by
    intro x _
    simp only [f, g]
    have : exp (k * (θ - φ - x)) * exp (k * (θ - x - φ)) =
        e * exp (k * (2 * (θ - φ - x) - ℓ)) := by
      simp only [e, hℓ]; rw [← exp_add, ← exp_add]; ring_nf
    rw [← mul_div_assoc, this]
    gcongr
    linarith [add_one_le_exp (k * (2 * (θ - φ - x) - ℓ))]
  have hint : ∫ x in θ - ψ..θ - φ, g x = e * ℓ / (2 * sin θ) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => e / (2 * sin θ) * (x + k * (2 * (θ - φ) * x - x ^ 2 - ℓ * x)))
      (f' := g) (a := θ - ψ) (b := θ - φ) (fun x _ => by
        have := ((hasDerivAt_id' x).add ((((hasDerivAt_id' x).const_mul (2 * (θ - φ))).sub
          ((hasDerivAt_pow 2 x))).sub ((hasDerivAt_id' x).const_mul ℓ) |>.const_mul k)).const_mul
          (e / (2 * sin θ))
        refine this.congr_deriv ?_
        simp only [g]; field_simp; ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [this, hℓ]
    field_simp
    ring
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith [h.φψ] : θ - ψ ≤ θ - φ)
    (Continuous.intervalIntegrable (by fun_prop : Continuous g) _ _)
    (Continuous.intervalIntegrable (by fun_prop : Continuous f) _ _) hfg
  rw [hint] at hmono
  -- the initial part: `s e^{kL} ≥ sin (θ + L)`
  have hexp : sin (θ + L) ≤ sin θ * exp (k * L) := by
    have h1 := add_one_le_exp (k * L)
    have h2 : sin (θ + L) = sin θ * cos L + cos θ * sin L := sin_add _ _
    have h3 := cos_le_one L
    have h4 := sin_le hL0
    have h5 : sin θ * (k * L) = cos θ * L := by rw [hk]; field_simp
    have := mul_le_mul_of_nonneg_left h1 hs.le
    nlinarith [mul_le_mul_of_nonneg_left h4 hc, mul_le_mul_of_nonneg_left h3 hs.le]
  have hsinℓ : sin ℓ < ℓ := sin_lt hℓ0
  have he : 0 < e := exp_pos _
  have hfinal : sin θ * (∫ x in θ - ψ..θ - φ, f x) ≥ e * ℓ / 2 := by
    have := mul_le_mul_of_nonneg_left hmono hs.le
    have e3 : sin θ * (e * ℓ / (2 * sin θ)) = e * ℓ / 2 := by field_simp
    linarith
  rw [e1]
  have : e * sin (θ + L) ≤ e * (sin θ * exp (k * L)) := mul_le_mul_of_nonneg_left hexp he.le
  have : e * sin ℓ < e * ℓ := mul_lt_mul_of_pos_left hsinℓ he
  simp only [f] at hfinal
  nlinarith

/-! ## The direction of crossing (Lemma A.2.1) -/

/-- The algebra of Lemma A.2.1: with `T_φ = -b + T_d M / p`, `T_ψ = h (B_T - T_d n / p)`,
`N_φ = -(d + b c) / s + N_d M / p`, `N_ψ = h (B_N - N_d n / p)`, the derivative
`(N_ψ T_φ - N_φ T_ψ) / T_φ` of `N` along `T = 0` is positive. -/
theorem crossing_algebra {s c b d h BT BN Td Nd M p n sσ sL : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hd : 0 < d) (hh : 0 < h) (hp : 0 < p) (hM : 0 < M) (hTd : Td < 0)
    (hVD : c * Td - s * Nd < 0) (hBT : 0 < BT) (hsσ : 0 < sσ)
    (hBD : (c * BT - s * BN) * sσ + BT * sL ≤ 0) (hproj : d * sσ < b * sL)
    (hκ : 0 < M * BT - b * n) :
    (-b + Td * M / p) ≠ 0 ∧
    0 < ((h * (BN - Nd * n / p)) * (-b + Td * M / p) -
        (-(d + b * c) / s + Nd * M / p) * (h * (BT - Td * n / p))) / (-b + Td * M / p) := by
  have ha1 : -b + Td * M / p < 0 := by
    have : Td * M / p < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hTd hM) hp
    linarith
  refine ⟨ha1.ne, ?_⟩
  have hden : 0 < b * p - M * Td := by nlinarith
  set κ' := h * (M * BT - b * n) / (b * p - M * Td) with hκ'
  have hκpos : 0 < κ' := div_pos (mul_pos hh hκ) hden
  have key : ((h * (BN - Nd * n / p)) * (-b + Td * M / p) -
        (-(d + b * c) / s + Nd * M / p) * (h * (BT - Td * n / p))) / (-b + Td * M / p) =
      -(h * ((c * BT - s * BN) + d / b * BT) + κ' * ((c * Td - s * Nd) + d / b * Td)) / s := by
    have hD := hden.ne'
    have hs' := hs.ne'
    have hb' := hb.ne'
    have hp' := hp.ne'
    have ha : -b + Td * M / p = -(b * p - M * Td) / p := by field_simp; ring
    have hk : (-b + Td * M / p) * κ' = -(h * (M * BT - b * n)) / p := by
      rw [ha, hκ']; field_simp
    rw [div_eq_iff ha1.ne]
    have : -(h * ((c * BT - s * BN) + d / b * BT) + κ' * ((c * Td - s * Nd) + d / b * Td)) / s *
        (-b + Td * M / p) = -(h * ((c * BT - s * BN) + d / b * BT) * (-b + Td * M / p) +
          (-b + Td * M / p) * κ' * ((c * Td - s * Nd) + d / b * Td)) / s := by ring
    rw [this, hk]
    field_simp
    ring
  rw [key]
  have h1 : (c * BT - s * BN) + d / b * BT < 0 := by
    have e1 : (c * BT - s * BN) ≤ -(BT * sL) / sσ := by
      rw [le_div_iff₀ hsσ]; linarith
    have e2 : d / b * BT < BT * sL / sσ := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hb hsσ]; nlinarith
    have : -(BT * sL) / sσ = -(BT * sL / sσ) := by ring
    linarith
  have h2 : (c * Td - s * Nd) + d / b * Td < 0 := by
    have : d / b * Td < 0 := mul_neg_of_pos_of_neg (div_pos hd hb) hTd
    linarith
  have := mul_neg_of_pos_of_neg hh h1
  have := mul_neg_of_pos_of_neg hκpos h2
  exact div_pos (by linarith) hs

/-- `(c B_T - s B_N) sin σ + B_T sin L = s (e sin σ - sin 2ψ) / 2`. -/
theorem BD_identity (θ φ ψ e : ℝ) :
    (cos θ * (sin (φ + ψ) - sin (ψ - φ) / 2) - sin θ * (cos (φ + ψ) + (cos (ψ - φ) - e) / 2)) *
        sin (φ + ψ) + (sin (φ + ψ) - sin (ψ - φ) / 2) * sin (θ - (φ + ψ)) =
      sin θ * (e * sin (φ + ψ) - sin (2 * ψ)) / 2 := by
  have e1 : sin (2 * ψ) = sin ((ψ - φ) + (φ + ψ)) := by ring_nf
  have key : ∀ A l : ℝ, (cos θ * (sin A - sin l / 2) - sin θ * (cos A + (cos l - e) / 2)) *
      sin A + (sin A - sin l / 2) * sin (θ - A) = sin θ * (e * sin A - sin (l + A)) / 2 := by
    intro A l
    rw [sin_add, sin_sub]
    ring
  rw [e1, key]

/-! ## Step 5 -/

/-- `sin χ sin σ = s sin ψ + sin φ sin L`. -/
theorem sin_mul_sin_identity (θ φ ψ : ℝ) :
    sin (θ - φ) * sin (φ + ψ) = sin θ * sin ψ + sin φ * sin (θ - φ - ψ) := by
  have e : θ - φ - ψ = (θ - φ) - ψ := rfl
  rw [e, sin_sub (θ - φ), sin_sub θ, cos_sub θ, sin_add]
  linear_combination (sin θ * sin ψ) * sin_sq_add_cos_sq φ

/-! ### The quantities of Lemma A.2.1 at a point -/

/-- The slope `m` of the continuity equation (P) (`P_κ` up to a positive factor). -/
def slopeP (θ φ ψ : ℝ) : ℝ := sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ
/-- `b = s v = f(χ) - τ`. -/
def bOf (θ φ ψ : ℝ) : ℝ := dOf θ φ ψ * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)
/-- `∂_d T` (`𝒱_T`). -/
def TdOf (θ φ ψ : ℝ) : ℝ :=
  exp (cos θ / sin θ * (ψ - φ)) * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) - sin θ / 2
/-- `∂_d N` (`𝒱_N`). -/
def NdOf (θ φ ψ : ℝ) : ℝ :=
  Bcoef θ φ ψ (θ - φ) - exp (cos θ / sin θ * (ψ - φ)) * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2) -
    cos θ / 2
/-- `B_T`. -/
def BTf (φ ψ : ℝ) : ℝ := sin (φ + ψ) - sin (ψ - φ) / 2
/-- `B_N`. -/
def BNf (θ φ ψ : ℝ) : ℝ := cos (φ + ψ) + (cos (ψ - φ) - exp (cos θ / sin θ * (ψ - φ))) / 2
/-- `m / s` with `m = v sin χ + ½ u sin φ` of Lemma A.2.1. -/
def Mf (θ φ ψ : ℝ) : ℝ := (dOf θ φ ψ * sin φ / 2 + bOf θ φ ψ * sin (θ - φ)) / sin θ
/-- `n = ½ e^{kℓ} sin φ`. -/
def nf (θ φ ψ : ℝ) : ℝ := exp (cos θ / sin θ * (ψ - φ)) * sin φ / 2
/-- `h = 1 - F(ψ)`. -/
def hf (θ φ ψ : ℝ) : ℝ := 1 - midArm θ φ (dOf θ φ ψ) ψ / sin θ

theorem hasDerivAt_Tres_phi {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hm : slopeP θ φ ψ ≠ 0) (hφψ : φ < ψ)
    (hψ : ψ ≤ θ - ψ) :
    HasDerivAt (fun φ => Tres θ φ ψ)
      (Mf θ φ ψ / slopeP θ φ ψ * TdOf θ φ ψ + (NC θ φ ψ (dOf θ φ ψ) - bOf θ φ ψ)) φ := by
  have h2 := (hasDerivAt_TC (ψ := ψ) (hasDerivAt_dOf hs hm)).congr_of_eventuallyEq
    (f₁ := fun φ => Tres θ φ ψ) (by
      filter_upwards [Iio_mem_nhds hφψ] with x hx; exact Tres_eq_TC hs (le_of_lt hx) hψ)
  refine h2.congr_deriv ?_
  have hbr := TC_phi_bracket (θ := θ) (φ := φ) (ψ := ψ) (A := dOf θ φ ψ) hs
  rw [Mf, TdOf, bOf, ← hbr]
  unfold slopeP at hm ⊢
  field_simp
  ring

theorem hasDerivAt_Nres_phi {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hm : slopeP θ φ ψ ≠ 0) (hφψ : φ < ψ)
    (hψ : ψ ≤ θ - ψ) :
    HasDerivAt (fun φ => Nres θ φ ψ)
      (Mf θ φ ψ / slopeP θ φ ψ * NdOf θ φ ψ - TC θ φ ψ (dOf θ φ ψ) -
        (dOf θ φ ψ + bOf θ φ ψ * cos θ) / sin θ) φ := by
  have h2 := (hasDerivAt_NC_phi (ψ := ψ) hs (hasDerivAt_dOf hs hm)).congr_of_eventuallyEq
    (f₁ := fun φ => Nres θ φ ψ) (by
      filter_upwards [Iio_mem_nhds hφψ] with x hx; exact Nres_eq_NC hs (le_of_lt hx) hψ)
  refine h2.congr_deriv ?_
  rw [Mf, NdOf, bOf]
  unfold slopeP at hm ⊢
  field_simp

theorem hasDerivAt_Tres_psi {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hm : slopeP θ φ ψ ≠ 0) (hφψ : φ < ψ)
    (hψ : ψ < θ - ψ) :
    HasDerivAt (fun ψ => Tres θ φ ψ)
      (-(hf θ φ ψ * nf θ φ ψ / slopeP θ φ ψ) * TdOf θ φ ψ + hf θ φ ψ * BTf φ ψ) ψ := by
  have h2 := (hasDerivAt_TC_psi (φ := φ) hs (hasDerivAt_dOf_psi hs hm)).congr_of_eventuallyEq
    (f₁ := fun ψ => Tres θ φ ψ) (by
      have o2 : IsOpen {ψ : ℝ | ψ < θ - ψ} :=
        isOpen_lt continuous_id (continuous_const.sub continuous_id)
      filter_upwards [Ioi_mem_nhds hφψ, o2.mem_nhds (show ψ ∈ {ψ : ℝ | ψ < θ - ψ} from hψ)]
        with x h1 h2
      exact Tres_eq_TC hs (le_of_lt h1) (le_of_lt h2))
  refine h2.congr_deriv ?_
  rw [hf, nf, TdOf, BTf]
  unfold slopeP at hm ⊢
  field_simp
  ring

theorem hasDerivAt_Nres_psi {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hm : slopeP θ φ ψ ≠ 0) (hφψ : φ < ψ)
    (hψ : ψ < θ - ψ) :
    HasDerivAt (fun ψ => Nres θ φ ψ)
      (-(hf θ φ ψ * nf θ φ ψ / slopeP θ φ ψ) * NdOf θ φ ψ + hf θ φ ψ * BNf θ φ ψ) ψ := by
  have h2 := (hasDerivAt_NC_psi (φ := φ) hs (hasDerivAt_dOf_psi hs hm)).congr_of_eventuallyEq
    (f₁ := fun ψ => Nres θ φ ψ) (by
      have o2 : IsOpen {ψ : ℝ | ψ < θ - ψ} :=
        isOpen_lt continuous_id (continuous_const.sub continuous_id)
      filter_upwards [Ioi_mem_nhds hφψ, o2.mem_nhds (show ψ ∈ {ψ : ℝ | ψ < θ - ψ} from hψ)]
        with x h1 h2
      exact Nres_eq_NC hs (le_of_lt h1) (le_of_lt h2))
  refine h2.congr_deriv ?_
  rw [hf, nf, NdOf, BNf]
  unfold slopeP at hm ⊢
  field_simp
  ring

/-! ### Signs at a common zero (Steps 1, 2 and 5 of Section A.2.1) -/

theorem crossing_signs {θ φ ψ : ℝ} (h : Tri θ φ ψ) (hT : Tres θ φ ψ = 0) (hN : Nres θ φ ψ = 0) :
    0 < hf θ φ ψ ∧ 0 < Mf θ φ ψ ∧ TdOf θ φ ψ < 0 ∧
    cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ < 0 ∧ 0 < BTf φ ψ ∧ 0 < sin (φ + ψ) ∧
    (cos θ * BTf φ ψ - sin θ * BNf θ φ ψ) * sin (φ + ψ) + BTf φ ψ * sin (θ - (φ + ψ)) ≤ 0 ∧
    dOf θ φ ψ * sin (φ + ψ) < bOf θ φ ψ * sin (θ - (φ + ψ)) ∧
    0 < Mf θ φ ψ * BTf φ ψ - bOf θ φ ψ * nf θ φ ψ := by
  have hs := h.hs
  have hcontact := contact_h h hT hN
  have hd0 := h.hd
  have hb0 : 0 < bOf θ φ ψ := h.hb
  have hsφ := h.hsφ
  have hsχ := h.hsχ
  have hθπ := h.hθπ
  have hφ0 := h.φpos
  have hφψ := h.φψ
  have hψ := h.ψlt
  have hσ0 : 0 < sin (φ + ψ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hBTσ : sin (φ + ψ) / 2 < BTf φ ψ := by
    have e : sin (φ + ψ) - sin (ψ - φ) = 2 * cos ψ * sin φ := by
      rw [sin_add, sin_sub]; ring
    have hcψ : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [h.θle]⟩
    have := mul_pos (mul_pos two_pos hcψ) hsφ
    rw [BTf]; linarith
  refine ⟨?_, ?_, ?_, ?_, by linarith, hσ0, ?_, projection h hT hN, ?_⟩
  · rw [hf]; have : midArm θ φ (dOf θ φ ψ) ψ / sin θ < 1 := by rw [div_lt_one hs]; exact hcontact
    linarith
  · rw [Mf]; have := mul_pos hd0 hsφ; have := mul_pos hb0 hsχ; positivity
  · rw [TdOf]; linarith [exp_mul_S1_lt h.θpos h.θle hφ0 hφψ.le (by linarith)]
  · have i1 : sin (θ + (θ - φ - ψ)) = sin θ * cos (θ - φ - ψ) + cos θ * sin (θ - φ - ψ) :=
      sin_add _ _
    have i2 : sin (ψ - φ) = sin θ * cos (θ + φ - ψ) - cos θ * sin (θ + φ - ψ) := by
      rw [← sin_sub]; ring_nf
    have : cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ =
        exp (cos θ / sin θ * (ψ - φ)) * (sin (θ + (θ - φ - ψ)) + sin (ψ - φ) / 2) -
          sin θ * Bcoef θ φ ψ (θ - φ) := by
      rw [TdOf, NdOf, i1, i2]; ring
    rw [this]; linarith [VD_neg h]
  · have hs2ψ : exp (cos θ / sin θ * (ψ - φ)) * sin (φ + ψ) ≤ sin (2 * ψ) := by
      have := exp_mul_sin_le h.θpos hθπ (by linarith : 0 ≤ φ + ψ)
        (by linarith : φ + ψ ≤ 2 * ψ) (by linarith : 2 * ψ ≤ θ)
      have e2 : 2 * ψ - (φ + ψ) = ψ - φ := by ring
      rwa [e2] at this
    rw [BTf, BNf, BD_identity θ φ ψ]
    have := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hs2ψ) hs.le
    linarith
  · have hL : 0 < sin (θ - φ - ψ) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have hid := sin_mul_sin_identity θ φ ψ
    have hsψ := exp_mul_sin_le h.θpos hθπ hφ0.le hφψ.le (by linarith)
    have h1 : sin θ * (exp (cos θ / sin θ * (ψ - φ)) * sin φ) < sin (θ - φ) * sin (φ + ψ) := by
      linarith only [mul_le_mul_of_nonneg_left hsψ hs.le, mul_pos hsφ hL, hid]
    have h2 : bOf θ φ ψ * sin (θ - φ) / sin θ * BTf φ ψ ≤ Mf θ φ ψ * BTf φ ψ := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hBTσ, hσ0])
      rw [Mf]
      exact div_le_div_of_nonneg_right (by linarith only [mul_pos hd0 hsφ]) hs.le
    have h3 : bOf θ φ ψ * sin (θ - φ) / sin θ * (sin (φ + ψ) / 2) <
        bOf θ φ ψ * sin (θ - φ) / sin θ * BTf φ ψ :=
      mul_lt_mul_of_pos_left hBTσ (div_pos (mul_pos hb0 hsχ) hs)
    have h4 : bOf θ φ ψ * nf θ φ ψ < bOf θ φ ψ * sin (θ - φ) / sin θ * (sin (φ + ψ) / 2) := by
      have h5 : exp (cos θ / sin θ * (ψ - φ)) * sin φ < sin (θ - φ) * sin (φ + ψ) / sin θ := by
        rw [lt_div_iff₀ hs]; linarith only [h1]
      have h6 := mul_lt_mul_of_pos_left h5 hb0
      have e3 : bOf θ φ ψ * sin (θ - φ) / sin θ * (sin (φ + ψ) / 2) =
          bOf θ φ ψ * (sin (θ - φ) * sin (φ + ψ) / sin θ) / 2 := by ring
      have e4 : bOf θ φ ψ * nf θ φ ψ =
          bOf θ φ ψ * (exp (cos θ / sin θ * (ψ - φ)) * sin φ) / 2 := by rw [nf]; ring
      rw [e3, e4]; linarith only [h6]
    linarith only [h2, h3, h4]

/-- **Step 5 of Section A.2.1**: every common zero of `N` and `T` in the open triangle is an
upward crossing of `N` along `T = 0` (Lemmas A.2.1 and A.2.2). -/
theorem upwardCrossing {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) : UpwardCrossing θ := by
  intro φ₀ ψ₀ hφ₀ hφψ hψ hT0 hN0
  have h : Tri θ φ₀ ψ₀ := ⟨hθ₀, hθ, hφ₀, hφψ, hψ⟩
  have hs0 := h.hs.ne'
  have hm : 0 < slopeP θ φ₀ ψ₀ := h.hslope
  have hψψ : ψ₀ < θ - ψ₀ := by linarith
  have hTC0 : TC θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = 0 := by
    rw [← Tres_eq_TC hs0 hφψ.le hψψ.le]; exact hT0
  have hNC0 : NC θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = 0 := by
    rw [← Nres_eq_NC hs0 hφψ.le hψψ.le]; exact hN0
  obtain ⟨hhpos, hMpos, hTdneg, hVD, hBT, hσ0, hBD, hproj, hκ⟩ := crossing_signs h hT0 hN0
  obtain ⟨ha1, hJ⟩ := crossing_algebra h.hs (h.hb : 0 < bOf θ φ₀ ψ₀) h.hd hhpos hm hMpos hTdneg hVD hBT hσ0 hBD
    hproj hκ
  -- differentiability on the plane
  have hU : ∀ᶠ q : ℝ × ℝ in nhds (φ₀, ψ₀), q.1 < q.2 ∧ q.2 < θ - q.2 := by
    have o1 : IsOpen {q : ℝ × ℝ | q.1 < q.2} := isOpen_lt continuous_fst continuous_snd
    have o2 : IsOpen {q : ℝ × ℝ | q.2 < θ - q.2} :=
      isOpen_lt continuous_snd (continuous_const.sub continuous_snd)
    filter_upwards [o1.mem_nhds (show ((φ₀, ψ₀) : ℝ × ℝ) ∈ {q : ℝ × ℝ | q.1 < q.2} from hφψ),
      o2.mem_nhds (show ((φ₀, ψ₀) : ℝ × ℝ) ∈ {q : ℝ × ℝ | q.2 < θ - q.2} from hψψ)] with q h1 h2
    exact ⟨h1, h2⟩
  have hTeq : (fun q : ℝ × ℝ => Tres θ q.1 q.2) =ᶠ[nhds (φ₀, ψ₀)]
      fun q => TC θ q.1 q.2 (dOf θ q.1 q.2) := by
    filter_upwards [hU] with q hq
    exact Tres_eq_TC hs0 hq.1.le hq.2.le
  have hNeq : (fun q : ℝ × ℝ => Nres θ q.1 q.2) =ᶠ[nhds (φ₀, ψ₀)]
      fun q => NC θ q.1 q.2 (dOf θ q.1 q.2) := by
    filter_upwards [hU] with q hq
    exact Nres_eq_NC hs0 hq.1.le hq.2.le
  have hTF := ((differentiableAt_TC (p₀ := (φ₀, ψ₀)) hm.ne').congr_of_eventuallyEq
    hTeq).hasFDerivAt
  have hNF := ((differentiableAt_NC (p₀ := (φ₀, ψ₀)) hm.ne').congr_of_eventuallyEq
    hNeq).hasFDerivAt
  have hφline : HasDerivAt (fun φ : ℝ => (φ, ψ₀)) ((1 : ℝ), (0 : ℝ)) φ₀ :=
    (hasDerivAt_id φ₀).prodMk (hasDerivAt_const φ₀ ψ₀)
  have hψline : HasDerivAt (fun ψ : ℝ => (φ₀, ψ)) ((0 : ℝ), (1 : ℝ)) ψ₀ :=
    (hasDerivAt_const ψ₀ φ₀).prodMk (hasDerivAt_id ψ₀)
  have cTφ : HasDerivAt (fun φ => Tres θ φ ψ₀)
      (fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (1, 0)) φ₀ :=
    by have := hTF.comp_hasDerivAt φ₀ hφline; exact this
  have cNφ : HasDerivAt (fun φ => Nres θ φ ψ₀)
      (fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (1, 0)) φ₀ :=
    by have := hNF.comp_hasDerivAt φ₀ hφline; exact this
  have cTψ : HasDerivAt (fun ψ => Tres θ φ₀ ψ)
      (fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (0, 1)) ψ₀ :=
    by have := hTF.comp_hasDerivAt ψ₀ hψline; exact this
  have cNψ : HasDerivAt (fun ψ => Nres θ φ₀ ψ)
      (fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (0, 1)) ψ₀ :=
    by have := hNF.comp_hasDerivAt ψ₀ hψline; exact this
  have pTφ := cTφ.unique (hasDerivAt_Tres_phi hs0 hm.ne' hφψ hψψ.le)
  have pNφ := cNφ.unique (hasDerivAt_Nres_phi hs0 hm.ne' hφψ hψψ.le)
  have pTψ := cTψ.unique (hasDerivAt_Tres_psi hs0 hm.ne' hφψ hψψ)
  have pNψ := cNψ.unique (hasDerivAt_Nres_psi hs0 hm.ne' hφψ hψψ)
  rw [hNC0] at pTφ
  rw [hTC0] at pNφ
  have hTφ : fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (1, 0) =
      -bOf θ φ₀ ψ₀ + TdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ := by rw [pTφ]; ring
  have hNφ : fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (1, 0) =
      -(dOf θ φ₀ ψ₀ + bOf θ φ₀ ψ₀ * cos θ) / sin θ + NdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ := by
    rw [pNφ]; ring
  have hTψ : fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (0, 1) =
      hf θ φ₀ ψ₀ * (BTf φ₀ ψ₀ - TdOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀) := by
    rw [pTψ]; ring
  have hNψ : fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (0, 1) =
      hf θ φ₀ ψ₀ * (BNf θ φ₀ ψ₀ - NdOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀) := by
    rw [pNψ]; ring
  obtain ⟨ε, hε, hcross⟩ := crossing_of_hasFDerivAt hNF hTF hN0 hT0
    (by rw [hTφ]; exact ha1) (by rw [hTφ, hNφ, hTψ, hNψ]; exact hJ)
  exact ⟨ε, hε, fun φ ψ _ _ _ h1 h2 hT => hcross (φ, ψ) h1 h2 hT⟩

end AngledSofa.FivePhase
