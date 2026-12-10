import SofaProof.AcuteMono.Limits
import SofaProof.OnePhase.Area

/-!
# The degenerate five-phase area is the one-phase area

At `φ = ψ = 0` the five-phase arm on `[0, θ]` is `fMid θ 0 0`, which is the one-phase arm
`onePhaseArm θ` (Section 8.4). The five-phase area formula then reduces to the one-phase
area integral of Theorem 8.1.3 (`OnePhase.integral_integrand`), through the reflection
`t ↦ θ - t`, which turns the `c_β` term into the `c_α` term minus the axis of symmetry, and the
identity `∫_0^θ F(t) sin t dt = s`. Hence `fivePhaseArea θ 0 0 0 = A₁(θ)` for `0 < θ < π/2`
(`fivePhaseArea_zero_zero`), in particular at `θ = φ*` (`fiveAreaValueLeft`).
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa

section

variable {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0)
include hs hc

/-- `fMid θ 0 0` is the one-phase arm. -/
theorem fMid_zero_eq (t : ℝ) : fMid θ 0 0 t = onePhaseArm θ t := by
  have hk : cos θ / sin θ ≠ 0 := div_ne_zero hc hs
  have hI := mul_integral_exp (cos θ / sin θ) 0 t
  unfold fMid
  rw [linODE_def, intervalIntegral.integral_mul_const]
  have e : ∫ x in (0 : ℝ)..t, exp (cos θ / sin θ * (t - x)) =
      (exp (cos θ / sin θ * (t - 0)) - 1) / (cos θ / sin θ) := by
    rw [← hI]; field_simp
  rw [e, sub_zero, onePhaseArm, fI, tan_half_eq hs]
  simp only [cos_zero, sin_zero, mul_zero, add_zero]
  field_simp
  ring

theorem arm_zero_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fivePhaseArm θ 0 0 0 t = onePhaseArm θ t := by
  unfold fivePhaseArm
  by_cases h0 : t ≤ 0
  · have : t = 0 := le_antisymm h0 ht.1
    subst this
    rw [if_pos le_rfl, ← fMid_zero_eq hs hc, fMid, linODE_def]
    simp
  · rw [if_neg h0, sub_zero, if_pos ht.2, fMid_zero_eq hs hc]

theorem Y1_zero_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    FiveSofa.Y1 θ (fivePhaseArm θ 0 0 0) t = OnePhase.Y1 θ t := by
  have h : FiveSofa.Y1 θ (fivePhaseArm θ 0 0 0) t = FiveSofa.Y1 θ (onePhaseArm θ) t := by
    simp only [FiveSofa.Y1, outerCorner, PiLp.toLp_apply, Matrix.cons_val_zero]
    congr 2
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ht.1] at hx
    try simp only
    rw [arm_zero_eq hs hc ⟨hx.1, hx.2.trans ht.2⟩,
      arm_zero_eq hs hc ⟨by linarith [hx.2, ht.2], by linarith [hx.1]⟩]
  rw [h, FiveSofa.Y1, OnePhase.outerCorner_eq hs hc]
  simp

theorem Y2_zero_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    FiveSofa.Y2 θ (fivePhaseArm θ 0 0 0) t = OnePhase.Y2 θ t := by
  have h : FiveSofa.Y2 θ (fivePhaseArm θ 0 0 0) t = FiveSofa.Y2 θ (onePhaseArm θ) t := by
    simp only [FiveSofa.Y2, outerCorner, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    congr 2
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ht.1] at hx
    try simp only
    rw [arm_zero_eq hs hc ⟨hx.1, hx.2.trans ht.2⟩,
      arm_zero_eq hs hc ⟨by linarith [hx.2, ht.2], by linarith [hx.1]⟩]
  rw [h, FiveSofa.Y2, OnePhase.outerCorner_eq hs hc]
  simp

theorem Ga_zero_eq (t : ℝ) (ht : θ - t ∈ Icc 0 θ) :
    Ga θ (fivePhaseArm θ 0 0 0) t = OnePhase.G θ t / sin θ := by
  rw [Ga, arm_zero_eq hs hc ht, OnePhase.onePhaseArm_eq hs hc, OnePhase.G]
  ring

theorem Fa_zero_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    Fa θ (fivePhaseArm θ 0 0 0) t = OnePhase.F θ t / sin θ := by
  rw [Fa, arm_zero_eq hs hc ht, OnePhase.onePhaseArm_eq hs hc]
  ring

theorem Ca1_zero_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    FiveSofa.Ca1 θ (fivePhaseArm θ 0 0 0) t = OnePhase.Ca1 θ t := by
  rw [FiveSofa.Ca1, Y1_zero_eq hs hc ht, arm_zero_eq hs hc ht, OnePhase.onePhaseArm_eq hs hc,
    OnePhase.Y1, OnePhase.Ca1, tan_half_eq hs]
  field_simp
  ring

theorem Q2_zero_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    FiveSofa.Q2 θ (fivePhaseArm θ 0 0 0) t = OnePhase.Q2 θ t := by
  rw [FiveSofa.Q2, Y2_zero_eq hs hc ht, OnePhase.Q2]

theorem Mid_zero_eq (hθ : 0 ≤ θ) : Mid θ (fivePhaseArm θ 0 0 0) = 2 * OnePhase.m θ := by
  rw [Mid, Y1_zero_eq hs hc ⟨le_rfl, hθ⟩, Y1_zero_eq hs hc ⟨hθ, le_rfl⟩, OnePhase.Y1,
    OnePhase.Y1, OnePhase.G, OnePhase.G]
  simp only [sub_zero, sub_self, cos_zero]
  ring

omit hs hc in
theorem Cb1_reflect (x : ℝ) :
    OnePhase.Cb1 θ (θ - x) = 2 * OnePhase.m θ - OnePhase.Ca1 θ x := by
  rw [OnePhase.Cb1, OnePhase.Ca1, OnePhase.G, sub_sub_cancel]
  ring

/-- `∫_0^θ F(t) sin t dt = s`. -/
theorem integral_F_sin : ∫ v in (0 : ℝ)..θ, OnePhase.F θ v * sin v = sin θ := by
  set k := cos θ / sin θ with hk
  have hk2 : 1 + k ^ 2 = 1 / sin θ ^ 2 := by
    rw [hk]; field_simp; linear_combination sin_sq_add_cos_sq θ
  have h1k : 1 + k ^ 2 ≠ 0 := by positivity
  set Φ : ℝ → ℝ := fun v =>
    (exp (k * v) * (k * sin v - cos v) / (1 + k ^ 2) + sin θ ^ 2 * cos v) / (sin θ * cos θ)
    with hΦ
  have hd : ∀ v, HasDerivAt Φ (OnePhase.F θ v * sin v) v := by
    intro v
    have h := (((((hasDerivAt_id v).const_mul k).exp.mul
      (((hasDerivAt_sin v).const_mul k).sub (hasDerivAt_cos v))).div_const (1 + k ^ 2)).add
      ((hasDerivAt_cos v).const_mul (sin θ ^ 2))).div_const (sin θ * cos θ)
    refine h.congr_deriv ?_
    simp only [OnePhase.F, id, mul_one, ← hk, Pi.sub_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (Continuous.intervalIntegrable (by have := OnePhase.continuous_F θ; fun_prop) _ _)]
  simp only [hΦ, mul_zero, exp_zero, sin_zero, cos_zero, one_mul]
  have e : k * sin θ - cos θ = 0 := by rw [hk]; field_simp; ring
  rw [e, hk2]
  field_simp
  ring

/-- **The degenerate five-phase area is the one-phase area**: `fivePhaseArea θ 0 0 0 = A₁(θ)`
for `0 < θ < π/2`. -/
theorem fivePhaseArea_zero_zero (h0 : 0 < θ) (h1 : θ < π / 2) :
    fivePhaseArea θ 0 0 0 = A₁ θ := by
  have hθ := h0.le
  have cF := OnePhase.continuous_F θ
  have cG := OnePhase.continuous_G θ
  have cCa := OnePhase.continuous_Ca1 hs hc
  have cCb := OnePhase.continuous_Cb1 hs hc
  have cQ := OnePhase.continuous_Q2 hs hc
  set I1 := ∫ t in (0 : ℝ)..θ, OnePhase.G θ t * sin (θ - t) / sin θ * OnePhase.Ca1 θ t
  set I3 := ∫ t in (0 : ℝ)..θ,
    (OnePhase.G θ t * cos (θ - t) + OnePhase.F θ t * cos t) / sin θ * OnePhase.Q2 θ t
  have e1 : ∫ t in (0 : ℝ)..θ, rhoA θ 0 0 0 t * sin (θ - t) *
      FiveSofa.Ca1 θ (fivePhaseArm θ 0 0 0) t = I1 := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hθ] at ht
    have hr : rhoA θ 0 0 0 t = Ga θ (fivePhaseArm θ 0 0 0) t := by
      unfold rhoA; rw [if_neg (not_le.mpr ht.1), sub_zero, if_pos ht.2]
    rw [hr, Ga_zero_eq hs hc t ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      Ca1_zero_eq hs hc ⟨ht.1.le, ht.2⟩]
    ring
  have e3 : ∫ t in (0 : ℝ)..θ - 0, (Ga θ (fivePhaseArm θ 0 0 0) t * cos (θ - t) +
      Fa θ (fivePhaseArm θ 0 0 0) t * cos t) * FiveSofa.Q2 θ (fivePhaseArm θ 0 0 0) t = I3 := by
    rw [sub_zero]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hθ] at ht
    rw [Ga_zero_eq hs hc t ⟨by linarith [ht.2], by linarith [ht.1]⟩, Fa_zero_eq hs hc ht,
      Q2_zero_eq hs hc ht]
    ring
  have hval : fivePhaseArea θ 0 0 0 = 2 * I1 - 2 * OnePhase.m θ - I3 := by
    unfold fivePhaseArea
    rw [e1, e3, Mid_zero_eq hs hc hθ]
    simp only [sub_zero, intervalIntegral.integral_same]
    ring
  -- the one-phase integral
  have hA := OnePhase.integral_integrand h0 h1
  unfold OnePhase.integrand at hA
  have i1 : IntervalIntegrable (fun t => OnePhase.G θ t * sin (θ - t) / sin θ *
      OnePhase.Ca1 θ t) volume 0 θ := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t => OnePhase.F θ t * sin t / sin θ * OnePhase.Cb1 θ t)
      volume 0 θ := Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun t => (OnePhase.G θ t * cos (θ - t) + OnePhase.F θ t * cos t) /
      sin θ * OnePhase.Q2 θ t) volume 0 θ := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2] at hA
  -- the reflection
  have hrefl : ∫ t in (0 : ℝ)..θ, OnePhase.F θ t * sin t / sin θ * OnePhase.Cb1 θ t =
      2 * OnePhase.m θ - I1 := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun t => OnePhase.F θ t * sin t / sin θ * OnePhase.Cb1 θ t) (a := 0) (b := θ) θ
    simp only [sub_self, sub_zero] at h
    rw [← h]
    have hG1 : ∫ x in (0 : ℝ)..θ, OnePhase.G θ x * sin (θ - x) / sin θ = 1 := by
      have h2 := intervalIntegral.integral_comp_sub_left
        (fun t => OnePhase.F θ t * sin t / sin θ) (a := 0) (b := θ) θ
      simp only [sub_self, sub_zero] at h2
      simp only [OnePhase.G]
      rw [h2, intervalIntegral.integral_div, integral_F_sin hs hc, div_self hs]
    have e : ∀ x, OnePhase.F θ (θ - x) * sin (θ - x) / sin θ * OnePhase.Cb1 θ (θ - x) =
        2 * OnePhase.m θ * (OnePhase.G θ x * sin (θ - x) / sin θ) -
          OnePhase.G θ x * sin (θ - x) / sin θ * OnePhase.Ca1 θ x := by
      intro x; rw [Cb1_reflect, OnePhase.G]; ring
    simp only [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) i1,
      intervalIntegral.integral_const_mul, hG1]
    ring
  rw [hrefl] at hA
  rw [hval, ← hA]
  ring

end

/-- **`FiveAreaValueLeft`**: the degenerate five-phase area at `φ*` is `A₁(φ*)`. -/
theorem fiveAreaValueLeft : FiveAreaValueLeft :=
  fivePhaseArea_zero_zero sin_phiStar_ne cos_phiStar_ne φStar_pos' φStar_lt_pi_div_two'

/-- **`FiveAreaLimitLeft`** from the limit of the cuts at `φ*` (Theorem 10.5.1) alone. -/
theorem fiveAreaLimitLeft_of_cuts (hT : CutsTendToZero) : FiveAreaLimitLeft :=
  fiveAreaLimitLeft_of hT fiveAreaValueLeft

end AngledSofa.AcuteMono
