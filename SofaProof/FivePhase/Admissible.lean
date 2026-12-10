import SofaProof.FivePhase.LinODE

/-!
# The sign conditions of the five-phase arm (Proposition 10.5.2)

Proposition 10.5.2 states that for `φ* < θ ≤ π / 2` and every pair of cuts
`0 < φ < ψ < θ / 2`, the five-phase cap with these cuts has `f(φ) > τ` and `f(θ - φ) > τ`,
where `τ = tan (θ / 2)`.  The proof is Step 1 of Section A.2.1: the continuity equation (P)
is affine in the free constant with positive slope (inequality (A.5)), and at the value of the
constant where `f(φ) = τ` it is negative.

In the Lean encoding the free constant is the phase-I constant `lam`, and continuity at
`θ - φ` is the first clause of `gerverTypeMatch`.  The argument needs only `0 < θ ≤ π / 2`,
not `φ* < θ`.  We write `d = f(φ) - τ`; Proposition 10.2.2 gives
`f(θ - φ) - τ = d B + C` with `B, C ≥ 0` independent of `d` (`fIV_sub_tan_half`), and (P)
becomes `d (sin (θ - φ) - B sin φ) = C sin φ + cos (θ - φ) + (1 - cos φ) / 2`
(`slope_mul_eq`).  The slope is positive by (A.5) (`slope_pos`).

## Main results

* `tan_half_lt_of_junction`: `τ < f(φ)` and `τ < f(θ - φ)` from the continuity equation.
* `fivePhaseSpec_of_gerverTypeRoot`: every root is admissible (the `admissible` clause of
  `AcuteParameters`, in fact for all `0 < θ ≤ π / 2`).
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral

/-- `τ / s + k τ = 1`: the forcing of phases II–III in the variable `f - τ` is `1`
(Proposition 10.2.2, `s F' = c F + 1`). -/
theorem tan_half_div_sin_add {θ : ℝ} (hs : sin θ ≠ 0) :
    tan (θ / 2) / sin θ + cos θ / sin θ * tan (θ / 2) = 1 := by
  rw [tan_half_eq hs]
  field_simp
  linear_combination (-1) * sin_sq_add_cos_sq θ

/-- The middle profile started at `0` from `φ`: `F₀(t) = ∫_φ^t e^{k (t - x)} dx`. -/
def F0 (θ φ t : ℝ) : ℝ := linODE (cos θ / sin θ) (fun _ => 1) φ 0 t

theorem continuous_F0 (θ φ : ℝ) : Continuous (F0 θ φ) :=
  continuous_linODE _ continuous_const _ _

theorem F0_nonneg {θ φ t : ℝ} (h : φ ≤ t) : 0 ≤ F0 θ φ t :=
  linODE_nonneg h le_rfl fun _ _ => zero_le_one

/-- **Phases II–III in the variable `f - τ`** (Proposition 10.2.2):
`f(t) - τ = e^{k (t - φ)} (f(φ) - τ) + F₀(t)`. -/
theorem fMid_sub_tan_half {θ : ℝ} (hs : sin θ ≠ 0) (φ lam t : ℝ) :
    fMid θ φ lam t - tan (θ / 2) =
      exp (cos θ / sin θ * (t - φ)) * (fI θ lam φ - tan (θ / 2)) + F0 θ φ t := by
  rw [fMid, linODE_sub_const _ continuous_const, linODE_initial]
  have e : (fun _ : ℝ => tan (θ / 2) / sin θ + cos θ / sin θ * tan (θ / 2)) = fun _ => 1 := by
    funext _; exact tan_half_div_sin_add hs
  rw [e, F0]

/-- The response of `f(t)` on phase IV to the initial offset `d = f(φ) - τ`. -/
def Bcoef (θ φ ψ t : ℝ) : ℝ :=
  linODE (cos θ / sin θ) (fun x => exp (cos θ / sin θ * (θ - x - φ)) / (2 * sin θ)) (θ - ψ)
    (exp (cos θ / sin θ * (θ - ψ - φ))) t

/-- The value of `f(t) - τ` on phase IV when `f(φ) = τ`. -/
def Ccoef (θ φ ψ t : ℝ) : ℝ :=
  linODE (cos θ / sin θ) (fun x => F0 θ φ (θ - x) / (2 * sin θ) + 1 / 2) (θ - ψ)
    (F0 θ φ (θ - ψ)) t

/-- **Phase IV in the variable `f - τ`** (Proposition 10.2.2):
`f(t) - τ = (f(φ) - τ) B(t) + C(t)`. -/
theorem fIV_sub_tan_half {θ : ℝ} (hs : sin θ ≠ 0) (φ ψ lam t : ℝ) :
    fIV θ φ ψ lam t - tan (θ / 2) =
      (fI θ lam φ - tan (θ / 2)) * Bcoef θ φ ψ t + Ccoef θ φ ψ t := by
  have hcont : Continuous fun x => (fMid θ φ lam (θ - x) + tan (θ / 2)) / (2 * sin θ) - 1 / 2 := by
    have := continuous_fMid θ φ lam; fun_prop
  have hF0 := continuous_F0 θ φ
  rw [fIV, linODE_sub_const _ hcont]
  have hr : (fun x => (fMid θ φ lam (θ - x) + tan (θ / 2)) / (2 * sin θ) - 1 / 2 +
      cos θ / sin θ * tan (θ / 2)) = fun x => (fI θ lam φ - tan (θ / 2)) *
        (exp (cos θ / sin θ * (θ - x - φ)) / (2 * sin θ)) +
        (F0 θ φ (θ - x) / (2 * sin θ) + 1 / 2) := by
    funext x
    have h1 := fMid_sub_tan_half hs φ lam (θ - x)
    have h2 := tan_half_div_sin_add hs
    linear_combination h2 + (1 / (2 * sin θ)) * h1
  have ha : fMid θ φ lam (θ - ψ) - tan (θ / 2) =
      (fI θ lam φ - tan (θ / 2)) * exp (cos θ / sin θ * (θ - ψ - φ)) + F0 θ φ (θ - ψ) := by
    rw [fMid_sub_tan_half hs]; ring
  rw [hr, ha, linODE_add _ (by fun_prop) (by fun_prop), linODE_const_mul, Bcoef, Ccoef]

theorem Ccoef_nonneg {θ φ ψ : ℝ} (hs : 0 < sin θ) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    0 ≤ Ccoef θ φ ψ (θ - φ) := by
  refine linODE_nonneg (by linarith) (F0_nonneg (by linarith)) fun x hx => ?_
  have := F0_nonneg (θ := θ) (φ := φ) (t := θ - x) (by linarith [hx.2])
  positivity

theorem Bcoef_pos {θ φ ψ : ℝ} (hs : 0 < sin θ) (hφψ : φ ≤ ψ) :
    0 < Bcoef θ φ ψ (θ - φ) := by
  rw [Bcoef, linODE_initial]
  have := linODE_nonneg (k := cos θ / sin θ)
    (r := fun x => exp (cos θ / sin θ * (θ - x - φ)) / (2 * sin θ)) (t₀ := θ - ψ) (a := 0)
    (t := θ - φ) (by linarith) le_rfl fun x _ => by positivity
  have := mul_pos (exp_pos (cos θ / sin θ * (θ - φ - (θ - ψ))))
    (exp_pos (cos θ / sin θ * (θ - ψ - φ)))
  linarith

/-- `sin y ≥ sin φ` for `φ ≤ y ≤ θ - φ`, `0 < φ`, `θ < π`. -/
theorem sin_le_sin_of_mem {θ φ y : ℝ} (hθ : θ < π) (hφ : 0 < φ) (h₁ : φ ≤ y)
    (h₂ : y ≤ θ - φ) : sin φ ≤ sin y := by
  have e := Real.sin_sub_sin y φ
  have hs : 0 ≤ sin ((y - φ) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc : 0 ≤ cos ((y + φ) / 2) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  nlinarith [mul_nonneg hs hc]

/-- The projection of the uncorrected middle profile onto the wall (primitive (A.4)):
`∫_φ^{θ-φ} e^{k (y - φ)} sin y dy = s (sin (θ - φ) - e^{k (θ - 2 φ)} sin φ)`. -/
theorem integral_exp_mul_sin {θ : ℝ} (hs : sin θ ≠ 0) (φ : ℝ) :
    ∫ y in φ..θ - φ, exp (cos θ / sin θ * (y - φ)) * sin y =
      sin θ * (sin (θ - φ) - exp (cos θ / sin θ * (θ - 2 * φ)) * sin φ) := by
  set k := cos θ / sin θ
  have h : ∫ y in φ..θ - φ, exp (k * (y - φ)) * sin y =
      (-(sin θ * (exp (k * (θ - φ - φ)) * sin (θ - (θ - φ))))) -
        (-(sin θ * (exp (k * (φ - φ)) * sin (θ - φ)))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => -(sin θ * (exp (k * (y - φ)) * sin (θ - y)))) (fun y _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h1 : HasDerivAt (fun y => exp (k * (y - φ))) (exp (k * (y - φ)) * (k * 1)) y :=
      (((hasDerivAt_id' y).sub_const φ).const_mul k).exp
    have h2 : HasDerivAt (fun y => sin (θ - y)) (cos (θ - y) * (-1)) y :=
      ((hasDerivAt_id' y).const_sub θ).sin
    refine ((h1.mul h2).const_mul (sin θ)).neg.congr_deriv ?_
    simp only [k, sin_sub, cos_sub]
    field_simp
    linear_combination sin y * sin_sq_add_cos_sq θ
  rw [h]
  have e1 : θ - (θ - φ) = φ := by ring
  have e2 : θ - φ - φ = θ - 2 * φ := by ring
  rw [e1, e2, sub_self, mul_zero, exp_zero]
  ring

/-- **Inequality (A.5)**: the continuity equation (P) has positive slope in the initial
offset, `B(θ - φ) sin φ < sin (θ - φ)`. -/
theorem slope_pos {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) (hφ : 0 < φ) (hφψ : φ < ψ)
    (hψ : ψ ≤ θ / 2) : Bcoef θ φ ψ (θ - φ) * sin φ < sin (θ - φ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hθ
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  set k := cos θ / sin θ
  -- the integral `W = ∫_0^{2(ψ-φ)} e^{k w} dw`
  set W := ∫ w in (0 : ℝ)..2 * (ψ - φ), exp (k * w)
  have hW : 0 < W :=
    intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun _ _ => exp_pos _) (by linarith)
  -- `B = e^{k (θ - 2 φ)} + W / (4 s)`
  have hB : Bcoef θ φ ψ (θ - φ) = exp (k * (θ - 2 * φ)) + W / (4 * sin θ) := by
    rw [Bcoef, linODE_def]
    have e1 : exp (k * (θ - φ - (θ - ψ))) * exp (k * (θ - ψ - φ)) = exp (k * (θ - 2 * φ)) := by
      rw [← exp_add]; ring_nf
    have e2 : (fun x => exp (k * (θ - φ - x)) * (exp (k * (θ - x - φ)) / (2 * sin θ))) =
        fun x => (1 / (2 * sin θ)) * exp (k * (2 * (θ - φ - x))) := by
      funext x
      rw [show k * (2 * (θ - φ - x)) = k * (θ - φ - x) + k * (θ - x - φ) by ring, exp_add]
      ring
    have e3 : ∫ x in θ - ψ..θ - φ, exp (k * (2 * (θ - φ - x))) = W / 2 := by
      rw [intervalIntegral.integral_comp_sub_left (fun z => exp (k * (2 * z))) (θ - φ)]
      rw [intervalIntegral.integral_comp_mul_left (fun w => exp (k * w)) two_ne_zero]
      simp only [smul_eq_mul, W]
      rw [show 2 * (θ - φ - (θ - φ)) = 0 by ring, show 2 * (θ - φ - (θ - ψ)) = 2 * (ψ - φ) by ring]
      ring
    rw [e1, e2, intervalIntegral.integral_const_mul, e3]
    field_simp
    ring
  -- the projection: `s (sin χ - e^{k (θ - 2 φ)} sin φ) ≥ sin φ W`
  have hP : sin φ * W ≤ sin θ * (sin (θ - φ) - exp (k * (θ - 2 * φ)) * sin φ) := by
    rw [← integral_exp_mul_sin hs.ne']
    have hcont : Continuous fun y => exp (k * (y - φ)) * sin y := by fun_prop
    have h1 : ∫ y in φ..2 * ψ - φ, exp (k * (y - φ)) * sin y ≤
        ∫ y in φ..θ - φ, exp (k * (y - φ)) * sin y := by
      refine intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith) ?_
        (hcont.intervalIntegrable _ _)
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y hy => ?_)
      exact mul_nonneg (exp_pos _).le
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2]))
    have h2 : ∫ y in φ..2 * ψ - φ, exp (k * (y - φ)) * sin φ ≤
        ∫ y in φ..2 * ψ - φ, exp (k * (y - φ)) * sin y := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (hcont.intervalIntegrable _ _)
        fun y hy => ?_
      exact mul_le_mul_of_nonneg_left
        (sin_le_sin_of_mem hθ hφ hy.1 (by linarith [hy.2])) (exp_pos _).le
    have h3 : ∫ y in φ..2 * ψ - φ, exp (k * (y - φ)) * sin φ = sin φ * W := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right (fun w => exp (k * w)) φ]
      simp only [W]
      rw [show φ - φ = 0 by ring, show 2 * ψ - φ - φ = 2 * (ψ - φ) by ring]
      ring
    linarith
  rw [hB]
  have : sin φ * W / (4 * sin θ) < sin φ * W / sin θ := by
    apply div_lt_div_of_pos_left (mul_pos hsφ hW) hs (by linarith)
  have h4 : sin φ * W / sin θ ≤ sin (θ - φ) - exp (k * (θ - 2 * φ)) * sin φ := by
    rw [div_le_iff₀ hs]; linarith
  have e : (exp (k * (θ - 2 * φ)) + W / (4 * sin θ)) * sin φ =
      exp (k * (θ - 2 * φ)) * sin φ + sin φ * W / (4 * sin θ) := by ring
  linarith

/-- Elimination of `lam` between the two phase-I formulas (Remark 10.2.5):
`sin (θ - φ) fI(φ) - sin φ gI(φ) = (1 + cos φ) / 2`. -/
theorem sin_mul_fI_sub {θ : ℝ} (hs : sin θ ≠ 0) (lam φ : ℝ) :
    sin (θ - φ) * fI θ lam φ - sin φ * gI θ lam φ = (1 + cos φ) / 2 := by
  rw [fI, gI]
  have e : sin (θ - φ) + cos θ * sin φ = sin θ * cos φ := by rw [sin_sub]; ring
  field_simp
  linear_combination (1 + cos φ) * e + sin θ * sin_sq_add_cos_sq φ

/-- The value of (P) at `f(φ) = τ`: `τ (sin φ - sin (θ - φ)) + (1 + cos φ) / 2 =
cos (θ - φ) + (1 - cos φ) / 2`. -/
theorem tan_half_mul_sin_sub {θ : ℝ} (hs : sin θ ≠ 0) (φ : ℝ) :
    tan (θ / 2) * (sin φ - sin (θ - φ)) + (1 + cos φ) / 2 = cos (θ - φ) + (1 - cos φ) / 2 := by
  rw [tan_half_eq hs, sin_sub, cos_sub]
  field_simp
  linear_combination (-2 * sin φ) * sin_sq_add_cos_sq θ

/-- **The continuity equation in the offset `d = f(φ) - τ`** (Remark 10.2.5, (P)). -/
theorem slope_mul_eq {θ φ ψ lam : ℝ} (hs : sin θ ≠ 0)
    (hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ) :
    (fI θ lam φ - tan (θ / 2)) * (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ) =
      Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2 := by
  have h1 := fIV_sub_tan_half hs φ ψ lam (θ - φ)
  have h2 := sin_mul_fI_sub hs lam φ
  have h3 := tan_half_mul_sin_sub hs φ
  rw [hJ] at h1
  linear_combination sin φ * h1 + h2 + h3

/-- **Proposition 10.5.2, sign conditions** (Step 1 of Section A.2.1): if the five-phase arm
with cuts `0 < φ < ψ < θ / 2` is continuous at `θ - φ`, then `τ < f(φ)` and `τ < f(θ - φ)`.
Only `0 < θ ≤ π / 2` is used. -/
theorem tan_half_lt_of_junction {θ φ ψ lam : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) (hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ) :
    tan (θ / 2) < fI θ lam φ ∧ tan (θ / 2) < fIV θ φ ψ lam (θ - φ) := by
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hπ
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hcχ : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcφ : cos φ ≤ 1 := cos_le_one φ
  have hC := Ccoef_nonneg (θ := θ) hs hφψ.le (by linarith)
  have hB := Bcoef_pos (θ := θ) hs hφψ.le
  have hm := slope_pos hθ₀ hπ hφ hφψ hψ.le
  have hE := slope_mul_eq hs.ne' hJ
  have hd : 0 < fI θ lam φ - tan (θ / 2) := by
    by_contra hn
    push Not at hn
    have : (fI θ lam φ - tan (θ / 2)) * (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hn (by linarith)
    nlinarith [mul_nonneg hC hsφ.le]
  refine ⟨by linarith, ?_⟩
  have h1 := fIV_sub_tan_half hs.ne' φ ψ lam (θ - φ)
  nlinarith [mul_pos hd hB]

/-- **Every root is admissible** (the `admissible` clause of `AcuteParameters`; by
Proposition 10.5.2 the sign conditions hold for every five-phase cap with
`0 < φ < ψ < θ / 2`).  The hypothesis `φ* < θ` is not needed. -/
theorem fivePhaseSpec_of_gerverTypeRoot {θ φ ψ lam : ℝ} (hθ : θ ≤ π / 2)
    (h : GerverTypeRoot θ φ ψ lam) : FivePhaseSpec θ φ ψ lam := by
  obtain ⟨hφ, hφψ, hψ, hJ, hM⟩ := h
  have hθ₀ : 0 < θ := by linarith
  obtain ⟨h1, h2⟩ := tan_half_lt_of_junction hθ₀ hθ hφ hφψ hψ hJ
  refine ⟨hφ, hφψ, hψ, ?_, ?_, hJ, hM⟩
  · rw [fivePhaseArm_of_le le_rfl]; exact h1.le
  · rw [fivePhaseArm_of_IV (by linarith) (by linarith) le_rfl]; exact h2.le

/-- The `admissible` clause of `AngledSofa.AcuteParameters`. -/
theorem admissible : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam,
    GerverTypeRoot θ φ ψ lam → FivePhaseSpec θ φ ψ lam :=
  fun _ _ hθ _ _ _ h => fivePhaseSpec_of_gerverTypeRoot hθ h

end AngledSofa.FivePhase
