import SofaProof.FivePhase.Main

/-!
# The edge `φ = 0` (Step 4 of Section A.2.1)

At `φ = 0` the continuity equation gives `d = cot θ` (so `κ = 0`), and the middle arm is the
one-phase arm: `s F₁(y) = e^{k y} c / s + E_k(y)` (`G1`).  Step 4 of Section A.2.1 states

  `T(0, ψ) = ½ ∫_0^ψ (1 - F₁(x)) sin x dx`,

which we prove (`Tres_zero_eq`) by integrating the arm equations of phases II–IV against
`sin`.  Since `F₁` is increasing, this integral is positive for all `0 < ψ ≤ θ / 2` as soon as
it is positive at `ψ = θ / 2` (`edgeZero_of_halfMoment`).  So `EdgeZero θ` reduces to the single
inequality `HalfMoment θ`, which Step 4 proves by the chain of weighted means ending with
`-s N₁(θ) > 0`.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral Set

/-- `s F₁(y)`: the one-phase arm minus `τ`, started at `y = 0` with `d = cot θ`. -/
def G1 (θ y : ℝ) : ℝ := exp (cos θ / sin θ * (y - 0)) * (cos θ / sin θ) + F0 θ 0 y

/-- The one-phase profile `F₁ = (f_θ - τ) / s` of Section A.1.1. -/
def F1 (θ y : ℝ) : ℝ := G1 θ y / sin θ

/-- The outstanding inequality of Step 4: `∫_0^{θ/2} (1 - F₁) sin > 0`. -/
def HalfMoment (θ : ℝ) : Prop := 0 < ∫ y in (0 : ℝ)..θ / 2, (1 - F1 θ y) * sin y

theorem hasDerivAt_G1 (θ y : ℝ) :
    HasDerivAt (G1 θ) (cos θ / sin θ * G1 θ y + 1) y := by
  have h1 : HasDerivAt (fun y => exp (cos θ / sin θ * (y - 0)) * (cos θ / sin θ))
      (exp (cos θ / sin θ * (y - 0)) * (cos θ / sin θ * 1) * (cos θ / sin θ)) y :=
    ((((hasDerivAt_id' y).sub_const 0).const_mul _).exp).mul_const _
  refine (h1.add (hasDerivAt_F0 θ 0 y)).congr_deriv ?_
  rw [G1]; ring

theorem continuous_G1 (θ : ℝ) : Continuous (G1 θ) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_G1 θ y).continuousAt

theorem G1_zero (θ : ℝ) : G1 θ 0 = cos θ / sin θ := by
  rw [G1, F0_self]; simp

theorem dOf_zero (θ ψ : ℝ) : dOf θ 0 ψ = cos θ / sin θ := by
  rw [dOf]; simp

/-- `T(0, ψ)` in closed form. -/
theorem Tres_zero_closed {θ ψ : ℝ} (hs : sin θ ≠ 0) (hψ₀ : 0 ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    Tres θ 0 ψ = (1 - cos ψ + G1 θ ψ * sin (θ - ψ) - cos (θ - ψ)) / 2 := by
  set k := cos θ / sin θ
  set d := cos θ / sin θ
  set G4 : ℝ → ℝ := fun x => d * Bcoef θ 0 ψ x + Ccoef θ 0 ψ x with hG4
  have hG4θψ : G4 (θ - ψ) = G1 θ (θ - ψ) := by
    simp only [hG4, Bcoef, Ccoef, linODE_self, G1, d]; ring_nf
  have hFx1 : ∀ x, x ≤ θ - ψ → Fx θ 0 ψ d x = G1 θ x / sin θ := by
    intro x hx; rw [Fx, if_pos hx, G1]
  have hFx4 : ∀ x, θ - ψ ≤ x → Fx θ 0 ψ d x = G4 x / sin θ := by
    intro x hx
    rcases hx.lt_or_eq with hlt | heq
    · rw [Fx, if_neg (not_le.mpr hlt)]
    · rw [← heq, hFx1 _ le_rfl, hG4θψ]
  have hG4' : ∀ x, HasDerivAt G4 (k * G4 x + (G1 θ (θ - x) / (2 * sin θ) + 1 / 2)) x := by
    intro x
    have hB := hasDerivAt_linODE k (r := fun x => exp (k * (θ - x - 0)) / (2 * sin θ))
      (by fun_prop) (θ - ψ) (exp (k * (θ - ψ - 0))) x
    have hC := hasDerivAt_linODE k (r := fun x => F0 θ 0 (θ - x) / (2 * sin θ) + 1 / 2)
      (by have := continuous_F0 θ 0; fun_prop) (θ - ψ) (F0 θ 0 (θ - ψ)) x
    refine ((hB.const_mul d).add hC).congr_deriv ?_
    simp only [hG4, Bcoef, Ccoef, G1, k, d]
    ring
  have hF : Continuous (Fx θ 0 ψ d) := continuous_Fx θ 0 ψ d
  clear_value G4
  rw [Tres, dOf_zero θ ψ, sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ - ψ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have I1 : ∫ x in ψ..θ - ψ, (Fx θ 0 ψ d x - 1) * sin (x + 0) =
      (-(G1 θ (θ - ψ) * sin (θ - (θ - ψ))) + cos (θ - (θ - ψ)) + cos (θ - ψ)) -
        (-(G1 θ ψ * sin (θ - ψ)) + cos (θ - ψ) + cos ψ) := by
    rw [intervalIntegral.integral_congr (g := fun x => (G1 θ x / sin θ - 1) * sin x)
      fun x hx => by
        rw [uIcc_of_le hψ] at hx
        simp only [add_zero]; rw [hFx1 x hx.2]]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -(G1 θ x * sin (θ - x)) + cos (θ - x) + cos x) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by have := continuous_G1 θ; fun_prop) _ _)
    have h2 : HasDerivAt (fun x => sin (θ - x)) (cos (θ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub θ).sin
    have h3 : HasDerivAt (fun x => cos (θ - x)) (-sin (θ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub θ).cos
    refine ((((hasDerivAt_G1 θ x).mul h2).neg.add h3).add (hasDerivAt_cos x)).congr_deriv ?_
    have e : sin x = sin θ * cos (θ - x) - cos θ * sin (θ - x) := by
      rw [← sin_sub]; ring_nf
    rw [e]
    field_simp
    ring
  have I4 : ∫ x in θ - ψ..θ, (Fx θ 0 ψ d x - 1) * sin (x + 0) =
      (-(G4 θ * sin (θ - θ)) + G1 θ (θ - θ) * sin θ / 2 + cos θ / 2 + cos (θ - θ) / 2) -
        (-(G4 (θ - ψ) * sin (θ - (θ - ψ))) + G1 θ (θ - (θ - ψ)) * sin (θ - ψ) / 2 +
          cos (θ - ψ) / 2 + cos (θ - (θ - ψ)) / 2) := by
    rw [intervalIntegral.integral_congr (g := fun x => (G4 x / sin θ - 1) * sin x)
      fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx
        simp only [add_zero]; rw [hFx4 x hx.1]]
    have hG4c : Continuous G4 :=
      continuous_iff_continuousAt.mpr fun x => (hG4' x).continuousAt
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -(G4 x * sin (θ - x)) + G1 θ (θ - x) * sin x / 2 + cos x / 2 +
        cos (θ - x) / 2) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h2 : HasDerivAt (fun x => sin (θ - x)) (cos (θ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub θ).sin
    have h3 : HasDerivAt (fun x => cos (θ - x)) (-sin (θ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub θ).cos
    have h5 : HasDerivAt (fun x => G1 θ (θ - x))
        ((cos θ / sin θ * G1 θ (θ - x) + 1) * -1) x :=
      (hasDerivAt_G1 θ (θ - x)).comp x ((hasDerivAt_id' x).const_sub θ)
    refine (((((hG4' x).mul h2).neg.add ((h5.mul (hasDerivAt_sin x)).div_const 2)).add
      ((hasDerivAt_cos x).div_const 2)).add (h3.div_const 2)).congr_deriv ?_
    have e1 : sin x = sin θ * cos (θ - x) - cos θ * sin (θ - x) := by
      rw [← sin_sub]; ring_nf
    have e2 : sin (θ - x) = sin θ * cos x - cos θ * sin x := sin_sub _ _
    have e3 : cos (θ - x) = cos θ * cos x + sin θ * sin x := cos_sub _ _
    simp only [k]
    field_simp
    linear_combination (-2 * G4 x) * e1 - G1 θ (θ - x) * e2
  rw [I1, I4, hG4θψ]
  simp only [sub_self, sin_zero, cos_zero, sub_sub_cancel, G1_zero]
  field_simp
  ring

/-- **Step 4 of Section A.2.1**: `T(0, ψ) = ½ ∫_0^ψ (1 - F₁) sin`. -/
theorem Tres_zero_eq {θ ψ : ℝ} (hs : sin θ ≠ 0) (hψ₀ : 0 ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    Tres θ 0 ψ = (∫ y in (0 : ℝ)..ψ, (1 - F1 θ y) * sin y) / 2 := by
  rw [Tres_zero_closed hs hψ₀ hψ]
  have h : ∫ y in (0 : ℝ)..ψ, (1 - F1 θ y) * sin y =
      (-cos ψ - (-(G1 θ ψ * sin (θ - ψ)) + cos (θ - ψ))) -
        (-cos 0 - (-(G1 θ 0 * sin (θ - 0)) + cos (θ - 0))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => -cos y - (-(G1 θ y * sin (θ - y)) + cos (θ - y))) (fun y _ => ?_)
      (Continuous.intervalIntegrable (by have := continuous_G1 θ; unfold F1; fun_prop) _ _)
    have h2 : HasDerivAt (fun y => sin (θ - y)) (cos (θ - y) * -1) y :=
      ((hasDerivAt_id' y).const_sub θ).sin
    have h3 : HasDerivAt (fun y => cos (θ - y)) (-sin (θ - y) * -1) y :=
      ((hasDerivAt_id' y).const_sub θ).cos
    refine ((hasDerivAt_cos y).neg.sub (((hasDerivAt_G1 θ y).mul h2).neg.add h3)).congr_deriv ?_
    have e : sin y = sin θ * cos (θ - y) - cos θ * sin (θ - y) := by
      rw [← sin_sub]; ring_nf
    rw [F1, e]
    field_simp
    ring
  rw [h, G1_zero, sub_zero, cos_zero]
  field_simp
  ring

/-- `F₁` is strictly increasing on `[0, ∞)` for `0 < θ ≤ π / 2`. -/
theorem F1_strictMonoOn {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) : StrictMonoOn (F1 θ) (Ici 0) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hθ
  have hk : 0 ≤ cos θ / sin θ := div_nonneg hc hs.le
  have hG : StrictMonoOn (G1 θ) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_G1 θ).continuousOn
      fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hasDerivAt_G1 θ y).deriv]
    have : 0 ≤ G1 θ y := by
      rw [G1]
      have := F0_nonneg (θ := θ) (φ := 0) (t := y) (le_of_lt hy)
      positivity
    positivity
  intro a ha b hb hab
  exact div_lt_div_of_pos_right (hG ha hb hab) hs

/-- **`EdgeZero` from the single inequality at `ψ = θ / 2`**: the integrand of Step 4 changes
sign at most once, from positive to negative. -/
theorem edgeZero_of_halfMoment {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (h : HalfMoment θ) :
    EdgeZero θ := by
  intro ψ hψ₀ hψ
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])).ne'
  rw [Tres_zero_eq hs hψ₀.le (by linarith)]
  apply half_pos
  have hmono := F1_strictMonoOn hθ₀ hθ
  have hcont : Continuous fun y => (1 - F1 θ y) * sin y := by
    have := continuous_G1 θ; unfold F1; fun_prop
  rcases le_or_gt (F1 θ ψ) 1 with h1 | h1
  · refine intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _) (fun y hy => ?_) hψ₀
    have : F1 θ y < F1 θ ψ := hmono (mem_Ici.mpr hy.1.le) (mem_Ici.mpr hψ₀.le) hy.2
    exact mul_pos (by linarith)
      (sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, pi_pos]))
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 ψ) (hcont.intervalIntegrable ψ (θ / 2))
    have hneg : ∫ y in ψ..θ / 2, (1 - F1 θ y) * sin y ≤ 0 := by
      have := intervalIntegral.integral_nonneg (μ := volume)
        (f := fun y => -((1 - F1 θ y) * sin y)) hψ
        fun y hy => by
          have : F1 θ ψ ≤ F1 θ y :=
            hmono.monotoneOn (mem_Ici.mpr hψ₀.le) (mem_Ici.mpr (by linarith [hy.1])) hy.1
          have := mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - F1 θ y ≤ 0)
            (sin_nonneg_of_nonneg_of_le_pi (x := y) (by linarith [hy.1])
              (by linarith [hy.2, pi_pos]))
          linarith
      rw [intervalIntegral.integral_neg] at this
      linarith
    unfold HalfMoment at h
    linarith

/-- **`AcuteParameters`** from Lemma 8.6.1 and the outstanding statements of Appendix A, with
the edge condition of Step 4 reduced to `HalfMoment`. -/
theorem acuteParameters_of_appendixA' (hφ : ∃! x : ℝ, PhiStarSpec x)
    (hζ : ∀ θ : ℝ, φStar < θ → θ < π / 2 →
      θ * (cos θ / sin θ) - log (1 + 2 * cos θ - cos θ ^ 2) < 0)
    (h3 : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → StepThree θ)
    (h4 : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → HalfMoment θ)
    (hB : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → BoundarySign θ)
    (hX : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → UpwardCrossing θ) :
    AcuteParameters := by
  have hpos : 0 < φStar := (Classical.epsilon_spec hφ.exists : PhiStarSpec φStar).1
  exact acuteParameters_of_appendixA hφ hζ h3
    (fun θ h₀ h₁ => edgeZero_of_halfMoment (by linarith) h₁ (h4 θ h₀ h₁)) hB hX

end AngledSofa.FivePhase
