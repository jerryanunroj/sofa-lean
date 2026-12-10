import SofaProof.ThreeSofa.Geom

/-!
# The area identity of the three-phase sofa

The area of the three-phase sofa reduces, after the horizontal-slice computation, to the
identity

`∫₀^ψ ρ_β (cos t + cos 2t) dt = s ∫_{t₁}^ψ F G sin 2t dt`.

Phase I contributes `(sin t₁)/2 + (sin 2t₁)/4`.  On the core the integrand has the explicit
antiderivative `Ψ(t, F(t), G(t)) / (6 E)`, `E = 5 - 4c²`, along the linear system
`s F' = (1 + G)/2 + c F`, `s G' = -((1 + F)/2 + c G)` (`hasDerivAt_Psic`), and the endpoint
values of `Ψ` give `-(sin t₁)/2 - (sin 2t₁)/4` by the matching condition `G1_mul`
(`endpoint_poly`).
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

set_option linter.unusedSectionVars false

/-- A trigonometric polynomial of degree two. -/
def T2p (α β γ δ t : ℝ) : ℝ := α * cos t + β * sin t + γ * cos (2 * t) + δ * sin (2 * t)

theorem hasDerivAt_T2p (α β γ δ t : ℝ) :
    HasDerivAt (T2p α β γ δ)
      (-(α * sin t) + β * cos t - 2 * γ * sin (2 * t) + 2 * δ * cos (2 * t)) t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h := (((((hasDerivAt_cos t).const_mul α).add ((hasDerivAt_sin t).const_mul β)).add
    (((hasDerivAt_cos (2 * t)).comp t h2).const_mul γ)).add
    (((hasDerivAt_sin (2 * t)).comp t h2).const_mul δ))
  exact h.congr_deriv (by ring)

/-- The weight `E = 5 - 4 c²`. -/
def EE (θ : ℝ) : ℝ := 5 - 4 * cos θ ^ 2

/-- `6 E` times the antiderivative of the core integrand. -/
def PsiT (θ t F G : ℝ) : ℝ :=
  T2p (2 * sin θ * EE θ) (2 * (2 - cos θ) * EE θ) (sin θ * (5 - 2 * cos θ))
      (8 - cos θ - 6 * cos θ ^ 2) t +
    F * T2p (4 * cos θ * sin θ * EE θ) (4 * (1 - cos θ ^ 2) * EE θ)
      (2 * sin θ * (2 - cos θ) * (2 * cos θ + 1)) (2 * (1 - cos θ ^ 2) * (7 - 2 * cos θ)) t +
    G * T2p (2 * sin θ * EE θ) 0 (2 * sin θ * (1 + cos θ) * (3 - 2 * cos θ))
      (2 * (1 - cos θ ^ 2) * (2 * cos θ - 3)) t +
    F ^ 2 * T2p 0 0 (cos θ * sin θ * EE θ) ((1 - cos θ ^ 2) * EE θ) t +
    G ^ 2 * T2p 0 0 (cos θ * sin θ * EE θ) (-((1 - cos θ ^ 2) * EE θ)) t +
    F * G * T2p 0 0 (4 * sin θ * EE θ) 0 t

/-- Linearity in the form `∫ A - ∫ B = ∫ C + ∫ D` from a pointwise identity. -/
theorem int_sub_eq_add {A B C D : ℝ → ℝ} {a b : ℝ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D) (h : ∀ x ∈ uIcc a b, A x - B x = C x + D x) :
    (∫ x in a..b, A x) - (∫ x in a..b, B x) = (∫ x in a..b, C x) + ∫ x in a..b, D x := by
  rw [← intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (hC.intervalIntegrable _ _) (hD.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr h

/-- Linearity in the form `∫ A + ∫ B = ∫ C + ∫ D` from a pointwise identity. -/
theorem int_add_eq_add {A B C D : ℝ → ℝ} {a b : ℝ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D) (h : ∀ x ∈ uIcc a b, A x + B x = C x + D x) :
    (∫ x in a..b, A x) + (∫ x in a..b, B x) = (∫ x in a..b, C x) + ∫ x in a..b, D x := by
  rw [← intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (hC.intervalIntegrable _ _) (hD.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr h

/-- FTC for an everywhere differentiable function with continuous derivative. -/
theorem int_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') : ∫ x in a..b, f' x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hf'.intervalIntegrable _ _)

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

theorem hasDerivAt_Psic (u : ℝ) :
    HasDerivAt (fun u => PsiT θ u (Fm θ t₁ (u - θ / 2)) (Gm θ t₁ (u - θ / 2)))
      (6 * EE θ * ((1 + Fm θ t₁ (u - θ / 2)) / 2 * (cos u + cos (2 * u)) -
        sin θ * Fm θ t₁ (u - θ / 2) * Gm θ t₁ (u - θ / 2) * sin (2 * u))) u := by
  have hF := (H.hasDerivAt_Fm (u - θ / 2)).comp_sub_const u (θ / 2)
  have hG := (H.hasDerivAt_Gm (u - θ / 2)).comp_sub_const u (θ / 2)
  have hT := fun α β γ δ => hasDerivAt_T2p α β γ δ u
  have h := (((((hT (2 * sin θ * EE θ) (2 * (2 - cos θ) * EE θ) (sin θ * (5 - 2 * cos θ))
      (8 - cos θ - 6 * cos θ ^ 2)).add (hF.mul (hT (4 * cos θ * sin θ * EE θ)
      (4 * (1 - cos θ ^ 2) * EE θ) (2 * sin θ * (2 - cos θ) * (2 * cos θ + 1))
      (2 * (1 - cos θ ^ 2) * (7 - 2 * cos θ))))).add (hG.mul (hT (2 * sin θ * EE θ) 0
      (2 * sin θ * (1 + cos θ) * (3 - 2 * cos θ)) (2 * (1 - cos θ ^ 2) * (2 * cos θ - 3))))).add
    ((hF.pow 2).mul (hT 0 0 (cos θ * sin θ * EE θ) ((1 - cos θ ^ 2) * EE θ)))).add
    ((hG.pow 2).mul (hT 0 0 (cos θ * sin θ * EE θ) (-((1 - cos θ ^ 2) * EE θ))))).add
    ((hF.mul hG).mul (hT 0 0 (4 * sin θ * EE θ) 0))
  refine h.congr_deriv ?_
  have hs := H.sin_ne
  simp only [Pi.mul_apply, Pi.pow_apply]
  generalize Fm θ t₁ (u - θ / 2) = F
  generalize Gm θ t₁ (u - θ / 2) = G
  simp only [T2p, EE, cos_two_mul, sin_two_mul]
  push_cast
  field_simp
  linear_combination (4*(sin u)*(8*(cos u)*F^2*(cos θ)^3 - 10*(cos u)*F^2*(cos θ) + 8*(cos u)*F*G*(cos θ)^2 - 10*(cos u)*F*G + 8*(cos u)*F*(cos θ)^2 - 12*(cos u)*F*(cos θ) - 8*(cos u)*F + 8*(cos u)*G^2*(cos θ)^3 - 10*(cos u)*G^2*(cos θ) + 8*(cos u)*G*(cos θ)^2 - 4*(cos u)*G*(cos θ) - 12*(cos u)*G + 4*(cos u)*(cos θ) - 10*(cos u) + 8*F*(cos θ)^3 - 10*F*(cos θ) + 4*G*(cos θ)^2 - 5*G + 4*(cos θ)^2 - 5)) * sin_sq_add_cos_sq θ

theorem EE_pos : 0 < EE θ := by
  have := cos_sq_le_one θ
  unfold EE; linarith

/-- **The endpoint values of `Ψ`**: `Ψ(ψ, G₁, 0) - Ψ(t₁, 0, G₁) = -6E ((sin t₁)/2 + (sin 2t₁)/4)`,
by the matching condition `s sin t₁ G₁ = b cos t₁ - 1/2 - s sin t₁` (`G1_mul`). -/
theorem endpoint :
    PsiT θ (θ - t₁) (G1 θ t₁) 0 - PsiT θ t₁ 0 (G1 θ t₁) =
      -(6 * EE θ * (sin t₁ / 2 + sin (2 * t₁) / 4)) := by
  have hg := H.G1_mul
  unfold ThreePhaseMatch.bb at hg
  have key : (sin θ * sin t₁) ^ 2 * (PsiT θ (θ - t₁) (G1 θ t₁) 0 - PsiT θ t₁ 0 (G1 θ t₁) +
      6 * EE θ * (sin t₁ / 2 + sin (2 * t₁) / 4)) = 0 := by
    simp only [PsiT, T2p, EE, cos_two_mul, sin_two_mul, cos_sub, sin_sub]
    linear_combination (-(sin t₁)*(-8*(cos t₁)^2*(cos θ)^7 + 4*(cos t₁)^2*(cos θ)^6 - 8*(cos t₁)^2*(cos θ)^5*(sin θ)^2 + 26*(cos t₁)^2*(cos θ)^5 + 4*(cos t₁)^2*(cos θ)^4*(sin θ)^2 - 13*(cos t₁)^2*(cos θ)^4 + 18*(cos t₁)^2*(cos θ)^3*(sin θ)^2 - 28*(cos t₁)^2*(cos θ)^3 - 9*(cos t₁)^2*(cos θ)^2*(sin θ)^2 + 14*(cos t₁)^2*(cos θ)^2 - 14*(cos t₁)^2*(cos θ)*(sin θ)^2 + 10*(cos t₁)^2*(cos θ) + 7*(cos t₁)^2*(sin θ)^2 - 5*(cos t₁)^2 + 8*(cos t₁)*(sin t₁)*(cos θ)^6*(G1 θ t₁)*(sin θ) - 16*(cos t₁)*(sin t₁)*(cos θ)^6*(sin θ) + 12*(cos t₁)*(sin t₁)*(cos θ)^5*(sin θ) + 8*(cos t₁)*(sin t₁)*(cos θ)^4*(G1 θ t₁)*(sin θ)^3 - 26*(cos t₁)*(sin t₁)*(cos θ)^4*(G1 θ t₁)*(sin θ) - 16*(cos t₁)*(sin t₁)*(cos θ)^4*(sin θ)^3 + 16*(cos t₁)*(sin t₁)*(cos θ)^4*(sin θ) + 12*(cos t₁)*(sin t₁)*(cos θ)^3*(sin θ)^3 - 25*(cos t₁)*(sin t₁)*(cos θ)^3*(sin θ) - 2*(cos t₁)*(sin t₁)*(cos θ)^2*(G1 θ t₁)*(sin θ)^3 + 28*(cos t₁)*(sin t₁)*(cos θ)^2*(G1 θ t₁)*(sin θ) + 16*(cos t₁)*(sin t₁)*(cos θ)^2*(sin θ)^3 + 2*(cos t₁)*(sin t₁)*(cos θ)^2*(sin θ) - 13*(cos t₁)*(sin t₁)*(cos θ)*(sin θ)^3 + 13*(cos t₁)*(sin t₁)*(cos θ)*(sin θ) - 10*(cos t₁)*(sin t₁)*(G1 θ t₁)*(sin θ)^3 - 10*(cos t₁)*(sin t₁)*(G1 θ t₁)*(sin θ) - 18*(cos t₁)*(sin t₁)*(sin θ)^3 - 2*(cos t₁)*(sin t₁)*(sin θ) - 4*(cos t₁)*(cos θ)^6 - 4*(cos t₁)*(cos θ)^4*(sin θ)^2 + 13*(cos t₁)*(cos θ)^4 + 9*(cos t₁)*(cos θ)^2*(sin θ)^2 - 14*(cos t₁)*(cos θ)^2 - 5*(cos t₁)*(sin θ)^2 + 5*(cos t₁) + 8*(sin t₁)^2*(cos θ)^5*(G1 θ t₁)*(sin θ)^2 - 8*(sin t₁)^2*(cos θ)^5*(sin θ)^2 + 8*(sin t₁)^2*(cos θ)^4*(sin θ)^2 + 8*(sin t₁)^2*(cos θ)^3*(G1 θ t₁)*(sin θ)^4 - 18*(sin t₁)^2*(cos θ)^3*(G1 θ t₁)*(sin θ)^2 - 8*(sin t₁)^2*(cos θ)^3*(sin θ)^4 - 10*(sin t₁)^2*(cos θ)^3*(sin θ)^2 + 8*(sin t₁)^2*(cos θ)^2*(sin θ)^4 - 8*(sin t₁)^2*(cos θ)^2*(sin θ)^2 - 10*(sin t₁)^2*(cos θ)*(G1 θ t₁)*(sin θ)^4 + 10*(sin t₁)^2*(cos θ)*(G1 θ t₁)*(sin θ)^2 - 2*(sin t₁)^2*(cos θ)*(sin θ)^4 + 18*(sin t₁)^2*(cos θ)*(sin θ)^2 - 8*(sin t₁)^2*(sin θ)^4 + 12*(sin t₁)*(cos θ)^5*(sin θ) + 12*(sin t₁)*(cos θ)^3*(sin θ)^3 - 27*(sin t₁)*(cos θ)^3*(sin θ) - 15*(sin t₁)*(cos θ)*(sin θ)^3 + 15*(sin t₁)*(cos θ)*(sin θ) + 4*(cos θ)*(sin θ)^2 - 2*(sin θ)^2)) * hg + (-(sin t₁)*(16*(cos t₁)^3*(cos θ)^6 - 16*(cos t₁)^3*(cos θ)^5 - 32*(cos t₁)^3*(cos θ)^4 + 36*(cos t₁)^3*(cos θ)^3 + 19*(cos t₁)^3*(cos θ)^2 - 28*(cos t₁)^3*(cos θ) + 7*(cos t₁)^3 + 48*(cos t₁)^2*(sin t₁)*(cos θ)^5*(sin θ) - 48*(cos t₁)^2*(sin t₁)*(cos θ)^4*(sin θ) - 24*(cos t₁)^2*(sin t₁)*(cos θ)^3*(sin θ) + 44*(cos t₁)^2*(sin t₁)*(cos θ)^2*(sin θ) + 11*(cos t₁)^2*(sin t₁)*(cos θ)*(sin θ) - 12*(cos t₁)^2*(sin t₁)*(sin θ) + 16*(cos t₁)^2*(cos θ)^5 - 8*(cos t₁)^2*(cos θ)^4 - 36*(cos t₁)^2*(cos θ)^3 + 18*(cos t₁)^2*(cos θ)^2 + 24*(cos t₁)^2*(cos θ) - 12*(cos t₁)^2 + 48*(cos t₁)*(sin t₁)^2*(cos θ)^4*(sin θ)^2 - 48*(cos t₁)*(sin t₁)^2*(cos θ)^3*(sin θ)^2 + 20*(cos t₁)*(sin t₁)^2*(cos θ)^2*(sin θ)^2 + 8*(cos t₁)*(sin t₁)^2*(cos θ)^2 + 4*(cos t₁)*(sin t₁)^2*(cos θ)*(sin θ)^2 - 8*(cos t₁)*(sin t₁)^2*(cos θ) - 4*(cos t₁)*(sin t₁)^2*(sin θ)^2 + 2*(cos t₁)*(sin t₁)^2 + 12*(cos t₁)*(sin t₁)*(cos θ)^2*(sin θ) - 2*(cos t₁)*(sin t₁)*(cos θ)*(sin θ) + 8*(cos t₁)*(sin t₁)*(sin θ) + 4*(cos t₁)*(cos θ)^4 - 17*(cos t₁)*(cos θ)^2 + 8*(cos t₁)*(cos θ) + 3*(cos t₁) + 16*(sin t₁)^3*(cos θ)^3*(sin θ)^3 - 16*(sin t₁)^3*(cos θ)^2*(sin θ)^3 + 12*(sin t₁)^3*(cos θ)*(sin θ)^3 + 8*(sin t₁)^3*(cos θ)*(sin θ) - 4*(sin t₁)^3*(sin θ)^3 - 4*(sin t₁)^3*(sin θ) - 16*(sin t₁)^2*(cos θ)^3*(sin θ)^2 + 8*(sin t₁)^2*(cos θ)^2*(sin θ)^2 + 32*(sin t₁)^2*(cos θ)*(sin θ)^2 + 4*(sin t₁)^2*(cos θ) - 12*(sin t₁)^2*(sin θ)^2 - 2*(sin t₁)^2 - 12*(sin t₁)*(cos θ)^3*(sin θ) + 7*(sin t₁)*(cos θ)*(sin θ) + 4*(sin t₁)*(sin θ) - 4*(cos θ) + 2)/2) * sin_sq_add_cos_sq θ + ((sin t₁)*((cos θ) - 1)*((cos θ) + 1)*(2*(cos θ) - 1)*(2*(cos t₁)*(cos θ) - (cos t₁) + 2*(sin t₁)*(sin θ) + 1)) * sin_sq_add_cos_sq t₁
  have hne : (sin θ * sin t₁) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero H.sin_ne H.sin_t1_ne)
  have := (mul_eq_zero.1 key).resolve_left hne
  linarith

theorem Fm_hh : Fm θ t₁ (hh θ t₁) = G1 θ t₁ := by rw [Fm, H.Am_h, G1]

theorem Fm_neg_hh : Fm θ t₁ (-hh θ t₁) = 0 := by rw [Fm, H.Am_neg_h, sub_self, zero_div]

theorem GG_mid {t : ℝ} (h1 : t₁ ≤ t) (h2 : t ≤ θ - t₁) : GG θ t₁ t = Gm θ t₁ (t - θ / 2) := by
  rw [GG, H.FF_mid (by linarith) (by linarith), Gm, Fm]; congr 2; ring_nf

/-- **The area identity** `∫₀^ψ ρ_β (cos t + cos 2t) = s ∫_{t₁}^ψ F G sin 2t`. -/
theorem core_identity :
    ∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * (cos u + cos (2 * u)) =
      sin θ * ∫ u in t₁..(θ - t₁), FF θ t₁ u * GG θ t₁ u * sin (2 * u) := by
  have hc1 : Continuous fun u => rho θ t₁ u * (cos u + cos (2 * u)) :=
    H.continuous_rho.mul (by fun_prop)
  have hc2 : Continuous fun u => FF θ t₁ u * GG θ t₁ u * sin (2 * u) :=
    (H.continuous_FF.mul H.continuous_GG).mul (by fun_prop)
  have h2u : ∀ u : ℝ, HasDerivAt (fun t : ℝ => 2 * t) 2 u := fun u => by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  rw [int_split hc1 0 t₁]
  -- phase I
  have hI : ∫ u in (0 : ℝ)..t₁, rho θ t₁ u * (cos u + cos (2 * u)) =
      sin t₁ / 2 + sin (2 * t₁) / 4 := by
    have e : ∫ u in (0 : ℝ)..t₁, rho θ t₁ u * (cos u + cos (2 * u)) =
        ∫ u in (0 : ℝ)..t₁, (cos u + cos (2 * u)) / 2 := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le H.t1_pos.le] at hr
      simp only [H.rho_I hr.2]; ring
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => sin u / 2 + sin (2 * u) / 4)
      (fun u _ => by
        have := ((hasDerivAt_sin u).div_const 2).add (((hasDerivAt_sin (2 * u)).comp u (h2u u)).div_const 4)
        exact this.congr_deriv (by ring))
      ((by fun_prop : Continuous fun u => (cos u + cos (2 * u)) / 2).intervalIntegrable _ _)]
    simp
  -- the core
  have hcore : (∫ u in t₁..(θ - t₁), rho θ t₁ u * (cos u + cos (2 * u))) -
      sin θ * ∫ u in t₁..(θ - t₁), FF θ t₁ u * GG θ t₁ u * sin (2 * u) =
      (PsiT θ (θ - t₁) (G1 θ t₁) 0 - PsiT θ t₁ 0 (G1 θ t₁)) / (6 * EE θ) := by
    have e0 : sin θ * ∫ u in t₁..(θ - t₁), FF θ t₁ u * GG θ t₁ u * sin (2 * u) =
        ∫ u in t₁..(θ - t₁), sin θ * (FF θ t₁ u * GG θ t₁ u * sin (2 * u)) :=
      (intervalIntegral.integral_const_mul _ _).symm
    have hc3 : Continuous fun u => sin θ * (FF θ t₁ u * GG θ t₁ u * sin (2 * u)) :=
      continuous_const.mul hc2
    rw [e0, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc3.intervalIntegrable _ _)]
    have hE := H.EE_pos
    have e : ∫ u in t₁..(θ - t₁), (rho θ t₁ u * (cos u + cos (2 * u)) -
        sin θ * (FF θ t₁ u * GG θ t₁ u * sin (2 * u))) =
        ∫ u in t₁..(θ - t₁), (6 * EE θ * ((1 + Fm θ t₁ (u - θ / 2)) / 2 * (cos u + cos (2 * u)) -
          sin θ * Fm θ t₁ (u - θ / 2) * Gm θ t₁ (u - θ / 2) * sin (2 * u))) / (6 * EE θ) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (by linarith [H.t1_lt])] at hr
      simp only [H.rho_core hr.1, H.FF_mid hr.1 hr.2, H.GG_mid hr.1 hr.2]
      field_simp
    have hd := fun u (_ : u ∈ uIcc t₁ (θ - t₁)) => H.hasDerivAt_Psic u
    have hint : IntervalIntegrable (fun u => 6 * EE θ * ((1 + Fm θ t₁ (u - θ / 2)) / 2 *
        (cos u + cos (2 * u)) - sin θ * Fm θ t₁ (u - θ / 2) * Gm θ t₁ (u - θ / 2) * sin (2 * u)))
        volume t₁ (θ - t₁) := by
      have hF : Continuous fun u => Fm θ t₁ (u - θ / 2) :=
        continuous_iff_continuousAt.2 fun u =>
          ((H.hasDerivAt_Fm (u - θ / 2)).comp_sub_const u (θ / 2)).continuousAt
      have hG : Continuous fun u => Gm θ t₁ (u - θ / 2) :=
        continuous_iff_continuousAt.2 fun u =>
          ((H.hasDerivAt_Gm (u - θ / 2)).comp_sub_const u (θ / 2)).continuousAt
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [e, intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have e1 : θ - t₁ - θ / 2 = hh θ t₁ := by unfold hh; ring
    have e2 : t₁ - θ / 2 = -hh θ t₁ := by unfold hh; ring
    have e3 : Gm θ t₁ (hh θ t₁) = 0 := by rw [Gm]; exact H.Fm_neg_hh
    have e4 : Gm θ t₁ (-hh θ t₁) = G1 θ t₁ := by rw [Gm, neg_neg]; exact H.Fm_hh
    simp only [e1, e2, e3, e4, H.Fm_hh, H.Fm_neg_hh]
  have hE := H.EE_pos
  rw [H.endpoint, neg_div, mul_div_cancel_left₀ _ (by positivity)] at hcore
  rw [hI]
  linarith

/-! ## The slice integrals -/

/-- `∫₀^ψ (2ρ_β - 1) X = ∫_{t₁}^ψ F X`: `2ρ_β - 1` vanishes on phase I and is `F` on the core. -/
theorem integral_two_rho_sub {X : ℝ → ℝ} (hX : Continuous X) :
    ∫ u in (0 : ℝ)..(θ - t₁), (2 * rho θ t₁ u - 1) * X u =
      ∫ u in t₁..(θ - t₁), FF θ t₁ u * X u := by
  have hc : Continuous fun u => (2 * rho θ t₁ u - 1) * X u := (by have := H.continuous_rho; fun_prop)
  rw [int_split hc 0 t₁]
  have h0 : ∫ u in (0 : ℝ)..t₁, (2 * rho θ t₁ u - 1) * X u = ∫ u in (0 : ℝ)..t₁, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le H.t1_pos.le] at hr
    simp only [H.rho_I hr.2]; ring
  have h1 : ∫ u in t₁..(θ - t₁), (2 * rho θ t₁ u - 1) * X u = ∫ u in t₁..(θ - t₁), FF θ t₁ u * X u := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by linarith [H.t1_lt])] at hr
    simp only [H.rho_core hr.1]; ring
  rw [h0, h1, intervalIntegral.integral_zero, zero_add]

/-- Reflection `u ↦ θ - u` maps `[t₁, θ/2]` onto `[θ/2, ψ]`. -/
theorem integral_reflect {k : ℝ → ℝ} :
    ∫ u in t₁..(θ / 2), k (θ - u) = ∫ u in (θ / 2)..(θ - t₁), k u := by
  rw [intervalIntegral.integral_comp_sub_left k θ, show θ - θ / 2 = θ / 2 by ring]

/-- An antisymmetric function about `θ/2` has integral zero over `[t₁, ψ]`. -/
theorem integral_antisym {k : ℝ → ℝ} (hanti : ∀ u, k (θ - u) = -k u) :
    ∫ u in t₁..(θ - t₁), k u = 0 := by
  have h := intervalIntegral.integral_comp_sub_left k θ (a := t₁) (b := θ - t₁)
  rw [sub_sub_cancel] at h
  simp only [hanti, intervalIntegral.integral_neg] at h
  linarith

/-- A symmetric function about `θ/2`: `∫_{t₁}^ψ k = 2 ∫_{θ/2}^ψ k`. -/
theorem integral_sym_half {k : ℝ → ℝ} (hk : Continuous k) (hsym : ∀ u, k (θ - u) = k u) :
    ∫ u in t₁..(θ - t₁), k u = 2 * ∫ u in (θ / 2)..(θ - t₁), k u := by
  rw [int_split hk t₁ (θ / 2)]
  have := H.integral_reflect (k := k)
  simp only [hsym] at this
  rw [this]; ring

theorem qx_sym (t : ℝ) : qx θ t₁ (θ - t) = 2 * x0 θ t₁ - qx θ t₁ t := by
  rw [qx, qx, x0, Q0, Q0, Y0_sub H.continuous_arm, cos_sub, sin_sub]
  have hτ := tan_half_mul_sin_add_cos H.sin_ne
  have hs := H.sin_ne
  rw [tan_half_eq hs]
  field_simp
  linear_combination (cos t) * sin_sq_add_cos_sq θ

/-- **The slice integrals of the three-phase sofa give the area (13.4).**  With
`ℓ = x₀ - E_D(0)₁`, integration by parts turns the three slice integrals into
`ℓ + ∫₀^ψ ρ_β cos² - s ∫_{t₁}^ψ F G sin t cos t` (using the symmetry of the core), and
`core_identity` finishes. -/
theorem slice_identity :
    2 * ((∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * sin u * (x0 θ t₁ - cx θ t₁ u)) -
      (∫ u in (0 : ℝ)..(θ - t₁), (1 - rho θ t₁ u) * sin u * (x0 θ t₁ - ex θ t₁ u)) -
      ∫ u in (θ / 2)..(θ - t₁),
        -(GG θ t₁ u * sin (θ - u) - FF θ t₁ u * sin u) * (x0 θ t₁ - qx θ t₁ u)) =
    ∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * (1 + cos u) := by
  have hρ := H.continuous_rho
  have hcx := H.continuous_cx
  have hcy := H.continuous_cy
  have hex := H.continuous_ex
  have hey := H.continuous_ey
  have hqx := H.continuous_qx
  have hqy := H.continuous_qy
  have hF := H.continuous_FF
  have hG := H.continuous_GG
  have hψ0 : 0 ≤ θ - t₁ := H.psi_pos.le
  -- (a) the cap
  have hA : (∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * sin u * (x0 θ t₁ - cx θ t₁ u)) -
      (∫ u in (0 : ℝ)..(θ - t₁), cy θ t₁ u * rho θ t₁ u * cos u) = x0 θ t₁ - cx θ t₁ 0 := by
    rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous fun u =>
      rho θ t₁ u * sin u * (x0 θ t₁ - cx θ t₁ u)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u => cy θ t₁ u * rho θ t₁ u * cos u).intervalIntegrable _ _),
      int_deriv (f := fun u => -(cy θ t₁ u * (x0 θ t₁ - cx θ t₁ u)))
        (fun u => ((H.hasDerivAt_cy u).mul ((hasDerivAt_const u (x0 θ t₁)).sub
          (H.hasDerivAt_cx u))).neg.congr_deriv (by simp only [Pi.sub_apply]; ring)) (by fun_prop)]
    simp only [H.cy_psi, H.cy_zero]; ring
  -- (b) the tail
  have hB : (∫ u in (0 : ℝ)..(θ - t₁), (1 - rho θ t₁ u) * sin u * (x0 θ t₁ - ex θ t₁ u)) -
      (∫ u in (0 : ℝ)..(θ - t₁), ey θ t₁ u * (1 - rho θ t₁ u) * cos u) =
      ey θ t₁ (θ - t₁) * (x0 θ t₁ - ex θ t₁ (θ - t₁)) := by
    rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous fun u =>
      (1 - rho θ t₁ u) * sin u * (x0 θ t₁ - ex θ t₁ u)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u => ey θ t₁ u * (1 - rho θ t₁ u) * cos u).intervalIntegrable _ _),
      int_deriv (f := fun u => ey θ t₁ u * (x0 θ t₁ - ex θ t₁ u))
        (fun u => ((H.hasDerivAt_ey u).mul ((hasDerivAt_const u (x0 θ t₁)).sub
          (H.hasDerivAt_ex u))).congr_deriv (by simp only [Pi.sub_apply]; ring)) (by fun_prop)]
    simp only [H.ey_zero]; ring
  -- (c) the core
  have hC : (∫ u in (θ / 2)..(θ - t₁),
        -(GG θ t₁ u * sin (θ - u) - FF θ t₁ u * sin u) * (x0 θ t₁ - qx θ t₁ u)) +
      (∫ u in (θ / 2)..(θ - t₁),
        qy θ t₁ u * -(GG θ t₁ u * cos (θ - u) + FF θ t₁ u * cos u)) =
      -(qy θ t₁ (θ - t₁) * (x0 θ t₁ - qx θ t₁ (θ - t₁))) := by
    rw [← intervalIntegral.integral_add ((by fun_prop : Continuous fun u =>
      -(GG θ t₁ u * sin (θ - u) - FF θ t₁ u * sin u) * (x0 θ t₁ - qx θ t₁ u)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u =>
        qy θ t₁ u * -(GG θ t₁ u * cos (θ - u) + FF θ t₁ u * cos u)).intervalIntegrable _ _),
      int_deriv (f := fun u => -(qy θ t₁ u * (x0 θ t₁ - qx θ t₁ u)))
        (fun u => ((H.hasDerivAt_qy u).mul ((hasDerivAt_const u (x0 θ t₁)).sub
          (H.hasDerivAt_qx u))).neg.congr_deriv (by simp only [Pi.sub_apply]; ring)) (by fun_prop)]
    simp only [H.qx_half]; ring
  -- (d) symmetrization of the core term
  have hD : ∫ u in t₁..(θ - t₁), qy θ t₁ u * -(GG θ t₁ u * cos (θ - u) + FF θ t₁ u * cos u) =
      2 * ∫ u in (θ / 2)..(θ - t₁), qy θ t₁ u * -(GG θ t₁ u * cos (θ - u) + FF θ t₁ u * cos u) :=
    H.integral_sym_half (by fun_prop) fun u => by
      simp only [H.qy_sym, GG, sub_sub_cancel]; ring
  -- (e) the antisymmetric part vanishes
  have hE : ∫ u in t₁..(θ - t₁), qy θ t₁ u * (FF θ t₁ u * cos u - GG θ t₁ u * cos (θ - u)) = 0 :=
    H.integral_antisym fun u => by
      simp only [H.qy_sym, GG, sub_sub_cancel]; ring
  -- (f) the outer and tail terms
  have hF' : (∫ u in (0 : ℝ)..(θ - t₁), cy θ t₁ u * rho θ t₁ u * cos u) -
      (∫ u in (0 : ℝ)..(θ - t₁), ey θ t₁ u * (1 - rho θ t₁ u) * cos u) =
      (∫ u in (0 : ℝ)..(θ - t₁), (2 * rho θ t₁ u - 1) * (cy θ t₁ u * cos u)) +
      ∫ u in (0 : ℝ)..(θ - t₁), (1 - rho θ t₁ u) * cos u ^ 2 :=
    int_sub_eq_add (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun u _ => by
      simp only [ey]; ring
  -- (g) `2ρ - 1 = F` on the core
  have hG1 := H.integral_two_rho_sub (X := fun u => cy θ t₁ u * cos u) (by fun_prop)
  have hG2 := H.integral_two_rho_sub (X := fun u => cos u ^ 2) (by fun_prop)
  -- (h) the core pointwise identity
  have hH : (∫ u in t₁..(θ - t₁), FF θ t₁ u * (cy θ t₁ u * cos u)) +
      (∫ u in t₁..(θ - t₁), qy θ t₁ u * -(GG θ t₁ u * cos (θ - u) + FF θ t₁ u * cos u) / 2) =
      (∫ u in t₁..(θ - t₁), qy θ t₁ u * (FF θ t₁ u * cos u - GG θ t₁ u * cos (θ - u)) / 2) +
      ∫ u in t₁..(θ - t₁), (FF θ t₁ u * cos u ^ 2 - sin θ * (FF θ t₁ u * GG θ t₁ u * sin u * cos u)) :=
    int_add_eq_add (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun u hu => by
      rw [uIcc_of_le (by linarith [H.t1_lt])] at hu
      have e := H.qy_eq (t := u) (by linarith [hu.1, H.t1_pos]) hu.2
      rw [ey] at e
      have : cy θ t₁ u = qy θ t₁ u + cos u - sin θ * GG θ t₁ u * sin u := by linarith
      rw [this]; ring
  -- (i) split the last integral, and the halves
  have hI1 : ∫ u in t₁..(θ - t₁), (FF θ t₁ u * cos u ^ 2 -
      sin θ * (FF θ t₁ u * GG θ t₁ u * sin u * cos u)) =
      (∫ u in t₁..(θ - t₁), FF θ t₁ u * cos u ^ 2) -
        sin θ * ∫ u in t₁..(θ - t₁), FF θ t₁ u * GG θ t₁ u * sin u * cos u := by
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun u =>
      FF θ t₁ u * cos u ^ 2).intervalIntegrable _ _) ((by fun_prop : Continuous fun u =>
      sin θ * (FF θ t₁ u * GG θ t₁ u * sin u * cos u)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hI2 : ∫ u in t₁..(θ - t₁), qy θ t₁ u * -(GG θ t₁ u * cos (θ - u) + FF θ t₁ u * cos u) / 2 =
      (∫ u in t₁..(θ - t₁), qy θ t₁ u * -(GG θ t₁ u * cos (θ - u) + FF θ t₁ u * cos u)) / 2 :=
    intervalIntegral.integral_div _ _
  have hI3 : ∫ u in t₁..(θ - t₁), qy θ t₁ u * (FF θ t₁ u * cos u - GG θ t₁ u * cos (θ - u)) / 2 =
      (∫ u in t₁..(θ - t₁), qy θ t₁ u * (FF θ t₁ u * cos u - GG θ t₁ u * cos (θ - u))) / 2 :=
    intervalIntegral.integral_div _ _
  -- (j) the identity, in terms of `cos²` and `sin cos`
  have hJ := H.core_identity
  have hJ1a : (∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * (cos u + cos (2 * u))) +
      (∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u) =
      (∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * cos u) +
        ∫ u in (0 : ℝ)..(θ - t₁), 2 * (rho θ t₁ u * cos u ^ 2) :=
    int_add_eq_add (by fun_prop) hρ (by fun_prop) (by fun_prop) fun u _ => by
      rw [cos_two_mul]; ring
  have hJ1b : (∫ u in (0 : ℝ)..(θ - t₁), (1 - rho θ t₁ u) * cos u ^ 2) +
      (∫ u in (0 : ℝ)..(θ - t₁), (2 * rho θ t₁ u - 1) * cos u ^ 2) =
      (∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * cos u ^ 2) + ∫ u in (0 : ℝ)..(θ - t₁), (0 : ℝ) :=
    int_add_eq_add (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun u _ => by ring
  rw [intervalIntegral.integral_zero, add_zero] at hJ1b
  rw [intervalIntegral.integral_const_mul] at hJ1a
  have hJ2 : ∫ u in t₁..(θ - t₁), FF θ t₁ u * GG θ t₁ u * sin (2 * u) =
      2 * ∫ u in t₁..(θ - t₁), FF θ t₁ u * GG θ t₁ u * sin u * cos u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [sin_two_mul]; ring
  have hK := H.x0_sub_cx0
  have hL : ∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * (1 + cos u) =
      (∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u) + ∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * cos u := by
    rw [← intervalIntegral.integral_add (hρ.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u => rho θ t₁ u * cos u).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [H.qy_psi, H.qx_psi] at hC
  rw [hJ2] at hJ
  have hsP : sin θ * (2 * ∫ u in t₁..(θ - t₁), FF θ t₁ u * GG θ t₁ u * sin u * cos u) =
      2 * (sin θ * ∫ u in t₁..(θ - t₁), FF θ t₁ u * GG θ t₁ u * sin u * cos u) := by ring
  rw [hsP] at hJ
  linarith

end Hyp

end AngledSofa.ThreeSofa
