import SofaProof.FivePhase.StepThree

/-!
# The closed form of `N` and the partial derivatives of `T` and `N`

The analog of `Tres_eq_TC` for the residual `N` (`Nres_eq_NC`), and the partial derivatives of
`T` and `N` in `φ` and `ψ` along `d = dOf θ φ ψ` (the formulas (A.2) of Lemma A.2.1, written
in the offset `d = s F(φ)` instead of the displacement `κ`).
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral Set

/-- The closed form of `N` for the offset `d`. -/
def NC (θ φ ψ d : ℝ) : ℝ :=
  (d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) -
    midArm θ φ d ψ * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2) - d * cos θ / 2 +
    (sin (ψ - φ) / 2 - sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2 + sin (ψ + φ) - sin θ / 2)

/-- **The closed form of `N`**. -/
theorem Ngen_eq_NC {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) (d : ℝ) :
    (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (x + φ)) - d * cos θ = NC θ φ ψ d := by
  set k := cos θ / sin θ with hk
  set m := midArm θ φ d
  set G4 : ℝ → ℝ := fun x => d * Bcoef θ φ ψ x + Ccoef θ φ ψ x with hG4
  have hG4θψ : G4 (θ - ψ) = m (θ - ψ) := by
    simp only [hG4, Bcoef, Ccoef, linODE_self, m, midArm]; ring
  have hFx1 : ∀ x, x ≤ θ - ψ → Fx θ φ ψ d x = m x / sin θ := by
    intro x hx; rw [Fx, if_pos hx]; rfl
  have hFx4 : ∀ x, θ - ψ ≤ x → Fx θ φ ψ d x = G4 x / sin θ := by
    intro x hx
    rcases hx.lt_or_eq with hlt | heq
    · rw [Fx, if_neg (not_le.mpr hlt)]
    · rw [← heq, hFx1 _ le_rfl, hG4θψ]
  have hG4' : ∀ x, HasDerivAt G4 (k * G4 x + (m (θ - x) / (2 * sin θ) + 1 / 2)) x := by
    intro x
    have hB := hasDerivAt_linODE k (r := fun x => exp (k * (θ - x - φ)) / (2 * sin θ))
      (by fun_prop) (θ - ψ) (exp (k * (θ - ψ - φ))) x
    have hC := hasDerivAt_linODE k (r := fun x => F0 θ φ (θ - x) / (2 * sin θ) + 1 / 2)
      (by have := continuous_F0 θ φ; fun_prop) (θ - ψ) (F0 θ φ (θ - ψ)) x
    refine ((hB.const_mul d).add hC).congr_deriv ?_
    simp only [hG4, Bcoef, Ccoef, m, midArm, k]
    ring
  have hm' : ∀ x, HasDerivAt m (k * m x + 1) x := hasDerivAt_midArm θ φ d
  have hmc : Continuous m := continuous_midArm θ φ d
  have hF : Continuous (Fx θ φ ψ d) := continuous_Fx θ φ ψ d
  have hm0 : m φ = d := midArm_self θ φ d
  have hNC : NC θ φ ψ d = G4 (θ - φ) - m ψ * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2) -
      d * cos θ / 2 + (sin (ψ - φ) / 2 - sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2 + sin (ψ + φ) -
        sin θ / 2) := rfl
  clear_value G4 m
  rw [hNC]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ - ψ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have I1 : ∫ x in ψ..θ - ψ, (Fx θ φ ψ d x - 1) * cos (x + φ) =
      (m (θ - ψ) * cos (θ - φ - (θ - ψ)) + sin (θ - φ - (θ - ψ)) - sin (θ - ψ + φ)) -
        (m ψ * cos (θ - φ - ψ) + sin (θ - φ - ψ) - sin (ψ + φ)) := by
    rw [intervalIntegral.integral_congr (g := fun x => (m x / sin θ - 1) * cos (x + φ))
      fun x hx => by
        rw [uIcc_of_le hψ] at hx
        simp only; rw [hFx1 x hx.2]]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => m x * cos (θ - φ - x) + sin (θ - φ - x) - sin (x + φ)) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h2 : HasDerivAt (fun x => cos (θ - φ - x)) (-sin (θ - φ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub _).cos
    have h3 : HasDerivAt (fun x => sin (θ - φ - x)) (cos (θ - φ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub _).sin
    have h4 : HasDerivAt (fun x => sin (x + φ)) (cos (x + φ) * 1) x :=
      ((hasDerivAt_id' x).add_const _).sin
    refine (((hm' x).mul h2).add h3 |>.sub h4).congr_deriv ?_
    have e : cos (x + φ) = cos θ * cos (θ - φ - x) + sin θ * sin (θ - φ - x) := by
      rw [← cos_sub]; ring_nf
    rw [e, hk]
    field_simp
    ring
  have I4 : ∫ x in θ - ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (x + φ) =
      (G4 (θ - φ) * cos (θ - φ - (θ - φ)) + m (θ - (θ - φ)) * cos (θ - φ + φ) / 2 -
          sin (θ - φ + φ) / 2 + sin (θ - φ - (θ - φ)) / 2) -
        (G4 (θ - ψ) * cos (θ - φ - (θ - ψ)) + m (θ - (θ - ψ)) * cos (θ - ψ + φ) / 2 -
          sin (θ - ψ + φ) / 2 + sin (θ - φ - (θ - ψ)) / 2) := by
    rw [intervalIntegral.integral_congr (g := fun x => (G4 x / sin θ - 1) * cos (x + φ))
      fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx
        simp only; rw [hFx4 x hx.1]]
    have hG4c : Continuous G4 :=
      continuous_iff_continuousAt.mpr fun x => (hG4' x).continuousAt
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => G4 x * cos (θ - φ - x) + m (θ - x) * cos (x + φ) / 2 -
        sin (x + φ) / 2 + sin (θ - φ - x) / 2) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h2 : HasDerivAt (fun x => cos (θ - φ - x)) (-sin (θ - φ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub _).cos
    have h3 : HasDerivAt (fun x => sin (θ - φ - x)) (cos (θ - φ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub _).sin
    have h4 : HasDerivAt (fun x => sin (x + φ)) (cos (x + φ) * 1) x :=
      ((hasDerivAt_id' x).add_const _).sin
    have h6 : HasDerivAt (fun x => cos (x + φ)) (-sin (x + φ) * 1) x :=
      ((hasDerivAt_id' x).add_const _).cos
    have h5 : HasDerivAt (fun x => m (θ - x)) ((k * m (θ - x) + 1) * -1) x :=
      (hm' (θ - x)).comp x ((hasDerivAt_id' x).const_sub θ)
    refine (((((hG4' x).mul h2).add ((h5.mul h6).div_const 2)).sub
      (h4.div_const 2)).add (h3.div_const 2)).congr_deriv ?_
    have e1 : cos (x + φ) = cos θ * cos (θ - φ - x) + sin θ * sin (θ - φ - x) := by
      rw [← cos_sub]; ring_nf
    have e2 : cos (θ - φ - x) = cos θ * cos (x + φ) + sin θ * sin (x + φ) := by
      rw [← cos_sub]; ring_nf
    rw [hk]
    field_simp
    linear_combination (-2 * G4 x) * e1 + m (θ - x) * e2
  rw [I1, I4, hG4θψ]
  have a1 : θ - φ - (θ - ψ) = ψ - φ := by ring
  have a2 : θ - ψ + φ = θ + φ - ψ := by ring
  have a3 : θ - (θ - ψ) = ψ := by ring
  rw [a1, a2, a3, sub_self, sub_sub_cancel, sub_add_cancel, hm0]
  simp only [sin_zero, cos_zero]
  ring

/-- **The closed form of `N`** (with `d = dOf θ φ ψ`). -/
theorem Nres_eq_NC {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    Nres θ φ ψ = NC θ φ ψ (dOf θ φ ψ) :=
  Ngen_eq_NC hs hφψ hψ _

/-! ## Derivatives in `ψ` -/

/-- Moving the starting time of `linODE`. -/
theorem hasDerivAt_linODE_start (k : ℝ) {r : ℝ → ℝ} (hr : Continuous r) {A : ℝ → ℝ}
    {A' t₀ : ℝ} (hA : HasDerivAt A A' t₀) (t : ℝ) :
    HasDerivAt (fun t₀ => linODE k r t₀ (A t₀) t)
      (exp (k * (t - t₀)) * (A' - k * A t₀ - r t₀)) t₀ := by
  simp only [linODE_def]
  have hg : Continuous fun x => exp (k * (t - x)) * r x := by fun_prop
  have hI : HasDerivAt (fun u => ∫ x in u..t, exp (k * (t - x)) * r x)
      (-(exp (k * (t - t₀)) * r t₀)) t₀ :=
    (intervalIntegral.integral_hasStrictDerivAt_left (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).hasDerivAt
  have hE : HasDerivAt (fun u => exp (k * (t - u))) (exp (k * (t - t₀)) * (k * -1)) t₀ := by
    have := (((hasDerivAt_id' t₀).const_sub t).const_mul k).exp
    simpa using this
  refine ((hE.mul hA).add hI).congr_deriv ?_
  ring

/-- `ψ ↦ B(θ - φ)`. -/
theorem hasDerivAt_Bdiag_psi (θ φ ψ : ℝ) :
    HasDerivAt (fun ψ => Bcoef θ φ ψ (θ - φ))
      (exp (cos θ / sin θ * (ψ - φ)) ^ 2 / (2 * sin θ)) ψ := by
  set k := cos θ / sin θ
  have hA : HasDerivAt (fun y => exp (k * (y - φ))) (exp (k * (θ - ψ - φ)) * (k * 1)) (θ - ψ) :=
    (((hasDerivAt_id' (θ - ψ)).sub_const φ).const_mul k).exp
  have h := (hasDerivAt_linODE_start k (r := fun x => exp (k * (θ - x - φ)) / (2 * sin θ))
    (by fun_prop) hA (θ - φ)).comp ψ ((hasDerivAt_id' ψ).const_sub θ)
  refine h.congr_deriv ?_
  have e1 : exp (k * (θ - φ - (θ - ψ))) = exp (k * (ψ - φ)) := by ring_nf
  have e2 : exp (k * (θ - (θ - ψ) - φ)) = exp (k * (ψ - φ)) := by ring_nf
  simp only [e1, e2]
  ring

/-- `ψ ↦ C(θ - φ)`. -/
theorem hasDerivAt_Cdiag_psi (θ φ ψ : ℝ) :
    HasDerivAt (fun ψ => Ccoef θ φ ψ (θ - φ))
      (-(exp (cos θ / sin θ * (ψ - φ)) * (1 / 2 - F0 θ φ ψ / (2 * sin θ)))) ψ := by
  set k := cos θ / sin θ
  have h := (hasDerivAt_linODE_start k (r := fun x => F0 θ φ (θ - x) / (2 * sin θ) + 1 / 2)
    (by have := continuous_F0 θ φ; fun_prop) (hasDerivAt_F0 θ φ (θ - ψ)) (θ - φ)).comp ψ
    ((hasDerivAt_id' ψ).const_sub θ)
  refine h.congr_deriv ?_
  have e1 : exp (k * (θ - φ - (θ - ψ))) = exp (k * (ψ - φ)) := by ring_nf
  simp only [e1, sub_sub_cancel]
  ring

/-- `ψ ↦ d = dOf θ φ ψ`: `d_ψ = e^{kℓ} (s F(ψ) - s) sin φ / (2 s m)`. -/
theorem hasDerivAt_dOf_psi {θ φ ψ : ℝ} (hs : sin θ ≠ 0)
    (hm : sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ ≠ 0) :
    HasDerivAt (fun ψ => dOf θ φ ψ)
      (exp (cos θ / sin θ * (ψ - φ)) * (midArm θ φ (dOf θ φ ψ) ψ - sin θ) * sin φ /
        (2 * sin θ * (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ))) ψ := by
  have hR : HasDerivAt (fun ψ => Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2)
      _ ψ := (((hasDerivAt_Cdiag_psi θ φ ψ).mul_const (sin φ)).add_const _).add_const _
  have hM : HasDerivAt (fun ψ => sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ) _ ψ :=
    ((hasDerivAt_Bdiag_psi θ φ ψ).mul_const (sin φ)).const_sub _
  refine (hR.div hM hm).congr_deriv ?_
  rw [midArm, dOf]
  set B := Bcoef θ φ ψ (θ - φ)
  set C := Ccoef θ φ ψ (θ - φ)
  set m := sin (θ - φ) - B * sin φ with hm_def
  set e := exp (cos θ / sin θ * (ψ - φ))
  field_simp
  ring

/-! ## Partial derivatives of the closed forms -/

/-- `ψ`-derivative of `TC` along a curve `d = A(ψ)`:
`T_ψ = A' T_d + h B_T` with `h = 1 - F(ψ)`, `B_T = sin σ - ½ sin ℓ`. -/
theorem hasDerivAt_TC_psi {θ φ ψ A' : ℝ} {A : ℝ → ℝ} (hs : sin θ ≠ 0) (hA : HasDerivAt A A' ψ) :
    HasDerivAt (fun ψ => TC θ φ ψ (A ψ))
      (A' * (exp (cos θ / sin θ * (ψ - φ)) * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) -
          sin θ / 2) +
        (1 - midArm θ φ (A ψ) ψ / sin θ) * (sin (φ + ψ) - sin (ψ - φ) / 2)) ψ := by
  set k := cos θ / sin θ with hk
  have e : (fun ψ => TC θ φ ψ (A ψ)) = fun ψ =>
      (exp (k * (ψ - φ)) * A ψ + F0 θ φ ψ) * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) -
        A ψ * sin θ / 2 + (cos (ψ - φ) / 2 - cos (θ - φ - ψ) - cos (ψ + φ) + 1 / 2 +
          cos θ / 2 + cos (θ + φ - ψ) / 2) := rfl
  rw [e]
  have l1 : HasDerivAt (fun ψ => θ - φ - ψ) (-1) ψ := by
    simpa using (hasDerivAt_id' ψ).const_sub (θ - φ)
  have l2 : HasDerivAt (fun ψ => θ + φ - ψ) (-1) ψ := by
    simpa using (hasDerivAt_id' ψ).const_sub (θ + φ)
  have l3 : HasDerivAt (fun ψ => ψ - φ) 1 ψ := by
    simpa using (hasDerivAt_id' ψ).sub_const φ
  have l4 : HasDerivAt (fun ψ => ψ + φ) 1 ψ := by
    simpa using (hasDerivAt_id' ψ).add_const φ
  have hE : HasDerivAt (fun ψ => exp (k * (ψ - φ))) (exp (k * (ψ - φ)) * (k * 1)) ψ :=
    (l3.const_mul k).exp
  have hM := (hE.mul hA).add (hasDerivAt_F0 θ φ ψ)
  have hS := l1.sin.sub (l2.sin.div_const 2)
  have hC := ((((l3.cos.div_const 2).sub l1.cos).sub l4.cos).add_const (1 / 2)).add_const
    (cos θ / 2) |>.add (l2.cos.div_const 2)
  refine (((hM.mul hS).sub ((hA.mul_const (sin θ)).div_const 2)).add hC).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, midArm]
  have a1 : sin (θ - φ - ψ) = sin θ * cos (φ + ψ) - cos θ * sin (φ + ψ) := by
    rw [← sin_sub]; ring_nf
  have a2 : sin (θ + φ - ψ) = sin θ * cos (ψ - φ) - cos θ * sin (ψ - φ) := by
    rw [← sin_sub]; ring_nf
  have a3 : cos (θ - φ - ψ) = cos θ * cos (φ + ψ) + sin θ * sin (φ + ψ) := by
    rw [← cos_sub]; ring_nf
  have a4 : cos (θ + φ - ψ) = cos θ * cos (ψ - φ) + sin θ * sin (ψ - φ) := by
    rw [← cos_sub]; ring_nf
  have a5 : ψ + φ = φ + ψ := by ring
  rw [a1, a2, a3, a4, a5, hk]
  field_simp
  linear_combination (exp (cos θ * (ψ - φ) / sin θ) * A ψ + F0 θ φ ψ) *
    (sin (ψ - φ) - 2 * sin (φ + ψ)) * sin_sq_add_cos_sq θ

/-- The `φ`-derivative of `T` at fixed `κ` is `N - b` (`T_φ = N - s v` in Lemma A.2.1). -/
theorem TC_phi_bracket {θ φ ψ A : ℝ} (hs : sin θ ≠ 0) :
    midArm θ φ A ψ * (-cos (θ - φ - ψ) - cos (θ + φ - ψ) / 2) -
        (cos θ / sin θ * A + 1) * sin θ / 2 +
        (sin (ψ - φ) / 2 - sin (θ - φ - ψ) + sin (ψ + φ) - sin (θ + φ - ψ) / 2) =
      NC θ φ ψ A - (A * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) := by
  rw [NC]
  field_simp
  ring

/-- `ψ`-derivative of `NC` along a curve `d = A(ψ)`:
`N_ψ = A' N_d + h B_N` with `B_N = cos σ + ½ (cos ℓ - e^{kℓ})`. -/
theorem hasDerivAt_NC_psi {θ φ ψ A' : ℝ} {A : ℝ → ℝ} (hs : sin θ ≠ 0) (hA : HasDerivAt A A' ψ) :
    HasDerivAt (fun ψ => NC θ φ ψ (A ψ))
      (A' * (Bcoef θ φ ψ (θ - φ) -
          exp (cos θ / sin θ * (ψ - φ)) * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2) - cos θ / 2) +
        (1 - midArm θ φ (A ψ) ψ / sin θ) *
          (cos (φ + ψ) + (cos (ψ - φ) - exp (cos θ / sin θ * (ψ - φ))) / 2)) ψ := by
  set k := cos θ / sin θ with hk
  have e : (fun ψ => NC θ φ ψ (A ψ)) = fun ψ =>
      (A ψ * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) -
        (exp (k * (ψ - φ)) * A ψ + F0 θ φ ψ) * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2) -
        A ψ * cos θ / 2 + (sin (ψ - φ) / 2 - sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2 +
          sin (ψ + φ) - sin θ / 2) := rfl
  rw [e]
  have l1 : HasDerivAt (fun ψ => θ - φ - ψ) (-1) ψ := by
    simpa using (hasDerivAt_id' ψ).const_sub (θ - φ)
  have l2 : HasDerivAt (fun ψ => θ + φ - ψ) (-1) ψ := by
    simpa using (hasDerivAt_id' ψ).const_sub (θ + φ)
  have l3 : HasDerivAt (fun ψ => ψ - φ) 1 ψ := by
    simpa using (hasDerivAt_id' ψ).sub_const φ
  have l4 : HasDerivAt (fun ψ => ψ + φ) 1 ψ := by
    simpa using (hasDerivAt_id' ψ).add_const φ
  have hE : HasDerivAt (fun ψ => exp (k * (ψ - φ))) (exp (k * (ψ - φ)) * (k * 1)) ψ :=
    (l3.const_mul k).exp
  have hM := (hE.mul hA).add (hasDerivAt_F0 θ φ ψ)
  have hb := (hA.mul (hasDerivAt_Bdiag_psi θ φ ψ)).add (hasDerivAt_Cdiag_psi θ φ ψ)
  have hS := l1.cos.add (l2.cos.div_const 2)
  have hC := (((((l3.sin.div_const 2).sub l1.sin).sub (l2.sin.div_const 2)).add l4.sin).sub_const
    (sin θ / 2))
  refine (((hb.sub (hM.mul hS)).sub ((hA.mul_const (cos θ)).div_const 2)).add hC).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, midArm]
  have a1 : sin (θ - φ - ψ) = sin θ * cos (φ + ψ) - cos θ * sin (φ + ψ) := by
    rw [← sin_sub]; ring_nf
  have a2 : sin (θ + φ - ψ) = sin θ * cos (ψ - φ) - cos θ * sin (ψ - φ) := by
    rw [← sin_sub]; ring_nf
  have a3 : cos (θ - φ - ψ) = cos θ * cos (φ + ψ) + sin θ * sin (φ + ψ) := by
    rw [← cos_sub]; ring_nf
  have a4 : cos (θ + φ - ψ) = cos θ * cos (ψ - φ) + sin θ * sin (ψ - φ) := by
    rw [← cos_sub]; ring_nf
  have a5 : ψ + φ = φ + ψ := by ring
  rw [a1, a2, a3, a4, a5, hk]
  field_simp
  linear_combination -(exp (cos θ * (ψ - φ) / sin θ) * A ψ + F0 θ φ ψ) *
    (2 * cos (φ + ψ) + cos (ψ - φ)) * sin_sq_add_cos_sq θ

/-- `φ`-derivative of `NC` along a curve `d = A(φ)` with `A' = k A + 1 + Q`:
`N_φ = Q N_d - T - (d + b c) / s` (Lemma A.2.1: `∂_φ W = i W - u - v e^{iθ}` at fixed `κ`). -/
theorem hasDerivAt_NC_phi {θ ψ φ Q : ℝ} {A : ℝ → ℝ} (hs : sin θ ≠ 0)
    (hA : HasDerivAt A (cos θ / sin θ * A φ + 1 + Q) φ) :
    HasDerivAt (fun φ => NC θ φ ψ (A φ))
      (Q * (Bcoef θ φ ψ (θ - φ) -
          exp (cos θ / sin θ * (ψ - φ)) * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2) - cos θ / 2) -
        TC θ φ ψ (A φ) -
        (A φ + (A φ * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) * cos θ) / sin θ) φ := by
  set k := cos θ / sin θ with hk
  have e : (fun φ => NC θ φ ψ (A φ)) = fun φ =>
      (A φ * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) -
        (exp (k * (ψ - φ)) * A φ + F0 θ φ ψ) * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2) -
        A φ * cos θ / 2 + (sin (ψ - φ) / 2 - sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2 +
          sin (ψ + φ) - sin θ / 2) := rfl
  rw [e]
  have l1 : HasDerivAt (fun φ => θ - φ - ψ) (-1) φ := by
    simpa using ((hasDerivAt_id' φ).const_sub θ).sub_const ψ
  have l2 : HasDerivAt (fun φ => θ + φ - ψ) 1 φ := by
    simpa using ((hasDerivAt_id' φ).const_add θ).sub_const ψ
  have l3 : HasDerivAt (fun φ => ψ - φ) (-1) φ := by
    simpa using (hasDerivAt_id' φ).const_sub ψ
  have l4 : HasDerivAt (fun φ => ψ + φ) 1 φ := by
    simpa using (hasDerivAt_id' φ).const_add ψ
  have hE : HasDerivAt (fun φ => exp (k * (ψ - φ))) (exp (k * (ψ - φ)) * (k * -1)) φ :=
    (l3.const_mul k).exp
  have hM := (hE.mul hA).add (hasDerivAt_F0_left θ ψ φ)
  have hb := (hA.mul (hasDerivAt_Bdiag θ ψ φ)).add (hasDerivAt_Cdiag θ ψ φ)
  have hS := l1.cos.add (l2.cos.div_const 2)
  have hC := (((((l3.sin.div_const 2).sub l1.sin).sub (l2.sin.div_const 2)).add l4.sin).sub_const
    (sin θ / 2))
  refine (((hb.sub (hM.mul hS)).sub ((hA.mul_const (cos θ)).div_const 2)).add hC).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, TC, midArm]
  have a1 : sin (θ - φ - ψ) = sin θ * cos (φ + ψ) - cos θ * sin (φ + ψ) := by
    rw [← sin_sub]; ring_nf
  have a2 : sin (θ + φ - ψ) = sin θ * cos (ψ - φ) - cos θ * sin (ψ - φ) := by
    rw [← sin_sub]; ring_nf
  have a3 : cos (θ - φ - ψ) = cos θ * cos (φ + ψ) + sin θ * sin (φ + ψ) := by
    rw [← cos_sub]; ring_nf
  have a4 : cos (θ + φ - ψ) = cos θ * cos (ψ - φ) + sin θ * sin (ψ - φ) := by
    rw [← cos_sub]; ring_nf
  have a5 : ψ + φ = φ + ψ := by ring
  rw [a1, a2, a3, a4, a5, hk]
  field_simp
  linear_combination (-A φ) * sin_sq_add_cos_sq θ

end AngledSofa.FivePhase
