import SofaProof.FivePhase.EdgeZero

/-!
# Closed forms and `φ`-derivatives of the residuals

For fixed `ψ` we express the rotated residual `T(φ, ψ)` of Section 10.5 in closed form in
terms of the offset `d = f(φ) - τ` (`Tres_eq_TC`), by integrating the arm equations of
phases II–IV against `sin (x + φ)` (the same primitives as in Step 4 of Section A.2.1).
We also differentiate the offset `d = dOf θ φ ψ` of (P) in `φ` (`hasDerivAt_dOf`).  These
are the ingredients of Step 3 of Section A.2.1.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral Set

/-! ## Flow property of `linODE` -/

/-- Restarting the solution of `f' = k f + r` at `t₁` does not change it. -/
theorem linODE_restart (k : ℝ) {r : ℝ → ℝ} (hr : Continuous r) (t₀ t₁ a t : ℝ) :
    linODE k r t₁ (linODE k r t₀ a t₁) t = linODE k r t₀ a t := by
  simp only [linODE_def]
  have e : exp (k * (t - t₁)) * ∫ x in t₀..t₁, exp (k * (t₁ - x)) * r x =
      ∫ x in t₀..t₁, exp (k * (t - x)) * r x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← mul_assoc, ← exp_add]
    ring_nf
  have e2 : exp (k * (t - t₁)) * exp (k * (t₁ - t₀)) = exp (k * (t - t₀)) := by
    rw [← exp_add]; ring_nf
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := t₀) (b := t₁) (c := t)
    (f := fun x => exp (k * (t - x)) * r x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← e, ← e2]
  ring

/-- `F₀` started at `a`, restarted at `b`. -/
theorem F0_split (θ a b x : ℝ) :
    F0 θ a x = exp (cos θ / sin θ * (x - b)) * F0 θ a b + F0 θ b x := by
  rw [F0, ← linODE_restart _ continuous_const a b, linODE_initial]
  rfl

theorem exp_sub_eq (k y φ : ℝ) : exp (k * (y - φ)) = exp (-(k * φ)) * exp (k * (y - 0)) := by
  rw [← exp_add]; ring_nf

/-- `B` scales with `e^{-k φ}`. -/
theorem Bcoef_eq (θ φ ψ t : ℝ) :
    Bcoef θ φ ψ t = exp (-(cos θ / sin θ * φ)) * Bcoef θ 0 ψ t := by
  rw [Bcoef, Bcoef, ← linODE_const_mul]
  congr 1
  · funext x; rw [exp_sub_eq _ (θ - x) φ]; ring
  · rw [exp_sub_eq _ (θ - ψ) φ]

/-- `F₀` started at `φ`, in terms of `F₀` started at `0`. -/
theorem F0_eq (θ φ y : ℝ) :
    F0 θ φ y = F0 θ 0 y + -(exp (-(cos θ / sin θ * φ)) * F0 θ 0 φ) *
      exp (cos θ / sin θ * (y - 0)) := by
  rw [F0_split θ 0 φ y, exp_sub_eq _ y φ]
  ring

/-- `C` in terms of the data started at `0`. -/
theorem Ccoef_eq (θ φ ψ t : ℝ) :
    Ccoef θ φ ψ t = Ccoef θ 0 ψ t + -(exp (-(cos θ / sin θ * φ)) * F0 θ 0 φ) *
      Bcoef θ 0 ψ t := by
  rw [Ccoef, Ccoef, Bcoef, ← linODE_const_mul, ← linODE_add _
    (by have := continuous_F0 θ 0; fun_prop) (by fun_prop)]
  congr 1
  · funext x; rw [F0_eq θ φ (θ - x)]; ring
  · rw [F0_eq θ φ (θ - ψ)]

/-! ## Derivatives in `φ` -/

theorem hasDerivAt_Bcoef_zero (θ ψ x : ℝ) :
    HasDerivAt (Bcoef θ 0 ψ) (cos θ / sin θ * Bcoef θ 0 ψ x +
      exp (cos θ / sin θ * (θ - x - 0)) / (2 * sin θ)) x :=
  hasDerivAt_linODE _ (by fun_prop) _ _ _

theorem hasDerivAt_Ccoef_zero (θ ψ x : ℝ) :
    HasDerivAt (Ccoef θ 0 ψ) (cos θ / sin θ * Ccoef θ 0 ψ x +
      (F0 θ 0 (θ - x) / (2 * sin θ) + 1 / 2)) x :=
  hasDerivAt_linODE _ (by have := continuous_F0 θ 0; fun_prop) _ _ _

theorem exp_neg_mul_exp (k θ φ : ℝ) : exp (-(k * φ)) * exp (k * (θ - (θ - φ) - 0)) = 1 := by
  rw [← exp_add]; ring_nf; simp

/-- `φ ↦ B(θ - φ)` (with data started at `φ`). -/
theorem hasDerivAt_Bdiag (θ ψ φ : ℝ) :
    HasDerivAt (fun φ => Bcoef θ φ ψ (θ - φ))
      (-2 * (cos θ / sin θ) * Bcoef θ φ ψ (θ - φ) - 1 / (2 * sin θ)) φ := by
  have e : (fun φ => Bcoef θ φ ψ (θ - φ)) =
      fun φ => exp (-(cos θ / sin θ * φ)) * Bcoef θ 0 ψ (θ - φ) :=
    funext fun φ => Bcoef_eq θ φ ψ (θ - φ)
  rw [e]
  have h1 : HasDerivAt (fun φ => exp (-(cos θ / sin θ * φ)))
      (exp (-(cos θ / sin θ * φ)) * -(cos θ / sin θ * 1)) φ :=
    ((hasDerivAt_id' φ).const_mul _).neg.exp
  have h2 : HasDerivAt (fun φ => Bcoef θ 0 ψ (θ - φ)) _ φ :=
    (hasDerivAt_Bcoef_zero θ ψ (θ - φ)).comp φ ((hasDerivAt_id' φ).const_sub θ)
  refine (h1.mul h2).congr_deriv ?_
  rw [Bcoef_eq θ φ ψ (θ - φ)]
  linear_combination (-1 / (2 * sin θ)) * exp_neg_mul_exp (cos θ / sin θ) θ φ

/-- `φ ↦ C(θ - φ)` (with data started at `φ`). -/
theorem hasDerivAt_Cdiag (θ ψ φ : ℝ) :
    HasDerivAt (fun φ => Ccoef θ φ ψ (θ - φ))
      (-(cos θ / sin θ) * Ccoef θ φ ψ (θ - φ) - 1 / 2 - Bcoef θ φ ψ (θ - φ)) φ := by
  have e : (fun φ => Ccoef θ φ ψ (θ - φ)) = fun φ => Ccoef θ 0 ψ (θ - φ) +
      -(exp (-(cos θ / sin θ * φ)) * F0 θ 0 φ) * Bcoef θ 0 ψ (θ - φ) :=
    funext fun φ => Ccoef_eq θ φ ψ (θ - φ)
  rw [e]
  have h1 : HasDerivAt (fun φ => exp (-(cos θ / sin θ * φ)))
      (exp (-(cos θ / sin θ * φ)) * -(cos θ / sin θ * 1)) φ :=
    ((hasDerivAt_id' φ).const_mul _).neg.exp
  have h2 : HasDerivAt (fun φ => Bcoef θ 0 ψ (θ - φ)) _ φ :=
    (hasDerivAt_Bcoef_zero θ ψ (θ - φ)).comp φ ((hasDerivAt_id' φ).const_sub θ)
  have h3 : HasDerivAt (fun φ => Ccoef θ 0 ψ (θ - φ)) _ φ :=
    (hasDerivAt_Ccoef_zero θ ψ (θ - φ)).comp φ ((hasDerivAt_id' φ).const_sub θ)
  have h4 := hasDerivAt_F0 θ 0 φ
  have h5 : HasDerivAt (fun φ => -(exp (-(cos θ / sin θ * φ)) * F0 θ 0 φ)) _ φ :=
    (h1.mul h4).neg
  refine (h3.add (h5.mul h2)).congr_deriv ?_
  rw [Ccoef_eq θ φ ψ (θ - φ), Bcoef_eq θ φ ψ (θ - φ), sub_sub_cancel]
  have h6 : exp (-(cos θ / sin θ * φ)) * exp (cos θ / sin θ * (φ - 0)) = 1 := by
    rw [← exp_add]; ring_nf; simp
  linear_combination (F0 θ 0 φ / (2 * sin θ)) * h6

/-- `φ ↦ F₀` from `φ` to `ψ`. -/
theorem hasDerivAt_F0_left (θ ψ φ : ℝ) :
    HasDerivAt (fun φ => F0 θ φ ψ) (-exp (cos θ / sin θ * (ψ - φ))) φ := by
  set k := cos θ / sin θ
  have e : (fun φ => F0 θ φ ψ) = fun φ => F0 θ 0 ψ - exp (k * (ψ - φ)) * F0 θ 0 φ :=
    funext fun φ => by rw [F0_split θ 0 φ ψ]; ring
  rw [e]
  have h1 : HasDerivAt (fun φ => exp (k * (ψ - φ))) (exp (k * (ψ - φ)) * (k * -1)) φ :=
    (((hasDerivAt_id' φ).const_sub ψ).const_mul k).exp
  refine ((h1.mul (hasDerivAt_F0 θ 0 φ)).const_sub _).congr_deriv ?_
  ring

/-- **The `φ`-derivative of the offset** `d = dOf θ φ ψ` of (P): with `b = f(θ - φ) - τ`
and `m` the slope of (P), `d' = k d + 1 + (d sin φ / 2 + b sin (θ - φ)) / (s m)`. -/
theorem hasDerivAt_dOf {θ ψ φ : ℝ} (hs : sin θ ≠ 0)
    (hm : sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ ≠ 0) :
    HasDerivAt (fun φ => dOf θ φ ψ) (cos θ / sin θ * dOf θ φ ψ + 1 +
      (dOf θ φ ψ * sin φ / 2 + (dOf θ φ ψ * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) *
        sin (θ - φ)) / (sin θ * (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ))) φ := by
  have hsub : HasDerivAt (fun φ => θ - φ) (-1) φ := by
    simpa using (hasDerivAt_id' φ).const_sub θ
  have hR : HasDerivAt (fun φ => Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2)
      _ φ :=
    (((hasDerivAt_Cdiag θ ψ φ).mul (hasDerivAt_sin φ)).add hsub.cos).add
      (((hasDerivAt_cos φ).const_sub 1).div_const 2)
  have hM : HasDerivAt (fun φ => sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ) _ φ :=
    hsub.sin.sub ((hasDerivAt_Bdiag θ ψ φ).mul (hasDerivAt_sin φ))
  refine (hR.div hM hm).congr_deriv ?_
  rw [dOf]
  set B := Bcoef θ φ ψ (θ - φ)
  set C := Ccoef θ φ ψ (θ - φ)
  set m := sin (θ - φ) - B * sin φ with hm_def
  have e1 : sin (θ - φ) = sin θ * cos φ - cos θ * sin φ := sin_sub _ _
  have e2 : cos (θ - φ) = cos θ * cos φ + sin θ * sin φ := cos_sub _ _
  field_simp
  rw [hm_def, e1, e2]
  linear_combination (4 * C * sin φ ^ 2 + 4 * cos θ * sin φ * cos φ + 4 * sin θ * sin φ ^ 2 +
    2 * sin φ - 2 * sin φ * cos φ) * sin_sq_add_cos_sq θ

/-! ## The closed form of `T` -/

/-- The middle arm `s F` on phases II–III, for the offset `d`. -/
def midArm (θ φ d x : ℝ) : ℝ := exp (cos θ / sin θ * (x - φ)) * d + F0 θ φ x

/-- The closed form of `T` for the offset `d`. -/
def TC (θ φ ψ d : ℝ) : ℝ :=
  midArm θ φ d ψ * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) - d * sin θ / 2 +
    (cos (ψ - φ) / 2 - cos (θ - φ - ψ) - cos (ψ + φ) + 1 / 2 + cos θ / 2 + cos (θ + φ - ψ) / 2)

theorem hasDerivAt_midArm (θ φ d x : ℝ) :
    HasDerivAt (midArm θ φ d) (cos θ / sin θ * midArm θ φ d x + 1) x := by
  have h1 : HasDerivAt (fun x => exp (cos θ / sin θ * (x - φ)) * d)
      (exp (cos θ / sin θ * (x - φ)) * (cos θ / sin θ * 1) * d) x :=
    ((((hasDerivAt_id' x).sub_const φ).const_mul _).exp).mul_const _
  refine (h1.add (hasDerivAt_F0 θ φ x)).congr_deriv ?_
  rw [midArm]; ring

theorem continuous_midArm (θ φ d : ℝ) : Continuous (midArm θ φ d) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_midArm θ φ d x).continuousAt

theorem midArm_self (θ φ d : ℝ) : midArm θ φ d φ = d := by
  rw [midArm, F0_self]; simp

/-- **The closed form of `T`**: integrating the arm equations of phases II–IV against
`sin (x + φ)` gives `T` in terms of `d = f(φ) - τ` and `s F(ψ)` only. -/
theorem Tgen_eq_TC {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) (d : ℝ) :
    (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x + φ)) - d * sin θ = TC θ φ ψ d := by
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
  have hTC : TC θ φ ψ d = m ψ * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) - d * sin θ / 2 +
    (cos (ψ - φ) / 2 - cos (θ - φ - ψ) - cos (ψ + φ) + 1 / 2 + cos θ / 2 +
      cos (θ + φ - ψ) / 2) := rfl
  clear_value G4 m
  rw [hTC]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ - ψ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have I1 : ∫ x in ψ..θ - ψ, (Fx θ φ ψ d x - 1) * sin (x + φ) =
      (-(m (θ - ψ) * sin (θ - φ - (θ - ψ))) + cos (θ - φ - (θ - ψ)) + cos (θ - ψ + φ)) -
        (-(m ψ * sin (θ - φ - ψ)) + cos (θ - φ - ψ) + cos (ψ + φ)) := by
    rw [intervalIntegral.integral_congr (g := fun x => (m x / sin θ - 1) * sin (x + φ))
      fun x hx => by
        rw [uIcc_of_le hψ] at hx
        simp only; rw [hFx1 x hx.2]]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -(m x * sin (θ - φ - x)) + cos (θ - φ - x) + cos (x + φ)) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h2 : HasDerivAt (fun x => sin (θ - φ - x)) (cos (θ - φ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub _).sin
    have h3 : HasDerivAt (fun x => cos (θ - φ - x)) (-sin (θ - φ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub _).cos
    have h4 : HasDerivAt (fun x => cos (x + φ)) (-sin (x + φ) * 1) x :=
      ((hasDerivAt_id' x).add_const _).cos
    refine (((hm' x).mul h2).neg.add h3 |>.add h4).congr_deriv ?_
    have e : sin (x + φ) = sin θ * cos (θ - φ - x) - cos θ * sin (θ - φ - x) := by
      rw [← sin_sub]; ring_nf
    rw [e, hk]
    field_simp
    ring
  have I4 : ∫ x in θ - ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x + φ) =
      (-(G4 (θ - φ) * sin (θ - φ - (θ - φ))) + m (θ - (θ - φ)) * sin (θ - φ + φ) / 2 +
          cos (θ - φ - (θ - φ)) / 2 + cos (θ - φ + φ) / 2) -
        (-(G4 (θ - ψ) * sin (θ - φ - (θ - ψ))) + m (θ - (θ - ψ)) * sin (θ - ψ + φ) / 2 +
          cos (θ - φ - (θ - ψ)) / 2 + cos (θ - ψ + φ) / 2) := by
    rw [intervalIntegral.integral_congr (g := fun x => (G4 x / sin θ - 1) * sin (x + φ))
      fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx
        simp only; rw [hFx4 x hx.1]]
    have hG4c : Continuous G4 :=
      continuous_iff_continuousAt.mpr fun x => (hG4' x).continuousAt
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -(G4 x * sin (θ - φ - x)) + m (θ - x) * sin (x + φ) / 2 +
        cos (θ - φ - x) / 2 + cos (x + φ) / 2) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h2 : HasDerivAt (fun x => sin (θ - φ - x)) (cos (θ - φ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub _).sin
    have h3 : HasDerivAt (fun x => cos (θ - φ - x)) (-sin (θ - φ - x) * -1) x :=
      ((hasDerivAt_id' x).const_sub _).cos
    have h4 : HasDerivAt (fun x => cos (x + φ)) (-sin (x + φ) * 1) x :=
      ((hasDerivAt_id' x).add_const _).cos
    have h6 : HasDerivAt (fun x => sin (x + φ)) (cos (x + φ) * 1) x :=
      ((hasDerivAt_id' x).add_const _).sin
    have h5 : HasDerivAt (fun x => m (θ - x)) ((k * m (θ - x) + 1) * -1) x :=
      (hm' (θ - x)).comp x ((hasDerivAt_id' x).const_sub θ)
    refine (((((hG4' x).mul h2).neg.add ((h5.mul h6).div_const 2)).add
      (h3.div_const 2)).add (h4.div_const 2)).congr_deriv ?_
    have e1 : sin (x + φ) = sin θ * cos (θ - φ - x) - cos θ * sin (θ - φ - x) := by
      rw [← sin_sub]; ring_nf
    have e2 : sin (θ - φ - x) = sin θ * cos (x + φ) - cos θ * sin (x + φ) := by
      rw [← sin_sub]; ring_nf
    rw [hk]
    field_simp
    linear_combination (-2 * G4 x) * e1 - m (θ - x) * e2
  rw [I1, I4, hG4θψ]
  have a1 : θ - φ - (θ - ψ) = ψ - φ := by ring
  have a2 : θ - ψ + φ = θ + φ - ψ := by ring
  have a3 : θ - (θ - ψ) = ψ := by ring
  rw [a1, a2, a3, sub_self, sub_sub_cancel, sub_add_cancel, hm0]
  simp only [sin_zero, cos_zero]
  ring

/-- **The closed form of `T`** (with `d = dOf θ φ ψ`). -/
theorem Tres_eq_TC {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    Tres θ φ ψ = TC θ φ ψ (dOf θ φ ψ) :=
  Tgen_eq_TC hs hφψ hψ _

end AngledSofa.FivePhase
