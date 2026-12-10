import SofaProof.Teardrop.Basic

/-!
# The teardrop: contact vectors and contact relations (Lemmas 14.1.5–14.1.7)

We write the three boundary curves of Definition 14.1.2 in coordinates and prove:

* the contact vectors `R₁ = e₁ - s ρC v₁`, `R₂ = e₂ + s ρA v₂` satisfy `R₁' = 2A' + C'`,
  `R₂' = A' + 2C'` (Lemma 14.1.5), which gives the closed forms
  `3 A(t) = 2 (R₁(t) - R₁(0)) - (R₂(t) - R₂(0))` and
  `3 C(t) = 2 (R₂(t) - R₂(γ)) - (R₁(t) - R₁(γ))`;
* the endpoint facts of Lemmas 14.1.6 and 14.1.7: `A(γ)_y = 1/2`, i.e.
  `∫₀^γ ρA(t) sin(γ - t) dt = 1/2`, `C(0)` is the reflection of `A(γ)`, and
  `q(γ) = (q₀ₓ, -1/2)`;
* the contact relations `A - q = R₁`, `C - q = R₂` (Lemma 14.1.7);
* the length of the horizontal edges `ℓ = A(γ)ₓ - q₀ₓ = s ρA(0)` (Lemma 14.2.3).

Here `e₁(t) = (sin(θ + t), -cos(θ + t))`, `v₁(t) = (cos(θ + t), sin(θ + t))`,
`e₂(t) = (sin t, -cos t)`, `v₂(t) = (cos t, sin t)`, which are the vectors of Section 14.1.1
(`e₁ = u_{π/2-γ+t}`, `v₁ = u_{π-γ+t}`, `e₂ = u_{-π/2+t}`, `v₂ = u_t`).
-/

noncomputable section

namespace AngledSofa.Teardrop

open Real

set_option linter.unusedSectionVars false

/-! ## Coordinates -/

/-- `A(t)ₓ`. -/
def Ax (θ t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, ρA θ x * cos (θ + x)
/-- `A(t)_y`. -/
def Ay (θ t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, ρA θ x * sin (θ + x)
/-- `C(t)ₓ`. -/
def Cx (θ t : ℝ) : ℝ := -∫ x in t..(π - θ), ρC θ x * cos x
/-- `C(t)_y`. -/
def Cy (θ t : ℝ) : ℝ := -∫ x in t..(π - θ), ρC θ x * sin x
/-- `q₀ₓ = -(2 - c) / (2 s)`. -/
def q0x (θ : ℝ) : ℝ := -(2 - cos θ) / (2 * sin θ)
/-- `q(t)ₓ`. -/
def qx (θ t : ℝ) : ℝ := q0x θ - Ax θ t - (Cx θ t - Cx θ 0)
/-- `q(t)_y`. -/
def qy (θ t : ℝ) : ℝ := 1 / 2 - Ay θ t - (Cy θ t - Cy θ 0)

theorem A_eq (θ t : ℝ) : A θ t = !₂[Ax θ t, Ay θ t] := rfl

theorem C_eq (θ t : ℝ) : C θ t = !₂[Cx θ t, Cy θ t] := rfl

theorem q_eq (θ t : ℝ) : q θ t = !₂[qx θ t, qy θ t] := by
  ext i
  fin_cases i <;> simp [q, qx, qy, q0x, A, C, Ax, Ay, Cx, Cy]

/-! ## Derivatives -/

theorem hasDerivAt_Ax (θ t : ℝ) : HasDerivAt (Ax θ) (ρA θ t * cos (θ + t)) t :=
  (((continuous_ρA θ).mul (by fun_prop)).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem hasDerivAt_Ay (θ t : ℝ) : HasDerivAt (Ay θ) (ρA θ t * sin (θ + t)) t :=
  (((continuous_ρA θ).mul (by fun_prop)).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem Cx_eq (θ t : ℝ) : Cx θ t = ∫ x in (π - θ)..t, ρC θ x * cos x := by
  rw [Cx, intervalIntegral.integral_symm, neg_neg]

theorem Cy_eq (θ t : ℝ) : Cy θ t = ∫ x in (π - θ)..t, ρC θ x * sin x := by
  rw [Cy, intervalIntegral.integral_symm, neg_neg]

theorem hasDerivAt_Cx (θ t : ℝ) : HasDerivAt (Cx θ) (ρC θ t * cos t) t := by
  have := (((continuous_ρC θ).mul continuous_cos).integral_hasStrictDerivAt (π - θ) t).hasDerivAt
  exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => Cx_eq θ x)

theorem hasDerivAt_Cy (θ t : ℝ) : HasDerivAt (Cy θ) (ρC θ t * sin t) t := by
  have := (((continuous_ρC θ).mul continuous_sin).integral_hasStrictDerivAt (π - θ) t).hasDerivAt
  exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => Cy_eq θ x)

/-- `q' = -A' - C'`. -/
theorem hasDerivAt_qx (θ t : ℝ) :
    HasDerivAt (qx θ) (-(ρA θ t * cos (θ + t)) - ρC θ t * cos t) t := by
  have : HasDerivAt (fun x => q0x θ - Ax θ x - (Cx θ x - Cx θ 0)) _ t :=
    ((hasDerivAt_Ax θ t).const_sub (q0x θ)).sub ((hasDerivAt_Cx θ t).sub_const (Cx θ 0))
  exact this

theorem hasDerivAt_qy (θ t : ℝ) :
    HasDerivAt (qy θ) (-(ρA θ t * sin (θ + t)) - ρC θ t * sin t) t := by
  have : HasDerivAt (fun x => 1 / 2 - Ay θ x - (Cy θ x - Cy θ 0)) _ t :=
    ((hasDerivAt_Ay θ t).const_sub (1 / 2)).sub ((hasDerivAt_Cy θ t).sub_const (Cy θ 0))
  exact this

theorem Ax_zero (θ : ℝ) : Ax θ 0 = 0 := by simp [Ax]
theorem Ay_zero (θ : ℝ) : Ay θ 0 = 0 := by simp [Ay]
theorem Cx_end (θ : ℝ) : Cx θ (π - θ) = 0 := by simp [Cx]
theorem Cy_end (θ : ℝ) : Cy θ (π - θ) = 0 := by simp [Cy]
theorem qx_zero (θ : ℝ) : qx θ 0 = q0x θ := by simp [qx, Ax_zero]
theorem qy_zero (θ : ℝ) : qy θ 0 = 1 / 2 := by simp [qy, Ay_zero]

/-! ## The contact vectors (Lemma 14.1.5) -/

/-- `R₁ = e₁ - s ρC v₁`, first coordinate. -/
def R1x (θ t : ℝ) : ℝ := sin (θ + t) - sin θ * ρC θ t * cos (θ + t)
/-- `R₁ = e₁ - s ρC v₁`, second coordinate. -/
def R1y (θ t : ℝ) : ℝ := -cos (θ + t) - sin θ * ρC θ t * sin (θ + t)
/-- `R₂ = e₂ + s ρA v₂`, first coordinate. -/
def R2x (θ t : ℝ) : ℝ := sin t + sin θ * ρA θ t * cos t
/-- `R₂ = e₂ + s ρA v₂`, second coordinate. -/
def R2y (θ t : ℝ) : ℝ := -cos t + sin θ * ρA θ t * sin t

theorem cos_eq_aux (θ t : ℝ) : cos t = cos (θ + t) * cos θ + sin (θ + t) * sin θ := by
  rw [← cos_sub]; ring_nf

theorem sin_eq_aux (θ t : ℝ) : sin t = sin (θ + t) * cos θ - cos (θ + t) * sin θ := by
  rw [← sin_sub]; ring_nf

theorem cos_add_eq_aux (θ t : ℝ) : cos (θ + t) = cos θ * cos t - sin θ * sin t := cos_add θ t

theorem sin_add_eq_aux (θ t : ℝ) : sin (θ + t) = sin θ * cos t + cos θ * sin t := sin_add θ t

/-- `R₁ₓ' = 2 A'ₓ + C'ₓ`. -/
theorem hasDerivAt_R1x {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (R1x θ) (2 * (ρA θ t * cos (θ + t)) + ρC θ t * cos t) t := by
  have hc : HasDerivAt (fun x => cos (θ + x)) (-sin (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).cos
  have hsn : HasDerivAt (fun x => sin (θ + x)) (cos (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).sin
  have := hsn.sub (((hasDerivAt_ρC hs t).const_mul (sin θ)).mul hc)
  refine this.congr_deriv ?_
  rw [cos_eq_aux θ t]
  field_simp
  ring

/-- `R₁_y' = 2 A'_y + C'_y`. -/
theorem hasDerivAt_R1y {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (R1y θ) (2 * (ρA θ t * sin (θ + t)) + ρC θ t * sin t) t := by
  have hc : HasDerivAt (fun x => cos (θ + x)) (-sin (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).cos
  have hsn : HasDerivAt (fun x => sin (θ + x)) (cos (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).sin
  have := hc.neg.sub (((hasDerivAt_ρC hs t).const_mul (sin θ)).mul hsn)
  refine this.congr_deriv ?_
  rw [sin_eq_aux θ t]
  field_simp
  ring

/-- `R₂ₓ' = A'ₓ + 2 C'ₓ`. -/
theorem hasDerivAt_R2x {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (R2x θ) (ρA θ t * cos (θ + t) + 2 * (ρC θ t * cos t)) t := by
  have := (hasDerivAt_sin t).add (((hasDerivAt_ρA hs t).const_mul (sin θ)).mul (hasDerivAt_cos t))
  refine this.congr_deriv ?_
  rw [cos_add_eq_aux θ t]
  field_simp
  ring

/-- `R₂_y' = A'_y + 2 C'_y`. -/
theorem hasDerivAt_R2y {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (R2y θ) (ρA θ t * sin (θ + t) + 2 * (ρC θ t * sin t)) t := by
  have := (hasDerivAt_cos t).neg.add
    (((hasDerivAt_ρA hs t).const_mul (sin θ)).mul (hasDerivAt_sin t))
  refine this.congr_deriv ?_
  rw [sin_add_eq_aux θ t]
  field_simp
  ring

/-- A function with zero derivative everywhere is constant. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f 0 x) (x y : ℝ) :
    f x = f y :=
  is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt) (fun x => (hf x).deriv) x y

/-- **Closed form of the arc `A`** (Lemma 14.1.5): `3 A = 2 [R₁]₀ᵗ - [R₂]₀ᵗ`. -/
theorem three_Ax {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    3 * Ax θ t = 2 * (R1x θ t - R1x θ 0) - (R2x θ t - R2x θ 0) := by
  have := eq_of_hasDerivAt_zero (f := fun t => 3 * Ax θ t - 2 * R1x θ t + R2x θ t)
    (fun x => by
      have := (((hasDerivAt_Ax θ x).const_mul 3).sub ((hasDerivAt_R1x hs x).const_mul 2)).add
        (hasDerivAt_R2x hs x)
      exact this.congr_deriv (by ring)) t 0
  simp only [Ax_zero] at this
  linarith

theorem three_Ay {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    3 * Ay θ t = 2 * (R1y θ t - R1y θ 0) - (R2y θ t - R2y θ 0) := by
  have := eq_of_hasDerivAt_zero (f := fun t => 3 * Ay θ t - 2 * R1y θ t + R2y θ t)
    (fun x => by
      have := (((hasDerivAt_Ay θ x).const_mul 3).sub ((hasDerivAt_R1y hs x).const_mul 2)).add
        (hasDerivAt_R2y hs x)
      exact this.congr_deriv (by ring)) t 0
  simp only [Ay_zero] at this
  linarith

/-- **Closed form of the arc `C`** (Lemma 14.1.5): `3 C = 2 [R₂]_γᵗ - [R₁]_γᵗ`. -/
theorem three_Cx {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    3 * Cx θ t = 2 * (R2x θ t - R2x θ (π - θ)) - (R1x θ t - R1x θ (π - θ)) := by
  have := eq_of_hasDerivAt_zero (f := fun t => 3 * Cx θ t - 2 * R2x θ t + R1x θ t)
    (fun x => by
      have := (((hasDerivAt_Cx θ x).const_mul 3).sub ((hasDerivAt_R2x hs x).const_mul 2)).add
        (hasDerivAt_R1x hs x)
      exact this.congr_deriv (by ring)) t (π - θ)
  simp only [Cx_end] at this
  linarith

theorem three_Cy {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    3 * Cy θ t = 2 * (R2y θ t - R2y θ (π - θ)) - (R1y θ t - R1y θ (π - θ)) := by
  have := eq_of_hasDerivAt_zero (f := fun t => 3 * Cy θ t - 2 * R2y θ t + R1y θ t)
    (fun x => by
      have := (((hasDerivAt_Cy θ x).const_mul 3).sub ((hasDerivAt_R2y hs x).const_mul 2)).add
        (hasDerivAt_R1y hs x)
      exact this.congr_deriv (by ring)) t (π - θ)
  simp only [Cy_end] at this
  linarith

/-! ## Endpoint values (Lemma 14.1.6) -/

namespace Angle

variable {θ : ℝ} (h : Angle θ)
include h

theorem R1x_zero : R1x θ 0 = -q0x θ := by
  have hs := h.sin_pos
  rw [R1x, add_zero, h.ρC_zero, q0x]
  field_simp
  nlinarith [sin_sq_add_cos_sq θ]

theorem R1y_zero : R1y θ 0 = -1 / 2 := by
  have hs := h.sin_pos
  rw [R1y, add_zero, h.ρC_zero]
  field_simp
  ring

theorem R1x_end : R1x θ (π - θ) = sin θ * ρA θ 0 := by
  rw [R1x, ρC_end, show θ + (π - θ) = π by ring, sin_pi, cos_pi]; ring

theorem R1y_end : R1y θ (π - θ) = 1 := by
  rw [R1y, show θ + (π - θ) = π by ring, sin_pi, cos_pi]; ring

theorem R2x_zero : R2x θ 0 = sin θ * ρA θ 0 := by simp [R2x]

theorem R2y_zero : R2y θ 0 = -1 := by simp [R2y]

theorem R2x_end : R2x θ (π - θ) = -q0x θ := by
  have hs := h.sin_pos
  rw [R2x, h.ρA_end, sin_pi_sub, cos_pi_sub, q0x]
  field_simp
  nlinarith [sin_sq_add_cos_sq θ]

theorem R2y_end : R2y θ (π - θ) = 1 / 2 := by
  have hs := h.sin_pos
  rw [R2y, h.ρA_end, sin_pi_sub, cos_pi_sub]
  field_simp
  nlinarith [sin_sq_add_cos_sq θ]

/-- `A(γ)ₓ = q₀ₓ + s ρA(0)`. -/
theorem Ax_end : Ax θ (π - θ) = q0x θ + sin θ * ρA θ 0 := by
  have := three_Ax h.sin_ne (π - θ)
  rw [h.R1x_end, h.R1x_zero, h.R2x_end, h.R2x_zero] at this
  linarith

/-- `A(γ)_y = 1 / 2` (Lemma 14.1.7). -/
theorem Ay_end : Ay θ (π - θ) = 1 / 2 := by
  have := three_Ay h.sin_ne (π - θ)
  rw [h.R1y_end, h.R1y_zero, h.R2y_end, h.R2y_zero] at this
  linarith

/-- **Lemma 14.1.6**: `∫₀^γ ρA(t) sin(γ - t) dt = 1 / 2`. -/
theorem integral_ρA_mul_sin : ∫ t in (0 : ℝ)..(π - θ), ρA θ t * sin (π - θ - t) = 1 / 2 := by
  rw [← h.Ay_end, Ay]
  congr 1
  ext t
  rw [show π - θ - t = π - (θ + t) by ring, sin_pi_sub]

theorem Cx_zero : Cx θ 0 = q0x θ + sin θ * ρA θ 0 := by
  have := three_Cx h.sin_ne 0
  rw [h.R1x_end, h.R1x_zero, h.R2x_end, h.R2x_zero] at this
  linarith

theorem Cy_zero : Cy θ 0 = -1 / 2 := by
  have := three_Cy h.sin_ne 0
  rw [h.R1y_end, h.R1y_zero, h.R2y_end, h.R2y_zero] at this
  linarith

theorem qx_end : qx θ (π - θ) = q0x θ := by
  rw [qx, Cx_end, h.Ax_end, h.Cx_zero]; ring

theorem qy_end : qy θ (π - θ) = -1 / 2 := by
  rw [qy, Cy_end, h.Ay_end, h.Cy_zero]; ring

/-- **Contact relation** `A - q = R₁` (Lemma 14.1.7), first coordinate. -/
theorem Ax_sub_qx (t : ℝ) : Ax θ t - qx θ t = R1x θ t := by
  have h1 := three_Ax h.sin_ne t
  have h2 := three_Cx h.sin_ne t
  rw [h.R1x_zero, h.R2x_zero] at h1
  rw [h.R1x_end, h.R2x_end] at h2
  rw [qx, h.Cx_zero]
  linarith

theorem Ay_sub_qy (t : ℝ) : Ay θ t - qy θ t = R1y θ t := by
  have h1 := three_Ay h.sin_ne t
  have h2 := three_Cy h.sin_ne t
  rw [h.R1y_zero, h.R2y_zero] at h1
  rw [h.R1y_end, h.R2y_end] at h2
  rw [qy, h.Cy_zero]
  linarith

/-- **Contact relation** `C - q = R₂` (Lemma 14.1.7), first coordinate. -/
theorem Cx_sub_qx (t : ℝ) : Cx θ t - qx θ t = R2x θ t := by
  have h1 := three_Ax h.sin_ne t
  have h2 := three_Cx h.sin_ne t
  rw [h.R1x_zero, h.R2x_zero] at h1
  rw [h.R1x_end, h.R2x_end] at h2
  rw [qx, h.Cx_zero]
  linarith

theorem Cy_sub_qy (t : ℝ) : Cy θ t - qy θ t = R2y θ t := by
  have h1 := three_Ay h.sin_ne t
  have h2 := three_Cy h.sin_ne t
  rw [h.R1y_zero, h.R2y_zero] at h1
  rw [h.R1y_end, h.R2y_end] at h2
  rw [qy, h.Cy_zero]
  linarith

/-! ### The statements of Lemma 14.1.7 in vector form -/

theorem q_end : q θ (π - θ) = !₂[-(2 - cos θ) / (2 * sin θ), -1 / 2] := by
  rw [q_eq, h.qx_end, h.qy_end, q0x]

theorem A_end_one : A θ (π - θ) 1 = 1 / 2 := by
  simp [A_eq, h.Ay_end]

/-- `C(0)` is the reflection of `A(γ)` in the horizontal axis. -/
theorem C_zero_eq : C θ 0 = !₂[A θ (π - θ) 0, -A θ (π - θ) 1] := by
  rw [C_eq, h.Cx_zero, h.Cy_zero]
  simp [A_eq, h.Ax_end, h.Ay_end]
  norm_num

/-- The upper edge `[q(0), A(γ)]` is horizontal, of length `ℓ = s ρA(0) > 0`
(Lemma 14.2.3). -/
theorem edge_length : A θ (π - θ) 0 - q θ 0 0 = sin θ * ρA θ 0 ∧
    A θ (π - θ) 1 = q θ 0 1 ∧ 0 < sin θ * ρA θ 0 := by
  refine ⟨?_, ?_, mul_pos h.sin_pos h.ρA_zero_pos⟩
  · simp [A_eq, q_eq, h.Ax_end, qx_zero]
  · simp [A_eq, q_eq, h.Ay_end, qy_zero]

end Angle

end AngledSofa.Teardrop
