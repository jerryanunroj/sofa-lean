import SofaProof.Obtuse.PartialII.Thm1852Stat

/-!
# Corollary 18.7.1, part 1: the curve `Γ_{d*}` of the stationary data (Section 18.5)

Throughout `π/2 < θ < π`, `0 < ε < γ = π − θ` and `ϰ = γ − ε`. The stationary radii are
`ϱ_A = rhoAK θ ε`, `ϱ_C = rhoCK θ ε`, the inner corner is `q = (qsx, qsy)` and `ℓ_ε = ellII θ ε`.
The vertices of the rhombus are `P⁺ = (0, ½)` and `P⁻ = (−tan(ε/2), −½)`.

We define the two outer arcs through the contact vectors of Lemma 14.1.5,
`A = q + R₁`, `C = q + R₂` with `R₁ = e₁ − s ϱ_C v₁`, `R₂ = e₂ + s ϱ_A v₂`, so that the contact
relations of **Proposition 18.5.1(c)** hold by construction, and prove:

* `hasDerivAt_Ax`, …: `A' = ϱ_A v₁`, `C' = ϱ_C v₂` (so `A`, `C` are the arcs
  `A(t) = C(ϰ) + ∫₀ᵗ ϱ_A v₁`, `C(t) = C(0) + ∫₀ᵗ ϱ_C v₂` of (18.3));
* `C_zero`: `C(0) = P⁻ + (ℓ_ε, 0)`; `A_kappa`: `A(ϰ) = P⁺ − ℓ_ε v` with `v = (−cos ε, sin ε)`;
  `C_kappa`: the tip `C(ϰ) = A(0)`; together with `qsx_kappa`, `qsy_kappa`
  (`q(ϰ) = P⁻ + ℓ_ε v`) this is **Proposition 18.5.1(b)** (closure);
* `W1_A_self`, `W2_C_self` and the tangential components: **Proposition 18.5.1(c)**.
-/

noncomputable section

namespace AngledSofa.Obtuse.Attain

open Real Set PartialQ

/-- The standing hypotheses of Corollary 18.7.1: `π/2 < θ < π` and `0 < ε < γ`. -/
structure Std (θ ε : ℝ) : Prop where
  h0 : π / 2 < θ
  h1 : θ < π
  hε0 : 0 < ε
  hε1 : ε < π - θ

/-- The length `ϰ = γ − ε` of the turn. -/
def kap (θ ε : ℝ) : ℝ := π - θ - ε

/-- `A(t)₁ = q(t)₁ + R₁(t)₁`. -/
def Ax (θ ε t : ℝ) : ℝ := qsx θ ε t + R1x θ ε t
/-- `A(t)₂ = q(t)₂ + R₁(t)₂`. -/
def Ay (θ ε t : ℝ) : ℝ := qsy θ ε t + R1y θ ε t
/-- `C(t)₁ = q(t)₁ + R₂(t)₁`. -/
def Cx (θ ε t : ℝ) : ℝ := qsx θ ε t + R2x θ ε t
/-- `C(t)₂ = q(t)₂ + R₂(t)₂`. -/
def Cy (θ ε t : ℝ) : ℝ := qsy θ ε t + R2y θ ε t

variable {θ ε : ℝ}

-- The `Std` argument is kept on every lemma so that dot notation `h.foo` works.
set_option linter.unusedSectionVars false

namespace Std

variable (h : Std θ ε)
include h

theorem angle : Teardrop.Angle θ := ⟨h.h0.le, h.h1⟩
theorem sin_pos : 0 < sin θ := h.angle.sin_pos
theorem cos_neg : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h.h0 (by linarith [h.h1, pi_pos])
theorem kap_pos : 0 < kap θ ε := by unfold kap; linarith [h.hε1]
theorem kap_lt : kap θ ε < π / 2 := by unfold kap; linarith [h.h0, h.hε0]
theorem kap_le_theta : kap θ ε ≤ θ := by unfold kap; linarith [h.h0, h.hε0]
theorem theta_add_kap : θ + kap θ ε = π - ε := by unfold kap; ring

/-! ## Derivatives -/

theorem hasDerivAt_R1x (t : ℝ) :
    HasDerivAt (R1x θ ε) (2 * rhoAK θ ε t * cos (θ + t) + rhoCK θ ε t * cos t) t := by
  have hs := h.angle.sin_ne
  have hC := hasDerivAt_rhoCK ε h.angle t
  have hθt : HasDerivAt (fun t => θ + t) 1 t := by simpa using (hasDerivAt_id t).const_add θ
  have h1 := hθt.sin.sub ((hC.const_mul (sin θ)).mul hθt.cos)
  have e : R1x θ ε = fun t => sin (θ + t) - sin θ * rhoCK θ ε t * cos (θ + t) := by
    funext t; rfl
  rw [e]
  refine h1.congr_deriv ?_
  field_simp
  rw [cos_add, sin_add]
  linear_combination (rhoCK θ ε t * cos t) * sin_sq_add_cos_sq θ

theorem hasDerivAt_R1y (t : ℝ) :
    HasDerivAt (R1y θ ε) (2 * rhoAK θ ε t * sin (θ + t) + rhoCK θ ε t * sin t) t := by
  have hs := h.angle.sin_ne
  have hC := hasDerivAt_rhoCK ε h.angle t
  have hθt : HasDerivAt (fun t => θ + t) 1 t := by simpa using (hasDerivAt_id t).const_add θ
  have h1 := hθt.cos.neg.sub ((hC.const_mul (sin θ)).mul hθt.sin)
  have e : R1y θ ε = fun t => -cos (θ + t) - sin θ * rhoCK θ ε t * sin (θ + t) := by
    funext t; rfl
  rw [e]
  refine h1.congr_deriv ?_
  field_simp
  rw [cos_add, sin_add]
  linear_combination (rhoCK θ ε t * sin t) * sin_sq_add_cos_sq θ

theorem hasDerivAt_R2x (t : ℝ) :
    HasDerivAt (R2x θ ε) (rhoAK θ ε t * cos (θ + t) + 2 * rhoCK θ ε t * cos t) t := by
  have hs := h.angle.sin_ne
  have hA := hasDerivAt_rhoAK ε h.angle t
  have h1 := (hasDerivAt_sin t).add ((hA.const_mul (sin θ)).mul (hasDerivAt_cos t))
  have e : R2x θ ε = fun t => sin t + sin θ * rhoAK θ ε t * cos t := by funext t; rfl
  rw [e]
  refine h1.congr_deriv ?_
  field_simp
  rw [cos_add]
  ring

theorem hasDerivAt_R2y (t : ℝ) :
    HasDerivAt (R2y θ ε) (rhoAK θ ε t * sin (θ + t) + 2 * rhoCK θ ε t * sin t) t := by
  have hs := h.angle.sin_ne
  have hA := hasDerivAt_rhoAK ε h.angle t
  have h1 := (hasDerivAt_cos t).neg.add ((hA.const_mul (sin θ)).mul (hasDerivAt_sin t))
  have e : R2y θ ε = fun t => -cos t + sin θ * rhoAK θ ε t * sin t := by funext t; rfl
  rw [e]
  refine h1.congr_deriv ?_
  field_simp
  rw [sin_add]
  ring

/-- `A' = ϱ_A v₁`, first coordinate. -/
theorem hasDerivAt_Ax (t : ℝ) : HasDerivAt (Ax θ ε) (rhoAK θ ε t * cos (θ + t)) t := by
  have := (hasDerivAt_qsx ε h.angle t).add (h.hasDerivAt_R1x t)
  exact this.congr_deriv (by ring)

/-- `A' = ϱ_A v₁`, second coordinate. -/
theorem hasDerivAt_Ay (t : ℝ) : HasDerivAt (Ay θ ε) (rhoAK θ ε t * sin (θ + t)) t := by
  have := (hasDerivAt_qsy ε h.angle t).add (h.hasDerivAt_R1y t)
  exact this.congr_deriv (by ring)

/-- `C' = ϱ_C v₂`, first coordinate. -/
theorem hasDerivAt_Cx (t : ℝ) : HasDerivAt (Cx θ ε) (rhoCK θ ε t * cos t) t := by
  have := (hasDerivAt_qsx ε h.angle t).add (h.hasDerivAt_R2x t)
  exact this.congr_deriv (by ring)

/-- `C' = ϱ_C v₂`, second coordinate. -/
theorem hasDerivAt_Cy (t : ℝ) : HasDerivAt (Cy θ ε) (rhoCK θ ε t * sin t) t := by
  have := (hasDerivAt_qsy ε h.angle t).add (h.hasDerivAt_R2y t)
  exact this.congr_deriv (by ring)

theorem continuous_Ax : Continuous (Ax θ ε) :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_Ax t).continuousAt
theorem continuous_Ay : Continuous (Ay θ ε) :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_Ay t).continuousAt
theorem continuous_Cx : Continuous (Cx θ ε) :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_Cx t).continuousAt
theorem continuous_Cy : Continuous (Cy θ ε) :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_Cy t).continuousAt
theorem continuous_qsx' : Continuous (qsx θ ε) := continuous_qsx ε h.angle
theorem continuous_qsy' : Continuous (qsy θ ε) := continuous_qsy ε h.angle

/-! ## Closure (Proposition 18.5.1(b)) -/

/-- `s ϱ_A(0) = 2ℓ_ε − tan(ε/2)` (definition of `ℓ_ε` in (18.3)). -/
theorem sin_rhoA0 : sin θ * rhoAK θ ε 0 = 2 * ellII θ ε - tan (ε / 2) := by
  rw [ellII, rhoAK_zero]; ring

theorem tan_half_mul : tan (ε / 2) * (1 + cos ε) = sin ε := by
  have hc : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith [h.hε0, pi_pos],
    by linarith [h.hε1, h.h0, pi_pos]⟩
  have hse : sin ε = 2 * sin (ε / 2) * cos (ε / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hce : cos ε = 2 * cos (ε / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  rw [tan_eq_sin_div_cos, hse, hce]
  field_simp
  ring

theorem tan_half_mul' : cos ε + tan (ε / 2) * sin ε = 1 := by
  have hc : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith [h.hε0, pi_pos],
    by linarith [h.hε1, h.h0, pi_pos]⟩
  have hse : sin ε = 2 * sin (ε / 2) * cos (ε / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hce : cos ε = 2 * cos (ε / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  rw [tan_eq_sin_div_cos, hse, hce]
  field_simp
  linear_combination 2 * sin_sq_add_cos_sq (ε / 2)

theorem qsx_kap : qsx θ ε (kap θ ε) = -tan (ε / 2) - ellII θ ε * cos ε :=
  qsx_kappa ε h.h0 h.h1 h.hε0.le h.hε1

theorem qsy_kap : qsy θ ε (kap θ ε) = -(1 / 2) + ellII θ ε * sin ε :=
  qsy_kappa ε h.h0 h.h1 h.hε0.le h.hε1

/-- `C(0) = P⁻ + (ℓ_ε, 0)`. -/
theorem Cx_zero : Cx θ ε 0 = -tan (ε / 2) + ellII θ ε := by
  have := h.sin_rhoA0
  rw [Cx, qsx_zero, R2x]
  simp only [sin_zero, cos_zero, mul_one, zero_add]
  linarith

theorem Cy_zero : Cy θ ε 0 = -(1 / 2) := by
  rw [Cy, qsy_zero, R2y]; simp; norm_num

/-- `A(ϰ) = P⁺ − ℓ_ε v`, `v = (−cos ε, sin ε)`. -/
theorem Ax_kap : Ax θ ε (kap θ ε) = ellII θ ε * cos ε := by
  have h1 := h.sin_rhoA0
  have h2 := h.tan_half_mul
  rw [Ax, h.qsx_kap, R1x, h.theta_add_kap, sin_pi_sub, cos_pi_sub, kap, rhoCK_kappa]
  linear_combination (cos ε) * h1 - h2

theorem Ay_kap : Ay θ ε (kap θ ε) = 1 / 2 - ellII θ ε * sin ε := by
  have h1 := h.sin_rhoA0
  have h2 := h.tan_half_mul'
  rw [Ay, h.qsy_kap, R1y, h.theta_add_kap, sin_pi_sub, cos_pi_sub, kap, rhoCK_kappa]
  linear_combination (-sin ε) * h1 + h2

/-- The tip: `C(ϰ) = A(0)`. -/
theorem Cx_kap : Cx θ ε (kap θ ε) = Ax θ ε 0 := by
  have e1 := h.Ax_kap
  have e2 := h.Cx_zero
  have e3 := h.qsx_kap
  rw [Ax, kap] at e1
  rw [Cx] at e2
  rw [kap] at e3
  rw [Cx, Ax, kap]
  have e4 := qsx_zero (θ := θ) ε
  unfold qsx at e1 e3 ⊢
  linear_combination -e1 + e2 - e3 - e4

theorem Cy_kap : Cy θ ε (kap θ ε) = Ay θ ε 0 := by
  have e1 := h.Ay_kap
  have e2 := h.Cy_zero
  have e3 := h.qsy_kap
  rw [Ay, kap] at e1
  rw [Cy] at e2
  rw [kap] at e3
  rw [Cy, Ay, kap]
  have e5 := qsy_zero (θ := θ) ε
  unfold qsy at e1 e3 ⊢
  linear_combination -e1 + e2 - e3 - e5

end Std

end AngledSofa.Obtuse.Attain
