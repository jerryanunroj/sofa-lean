import SofaProof.Obtuse.PartialII.Stationary
import SofaProof.Obtuse.PartialII.Deriv

/-!
# Theorem 18.5.2: the stationary corner path (Proposition 18.5.1(b), (c))

For `π/2 < θ < π`, `0 < ε < γ` and `ϰ = γ − ε`, let `ϱ_A`, `ϱ_C` be the stationary radii
(`rhoAK`, `rhoCK`). The contact vectors of Lemma 14.2.1 are
`R₁ = e₁ − s ϱ_C v₁` and `R₂ = e₂ + s ϱ_A v₂`. By Proposition 18.5.1(a),
`R₁' = 2ϱ_A v₁ + ϱ_C v₂` and `R₂' = ϱ_A v₁ + 2ϱ_C v₂`, so
`q = P⁺ − (ℓ_ε, 0) − (R₁ + R₂ − R₁(0) − R₂(0))/3` satisfies `q' = −(ϱ_A v₁ + ϱ_C v₂)`: it is
the inner corner of the stationary data of Section 18.5, written without an integral
(`qsx`, `qsy`, `hasDerivAt_qsx`, `hasDerivAt_qsy`).

* `qsx_kappa`, `qsy_kappa`: **Proposition 18.5.1(b)** (closure), `q(ϰ) = P⁻ + ℓ_ε v` with
  `P⁻ = (−tan(ε/2), −½)` and `v = (−cos ε, sin ε)`. As in the paper, closure is the defining
  equation of the amplitude `m` (`m_rel`).

The closure identity is a polynomial identity modulo `sin² + cos² = 1` (for `θ` and `ε/2`) and
the inverse relations; the certificate was computed by multivariate division.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set

namespace PartialQ

/-- First coordinate of `R₁ = e₁ − s ϱ_C v₁`. -/
def R1x (θ ε t : ℝ) : ℝ := sin (θ + t) - sin θ * rhoCK θ ε t * cos (θ + t)

/-- Second coordinate of `R₁ = e₁ − s ϱ_C v₁`. -/
def R1y (θ ε t : ℝ) : ℝ := -cos (θ + t) - sin θ * rhoCK θ ε t * sin (θ + t)

/-- First coordinate of `R₂ = e₂ + s ϱ_A v₂`. -/
def R2x (θ ε t : ℝ) : ℝ := sin t + sin θ * rhoAK θ ε t * cos t

/-- Second coordinate of `R₂ = e₂ + s ϱ_A v₂`. -/
def R2y (θ ε t : ℝ) : ℝ := -cos t + sin θ * rhoAK θ ε t * sin t

/-- First coordinate of the stationary inner corner
`q = P⁺ − (ℓ_ε, 0) − (R₁ + R₂ − R₁(0) − R₂(0))/3`. -/
def qsx (θ ε t : ℝ) : ℝ := -ellII θ ε - (R1x θ ε t + R2x θ ε t - R1x θ ε 0 - R2x θ ε 0) / 3

/-- Second coordinate of the stationary inner corner. -/
def qsy (θ ε t : ℝ) : ℝ := 1 / 2 - (R1y θ ε t + R2y θ ε t - R1y θ ε 0 - R2y θ ε 0) / 3

variable {θ : ℝ} (ε : ℝ)

theorem qsx_zero : qsx θ ε 0 = -ellII θ ε := by simp [qsx]

theorem qsy_zero : qsy θ ε 0 = 1 / 2 := by simp [qsy]

theorem rhoCK_zero : rhoCK θ ε 0 = rhoAK θ ε (π - θ - ε) := by simp [rhoCK]

theorem rhoCK_kappa : rhoCK θ ε (π - θ - ε) = rhoAK θ ε 0 := by simp [rhoCK]

theorem rhoAK_kappa : rhoAK θ ε (π - θ - ε) =
    1 / (2 + cos θ) + mII θ ε * PhiPlusII θ ε := by
  have e : Teardrop.ν θ * (π - θ - ε - (π - θ - ε) / 2) = XkII θ ε := by rw [XkII]; ring
  rw [rhoAK, phiII, e, PhiPlusII]

theorem continuous_rhoAK : Continuous (rhoAK θ ε) := by unfold rhoAK phiII; fun_prop

theorem continuous_rhoCK : Continuous (rhoCK θ ε) := by unfold rhoCK rhoAK phiII; fun_prop

section Ode

variable (h : Teardrop.Angle θ)
include h

theorem hasDerivAt_qsx (t : ℝ) :
    HasDerivAt (qsx θ ε) (-(rhoAK θ ε t * cos (θ + t)) - rhoCK θ ε t * cos t) t := by
  have hs := h.sin_ne
  have hA := hasDerivAt_rhoAK ε h t
  have hC := hasDerivAt_rhoCK ε h t
  have hθt : HasDerivAt (fun t => θ + t) 1 t := by simpa using (hasDerivAt_id t).const_add θ
  have h1 := (hθt.sin.sub ((hC.const_mul (sin θ)).mul hθt.cos)).add
    ((hasDerivAt_sin t).add ((hA.const_mul (sin θ)).mul (hasDerivAt_cos t)))
  have h2 := (((h1.sub_const (R1x θ ε 0)).sub_const (R2x θ ε 0)).div_const 3).const_sub
    (-ellII θ ε)
  have e : qsx θ ε = fun t => -ellII θ ε - ((sin (θ + t) - sin θ * rhoCK θ ε t * cos (θ + t)) +
      (sin t + sin θ * rhoAK θ ε t * cos t) - R1x θ ε 0 - R2x θ ε 0) / 3 := by
    funext t; simp only [qsx, R1x, R2x]
  rw [e]
  refine h2.congr_deriv ?_
  field_simp
  rw [cos_add, sin_add]
  linear_combination (-(rhoCK θ ε t * cos t)) * sin_sq_add_cos_sq θ

theorem hasDerivAt_qsy (t : ℝ) :
    HasDerivAt (qsy θ ε) (-(rhoAK θ ε t * sin (θ + t)) - rhoCK θ ε t * sin t) t := by
  have hs := h.sin_ne
  have hA := hasDerivAt_rhoAK ε h t
  have hC := hasDerivAt_rhoCK ε h t
  have hθt : HasDerivAt (fun t => θ + t) 1 t := by simpa using (hasDerivAt_id t).const_add θ
  have h1 := (hθt.cos.neg.sub ((hC.const_mul (sin θ)).mul hθt.sin)).add
    ((hasDerivAt_cos t).neg.add ((hA.const_mul (sin θ)).mul (hasDerivAt_sin t)))
  have h2 := (((h1.sub_const (R1y θ ε 0)).sub_const (R2y θ ε 0)).div_const 3).const_sub (1 / 2)
  have e : qsy θ ε = fun t => 1 / 2 - ((-cos (θ + t) - sin θ * rhoCK θ ε t * sin (θ + t)) +
      (-cos t + sin θ * rhoAK θ ε t * sin t) - R1y θ ε 0 - R2y θ ε 0) / 3 := by
    funext t; simp only [qsy, R1y, R2y]
  rw [e]
  refine h2.congr_deriv ?_
  field_simp
  rw [cos_add, sin_add]
  linear_combination (-(rhoCK θ ε t * sin t)) * sin_sq_add_cos_sq θ

theorem continuous_qsx : Continuous (qsx θ ε) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_qsx ε h t).continuousAt

theorem continuous_qsy : Continuous (qsy θ ε) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_qsy ε h t).continuousAt

end Ode

/-- The defining equation of the amplitude `m` (Section 18.5):
`s (2 sin γ̄ (ϱ_A(ϰ) − r₀) + sin(ε/2) (ϱ_A(0) − r₀)) = 3 r₀ cos γ̄`. -/
theorem m_rel (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    sin θ * (2 * sin (gbarII θ ε) * (rhoAK θ ε (π - θ - ε) - 1 / (2 + cos θ)) +
      sin (ε / 2) * (rhoAK θ ε 0 - 1 / (2 + cos θ))) =
      3 * (1 / (2 + cos θ)) * cos (gbarII θ ε) := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hs := h.sin_ne
  have hN := (chiN2II_pos h0 h1 hε0 hε1).ne'
  have h2 := (Teardrop.two_add_cos_pos θ).ne'
  have hm : mII θ ε * (sin θ * chiN2II θ ε) = 3 * (1 / (2 + cos θ)) * cos (gbarII θ ε) := by
    rw [mII]; field_simp
  rw [rhoAK_kappa, rhoAK_zero, rhoA0II]
  rw [chiN2II] at hm
  linear_combination hm

set_option maxHeartbeats 1000000 in
/-- The algebraic core of the closure, first coordinate. -/
theorem closure_alg_x {s c sh ch ich sg cg iv isg r0 T2 rA0 rAk ell : ℝ}
    (hell : ell = (sh * ich + s * rA0) / 2)
    (hrAk : rAk = r0 + (3 * r0 * cg - s * sh * (rA0 - r0)) * iv * isg / 2)
    (hiv : iv * s = 1) (hisg : isg * sg = 1) (hich : ich * ch = 1) (hr0 : r0 * T2 = 1)
    (hsg : sg = s * ch + c * sh) (hcg : cg = s * sh - c * ch) (hT2 : T2 = 2 + c)
    (hsc : c ^ 2 + s ^ 2 = 1) (hhc : ch ^ 2 + sh ^ 2 = 1) :
    -ell - ((2 * sh * ch - s * rA0 * -(ch ^ 2 - sh ^ 2)) + ((s * (ch ^ 2 - sh ^ 2) + c * (2 * sh * ch)) +
      s * rAk * -(c * (ch ^ 2 - sh ^ 2) - s * (2 * sh * ch))) - (s - s * rAk * c) - s * rA0) / 3 =
      -(sh * ich) - ell * (ch ^ 2 - sh ^ 2) := by
  subst hell hrAk
  have h1 : s ≠ 0 := by rintro rfl; simp at hiv
  have h2 : sg ≠ 0 := by rintro rfl; simp at hisg
  have h3 : ch ≠ 0 := by rintro rfl; simp at hich
  have h4 : T2 ≠ 0 := by rintro rfl; simp at hr0
  have hD : T2 * ch * s * sg ≠ 0 := by simp [h1, h2, h3, h4]
  apply mul_right_cancel₀ hD
  linear_combination ((1 / 2 : ℝ) * T2 * c * cg * ch ^ 3 * isg * r0 * s * sg + (-1 / 2 : ℝ) * T2 * c * cg * ch * isg * r0 * s * sg * sh ^ 2 + (-1 / 2 : ℝ) * T2 * c * cg * ch * isg * r0 * s * sg + (1 / 6 : ℝ) * T2 * c * ch ^ 3 * isg * r0 * s ^ 2 * sg * sh + (-1 / 6 : ℝ) * T2 * c * ch ^ 3 * isg * rA0 * s ^ 2 * sg * sh + (-1 / 6 : ℝ) * T2 * c * ch * isg * r0 * s ^ 2 * sg * sh ^ 3 + (-1 / 6 : ℝ) * T2 * c * ch * isg * r0 * s ^ 2 * sg * sh + (1 / 6 : ℝ) * T2 * c * ch * isg * rA0 * s ^ 2 * sg * sh ^ 3 + (1 / 6 : ℝ) * T2 * c * ch * isg * rA0 * s ^ 2 * sg * sh + (-1 : ℝ) * T2 * cg * ch ^ 2 * isg * r0 * s ^ 2 * sg * sh + (-1 / 3 : ℝ) * T2 * ch ^ 2 * isg * r0 * s ^ 3 * sg * sh ^ 2 + (1 / 3 : ℝ) * T2 * ch ^ 2 * isg * rA0 * s ^ 3 * sg * sh ^ 2) * hiv + ((1 / 2 : ℝ) * T2 * c * cg * ch ^ 3 * r0 * s + (-1 / 2 : ℝ) * T2 * c * cg * ch * r0 * s * sh ^ 2 + (-1 / 2 : ℝ) * T2 * c * cg * ch * r0 * s + (1 / 6 : ℝ) * T2 * c * ch ^ 3 * r0 * s ^ 2 * sh + (-1 / 6 : ℝ) * T2 * c * ch ^ 3 * rA0 * s ^ 2 * sh + (-1 / 6 : ℝ) * T2 * c * ch * r0 * s ^ 2 * sh ^ 3 + (-1 / 6 : ℝ) * T2 * c * ch * r0 * s ^ 2 * sh + (1 / 6 : ℝ) * T2 * c * ch * rA0 * s ^ 2 * sh ^ 3 + (1 / 6 : ℝ) * T2 * c * ch * rA0 * s ^ 2 * sh + (-1 : ℝ) * T2 * cg * ch ^ 2 * r0 * s ^ 2 * sh + (-1 / 3 : ℝ) * T2 * ch ^ 2 * r0 * s ^ 3 * sh ^ 2 + (1 / 3 : ℝ) * T2 * ch ^ 2 * rA0 * s ^ 3 * sh ^ 2) * hisg + ((1 / 2 : ℝ) * T2 * ch ^ 2 * s * sg * sh + (-1 / 2 : ℝ) * T2 * s * sg * sh ^ 3 + (1 / 2 : ℝ) * T2 * s * sg * sh) * hich + ((1 / 2 : ℝ) * c * cg * ch ^ 3 * s + (-1 / 2 : ℝ) * c * cg * ch * s * sh ^ 2 + (-1 / 2 : ℝ) * c * cg * ch * s + (1 / 3 : ℝ) * c * ch ^ 3 * s ^ 2 * sg + (1 / 6 : ℝ) * c * ch ^ 3 * s ^ 2 * sh + (-1 / 3 : ℝ) * c * ch * s ^ 2 * sg * sh ^ 2 + (-1 / 3 : ℝ) * c * ch * s ^ 2 * sg + (-1 / 6 : ℝ) * c * ch * s ^ 2 * sh ^ 3 + (-1 / 6 : ℝ) * c * ch * s ^ 2 * sh + (-1 : ℝ) * cg * ch ^ 2 * s ^ 2 * sh + (-2 / 3 : ℝ) * ch ^ 2 * s ^ 3 * sg * sh + (-1 / 3 : ℝ) * ch ^ 2 * s ^ 3 * sh ^ 2) * hr0 + ((-2 / 3 : ℝ) * T2 * c * ch ^ 2 * s * sh + (1 / 6 : ℝ) * T2 * ch ^ 3 * rA0 * s ^ 2 + (-1 / 3 : ℝ) * T2 * ch ^ 3 * s ^ 2 + (-1 / 6 : ℝ) * T2 * ch ^ 2 * s * sh + (-1 / 6 : ℝ) * T2 * ch * rA0 * s ^ 2 * sh ^ 2 + (-1 / 6 : ℝ) * T2 * ch * rA0 * s ^ 2 + (1 / 3 : ℝ) * T2 * ch * s ^ 2 * sh ^ 2 + (1 / 3 : ℝ) * T2 * ch * s ^ 2 + (-1 / 2 : ℝ) * T2 * s * sh ^ 3 + (1 / 2 : ℝ) * T2 * s * sh + (1 / 3 : ℝ) * c * ch ^ 3 * s ^ 2 + (-1 / 3 : ℝ) * c * ch * s ^ 2 * sh ^ 2 + (-1 / 3 : ℝ) * c * ch * s ^ 2 + (-2 / 3 : ℝ) * ch ^ 2 * s ^ 3 * sh) * hsg + ((1 / 2 : ℝ) * c * ch ^ 3 * s + (-1 / 2 : ℝ) * c * ch * s * sh ^ 2 + (-1 / 2 : ℝ) * c * ch * s + (-1 : ℝ) * ch ^ 2 * s ^ 2 * sh) * hcg + ((-2 / 3 : ℝ) * c ^ 2 * ch ^ 2 * s * sh ^ 2 + (-1 : ℝ) * c * ch ^ 3 * s ^ 2 * sh + (-1 / 6 : ℝ) * c * ch ^ 2 * s * sh ^ 2 + (1 / 3 : ℝ) * c * ch * s ^ 2 * sh ^ 3 + (1 / 3 : ℝ) * c * ch * s ^ 2 * sh + (-1 / 2 : ℝ) * c * s * sh ^ 4 + (1 / 2 : ℝ) * c * s * sh ^ 2 + (1 / 6 : ℝ) * ch ^ 4 * rA0 * s ^ 3 + (-1 / 3 : ℝ) * ch ^ 4 * s ^ 3 + (-1 / 6 : ℝ) * ch ^ 3 * s ^ 2 * sh + (1 / 6 : ℝ) * ch ^ 2 * rA0 * s ^ 3 * sh ^ 2 + (-1 / 6 : ℝ) * ch ^ 2 * rA0 * s ^ 3 + (1 / 3 : ℝ) * ch ^ 2 * s ^ 3 * sh ^ 2 + (1 / 3 : ℝ) * ch ^ 2 * s ^ 3 + (-1 / 2 : ℝ) * ch * s ^ 2 * sh ^ 3 + (1 / 2 : ℝ) * ch * s ^ 2 * sh) * hT2 + ((-2 / 3 : ℝ) * c * ch ^ 2 * s * sh ^ 2 + (-1 / 2 : ℝ) * ch ^ 4 * s + (-2 / 3 : ℝ) * ch ^ 3 * s ^ 2 * sh + (-1 : ℝ) * ch ^ 2 * s * sh ^ 2 + (1 / 2 : ℝ) * ch ^ 2 * s + (-1 / 2 : ℝ) * s * sh ^ 4 + (1 / 2 : ℝ) * s * sh ^ 2) * hsc + ((1 / 6 : ℝ) * c * ch ^ 2 * rA0 * s ^ 3 + (-1 / 2 : ℝ) * c * ch * s ^ 2 * sh + (-1 : ℝ) * c * s * sh ^ 2 + (1 / 3 : ℝ) * ch ^ 2 * rA0 * s ^ 3 + (-1 / 6 : ℝ) * ch ^ 2 * s ^ 3 + (-1 / 2 : ℝ) * ch ^ 2 * s + (-1 : ℝ) * ch * s ^ 2 * sh + (1 / 2 : ℝ) * s ^ 3 * sh ^ 2 + (-1 / 2 : ℝ) * s * sh ^ 2) * hhc

set_option maxHeartbeats 1000000 in
/-- The algebraic core of the closure, second coordinate. -/
theorem closure_alg_y {s c sh ch ich sg cg iv isg r0 T2 rA0 rAk ell : ℝ}
    (hell : ell = (sh * ich + s * rA0) / 2)
    (hrAk : rAk = r0 + (3 * r0 * cg - s * sh * (rA0 - r0)) * iv * isg / 2)
    (hiv : iv * s = 1) (hisg : isg * sg = 1) (hich : ich * ch = 1) (hr0 : r0 * T2 = 1)
    (hsg : sg = s * ch + c * sh) (hcg : cg = s * sh - c * ch) (hT2 : T2 = 2 + c)
    (hsc : c ^ 2 + s ^ 2 = 1) (hhc : ch ^ 2 + sh ^ 2 = 1) :
    1 / 2 - (((ch ^ 2 - sh ^ 2) - s * rA0 * (2 * sh * ch)) + (-(-(c * (ch ^ 2 - sh ^ 2) - s * (2 * sh * ch))) +
      s * rAk * (s * (ch ^ 2 - sh ^ 2) + c * (2 * sh * ch))) - (-c - s * rAk * s) - -1) / 3 =
      -(1 / 2) + ell * (2 * sh * ch) := by
  subst hell hrAk
  have h1 : s ≠ 0 := by rintro rfl; simp at hiv
  have h2 : sg ≠ 0 := by rintro rfl; simp at hisg
  have h3 : ch ≠ 0 := by rintro rfl; simp at hich
  have h4 : T2 ≠ 0 := by rintro rfl; simp at hr0
  have hD : T2 * ch * s * sg ≠ 0 := by simp [h1, h2, h3, h4]
  apply mul_right_cancel₀ hD
  linear_combination ((-1 : ℝ) * T2 * c * cg * ch ^ 2 * isg * r0 * s * sg * sh + (-1 / 3 : ℝ) * T2 * c * ch ^ 2 * isg * r0 * s ^ 2 * sg * sh ^ 2 + (1 / 3 : ℝ) * T2 * c * ch ^ 2 * isg * rA0 * s ^ 2 * sg * sh ^ 2 + (-1 / 2 : ℝ) * T2 * cg * ch ^ 3 * isg * r0 * s ^ 2 * sg + (1 / 2 : ℝ) * T2 * cg * ch * isg * r0 * s ^ 2 * sg * sh ^ 2 + (-1 / 2 : ℝ) * T2 * cg * ch * isg * r0 * s ^ 2 * sg + (-1 / 6 : ℝ) * T2 * ch ^ 3 * isg * r0 * s ^ 3 * sg * sh + (1 / 6 : ℝ) * T2 * ch ^ 3 * isg * rA0 * s ^ 3 * sg * sh + (1 / 6 : ℝ) * T2 * ch * isg * r0 * s ^ 3 * sg * sh ^ 3 + (-1 / 6 : ℝ) * T2 * ch * isg * r0 * s ^ 3 * sg * sh + (-1 / 6 : ℝ) * T2 * ch * isg * rA0 * s ^ 3 * sg * sh ^ 3 + (1 / 6 : ℝ) * T2 * ch * isg * rA0 * s ^ 3 * sg * sh) * hiv + ((-1 : ℝ) * T2 * c * cg * ch ^ 2 * r0 * s * sh + (-1 / 3 : ℝ) * T2 * c * ch ^ 2 * r0 * s ^ 2 * sh ^ 2 + (1 / 3 : ℝ) * T2 * c * ch ^ 2 * rA0 * s ^ 2 * sh ^ 2 + (-1 / 2 : ℝ) * T2 * cg * ch ^ 3 * r0 * s ^ 2 + (1 / 2 : ℝ) * T2 * cg * ch * r0 * s ^ 2 * sh ^ 2 + (-1 / 2 : ℝ) * T2 * cg * ch * r0 * s ^ 2 + (-1 / 6 : ℝ) * T2 * ch ^ 3 * r0 * s ^ 3 * sh + (1 / 6 : ℝ) * T2 * ch ^ 3 * rA0 * s ^ 3 * sh + (1 / 6 : ℝ) * T2 * ch * r0 * s ^ 3 * sh ^ 3 + (-1 / 6 : ℝ) * T2 * ch * r0 * s ^ 3 * sh + (-1 / 6 : ℝ) * T2 * ch * rA0 * s ^ 3 * sh ^ 3 + (1 / 6 : ℝ) * T2 * ch * rA0 * s ^ 3 * sh) * hisg + ((-1 : ℝ) * T2 * ch * s * sg * sh ^ 2) * hich + ((-1 : ℝ) * c * cg * ch ^ 2 * s * sh + (-2 / 3 : ℝ) * c * ch ^ 2 * s ^ 2 * sg * sh + (-1 / 3 : ℝ) * c * ch ^ 2 * s ^ 2 * sh ^ 2 + (-1 / 2 : ℝ) * cg * ch ^ 3 * s ^ 2 + (1 / 2 : ℝ) * cg * ch * s ^ 2 * sh ^ 2 + (-1 / 2 : ℝ) * cg * ch * s ^ 2 + (-1 / 3 : ℝ) * ch ^ 3 * s ^ 3 * sg + (-1 / 6 : ℝ) * ch ^ 3 * s ^ 3 * sh + (1 / 3 : ℝ) * ch * s ^ 3 * sg * sh ^ 2 + (-1 / 3 : ℝ) * ch * s ^ 3 * sg + (1 / 6 : ℝ) * ch * s ^ 3 * sh ^ 3 + (-1 / 6 : ℝ) * ch * s ^ 3 * sh) * hr0 + ((-1 / 3 : ℝ) * T2 * c * ch ^ 3 * s + (1 / 3 : ℝ) * T2 * c * ch * s * sh ^ 2 + (-1 / 3 : ℝ) * T2 * c * ch * s + (-1 / 3 : ℝ) * T2 * ch ^ 3 * s + (-1 / 3 : ℝ) * T2 * ch ^ 2 * rA0 * s ^ 2 * sh + (2 / 3 : ℝ) * T2 * ch ^ 2 * s ^ 2 * sh + (-2 / 3 : ℝ) * T2 * ch * s * sh ^ 2 + (2 / 3 : ℝ) * T2 * ch * s + (-2 / 3 : ℝ) * c * ch ^ 2 * s ^ 2 * sh + (-1 / 3 : ℝ) * ch ^ 3 * s ^ 3 + (1 / 3 : ℝ) * ch * s ^ 3 * sh ^ 2 + (-1 / 3 : ℝ) * ch * s ^ 3) * hsg + ((-1 : ℝ) * c * ch ^ 2 * s * sh + (-1 / 2 : ℝ) * ch ^ 3 * s ^ 2 + (1 / 2 : ℝ) * ch * s ^ 2 * sh ^ 2 + (-1 / 2 : ℝ) * ch * s ^ 2) * hcg + ((-1 / 3 : ℝ) * c ^ 2 * ch ^ 3 * s * sh + (1 / 3 : ℝ) * c ^ 2 * ch * s * sh ^ 3 + (-1 / 3 : ℝ) * c ^ 2 * ch * s * sh + (-1 / 3 : ℝ) * c * ch ^ 4 * s ^ 2 + (-1 / 3 : ℝ) * c * ch ^ 3 * s * sh + (1 : ℝ) * c * ch ^ 2 * s ^ 2 * sh ^ 2 + (-1 / 3 : ℝ) * c * ch ^ 2 * s ^ 2 + (-2 / 3 : ℝ) * c * ch * s * sh ^ 3 + (2 / 3 : ℝ) * c * ch * s * sh + (-1 / 3 : ℝ) * ch ^ 4 * s ^ 2 + (-1 / 6 : ℝ) * ch ^ 3 * rA0 * s ^ 3 * sh + (2 / 3 : ℝ) * ch ^ 3 * s ^ 3 * sh + (-2 / 3 : ℝ) * ch ^ 2 * s ^ 2 * sh ^ 2 + (2 / 3 : ℝ) * ch ^ 2 * s ^ 2 + (-1 / 6 : ℝ) * ch * rA0 * s ^ 3 * sh ^ 3 + (1 / 6 : ℝ) * ch * rA0 * s ^ 3 * sh) * hT2 + ((-1 / 3 : ℝ) * c * ch ^ 3 * s * sh + (1 / 3 : ℝ) * c * ch * s * sh ^ 3 + (-1 / 3 : ℝ) * c * ch * s * sh + (-1 / 3 : ℝ) * ch ^ 4 * s ^ 2 + (1 / 3 : ℝ) * ch ^ 2 * s ^ 2 * sh ^ 2 + (-1 / 3 : ℝ) * ch ^ 2 * s ^ 2) * hsc + ((-1 / 2 : ℝ) * c * ch ^ 2 * s ^ 2 + (-1 / 6 : ℝ) * c * ch * rA0 * s ^ 3 * sh + (-1 : ℝ) * c * ch * s * sh + (-1 : ℝ) * ch ^ 2 * s ^ 2 + (-1 / 3 : ℝ) * ch * rA0 * s ^ 3 * sh + (2 / 3 : ℝ) * ch * s ^ 3 * sh) * hhc


section Closure

variable (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ)
include h0 h1 hε0 hε1

omit h0 h1 hε0 hε1 in
/-- The trigonometric facts behind the endpoint values at `ϰ = γ − ε`. -/
theorem kappa_trig :
    sin (θ + (π - θ - ε)) = 2 * sin (ε / 2) * cos (ε / 2) ∧
    cos (θ + (π - θ - ε)) = -(cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) ∧
    sin (π - θ - ε) = sin θ * (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) +
      cos θ * (2 * sin (ε / 2) * cos (ε / 2)) ∧
    cos (π - θ - ε) = -(cos θ * (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) -
      sin θ * (2 * sin (ε / 2) * cos (ε / 2))) := by
  have hse : sin ε = 2 * sin (ε / 2) * cos (ε / 2) := by
    have := sin_two_mul (ε / 2); rw [show 2 * (ε / 2) = ε by ring] at this; exact this
  have hce : cos ε = cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2 := by
    have := cos_two_mul (ε / 2); rw [show 2 * (ε / 2) = ε by ring] at this
    linear_combination this + sin_sq_add_cos_sq (ε / 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show θ + (π - θ - ε) = π - ε by ring, sin_pi_sub, hse]
  · rw [show θ + (π - θ - ε) = π - ε by ring, cos_pi_sub, hce]
  · rw [show π - θ - ε = π - (θ + ε) by ring, sin_pi_sub, sin_add, hse, hce]
  · rw [show π - θ - ε = π - (θ + ε) by ring, cos_pi_sub, cos_add, hse, hce]

theorem cos_half_pos : 0 < cos (ε / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

theorem sin_gbar_pos : 0 < sin (gbarII θ ε) :=
  sin_pos_of_pos_of_lt_pi (by unfold gbarII; linarith) (by unfold gbarII; linarith [pi_pos])

/-- `ϱ_A(ϰ)` from the amplitude equation. -/
theorem rhoAK_kappa_eq : rhoAK θ ε (π - θ - ε) = 1 / (2 + cos θ) +
    (3 * (1 / (2 + cos θ)) * cos (gbarII θ ε) -
      sin θ * sin (ε / 2) * (rhoAK θ ε 0 - 1 / (2 + cos θ))) * (sin θ)⁻¹ *
      (sin (gbarII θ ε))⁻¹ / 2 := by
  have hs := (Teardrop.Angle.sin_pos ⟨h0.le, h1⟩).ne'
  have hg := (sin_gbar_pos ε h0 h1 hε0 hε1).ne'
  have hm := m_rel ε h0 h1 hε0 hε1
  field_simp
  linear_combination hm

/-- **Proposition 18.5.1(b)** (closure), first coordinate: `q₁(ϰ) = −tan(ε/2) − ℓ_ε cos ε`. -/
theorem qsx_kappa : qsx θ ε (π - θ - ε) = -tan (ε / 2) - ellII θ ε * cos ε := by
  obtain ⟨t1, t2, t3, t4⟩ := kappa_trig (θ := θ) ε
  have hch := (cos_half_pos ε h0 h1 hε0 hε1).ne'
  have hce : cos ε = cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2 := by
    have := cos_two_mul (ε / 2); rw [show 2 * (ε / 2) = ε by ring] at this
    linear_combination this + sin_sq_add_cos_sq (ε / 2)
  have hs := (Teardrop.Angle.sin_pos ⟨h0.le, h1⟩).ne'
  have hg := (sin_gbar_pos ε h0 h1 hε0 hε1).ne'
  have h2 := (Teardrop.two_add_cos_pos θ).ne'
  have key := closure_alg_x (s := sin θ) (c := cos θ) (sh := sin (ε / 2)) (ch := cos (ε / 2))
    (ich := (cos (ε / 2))⁻¹) (sg := sin (gbarII θ ε)) (cg := cos (gbarII θ ε))
    (iv := (sin θ)⁻¹) (isg := (sin (gbarII θ ε))⁻¹) (r0 := 1 / (2 + cos θ)) (T2 := 2 + cos θ)
    (rA0 := rhoAK θ ε 0) (rAk := rhoAK θ ε (π - θ - ε)) (ell := ellII θ ε)
    (by rw [ellII, rhoAK_zero, rhoA0II, tan_eq_sin_div_cos]; ring)
    (rhoAK_kappa_eq ε h0 h1 hε0 hε1) (inv_mul_cancel₀ hs) (inv_mul_cancel₀ hg)
    (inv_mul_cancel₀ hch) (by field_simp) sin_gbarII (by rw [cos_gbarII]; ring) rfl
    (cos_sq_add_sin_sq θ) (cos_sq_add_sin_sq (ε / 2))
  rw [qsx, R1x, R2x, R1x, R2x, t1, t2, t3, t4, rhoCK_kappa, rhoCK_zero, hce, tan_eq_sin_div_cos]
  simp only [add_zero, sin_zero, cos_zero, mul_one, zero_add]
  rw [div_eq_mul_inv (sin (ε / 2))]
  linear_combination key

/-- **Proposition 18.5.1(b)** (closure), second coordinate: `q₂(ϰ) = −½ + ℓ_ε sin ε`. -/
theorem qsy_kappa : qsy θ ε (π - θ - ε) = -(1 / 2) + ellII θ ε * sin ε := by
  obtain ⟨t1, t2, t3, t4⟩ := kappa_trig (θ := θ) ε
  have hch := (cos_half_pos ε h0 h1 hε0 hε1).ne'
  have hse : sin ε = 2 * sin (ε / 2) * cos (ε / 2) := by
    have := sin_two_mul (ε / 2); rw [show 2 * (ε / 2) = ε by ring] at this; exact this
  have hs := (Teardrop.Angle.sin_pos ⟨h0.le, h1⟩).ne'
  have hg := (sin_gbar_pos ε h0 h1 hε0 hε1).ne'
  have h2 := (Teardrop.two_add_cos_pos θ).ne'
  have key := closure_alg_y (s := sin θ) (c := cos θ) (sh := sin (ε / 2)) (ch := cos (ε / 2))
    (ich := (cos (ε / 2))⁻¹) (sg := sin (gbarII θ ε)) (cg := cos (gbarII θ ε))
    (iv := (sin θ)⁻¹) (isg := (sin (gbarII θ ε))⁻¹) (r0 := 1 / (2 + cos θ)) (T2 := 2 + cos θ)
    (rA0 := rhoAK θ ε 0) (rAk := rhoAK θ ε (π - θ - ε)) (ell := ellII θ ε)
    (by rw [ellII, rhoAK_zero, rhoA0II, tan_eq_sin_div_cos]; ring)
    (rhoAK_kappa_eq ε h0 h1 hε0 hε1) (inv_mul_cancel₀ hs) (inv_mul_cancel₀ hg)
    (inv_mul_cancel₀ hch) (by field_simp) sin_gbarII (by rw [cos_gbarII]; ring) rfl
    (cos_sq_add_sin_sq θ) (cos_sq_add_sin_sq (ε / 2))
  rw [qsy, R1y, R2y, R1y, R2y, t1, t2, t3, t4, rhoCK_kappa, rhoCK_zero, hse]
  simp only [add_zero, sin_zero, cos_zero, mul_zero]
  linear_combination key

end Closure

end PartialQ

end AngledSofa.Obtuse
