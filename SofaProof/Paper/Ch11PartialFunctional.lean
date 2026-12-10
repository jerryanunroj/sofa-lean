import SofaProof.Acute.Functional
import SofaProof.Acute.Setup

/-!
# The one-phase functional for a partial turn (Sections 8.3, 8.4 with `ω < θ`)

`SofaProof/Acute/Functional.lean` treats a full turn (`ω = θ`). Theorem 11.4.1 needs the same
analysis for a shorter turn `0 < ω < θ < π/2`, `ε = θ − ω > 0`, which the paper states in
Sections 8.3–8.4 for all `0 < ω ≤ θ`. This file supplies it, reusing the integrand
`Fn.lagr` and the pointwise identity `Fn.lagr_identity`.

* The stationary data of **Proposition 8.4.1** for a partial turn: the outer corner
  `y = Z + (f − 1/s) v_α − (g − 1/s) v_β` with `Z = (tan(ε/2), 1)`, `f = f_θ`,
  `g = f_θ(ω − ·)`, has supports `a* = 1 + AsP`, `b* = 1 + BsP`. They satisfy the
  Euler–Lagrange equations (`elP_A`, `elP_B`), the end values `a*(ω) = b*(0) = 1`
  (`AsP_self`, `BsP_zero`) and the natural boundary conditions of **Proposition 8.4.2**
  (`bcP_zero`, `bcP_end`).
* **Proposition 8.4.3** for a partial turn (`value_stationaryP`):
  `Φ(a*, b*) = 1/s + (e^{kω} − 1)/(s c²) − ω/c = Q*_I(θ, ω)` (`QstarI`).
* **Theorem 8.4.5(a)** for a partial turn (`PhiP_eq`, `PhiP_le`): for Lipschitz `(a, b)` with
  `a(ω) = b(0) = 1`, the functional (8.5) (`PhiP`, including the gap term `tan(ε/2)`) equals
  `Q*_I(θ, ω) − ½ ∫_0^ω (f_L² + m_L²)`, with `m_L = y cot(t + ε) − y'` (Theorem 8.3.4).

Since `ε > 0`, `cot(t + ε)` is smooth on `[0, ω]`, so the boundary function has no singular
endpoint.
-/

noncomputable section

namespace AngledSofa.Acute.FnP

open Real Set MeasureTheory Filter Topology intervalIntegral
open AngledSofa.Acute.Fn

/-- `Z₁ = tan(ε/2)`: the outer corner `Z = (tan(ε/2), 1)` of Proposition 8.4.1. -/
def ZP (θ ω : ℝ) : ℝ := tan ((θ - ω) / 2)

/-- `a* − 1 = Z · u_α + s f_θ(ω − t) − 2`. -/
def AsP (θ ω t : ℝ) : ℝ :=
  ZP θ ω * sin (θ - t) + cos (θ - t) + (exp (cos θ / sin θ * (ω - t)) - 1 + cos θ) / cos θ - 2

/-- `a*'`. -/
def AsdP (θ ω t : ℝ) : ℝ :=
  -(ZP θ ω * cos (θ - t)) + sin (θ - t) - cos θ / sin θ * exp (cos θ / sin θ * (ω - t)) / cos θ

/-- `a*''`. -/
def AsddP (θ ω t : ℝ) : ℝ :=
  -(ZP θ ω * sin (θ - t)) - cos (θ - t) +
    (cos θ / sin θ) ^ 2 * exp (cos θ / sin θ * (ω - t)) / cos θ

/-- `b* − 1 = Z · u_β + s f_θ(t) − 2`. -/
def BsP (θ ω t : ℝ) : ℝ :=
  -(ZP θ ω * sin t) + cos t + (exp (cos θ / sin θ * t) - 1 + cos θ) / cos θ - 2

/-- `b*'`. -/
def BsdP (θ ω t : ℝ) : ℝ :=
  -(ZP θ ω * cos t) - sin t + cos θ / sin θ * exp (cos θ / sin θ * t) / cos θ

/-- `b*''`. -/
def BsddP (θ ω t : ℝ) : ℝ :=
  ZP θ ω * sin t - cos t + (cos θ / sin θ) ^ 2 * exp (cos θ / sin θ * t) / cos θ

variable {θ ω : ℝ}

/-- The Euler–Lagrange equation for `a` (Proposition 8.4.2): `ρ_α = (g − τ)/s`. -/
theorem elP_A (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    AsddP θ ω t + (AsP θ ω t + 1) =
      (BsdP θ ω t + ((AsP θ ω t + 1) - cos θ * (BsP θ ω t + 1)) / sin θ - (1 - cos θ) / sin θ) /
        sin θ := by
  have hsc := sin_sq_add_cos_sq θ
  simp only [AsddP, AsP, BsdP, BsP, sin_sub, cos_sub]
  generalize exp (cos θ / sin θ * (ω - t)) = Ea
  generalize exp (cos θ / sin θ * t) = Eb
  field_simp
  linear_combination (Ea - 1) * hsc

/-- The Euler–Lagrange equation for `b` (Proposition 8.4.2): `ρ_β = (f − τ)/s`. -/
theorem elP_B (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    BsddP θ ω t + (BsP θ ω t + 1) =
      (((BsP θ ω t + 1) - cos θ * (AsP θ ω t + 1)) / sin θ - AsdP θ ω t - (1 - cos θ) / sin θ) /
        sin θ := by
  have hsc := sin_sq_add_cos_sq θ
  simp only [AsdP, AsP, BsddP, BsP, sin_sub, cos_sub]
  generalize exp (cos θ / sin θ * (ω - t)) = Ea
  generalize exp (cos θ / sin θ * t) = Eb
  field_simp
  linear_combination (Eb - 1 - cos θ * ZP θ ω * sin t + cos θ * cos t) * hsc

theorem hasDerivAt_AsP (t : ℝ) : HasDerivAt (AsP θ ω) (AsdP θ ω t) t := by
  have h1 := ((hasDerivAt_id t).const_sub θ).sin
  have h2 := ((hasDerivAt_id t).const_sub θ).cos
  have h3 := (((hasDerivAt_id t).const_sub ω).const_mul (cos θ / sin θ)).exp
  have := ((((h1.const_mul (ZP θ ω)).add h2).add
    (((h3.sub_const 1).add_const (cos θ)).div_const (cos θ))).sub_const 2)
  refine this.congr_deriv ?_
  simp only [AsdP, id]
  ring

theorem hasDerivAt_AsdP (t : ℝ) : HasDerivAt (AsdP θ ω) (AsddP θ ω t) t := by
  have h1 := ((hasDerivAt_id t).const_sub θ).sin
  have h2 := ((hasDerivAt_id t).const_sub θ).cos
  have h3 := (((hasDerivAt_id t).const_sub ω).const_mul (cos θ / sin θ)).exp
  have := ((h2.const_mul (ZP θ ω)).neg.add h1).sub
    ((h3.const_mul (cos θ / sin θ)).div_const (cos θ))
  refine this.congr_deriv ?_
  simp only [AsddP, id]
  ring

theorem hasDerivAt_BsP (t : ℝ) : HasDerivAt (BsP θ ω) (BsdP θ ω t) t := by
  have h3 := ((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp
  have := (((((hasDerivAt_sin t).const_mul (ZP θ ω)).neg.add (hasDerivAt_cos t)).add
    (((h3.sub_const 1).add_const (cos θ)).div_const (cos θ))).sub_const 2)
  refine this.congr_deriv ?_
  simp only [BsdP, id]
  ring

theorem hasDerivAt_BsdP (t : ℝ) : HasDerivAt (BsdP θ ω) (BsddP θ ω t) t := by
  have h3 := ((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp
  have := ((((hasDerivAt_cos t).const_mul (ZP θ ω)).neg.sub (hasDerivAt_sin t)).add
    ((h3.const_mul (cos θ / sin θ)).div_const (cos θ)))
  refine this.congr_deriv ?_
  simp only [BsddP, id]
  ring

theorem contDiff_AsP : ContDiff ℝ 1 (AsP θ ω) := by unfold AsP; fun_prop
theorem contDiff_AsdP : ContDiff ℝ 1 (AsdP θ ω) := by unfold AsdP; fun_prop
theorem contDiff_BsP : ContDiff ℝ 1 (BsP θ ω) := by unfold BsP; fun_prop
theorem contDiff_BsdP : ContDiff ℝ 1 (BsdP θ ω) := by unfold BsdP; fun_prop

theorem continuous_AsP : Continuous (AsP θ ω) := contDiff_AsP.continuous
theorem continuous_AsdP : Continuous (AsdP θ ω) := contDiff_AsdP.continuous
theorem continuous_BsP : Continuous (BsP θ ω) := contDiff_BsP.continuous
theorem continuous_BsdP : Continuous (BsdP θ ω) := contDiff_BsdP.continuous

theorem trig_ne (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) :
    sin θ ≠ 0 ∧ cos θ ≠ 0 ∧ sin (θ - ω) ≠ 0 :=
  ⟨(sin_pos_of_pos_of_lt_pi (hω0.trans hωθ) (by linarith [pi_pos])).ne',
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩).ne',
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'⟩

/-- `tan(ε/2) sin ε + cos ε = 1`. -/
theorem ZP_mul (hε : sin (θ - ω) ≠ 0) : ZP θ ω * sin (θ - ω) + cos (θ - ω) = 1 :=
  AngledSofa.Acute.tan_half_mul_sin_add_cos' hε

theorem AsP_self (hc : cos θ ≠ 0) (hε : sin (θ - ω) ≠ 0) : AsP θ ω ω = 0 := by
  have h := ZP_mul hε
  simp only [AsP, sub_self, mul_zero, exp_zero]
  field_simp
  linear_combination cos θ * h

theorem BsP_zero (hc : cos θ ≠ 0) : BsP θ ω 0 = 0 := by
  simp only [BsP, sin_zero, cos_zero, mul_zero, exp_zero]
  field_simp; ring

/-- The natural boundary condition at `t = 0`: `a*'(0) + k a*(0) = 0`. -/
theorem bcP_zero (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) :
    AsdP θ ω 0 + cos θ / sin θ * (AsP θ ω 0 + 1) = 0 := by
  have hsc := sin_sq_add_cos_sq θ
  simp only [AsdP, AsP, sub_zero]
  generalize exp (cos θ / sin θ * ω) = E
  field_simp
  linear_combination hsc

/-- The natural boundary condition at `t = ω`: `k b*(ω) - b*'(ω) = 0`. -/
theorem bcP_end (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (hε : sin (θ - ω) ≠ 0) :
    cos θ / sin θ * (BsP θ ω ω + 1) - BsdP θ ω ω = 0 := by
  have h := ZP_mul hε
  rw [sin_sub, cos_sub] at h
  simp only [BsP, BsdP]
  generalize exp (cos θ / sin θ * ω) = E
  field_simp
  linear_combination h

/-- The value `Q*_I(θ, ω) = 1/s + (e^{kω} − 1)/(s c²) − ω/c` (Theorem 11.4.1). -/
def QstarI (θ ω : ℝ) : ℝ :=
  1 / sin θ + (exp (ω * (cos θ / sin θ)) - 1) / (sin θ * cos θ ^ 2) - ω / cos θ

/-- An antiderivative of `2 + (a* − 1) + (b* − 1)`. -/
def GP (θ ω t : ℝ) : ℝ :=
  2 * t + (ZP θ ω * cos (θ - t) - sin (θ - t) +
      (-(exp (cos θ / sin θ * (ω - t)) / (cos θ / sin θ)) + (cos θ - 1) * t) / cos θ - 2 * t) +
    (ZP θ ω * cos t + sin t + (exp (cos θ / sin θ * t) / (cos θ / sin θ) + (cos θ - 1) * t) /
      cos θ - 2 * t)

theorem hasDerivAt_GP (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (GP θ ω) (2 + AsP θ ω t + BsP θ ω t) t := by
  have hk : cos θ / sin θ ≠ 0 := div_ne_zero hc hs
  have h1 := ((hasDerivAt_id t).const_sub θ).sin
  have h2 := ((hasDerivAt_id t).const_sub θ).cos
  have h3 := (((hasDerivAt_id t).const_sub ω).const_mul (cos θ / sin θ)).exp
  have h4 := ((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp
  have := (((hasDerivAt_id t).const_mul 2).add
    (((((h2.const_mul (ZP θ ω)).sub h1).add
      ((((h3.div_const (cos θ / sin θ)).neg).add ((hasDerivAt_id t).const_mul (cos θ - 1))).div_const
        (cos θ))).sub ((hasDerivAt_id t).const_mul 2)))).add
    (((((hasDerivAt_cos t).const_mul (ZP θ ω)).add (hasDerivAt_sin t)).add
      (((h4.div_const (cos θ / sin θ)).add ((hasDerivAt_id t).const_mul (cos θ - 1))).div_const
        (cos θ))).sub ((hasDerivAt_id t).const_mul 2))
  unfold GP
  refine this.congr_deriv ?_
  simp only [AsP, BsP, id]
  field_simp
  ring

/-- `tan(ε/2) (sin θ + sin ω) = cos ω − cos θ`. -/
theorem ZP_mul_sin_add (hε : sin (θ - ω) ≠ 0) :
    ZP θ ω * (sin θ + sin ω) = cos ω - cos θ := by
  have h := ZP_mul hε
  have hw := sin_sq_add_cos_sq ω
  have hθ := sin_sq_add_cos_sq θ
  have key : (ZP θ ω * (sin θ + sin ω) - (cos ω - cos θ)) * sin (θ - ω) = 0 := by
    rw [sin_sub] at h ⊢
    rw [cos_sub] at h
    linear_combination (sin θ + sin ω) * h + (-sin θ) * hw + (-sin ω) * hθ
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hε)

/-- **Proposition 8.4.3** for a partial turn (`0 < ω < θ < π/2`):
`Φ(a*, b*) = ½ ∫_0^ω (a* + b*) + (k/2)(a*(0) + b*(ω)) + tan(ε/2) = Q*_I(θ, ω)`. -/
theorem value_stationaryP (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) :
    (1 / 2) * (∫ t in (0 : ℝ)..ω, (2 + AsP θ ω t + BsP θ ω t)) +
      cos θ / sin θ / 2 * ((AsP θ ω 0 + 1) + (BsP θ ω ω + 1)) + ZP θ ω = QstarI θ ω := by
  obtain ⟨hs, hc, hε⟩ := trig_ne hω0 hωθ hθ1
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_GP hs hc t)
    (by
      have h1 : Continuous (AsP θ ω) := continuous_AsP
      have h2 : Continuous (BsP θ ω) := continuous_BsP
      apply Continuous.intervalIntegrable; fun_prop)]
  have hsc := sin_sq_add_cos_sq θ
  have hw := sin_sq_add_cos_sq ω
  have hZ := ZP_mul_sin_add hε
  have hpos : sin θ + sin ω ≠ 0 := by
    have := sin_pos_of_pos_of_lt_pi hω0 (by linarith [pi_pos])
    have := sin_pos_of_pos_of_lt_pi (hω0.trans hωθ) (by linarith [pi_pos])
    linarith
  simp only [GP, AsP, BsP, QstarI, sub_self, sub_zero, mul_zero, exp_zero, cos_zero, sin_zero]
  rw [mul_comm ω (cos θ / sin θ), sin_sub, cos_sub]
  generalize exp (cos θ / sin θ * ω) = E
  have hZ' : ZP θ ω = (cos ω - cos θ) / (sin θ + sin ω) := by
    rw [← hZ]; field_simp
  rw [hZ']
  field_simp
  linear_combination (cos θ ^ 3 * sin θ + cos θ ^ 2 * sin θ) * hw +
    (-cos θ ^ 2 * cos ω * sin θ + cos θ ^ 2 * sin θ + 2 * cos θ ^ 2 * sin ω +
      sin θ * (-2 + 2 * E) + sin ω * (-2 + 2 * E)) * hsc

/-! ## The exact identity for a partial turn (Theorem 8.4.5(a), `ω < θ`) -/

/-- `x = a − a*`. -/
def xDP (θ ω : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := a t - 1 - AsP θ ω t

/-- `y = b − b*`. -/
def yDP (θ ω : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ := b t - 1 - BsP θ ω t

/-- `cot(t + ε)`, the logarithmic derivative of `sin(t + ε)` (Theorem 8.3.4). -/
def cotE (θ ω t : ℝ) : ℝ := cos (t + (θ - ω)) / sin (t + (θ - ω))

/-- `f_L = (y − c x)/s − x'` (Theorem 8.3.4). -/
def fLP (θ ω : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  (yDP θ ω b t - cos θ * xDP θ ω a t) / sin θ - (deriv a t - AsdP θ ω t)

/-- `m_L = y cot(t + ε) − y'` (Theorem 8.3.4). -/
def mLP (θ ω : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  yDP θ ω b t * cotE θ ω t - (deriv b t - BsdP θ ω t)

/-- The boundary function; its derivative is `Fn.Bd` with `C = cot(t + ε)`. -/
def BtotP (θ ω : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  xDP θ ω a t * (-2 * AsdP θ ω t + BsP θ ω t / sin θ) +
    yDP θ ω b t * (-2 * BsdP θ ω t - AsP θ ω t / sin θ) -
    xDP θ ω a t * (yDP θ ω b t - cos θ * xDP θ ω a t) / sin θ - AsP θ ω t * AsdP θ ω t -
    BsP θ ω t * BsdP θ ω t - yDP θ ω b t * (yDP θ ω b t * cotE θ ω t)

/-- **Equation (8.5)** for a partial turn: `Φ(a, b) = ½ ∫_0^ω (a² − a'² + b² − b'² − q × q')
+ (k/2)(a(0)² + b(ω)²) + tan(ε/2)`. -/
def PhiP (θ ω : ℝ) (a b : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ t in (0 : ℝ)..ω, lagr θ (a t) (b t) (deriv a t) (deriv b t)) +
    cos θ / sin θ / 2 * (a 0 ^ 2 + b ω ^ 2) + ZP θ ω

section identity

variable {a b : ℝ → ℝ}

theorem hasDerivAt_cotE {t : ℝ} (ht : sin (t + (θ - ω)) ≠ 0) :
    HasDerivAt (cotE θ ω) (-(1 + cotE θ ω t ^ 2)) t :=
  (Fn.hasDerivAt_cot ht).comp_add_const t (θ - ω)

theorem hasDerivAt_BtotP {t : ℝ} (ht : sin (t + (θ - ω)) ≠ 0) (ha : DifferentiableAt ℝ a t)
    (hb : DifferentiableAt ℝ b t) :
    HasDerivAt (BtotP θ ω a b) (Bd θ (cotE θ ω t) (AsP θ ω t) (AsdP θ ω t) (AsddP θ ω t)
      (BsP θ ω t) (BsdP θ ω t) (BsddP θ ω t) (xDP θ ω a t) (yDP θ ω b t)
      (deriv a t - AsdP θ ω t) (deriv b t - BsdP θ ω t)) t := by
  have hx : HasDerivAt (xDP θ ω a) (deriv a t - AsdP θ ω t) t :=
    (ha.hasDerivAt.sub_const 1).sub (hasDerivAt_AsP t)
  have hy : HasDerivAt (yDP θ ω b) (deriv b t - BsdP θ ω t) t :=
    (hb.hasDerivAt.sub_const 1).sub (hasDerivAt_BsP t)
  have hA := hasDerivAt_AsP (θ := θ) (ω := ω) t
  have hAd := hasDerivAt_AsdP (θ := θ) (ω := ω) t
  have hB := hasDerivAt_BsP (θ := θ) (ω := ω) t
  have hBd := hasDerivAt_BsdP (θ := θ) (ω := ω) t
  have := (((((hx.mul ((hAd.const_mul (-2)).add (hB.div_const (sin θ)))).add
    (hy.mul ((hBd.const_mul (-2)).sub (hA.div_const (sin θ))))).sub
    ((hx.mul (hy.sub (hx.const_mul (cos θ)))).div_const (sin θ))).sub (hA.mul hAd)).sub
    (hB.mul hBd)).sub (hy.mul (hy.mul (hasDerivAt_cotE ht)))
  refine this.congr_deriv ?_
  simp only [Bd, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  ring

theorem sin_add_eps_pos (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) {t : ℝ}
    (ht : t ∈ Icc 0 ω) : 0 < sin (t + (θ - ω)) :=
  sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])

theorem continuousOn_cotE (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) :
    ContinuousOn (cotE θ ω) (Icc 0 ω) := by
  unfold cotE
  exact ((continuous_cos.comp (continuous_add_const _)).continuousOn).div
    ((continuous_sin.comp (continuous_add_const _)).continuousOn)
    fun t ht => (sin_add_eps_pos hω0 hωθ hθ1 ht).ne'

theorem ac_BtotP (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) {e : ℝ} (he : 0 ≤ e)
    (heω : e ≤ ω) {La Lb : NNReal} (ha : LipschitzWith La a) (hb : LipschitzWith Lb b) :
    AbsolutelyContinuousOnInterval (BtotP θ ω a b) e ω := by
  have hc1 : AbsolutelyContinuousOnInterval (fun _ => (1 : ℝ)) e ω :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hAs : AbsolutelyContinuousOnInterval (AsP θ ω) e ω :=
    contDiff_AsP.contDiffOn.absolutelyContinuousOnInterval
  have hAsd : AbsolutelyContinuousOnInterval (AsdP θ ω) e ω :=
    contDiff_AsdP.contDiffOn.absolutelyContinuousOnInterval
  have hBs : AbsolutelyContinuousOnInterval (BsP θ ω) e ω :=
    contDiff_BsP.contDiffOn.absolutelyContinuousOnInterval
  have hBsd : AbsolutelyContinuousOnInterval (BsdP θ ω) e ω :=
    contDiff_BsdP.contDiffOn.absolutelyContinuousOnInterval
  have hcot : AbsolutelyContinuousOnInterval (cotE θ ω) e ω := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    unfold cotE
    refine (show ContDiff ℝ 1 fun t => cos (t + (θ - ω)) by fun_prop).contDiffOn.div
      (show ContDiff ℝ 1 fun t => sin (t + (θ - ω)) by fun_prop).contDiffOn fun t ht => ?_
    rw [uIcc_of_le heω] at ht
    exact (sin_add_eps_pos hω0 hωθ hθ1 ⟨he.trans ht.1, ht.2⟩).ne'
  have hx : AbsolutelyContinuousOnInterval (xDP θ ω a) e ω :=
    ((ha.lipschitzOnWith (s := uIcc e ω)).absolutelyContinuousOnInterval.fun_sub hc1).fun_sub hAs
  have hy : AbsolutelyContinuousOnInterval (yDP θ ω b) e ω :=
    ((hb.lipschitzOnWith (s := uIcc e ω)).absolutelyContinuousOnInterval.fun_sub hc1).fun_sub hBs
  have := (((((hx.fun_mul ((hAsd.const_mul (-2)).fun_add (hBs.const_mul (sin θ)⁻¹))).fun_add
    (hy.fun_mul ((hBsd.const_mul (-2)).fun_sub (hAs.const_mul (sin θ)⁻¹)))).fun_sub
    ((hx.fun_mul (hy.fun_sub (hx.const_mul (cos θ)))).const_mul (sin θ)⁻¹)).fun_sub
    (hAs.fun_mul hAsd)).fun_sub (hBs.fun_mul hBsd)).fun_sub (hy.fun_mul (hy.fun_mul hcot))
  convert this using 1
  · rfl
  · funext t
    simp only [BtotP]
    ring

/-- **Theorem 8.4.5(a)** for a partial turn (`0 < ω < θ < π/2`), in support data: for
Lipschitz `(a, b)` with `a(ω) = b(0) = 1`,
`Φ(a, b) = Q*_I(θ, ω) − ½ ∫_0^ω (f_L² + m_L²) dt`, `L = (a − a*, b − b*)`, where
`Q*_I(θ, ω) = Φ(a*, b*)` is the value of Proposition 8.4.3. -/
theorem PhiP_eq (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) {La Lb : NNReal}
    (ha : LipschitzWith La a) (hb : LipschitzWith Lb b) (ha1 : a ω = 1) (hb1 : b 0 = 1) :
    PhiP θ ω a b =
      QstarI θ ω - (1 / 2) * ∫ t in (0 : ℝ)..ω, (fLP θ ω a b t ^ 2 + mLP θ ω b t ^ 2) := by
  obtain ⟨hs, hc, hε⟩ := trig_ne hω0 hωθ hθ1
  have hac := ha.continuous
  have hbc := hb.continuous
  have hAs : Continuous (AsP θ ω) := continuous_AsP
  have hAsd : Continuous (AsdP θ ω) := continuous_AsdP
  have hBs : Continuous (BsP θ ω) := continuous_BsP
  have hBsd : Continuous (BsdP θ ω) := continuous_BsdP
  have hxc : Continuous (xDP θ ω a) := by unfold xDP; fun_prop
  have hyc : Continuous (yDP θ ω b) := by unfold yDP; fun_prop
  have hcot := continuousOn_cotE hω0 hωθ hθ1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hyc.continuousOn.mul hcot)
  have hwm : Measurable fun t => yDP θ ω b t * cotE θ ω t := by
    unfold cotE
    exact hyc.measurable.mul ((continuous_cos.comp (continuous_add_const _)).measurable.div
      (continuous_sin.comp (continuous_add_const _)).measurable)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hω0.le⟩)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = La + Lb + K := ⟨_, rfl⟩
  have hda : ∀ t ∈ Icc 0 ω, |deriv a t| ≤ M := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) ha
    rw [Real.norm_eq_abs] at this
    have := Lb.2; linarith
  have hdb : ∀ t ∈ Icc 0 ω, |deriv b t| ≤ M := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hb
    rw [Real.norm_eq_abs] at this
    have := La.2; linarith
  have hwM : ∀ t ∈ Icc 0 ω, |yDP θ ω b t * cotE θ ω t| ≤ M := fun t ht => by
    have := hK t ht
    rw [Real.norm_eq_abs, Pi.mul_apply] at this
    have := La.2; have := Lb.2; linarith
  set I1 : ℝ → ℝ := fun t => lagr θ (a t) (b t) (deriv a t) (deriv b t)
  set I2 : ℝ → ℝ := fun t => 2 + AsP θ ω t + BsP θ ω t
  set I3 : ℝ → ℝ := fun t => fLP θ ω a b t ^ 2 + mLP θ ω b t ^ 2
  set I4 : ℝ → ℝ := fun t => Bd θ (cotE θ ω t) (AsP θ ω t) (AsdP θ ω t) (AsddP θ ω t)
    (BsP θ ω t) (BsdP θ ω t) (BsddP θ ω t) (xDP θ ω a t) (yDP θ ω b t)
    (deriv a t - AsdP θ ω t) (deriv b t - BsdP θ ω t)
  have pw : ∀ t, I1 t = I2 t - I3 t + I4 t := by
    intro t
    have e := lagr_identity hs (cotE θ ω t) (AsP θ ω t) (AsdP θ ω t) (AsddP θ ω t) (BsP θ ω t)
      (BsdP θ ω t) (BsddP θ ω t) (xDP θ ω a t) (yDP θ ω b t) (deriv a t - AsdP θ ω t)
      (deriv b t - BsdP θ ω t) (elP_A hs hc t) (elP_B hs hc t)
    rw [show AsP θ ω t + 1 + xDP θ ω a t = a t by unfold xDP; ring,
      show BsP θ ω t + 1 + yDP θ ω b t = b t by unfold yDP; ring,
      show AsdP θ ω t + (deriv a t - AsdP θ ω t) = deriv a t by ring,
      show BsdP θ ω t + (deriv b t - BsdP θ ω t) = deriv b t by ring] at e
    simp only [I1, I2, I3, I4, e, fLP, mLP]
    ring
  have h1 : IntervalIntegrable I1 volume 0 ω :=
    intervalIntegrable_of_bdd hω0.le
      (fun p : ℝ × ℝ × ℝ × ℝ => lagr θ (a p.1) (b p.1) p.2.1 p.2.2.1)
      (by unfold lagr crossX kapA; fun_prop) (measurable_deriv a) (measurable_deriv b) hwm M
      hda hdb hwM
  have h2 : IntervalIntegrable I2 volume 0 ω := by
    apply Continuous.intervalIntegrable; fun_prop
  have h3 : IntervalIntegrable I3 volume 0 ω :=
    intervalIntegrable_of_bdd hω0.le
      (fun p : ℝ × ℝ × ℝ × ℝ =>
        ((yDP θ ω b p.1 - cos θ * xDP θ ω a p.1) / sin θ - (p.2.1 - AsdP θ ω p.1)) ^ 2 +
          (p.2.2.2 - (p.2.2.1 - BsdP θ ω p.1)) ^ 2)
      (by fun_prop) (measurable_deriv a) (measurable_deriv b) hwm M hda hdb hwM
  have h4 : IntervalIntegrable I4 volume 0 ω := by
    have e : I4 = fun t => I1 t - I2 t + I3 t := funext fun t => by rw [pw t]; ring
    rw [e]
    exact (h1.sub h2).add h3
  have hy0 : yDP θ ω b 0 = 0 := by simp [yDP, hb1, BsP_zero hc]
  have hxω : xDP θ ω a ω = 0 := by simp [xDP, ha1, AsP_self hc hε]
  have hftc : ∫ t in (0 : ℝ)..ω, I4 t = BtotP θ ω a b ω - BtotP θ ω a b 0 := by
    refine integral_eq_sub_of_ac_Ioc hω0 ?_ (fun e he => ac_BtotP hω0 hωθ hθ1 he.1.le he.2.le
      ha hb) ?_ h4
    · have hcot0 : ContinuousAt (cotE θ ω) 0 := by
        unfold cotE
        exact ((continuous_cos.comp (continuous_add_const _)).continuousAt).div
          ((continuous_sin.comp (continuous_add_const _)).continuousAt)
          (sin_add_eps_pos hω0 hωθ hθ1 ⟨le_rfl, hω0.le⟩).ne'
      have : ContinuousAt (BtotP θ ω a b) 0 := by
        unfold BtotP
        exact ((((((hxc.continuousAt.mul ((hAsd.continuousAt.const_mul (-2)).add
          (hBs.continuousAt.div_const _))).add (hyc.continuousAt.mul
          ((hBsd.continuousAt.const_mul (-2)).sub (hAs.continuousAt.div_const _)))).sub
          ((hxc.continuousAt.mul (hyc.continuousAt.sub (hxc.continuousAt.const_mul _))).div_const
            _)).sub (hAs.continuousAt.mul hAsd.continuousAt)).sub
          (hBs.continuousAt.mul hBsd.continuousAt)).sub
          (hyc.continuousAt.mul (hyc.continuousAt.mul hcot0)))
      exact this.continuousWithinAt
    · filter_upwards [ha.ae_differentiableAt, hb.ae_differentiableAt] with t hta htb ht
      exact hasDerivAt_BtotP (sin_add_eps_pos hω0 hωθ hθ1 ⟨ht.1.le, ht.2.le⟩).ne' hta htb
  have hI : ∫ t in (0 : ℝ)..ω, I1 t =
      (∫ t in (0 : ℝ)..ω, I2 t) - (∫ t in (0 : ℝ)..ω, I3 t) +
        (BtotP θ ω a b ω - BtotP θ ω a b 0) := by
    rw [integral_congr (fun t _ => pw t), integral_add (h2.sub h3) h4, integral_sub h2 h3, hftc]
  have hv := value_stationaryP hω0 hωθ hθ1
  have hb0 := bcP_zero (ω := ω) hs hc
  have hbω := bcP_end hs hc hε
  have hcotω : cotE θ ω ω = cos θ / sin θ := by
    simp only [cotE, show ω + (θ - ω) = θ by ring]
  unfold PhiP
  change (1 / 2) * (∫ t in (0 : ℝ)..ω, I1 t) + _ + _ = _
  rw [hI, ← hv]
  simp only [BtotP, hy0, hxω, AsP_self hc hε, BsP_zero hc, hcotω]
  have ea : a 0 = AsP θ ω 0 + 1 + xDP θ ω a 0 := by unfold xDP; ring
  have eb : b ω = BsP θ ω ω + 1 + yDP θ ω b ω := by unfold yDP; ring
  rw [ea, eb]
  linear_combination (1 / 2) * (2 * xDP θ ω a 0 + AsP θ ω 0) * hb0 +
    (1 / 2) * (2 * yDP θ ω b ω + BsP θ ω ω) * hbω

/-- **Theorem 8.4.5(a)**, the inequality, for a partial turn: `Φ(a, b) ≤ Q*_I(θ, ω)`. -/
theorem PhiP_le (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) {La Lb : NNReal}
    (ha : LipschitzWith La a) (hb : LipschitzWith Lb b) (ha1 : a ω = 1) (hb1 : b 0 = 1) :
    PhiP θ ω a b ≤ QstarI θ ω := by
  rw [PhiP_eq hω0 hωθ hθ1 ha hb ha1 hb1]
  have : 0 ≤ ∫ t in (0 : ℝ)..ω, (fLP θ ω a b t ^ 2 + mLP θ ω b t ^ 2) :=
    integral_nonneg hω0.le fun t _ => by positivity
  linarith

end identity
