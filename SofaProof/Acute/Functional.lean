import Mathlib

/-!
# The one-phase functional in support data (Sections 8.3 and 8.4)

This file is pure analysis on `[0, θ]`, `0 < θ < π/2`; it depends only on Mathlib. Write
`s = sin θ`, `c = cos θ`, `k = c/s`, `τ = (1 - c)/s`.

For a pair `(a, b)` of support data (Section 8.3) with `a(θ) = b(0) = 1`, the inner corner is
`q = (a - 1) u_α + κ_α v_α` with `κ_α = ((b - 1) - c (a - 1))/s` (equation (8.3)), and in the
rotating frame `q × q' = (a - 1)² + (a - 1) κ_α' - κ_α a' + κ_α²` (`crossX`). For a full turn
(`ω = θ`, `ε = 0`) the functional (8.5) is

  `Φ(a, b) = ½ ∫_0^θ (a² - a'² + b² - b'² - q × q') dt + (k/2)(a(0)² + b(θ)²)`  (`Phi`).

The stationary data `(a*, b*)` of Proposition 8.4.1 are explicit (`As`, `Bs`, with
`a* = 1 + As`, `b* = 1 + Bs`): they are the supports of the outer corner
`y = Z + (f - 1/s) v_α - (g - 1/s) v_β`, `Z = (1/s - f_θ(θ), 1)`, namely
`a* = Z · u_α + s g - 1`, `b* = Z · u_β + s f - 1`. They satisfy the Euler–Lagrange equations
`ρ_α = (g - τ)/s`, `ρ_β = (f - τ)/s` (`el_A`, `el_B`) and the natural boundary conditions
`a*'(0) + k a*(0) = 0`, `k b*(θ) - b*'(θ) = 0` (Proposition 8.4.2).

The main result (`Phi_eq`) is the exact identity of **Theorem 8.4.5(a)** in support data,

  `Φ(a, b) = A₁(θ) - ½ ∫_0^θ (f_L² + m_L²) dt`,  `L = (x, y) = (a - a*, b - b*)`,

with `f_L = (y - c x)/s - x'` and `m_L = y cot t - y'` (Theorem 8.3.4), and with
`Φ(a*, b*) = A₁(θ)` (Proposition 8.4.3). It is proved by one pointwise identity
(`lagr_identity`), which combines the first variation (8.9), the square (8.7) of Lemma 8.3.3 for
the α-part and the square (8.8) with `D = sin t` for the β-part, followed by one integration.
-/

noncomputable section

namespace AngledSofa.Acute.Fn

open Real Set MeasureTheory Filter Topology intervalIntegral

/-! ## The integrand -/

/-- `κ_α = ((b - 1) - c (a - 1))/s` (equation (8.3)). -/
def kapA (θ a b : ℝ) : ℝ := ((b - 1) - cos θ * (a - 1)) / sin θ

/-- `q × q'` in support data: `(a - 1)² + (a - 1) κ_α' - κ_α a' + κ_α²`. -/
def crossX (θ a b ap bp : ℝ) : ℝ :=
  (a - 1) ^ 2 + (a - 1) * ((bp - cos θ * ap) / sin θ) - kapA θ a b * ap + kapA θ a b ^ 2

/-- The integrand of (8.5): `a² - a'² + b² - b'² - q × q'`. -/
def lagr (θ a b ap bp : ℝ) : ℝ := a ^ 2 - ap ^ 2 + b ^ 2 - bp ^ 2 - crossX θ a b ap bp

/-- **Equation (8.5)** for a full turn (`ε = 0`). -/
def Phi (θ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ t in (0 : ℝ)..θ, lagr θ (a t) (b t) (deriv a t) (deriv b t)) +
    cos θ / sin θ / 2 * (a 0 ^ 2 + b θ ^ 2)

/-- `A₁(θ) = (e^{θ cot θ} - s²)/(s c²) - θ/c`. -/
def A1val (θ : ℝ) : ℝ :=
  (exp (θ * (cos θ / sin θ)) - sin θ ^ 2) / (sin θ * cos θ ^ 2) - θ / cos θ

/-! ## The stationary data (Proposition 8.4.1) -/

/-- `Z₁ = 1/s - f_θ(θ)`. -/
def Z0 (θ : ℝ) : ℝ := 1 / sin θ - (exp (cos θ / sin θ * θ) - 1 + cos θ) / (sin θ * cos θ)

/-- `a* - 1`. -/
def As (θ t : ℝ) : ℝ :=
  Z0 θ * sin (θ - t) + cos (θ - t) + (exp (cos θ / sin θ * (θ - t)) - 1 + cos θ) / cos θ - 2

/-- `a*'`. -/
def Asd (θ t : ℝ) : ℝ :=
  -(Z0 θ * cos (θ - t)) + sin (θ - t) - cos θ / sin θ * exp (cos θ / sin θ * (θ - t)) / cos θ

/-- `a*''`. -/
def Asdd (θ t : ℝ) : ℝ :=
  -(Z0 θ * sin (θ - t)) - cos (θ - t) +
    (cos θ / sin θ) ^ 2 * exp (cos θ / sin θ * (θ - t)) / cos θ

/-- `b* - 1`. -/
def Bs (θ t : ℝ) : ℝ :=
  -(Z0 θ * sin t) + cos t + (exp (cos θ / sin θ * t) - 1 + cos θ) / cos θ - 2

/-- `b*'`. -/
def Bsd (θ t : ℝ) : ℝ :=
  -(Z0 θ * cos t) - sin t + cos θ / sin θ * exp (cos θ / sin θ * t) / cos θ

/-- `b*''`. -/
def Bsdd (θ t : ℝ) : ℝ :=
  Z0 θ * sin t - cos t + (cos θ / sin θ) ^ 2 * exp (cos θ / sin θ * t) / cos θ

/-- The boundary function whose derivative absorbs the linear terms (8.9) and the two
boundary squares of Theorem 8.3.4: its derivative is `Bd`. -/
def Bd (θ C A Ap App B Bp Bpp x y xp yp : ℝ) : ℝ :=
  xp * (-2 * Ap + B / sin θ) + x * (-2 * App + Bp / sin θ) + yp * (-2 * Bp - A / sin θ) +
    y * (-2 * Bpp - Ap / sin θ) - (xp * (y - cos θ * x) + x * (yp - cos θ * xp)) / sin θ -
    2 * y * yp * C + y ^ 2 * (1 + C ^ 2) - Ap ^ 2 - A * App - Bp ^ 2 - B * Bpp

/-- **The pointwise identity.** If `(A, B) = (a* - 1, b* - 1)` satisfies the Euler–Lagrange
equations at `t`, then for every displacement `(x, y)` with derivatives `(x', y')`,
`lagr(a* + x, b* + y) = a* + b* - f_L² - m_L² + B'`, where `C` stands for `cot t` and `B'` is
the derivative `Bd` of the boundary function. This combines the first variation (8.9), the
square (8.7) of Lemma 8.3.3 and the square (8.8) with `D = sin t`. -/
theorem lagr_identity {θ : ℝ} (hs : sin θ ≠ 0) (C A Ap App B Bp Bpp x y xp yp : ℝ)
    (hE1 : App + (A + 1) =
      (Bp + ((A + 1) - cos θ * (B + 1)) / sin θ - (1 - cos θ) / sin θ) / sin θ)
    (hE2 : Bpp + (B + 1) =
      (((B + 1) - cos θ * (A + 1)) / sin θ - Ap - (1 - cos θ) / sin θ) / sin θ) :
    lagr θ (A + 1 + x) (B + 1 + y) (Ap + xp) (Bp + yp) =
      2 + A + B - ((y - cos θ * x) / sin θ - xp) ^ 2 - (y * C - yp) ^ 2 +
        Bd θ C A Ap App B Bp Bpp x y xp yp := by
  have hsc := sin_sq_add_cos_sq θ
  have e1 : App = (Bp + ((A + 1) - cos θ * (B + 1)) / sin θ - (1 - cos θ) / sin θ) / sin θ -
      (A + 1) := by linarith
  have e2 : Bpp = (((B + 1) - cos θ * (A + 1)) / sin θ - Ap - (1 - cos θ) / sin θ) / sin θ -
      (B + 1) := by linarith
  subst e1 e2
  simp only [lagr, crossX, kapA, Bd]
  field_simp
  linear_combination (-A * (A + 2 * x)) * hsc

section stationary

variable {θ : ℝ}

theorem hasDerivAt_As (t : ℝ) : HasDerivAt (As θ) (Asd θ t) t := by
  have h1 := ((hasDerivAt_id t).const_sub θ).sin
  have h2 := ((hasDerivAt_id t).const_sub θ).cos
  have h3 := (((hasDerivAt_id t).const_sub θ).const_mul (cos θ / sin θ)).exp
  have := ((((h1.const_mul (Z0 θ)).add h2).add
    (((h3.sub_const 1).add_const (cos θ)).div_const (cos θ))).sub_const 2)
  refine this.congr_deriv ?_
  simp only [Asd, id]
  ring

theorem hasDerivAt_Asd (t : ℝ) : HasDerivAt (Asd θ) (Asdd θ t) t := by
  have h1 := ((hasDerivAt_id t).const_sub θ).sin
  have h2 := ((hasDerivAt_id t).const_sub θ).cos
  have h3 := (((hasDerivAt_id t).const_sub θ).const_mul (cos θ / sin θ)).exp
  have := ((h2.const_mul (Z0 θ)).neg.add h1).sub ((h3.const_mul (cos θ / sin θ)).div_const (cos θ))
  refine this.congr_deriv ?_
  simp only [Asdd, id]
  ring

theorem hasDerivAt_Bs (t : ℝ) : HasDerivAt (Bs θ) (Bsd θ t) t := by
  have h3 := ((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp
  have := (((((hasDerivAt_sin t).const_mul (Z0 θ)).neg.add (hasDerivAt_cos t)).add
    (((h3.sub_const 1).add_const (cos θ)).div_const (cos θ))).sub_const 2)
  refine this.congr_deriv ?_
  simp only [Bsd, id]
  ring

theorem hasDerivAt_Bsd (t : ℝ) : HasDerivAt (Bsd θ) (Bsdd θ t) t := by
  have h3 := ((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp
  have := ((((hasDerivAt_cos t).const_mul (Z0 θ)).neg.sub (hasDerivAt_sin t)).add
    ((h3.const_mul (cos θ / sin θ)).div_const (cos θ)))
  refine this.congr_deriv ?_
  simp only [Bsdd, id]
  ring

theorem continuous_As : Continuous (As θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_As t).continuousAt

theorem continuous_Asd : Continuous (Asd θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Asd t).continuousAt

theorem continuous_Bs : Continuous (Bs θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Bs t).continuousAt

theorem continuous_Bsd : Continuous (Bsd θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Bsd t).continuousAt

variable (hs : sin θ ≠ 0) (hc : cos θ ≠ 0)
include hs hc

/-- The Euler–Lagrange equation for `a`: `ρ_α = a* + a*'' = (g - τ)/s`. -/
theorem el_A (t : ℝ) :
    Asdd θ t + (As θ t + 1) =
      (Bsd θ t + ((As θ t + 1) - cos θ * (Bs θ t + 1)) / sin θ - (1 - cos θ) / sin θ) /
        sin θ := by
  have hsc := sin_sq_add_cos_sq θ
  simp only [Asdd, As, Bsd, Bs, Z0, sin_sub, cos_sub]
  field_simp
  linear_combination sin θ * (rexp (cos θ * (θ - t) / sin θ) - 1) * hsc

/-- The Euler–Lagrange equation for `b`: `ρ_β = b* + b*'' = (f - τ)/s`. -/
theorem el_B (t : ℝ) :
    Bsdd θ t + (Bs θ t + 1) =
      (((Bs θ t + 1) - cos θ * (As θ t + 1)) / sin θ - Asd θ t - (1 - cos θ) / sin θ) /
        sin θ := by
  have hsc := sin_sq_add_cos_sq θ
  simp only [Asd, As, Bsdd, Bs, Z0, sin_sub, cos_sub]
  field_simp
  linear_combination (cos θ * sin θ * cos t + rexp (cos θ * t / sin θ) * sin θ +
    rexp (cos θ * θ / sin θ) * sin t - sin θ - sin t) * hsc

omit hs in
theorem As_self : As θ θ = 0 := by
  simp only [As, sub_self, sin_zero, cos_zero, mul_zero, exp_zero]
  field_simp; ring

omit hs in
theorem Bs_zero : Bs θ 0 = 0 := by
  simp only [Bs, sin_zero, cos_zero, mul_zero, exp_zero]
  field_simp; ring

/-- `a*(0) = c`. -/
theorem As_zero : As θ 0 + 1 = cos θ := by
  have hsc := sin_sq_add_cos_sq θ
  simp only [As, Z0, sub_zero]
  field_simp
  ring_nf

/-- The natural boundary condition at `t = 0` (Proposition 8.4.2): `a*'(0) + k a*(0) = 0`. -/
theorem bc_zero : Asd θ 0 + cos θ / sin θ * (As θ 0 + 1) = 0 := by
  rw [As_zero hs hc]
  have hsc := sin_sq_add_cos_sq θ
  simp only [Asd, Z0, sub_zero]
  field_simp
  linear_combination hsc

/-- The natural boundary condition at `t = θ`: `k b*(θ) - b*'(θ) = 0`. -/
theorem bc_self : cos θ / sin θ * (Bs θ θ + 1) - Bsd θ θ = 0 := by
  have hsc := sin_sq_add_cos_sq θ
  simp only [Bs, Bsd, Z0]
  field_simp
  linear_combination hsc

omit hs hc in
theorem hasDerivAt_Gs (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => 2 * t + (Z0 θ * cos (θ - t) - sin (θ - t) +
      (-(exp (cos θ / sin θ * (θ - t)) / (cos θ / sin θ)) + (cos θ - 1) * t) / cos θ - 2 * t) +
      (Z0 θ * cos t + sin t + (exp (cos θ / sin θ * t) / (cos θ / sin θ) + (cos θ - 1) * t) /
        cos θ - 2 * t)) (2 + As θ t + Bs θ t) t := by
  have hk : cos θ / sin θ ≠ 0 := div_ne_zero hc hs
  have h1 := ((hasDerivAt_id t).const_sub θ).sin
  have h2 := ((hasDerivAt_id t).const_sub θ).cos
  have h3 := (((hasDerivAt_id t).const_sub θ).const_mul (cos θ / sin θ)).exp
  have h4 := ((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp
  have := (((hasDerivAt_id t).const_mul 2).add
    (((((h2.const_mul (Z0 θ)).sub h1).add
      ((((h3.div_const (cos θ / sin θ)).neg).add ((hasDerivAt_id t).const_mul (cos θ - 1))).div_const
        (cos θ))).sub ((hasDerivAt_id t).const_mul 2)))).add
    (((((hasDerivAt_cos t).const_mul (Z0 θ)).add (hasDerivAt_sin t)).add
      (((h4.div_const (cos θ / sin θ)).add ((hasDerivAt_id t).const_mul (cos θ - 1))).div_const
        (cos θ))).sub ((hasDerivAt_id t).const_mul 2))
  refine this.congr_deriv ?_
  simp only [As, Bs, id]
  field_simp
  ring

/-- `∫_0^θ (a* + b*) dt` in closed form, and **Proposition 8.4.3**:
`½ ∫_0^θ (a* + b*) + (k/2)(a*(0) + b*(θ)) = A₁(θ)`. -/
theorem value_stationary :
    (1 / 2) * (∫ t in (0 : ℝ)..θ, (2 + As θ t + Bs θ t)) +
      cos θ / sin θ / 2 * ((As θ 0 + 1) + (Bs θ θ + 1)) = A1val θ := by
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Gs hs hc t)
    (by
      have h1 : Continuous (As θ) := continuous_As
      have h2 : Continuous (Bs θ) := continuous_Bs
      apply Continuous.intervalIntegrable; fun_prop), As_zero hs hc]
  have hsc := sin_sq_add_cos_sq θ
  simp only [Bs, Z0, A1val, sub_self, sub_zero, mul_zero, exp_zero, cos_zero, sin_zero]
  rw [mul_comm θ (cos θ / sin θ)]
  field_simp
  ring_nf
  linear_combination (2 * rexp (θ * cos θ * (sin θ)⁻¹) + 2 * cos θ ^ 2) * hsc

end stationary

/-! ## Two analytic tools -/

/-- A function `G(t, p(t), q(t), r(t))` with `G` continuous and `p, q, r` measurable and bounded
on `[0, θ]` is integrable on `[0, θ]`. -/
theorem intervalIntegrable_of_bdd {θ : ℝ} (hθ : 0 ≤ θ) (G : ℝ × ℝ × ℝ × ℝ → ℝ)
    (hG : Continuous G) {p q r : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hr : Measurable r) (M : ℝ) (hpM : ∀ t ∈ Icc 0 θ, |p t| ≤ M)
    (hqM : ∀ t ∈ Icc 0 θ, |q t| ≤ M) (hrM : ∀ t ∈ Icc 0 θ, |r t| ≤ M) :
    IntervalIntegrable (fun t => G (t, p t, q t, r t)) volume 0 θ := by
  have hK : IsCompact (Icc 0 θ ×ˢ (Icc (-M) M ×ˢ (Icc (-M) M ×ˢ Icc (-M) M))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hθ]
  refine IntegrableOn.of_bound measure_Icc_lt_top ?_ C ?_
  · exact (hG.measurable.comp
      (measurable_id.prodMk (hp.prodMk (hq.prodMk hr)))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun t ht =>
      hC _ ⟨ht, abs_le.1 (hpM t ht), abs_le.1 (hqM t ht), abs_le.1 (hrM t ht)⟩

/-- The fundamental theorem of calculus with a possibly singular left endpoint: `f` is
absolutely continuous on every `[ε, θ]`, `ε > 0`, continuous at `0` from the right, with
derivative `g` a.e., and `g` is integrable on `[0, θ]`. -/
theorem integral_eq_sub_of_ac_Ioc {f g : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hf0 : ContinuousWithinAt f (Ioc 0 θ) 0)
    (hac : ∀ ε ∈ Ioo 0 θ, AbsolutelyContinuousOnInterval f ε θ)
    (hd : ∀ᵐ t, t ∈ Ioo 0 θ → HasDerivAt f (g t) t)
    (hg : IntervalIntegrable g volume 0 θ) :
    ∫ t in (0 : ℝ)..θ, g t = f θ - f 0 := by
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ θ := by
    rw [ae_iff]; simp
  have key : ∀ ε ∈ Ioo 0 θ, ∫ t in ε..θ, g t = f θ - f ε := by
    intro ε hε
    rw [← (hac ε hε).integral_deriv_eq_sub]
    refine integral_congr_ae ?_
    rw [uIoc_of_le hε.2.le]
    filter_upwards [hd, hne] with t ht htθ ht'
    exact (ht ⟨hε.1.trans ht'.1, lt_of_le_of_ne ht'.2 htθ⟩).deriv.symm
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 θ := Ioo_mem_nhdsGT hθ
  have h1 : Tendsto (fun ε => ∫ t in ε..θ, g t) (𝓝[>] 0) (𝓝 (f θ - f 0)) := by
    refine Tendsto.congr' (hev.mono fun ε hε => (key ε hε).symm) ?_
    refine tendsto_const_nhds.sub ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT hθ]
    exact hf0
  have h2 : Tendsto (fun ε => ∫ t in ε..θ, g t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..θ, g t)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hg
      (show (0 : ℝ) ∈ uIcc 0 θ from left_mem_uIcc)
    have hc0 : ContinuousWithinAt (fun u => ∫ t in (0 : ℝ)..u, g t) (Ioc 0 θ) 0 :=
      (hc 0 left_mem_uIcc).mono (by rw [uIcc_of_le hθ.le]; exact Ioc_subset_Icc_self)
    rw [← nhdsWithin_Ioc_eq_nhdsGT hθ]
    have := tendsto_const_nhds (x := ∫ t in (0 : ℝ)..θ, g t) |>.sub hc0.tendsto
    simp only [integral_same, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [integral_interval_sub_left hg]
    exact hg.mono_set (by
      rw [uIcc_of_le hθ.le, uIcc_of_le hε.1.le]
      exact Icc_subset_Icc le_rfl hε.2)
  exact tendsto_nhds_unique h2 h1

/-! ## The exact identity (Theorem 8.4.5(a) in support data) -/

/-- `x = a - a*`. -/
def xD (θ : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := a t - 1 - As θ t

/-- `y = b - b*`. -/
def yD (θ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ := b t - 1 - Bs θ t

/-- `f_L = (y - c x)/s - x'` (Lemma 8.3.3 and Theorem 8.3.4). -/
def fL (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  (yD θ b t - cos θ * xD θ a t) / sin θ - (deriv a t - Asd θ t)

/-- `m_L = y cot t - y'` (Theorem 8.3.4). -/
def mL (θ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ := yD θ b t * (cos t / sin t) - (deriv b t - Bsd θ t)

/-- The regular part of the boundary function. -/
def Bc (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  xD θ a t * (-2 * Asd θ t + Bs θ t / sin θ) + yD θ b t * (-2 * Bsd θ t - As θ t / sin θ) -
    xD θ a t * (yD θ b t - cos θ * xD θ a t) / sin θ - As θ t * Asd θ t - Bs θ t * Bsd θ t

/-- The boundary function (its derivative is `Bd`); the last term `y² cot t` is singular at
`t = 0` but tends to `0` there. -/
def Btot (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  Bc θ a b t - yD θ b t * (yD θ b t * (cos t / sin t))

section identity

variable {θ : ℝ} {a b : ℝ → ℝ}

theorem contDiff_As : ContDiff ℝ 1 (As θ) := by unfold As; fun_prop
theorem contDiff_Asd : ContDiff ℝ 1 (Asd θ) := by unfold Asd; fun_prop
theorem contDiff_Bs : ContDiff ℝ 1 (Bs θ) := by unfold Bs; fun_prop
theorem contDiff_Bsd : ContDiff ℝ 1 (Bsd θ) := by unfold Bsd; fun_prop

theorem hasDerivAt_cot {t : ℝ} (ht : sin t ≠ 0) :
    HasDerivAt (fun t => cos t / sin t) (-(1 + (cos t / sin t) ^ 2)) t := by
  have hsc := sin_sq_add_cos_sq t
  refine ((hasDerivAt_cos t).div (hasDerivAt_sin t) ht).congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_Btot {t : ℝ} (ht : sin t ≠ 0) (ha : DifferentiableAt ℝ a t)
    (hb : DifferentiableAt ℝ b t) :
    HasDerivAt (Btot θ a b) (Bd θ (cos t / sin t) (As θ t) (Asd θ t) (Asdd θ t) (Bs θ t)
      (Bsd θ t) (Bsdd θ t) (xD θ a t) (yD θ b t) (deriv a t - Asd θ t)
      (deriv b t - Bsd θ t)) t := by
  have hx : HasDerivAt (xD θ a) (deriv a t - Asd θ t) t :=
    (ha.hasDerivAt.sub_const 1).sub (hasDerivAt_As (θ := θ) t)
  have hy : HasDerivAt (yD θ b) (deriv b t - Bsd θ t) t :=
    (hb.hasDerivAt.sub_const 1).sub (hasDerivAt_Bs (θ := θ) t)
  have := (((((hx.mul (((hasDerivAt_Asd (θ := θ) t).const_mul (-2)).add
    ((hasDerivAt_Bs (θ := θ) t).div_const (sin θ)))).add (hy.mul (((hasDerivAt_Bsd (θ := θ) t).const_mul (-2)).sub
    ((hasDerivAt_As (θ := θ) t).div_const (sin θ))))).sub
    ((hx.mul (hy.sub (hx.const_mul (cos θ)))).div_const (sin θ))).sub
    ((hasDerivAt_As (θ := θ) t).mul (hasDerivAt_Asd (θ := θ) t))).sub
    ((hasDerivAt_Bs (θ := θ) t).mul (hasDerivAt_Bsd (θ := θ) t))).sub (hy.mul (hy.mul (hasDerivAt_cot ht)))
  refine this.congr_deriv ?_
  simp only [Bd, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  ring

theorem ac_Btot {ε : ℝ} (hε : 0 < ε) (hεθ : ε ≤ θ) (hθ : θ < π) {La Lb : NNReal}
    (ha : LipschitzWith La a) (hb : LipschitzWith Lb b) :
    AbsolutelyContinuousOnInterval (Btot θ a b) ε θ := by
  have hc1 : AbsolutelyContinuousOnInterval (fun _ => (1 : ℝ)) ε θ :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hAs : AbsolutelyContinuousOnInterval (As θ) ε θ :=
    contDiff_As.contDiffOn.absolutelyContinuousOnInterval
  have hAsd : AbsolutelyContinuousOnInterval (Asd θ) ε θ :=
    contDiff_Asd.contDiffOn.absolutelyContinuousOnInterval
  have hBs : AbsolutelyContinuousOnInterval (Bs θ) ε θ :=
    contDiff_Bs.contDiffOn.absolutelyContinuousOnInterval
  have hBsd : AbsolutelyContinuousOnInterval (Bsd θ) ε θ :=
    contDiff_Bsd.contDiffOn.absolutelyContinuousOnInterval
  have hcot : AbsolutelyContinuousOnInterval (fun t => cos t / sin t) ε θ := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    refine contDiff_cos.contDiffOn.div contDiff_sin.contDiffOn fun t ht => ?_
    rw [uIcc_of_le hεθ] at ht
    exact (sin_pos_of_pos_of_lt_pi (hε.trans_le ht.1) (ht.2.trans_lt hθ)).ne'
  have hx : AbsolutelyContinuousOnInterval (xD θ a) ε θ :=
    ((ha.lipschitzOnWith (s := uIcc ε θ)).absolutelyContinuousOnInterval.fun_sub hc1).fun_sub hAs
  have hy : AbsolutelyContinuousOnInterval (yD θ b) ε θ :=
    ((hb.lipschitzOnWith (s := uIcc ε θ)).absolutelyContinuousOnInterval.fun_sub hc1).fun_sub hBs
  have := (((((hx.fun_mul ((hAsd.const_mul (-2)).fun_add (hBs.const_mul (sin θ)⁻¹))).fun_add
    (hy.fun_mul ((hBsd.const_mul (-2)).fun_sub (hAs.const_mul (sin θ)⁻¹)))).fun_sub
    ((hx.fun_mul (hy.fun_sub (hx.const_mul (cos θ)))).const_mul (sin θ)⁻¹)).fun_sub
    (hAs.fun_mul hAsd)).fun_sub (hBs.fun_mul hBsd)).fun_sub (hy.fun_mul (hy.fun_mul hcot))
  convert this using 1
  · rfl
  · funext t
    simp only [Btot, Bc]
    ring

/-- `|y(t)| ≤ K t` on `[0, θ]` when `b(0) = 1`. -/
theorem abs_yD_le (hθ : 0 ≤ θ) (hc : cos θ ≠ 0) {Lb : NNReal} (hb : LipschitzWith Lb b) (hb1 : b 0 = 1) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc 0 θ, |yD θ b t| ≤ K * t := by
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_Bsd (θ := θ)).continuousOn (s := Icc 0 θ))
  have h0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, hθ⟩
  have hMB0 : 0 ≤ MB := (norm_nonneg _).trans (hMB 0 h0)
  refine ⟨Lb + MB, by positivity, fun t ht => ?_⟩
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hasDerivAt_Bs (θ := θ) x).hasDerivWithinAt) hMB (convex_Icc 0 θ) h0 ht
  have h2 := hb.dist_le_mul t 0
  rw [Bs_zero hc, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht.1] at h1
  rw [Real.dist_eq, Real.dist_eq, hb1, sub_zero, abs_of_nonneg ht.1] at h2
  unfold yD
  calc |b t - 1 - Bs θ t| ≤ |b t - 1| + |Bs θ t| := abs_sub _ _
    _ ≤ Lb * t + MB * t := add_le_add h2 h1
    _ = (Lb + MB) * t := by ring

/-- `0 ≤ t cot t ≤ 1` on `(0, π/2)`. -/
theorem mul_cot_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < π / 2) :
    0 ≤ t * (cos t / sin t) ∧ t * (cos t / sin t) ≤ 1 := by
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, ht1⟩
  refine ⟨by positivity, ?_⟩
  have := le_tan ht0.le ht1
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at this
  rw [← mul_div_assoc, div_le_one hs]
  exact this

/-- `|y(t) cot t| ≤ K` on `[0, θ]`. -/
theorem abs_yD_cot_le (hθ : θ < π / 2) {K : ℝ} (hK : 0 ≤ K)
    (hy : ∀ t ∈ Icc 0 θ, |yD θ b t| ≤ K * t) :
    ∀ t ∈ Icc 0 θ, |yD θ b t * (cos t / sin t)| ≤ K := by
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst h; simp [hK]
  · obtain ⟨h1, h2⟩ := mul_cot_le h (ht.2.trans_lt hθ)
    have hcot : 0 ≤ cos t / sin t := by
      have := mul_nonneg_iff_of_pos_left h |>.1 h1
      exact this
    rw [abs_mul, abs_of_nonneg hcot]
    calc |yD θ b t| * (cos t / sin t) ≤ K * t * (cos t / sin t) :=
          mul_le_mul_of_nonneg_right (hy t ht) hcot
      _ = K * (t * (cos t / sin t)) := by ring
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left h2 hK
      _ = K := mul_one K

/-- **Theorem 8.4.5(a)** (in support data, `ω = θ`): for Lipschitz support data `(a, b)` on
`[0, θ]` with `a(θ) = b(0) = 1`,
`Φ(a, b) = A₁(θ) - ½ ∫_0^θ (f_L² + m_L²) dt`, where `L = (a - a*, b - b*)`. -/
theorem Phi_eq (hθ0 : 0 < θ) (hθ1 : θ < π / 2) {La Lb : NNReal} (ha : LipschitzWith La a)
    (hb : LipschitzWith Lb b) (ha1 : a θ = 1) (hb1 : b 0 = 1) :
    Phi θ a b = A1val θ - (1 / 2) * ∫ t in (0 : ℝ)..θ, (fL θ a b t ^ 2 + mL θ b t ^ 2) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])).ne'
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩).ne'
  have hac := ha.continuous
  have hbc := hb.continuous
  have hAs : Continuous (As θ) := continuous_As
  have hAsd : Continuous (Asd θ) := continuous_Asd
  have hBs : Continuous (Bs θ) := continuous_Bs
  have hBsd : Continuous (Bsd θ) := continuous_Bsd
  have hxc : Continuous (xD θ a) := by unfold xD; fun_prop
  have hyc : Continuous (yD θ b) := by unfold yD; fun_prop
  obtain ⟨K, hK0, hyK⟩ := abs_yD_le hθ0.le hc hb hb1
  have hw := abs_yD_cot_le hθ1 hK0 hyK
  have hwm : Measurable fun t => yD θ b t * (cos t / sin t) :=
    hyc.measurable.mul (continuous_cos.measurable.div continuous_sin.measurable)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = La + Lb + K := ⟨_, rfl⟩
  have hda : ∀ t ∈ Icc 0 θ, |deriv a t| ≤ M := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) ha
    rw [Real.norm_eq_abs] at this
    have := Lb.2; linarith
  have hdb : ∀ t ∈ Icc 0 θ, |deriv b t| ≤ M := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hb
    rw [Real.norm_eq_abs] at this
    have := La.2; linarith
  have hwM : ∀ t ∈ Icc 0 θ, |yD θ b t * (cos t / sin t)| ≤ M := fun t ht => by
    have := hw t ht
    have := La.2; have := Lb.2; linarith
  -- the three integrands
  set I1 : ℝ → ℝ := fun t => lagr θ (a t) (b t) (deriv a t) (deriv b t)
  set I2 : ℝ → ℝ := fun t => 2 + As θ t + Bs θ t
  set I3 : ℝ → ℝ := fun t => fL θ a b t ^ 2 + mL θ b t ^ 2
  set I4 : ℝ → ℝ := fun t => Bd θ (cos t / sin t) (As θ t) (Asd θ t) (Asdd θ t) (Bs θ t)
    (Bsd θ t) (Bsdd θ t) (xD θ a t) (yD θ b t) (deriv a t - Asd θ t) (deriv b t - Bsd θ t)
  have pw : ∀ t, I1 t = I2 t - I3 t + I4 t := by
    intro t
    have e := lagr_identity hs (cos t / sin t) (As θ t) (Asd θ t) (Asdd θ t) (Bs θ t)
      (Bsd θ t) (Bsdd θ t) (xD θ a t) (yD θ b t) (deriv a t - Asd θ t) (deriv b t - Bsd θ t)
      (el_A hs hc t) (el_B hs hc t)
    rw [show As θ t + 1 + xD θ a t = a t by unfold xD; ring,
      show Bs θ t + 1 + yD θ b t = b t by unfold yD; ring,
      show Asd θ t + (deriv a t - Asd θ t) = deriv a t by ring,
      show Bsd θ t + (deriv b t - Bsd θ t) = deriv b t by ring] at e
    simp only [I1, I2, I3, I4, e, fL, mL]
    ring
  have h1 : IntervalIntegrable I1 volume 0 θ := by
    have := intervalIntegrable_of_bdd hθ0.le
      (fun p : ℝ × ℝ × ℝ × ℝ => lagr θ (a p.1) (b p.1) p.2.1 p.2.2.1)
      (by unfold lagr crossX kapA; fun_prop) (measurable_deriv a) (measurable_deriv b) hwm M
      hda hdb hwM
    exact this
  have h2 : IntervalIntegrable I2 volume 0 θ := by
    apply Continuous.intervalIntegrable; fun_prop
  have h3 : IntervalIntegrable I3 volume 0 θ := by
    have := intervalIntegrable_of_bdd hθ0.le
      (fun p : ℝ × ℝ × ℝ × ℝ =>
        ((yD θ b p.1 - cos θ * xD θ a p.1) / sin θ - (p.2.1 - Asd θ p.1)) ^ 2 +
          (p.2.2.2 - (p.2.2.1 - Bsd θ p.1)) ^ 2)
      (by fun_prop) (measurable_deriv a) (measurable_deriv b) hwm M hda hdb hwM
    exact this
  have h4 : IntervalIntegrable I4 volume 0 θ := by
    have e : I4 = fun t => I1 t - I2 t + I3 t := funext fun t => by rw [pw t]; ring
    rw [e]
    exact (h1.sub h2).add h3
  -- the boundary term
  have hy0 : yD θ b 0 = 0 := by simp [yD, hb1, Bs_zero hc]
  have hxθ : xD θ a θ = 0 := by simp [xD, ha1, As_self hc]
  have hftc : ∫ t in (0 : ℝ)..θ, I4 t = Btot θ a b θ - Btot θ a b 0 := by
    refine integral_eq_sub_of_ac_Ioc hθ0 ?_ (fun ε hε => ac_Btot hε.1 hε.2.le
      (by linarith [pi_pos]) ha hb) ?_ h4
    · have hBc : Continuous (Bc θ a b) := by unfold Bc; fun_prop
      have hyw : Tendsto (fun t => yD θ b t * (yD θ b t * (cos t / sin t)))
          (𝓝[Ioc 0 θ] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (a := fun t => |yD θ b t| * K) ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hw t (Ioc_subset_Icc_self ht)) (abs_nonneg _)
        · have := ((show Continuous fun t => |yD θ b t| * K by fun_prop).tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioc 0 θ))
          simpa [hy0] using this
      have := (hBc.continuousAt (x := 0)).continuousWithinAt (s := Ioc 0 θ) |>.tendsto.sub hyw
      rw [sub_zero] at this
      have e : Btot θ a b 0 = Bc θ a b 0 := by simp [Btot, hy0]
      rw [ContinuousWithinAt, e]
      exact this
    · filter_upwards [ha.ae_differentiableAt, hb.ae_differentiableAt] with t hta htb ht
      exact hasDerivAt_Btot (sin_pos_of_pos_of_lt_pi ht.1
        (ht.2.trans (by linarith [pi_pos]))).ne' hta htb
  have hI : ∫ t in (0 : ℝ)..θ, I1 t =
      (∫ t in (0 : ℝ)..θ, I2 t) - (∫ t in (0 : ℝ)..θ, I3 t) + (Btot θ a b θ - Btot θ a b 0) := by
    rw [integral_congr (fun t _ => pw t), integral_add (h2.sub h3) h4, integral_sub h2 h3, hftc]
  have hv := value_stationary hs hc
  have hb0 := bc_zero hs hc
  have hbθ := bc_self hs hc
  unfold Phi
  change (1 / 2) * (∫ t in (0 : ℝ)..θ, I1 t) + _ = _
  rw [hI, ← hv]
  simp only [Btot, Bc, hy0, hxθ, As_self hc, Bs_zero hc]
  have ea : a 0 = As θ 0 + 1 + xD θ a 0 := by unfold xD; ring
  have eb : b θ = Bs θ θ + 1 + yD θ b θ := by unfold yD; ring
  rw [ea, eb]
  linear_combination (1 / 2) * (2 * xD θ a 0 + As θ 0) * hb0 +
    (1 / 2) * (2 * yD θ b θ + Bs θ θ) * hbθ

/-- **Theorem 8.4.5(a)**, the inequality: `Φ(a, b) ≤ A₁(θ)`. -/
theorem Phi_le (hθ0 : 0 < θ) (hθ1 : θ < π / 2) {La Lb : NNReal} (ha : LipschitzWith La a)
    (hb : LipschitzWith Lb b) (ha1 : a θ = 1) (hb1 : b 0 = 1) : Phi θ a b ≤ A1val θ := by
  rw [Phi_eq hθ0 hθ1 ha hb ha1 hb1]
  have : 0 ≤ ∫ t in (0 : ℝ)..θ, (fL θ a b t ^ 2 + mL θ b t ^ 2) :=
    integral_nonneg hθ0.le fun t _ => by positivity
  linarith

end identity

end AngledSofa.Acute.Fn
