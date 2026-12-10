import SofaProof.Obtuse.PatternII.LossRescale

/-!
# Pattern II: the midpoint variation (Lemma 17.9.2)

`lem1792 : LossRescale.Lem1792`.

The path `η* = (q + y_T − 2Z)/a`, `a = −c`, is explicit: by the contact relations
`A − q = R₁ = e₁ − s ϱ_C v₁` and `C − q = R₂ = e₂ + s ϱ_A v₂` (Lemma 14.1.5) and the balance
`A' + C' + q' = 0`, `q = Z − (R₁ + R₂)/3`, so `η* = (w − (2/3)(R₁ + R₂))/a` (`etaS1`, `etaS2`),
with derivative `η*' = (w' − 2(ϱ_A v₁ + ϱ_C v₂))/a`.

* `etaS2_zero`, `etaS2_gamma`, `etaS1_gamma`: `η* ∈ 𝒴` and `λ_{η*} = 0`.
* `midpoint_identity`: `Ψ(η) − ξ B(η) = Ψ(η − ξ η*) − ½ ξ² B(η*)`. The momentum identity
  `p_{η*} = 3 𝓡 η* − 𝓡 w` of the proof makes the cross term of `Ψ` equal to
  `B(η) − (3/2)[η* × η]₀^γ`, and the boundary term vanishes since both paths end on the horizontal
  axis. In Lean the cross term is checked pointwise (`linear_combination`) and the boundary term
  is the fundamental theorem of calculus for the Lipschitz function `(3/2) η* × η`.
* `value_etaS`: `−(a/2) B(η*) = 2T − ℓ − γ/(1 − a)`, since `w × η*' = (2/(1 + c) − 2(ϱ_A + ϱ_C))/a`
  and `∫ ϱ_A = ∫ ϱ_C = T − ℓ/2` ((14.9)).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace LossRescale

open Concavity

variable {θ : ℝ}

/-- `η*'`, first coordinate. -/
def etaS1d (θ t : ℝ) : ℝ :=
  ((cos (θ + t) + cos t) / (1 + cos θ) -
    2 * (Teardrop.ρA θ t * cos (θ + t) + Teardrop.ρC θ t * cos t)) / -cos θ

/-- `η*'`, second coordinate. -/
def etaS2d (θ t : ℝ) : ℝ :=
  ((sin (θ + t) + sin t) / (1 + cos θ) -
    2 * (Teardrop.ρA θ t * sin (θ + t) + Teardrop.ρC θ t * sin t)) / -cos θ

theorem etaS1_eq (θ t : ℝ) : etaS1 θ t =
    ((sin (θ + t) + sin t) / (1 + cos θ) - 2 / 3 * (Teardrop.R1x θ t + Teardrop.R2x θ t)) /
      -cos θ := by
  rw [etaS1, wII_zero']

theorem etaS2_eq (θ t : ℝ) : etaS2 θ t =
    ((-cos (θ + t) - cos t) / (1 + cos θ) - 2 / 3 * (Teardrop.R1y θ t + Teardrop.R2y θ t)) /
      -cos θ := by
  rw [etaS2, wII_one']

theorem hasDerivAt_etaS1 (hs : sin θ ≠ 0) (t : ℝ) : HasDerivAt (etaS1 θ) (etaS1d θ t) t := by
  have hS : HasDerivAt (fun t => sin (θ + t)) (cos (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).sin
  have h := ((((hS.add (hasDerivAt_sin t)).div_const (1 + cos θ)).sub
    (((Teardrop.hasDerivAt_R1x hs t).add (Teardrop.hasDerivAt_R2x hs t)).const_mul (2 / 3))).div_const
      (-cos θ))
  rw [show etaS1 θ = _ from funext (etaS1_eq θ)]
  refine h.congr_deriv ?_
  rw [etaS1d]; ring

theorem hasDerivAt_etaS2 (hs : sin θ ≠ 0) (t : ℝ) : HasDerivAt (etaS2 θ) (etaS2d θ t) t := by
  have hC : HasDerivAt (fun t => cos (θ + t)) (-sin (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).cos
  have h := ((((hC.neg.sub (hasDerivAt_cos t)).div_const (1 + cos θ)).sub
    (((Teardrop.hasDerivAt_R1y hs t).add (Teardrop.hasDerivAt_R2y hs t)).const_mul (2 / 3))).div_const
      (-cos θ))
  rw [show etaS2 θ = _ from funext (etaS2_eq θ)]
  refine h.congr_deriv ?_
  rw [etaS2d]; ring

theorem continuous_etaS1d (θ : ℝ) : Continuous (etaS1d θ) := by
  have := Teardrop.continuous_ρA θ; have := Teardrop.continuous_ρC θ
  unfold etaS1d; fun_prop

theorem continuous_etaS2d (θ : ℝ) : Continuous (etaS2d θ) := by
  have := Teardrop.continuous_ρA θ; have := Teardrop.continuous_ρC θ
  unfold etaS2d; fun_prop

theorem lipI_etaS1 {L : ℝ} (hs : sin θ ≠ 0) : LipI L (etaS1 θ) :=
  Identity.LipI.of_hasDerivAt (hasDerivAt_etaS1 hs) (continuous_etaS1d θ)

theorem lipI_etaS2 {L : ℝ} (hs : sin θ ≠ 0) : LipI L (etaS2 θ) :=
  Identity.LipI.of_hasDerivAt (hasDerivAt_etaS2 hs) (continuous_etaS2d θ)

theorem deriv_etaS1 (hs : sin θ ≠ 0) : deriv (etaS1 θ) = etaS1d θ :=
  funext fun t => (hasDerivAt_etaS1 hs t).deriv

theorem deriv_etaS2 (hs : sin θ ≠ 0) : deriv (etaS2 θ) = etaS2d θ :=
  funext fun t => (hasDerivAt_etaS2 hs t).deriv

section Angle

variable (h : Teardrop.Angle θ) (hθ : π / 2 < θ)
include h hθ

theorem cos_ne : cos θ ≠ 0 := (SupportII.cos_neg' hθ h.lt).ne

theorem one_add_cos_ne : 1 + cos θ ≠ 0 := (Crossings.onePlusCos_pos hθ h.lt).ne'

/-- `η*₂(0) = 0`. -/
theorem etaS2_zero : etaS2 θ 0 = 0 := by
  have hc := one_add_cos_ne h hθ
  rw [etaS2_eq, h.R1y_zero, h.R2y_zero, add_zero, cos_zero]
  field_simp
  ring

/-- `η*₂(γ) = 0`. -/
theorem etaS2_gamma : etaS2 θ (π - θ) = 0 := by
  have hc := one_add_cos_ne h hθ
  rw [etaS2_eq, h.R1y_end, h.R2y_end, show θ + (π - θ) = π by ring, cos_pi, cos_pi_sub]
  field_simp
  ring

omit hθ in
/-- `λ_{η*} = η*₁(γ) − η*₁(0) = 0`. -/
theorem etaS1_gamma : etaS1 θ (π - θ) = etaS1 θ 0 := by
  rw [etaS1_eq, etaS1_eq, h.R1x_end, h.R2x_end, h.R1x_zero, h.R2x_zero,
    show θ + (π - θ) = π by ring, sin_pi, sin_pi_sub, add_zero, sin_zero, add_zero]
  ring

/-- The pointwise form of the momentum identity `p_{η*} = 3 𝓡 η* − 𝓡 w`: the integrand of
`Ψ(η − ξ η*)` is that of `Ψ(η)` minus `ξ w × η'`, plus `ξ` times the derivative of
`(3/2) η* × η`, plus `½ ξ² w × η*'`. -/
theorem fint_pt (t n1 n2 d1 d2 ξ : ℝ) :
    (3 / 2) * ((n1 - ξ * etaS1 θ t) * (d2 - ξ * etaS2d θ t) -
        (n2 - ξ * etaS2 θ t) * (d1 - ξ * etaS1d θ t)) -
      (1 / 2) * (((d1 - ξ * etaS1d θ t) * sin (θ + t) - (d2 - ξ * etaS2d θ t) * cos (θ + t)) ^ 2 +
        ((d1 - ξ * etaS1d θ t) * sin t - (d2 - ξ * etaS2d θ t) * cos t) ^ 2) =
    ((3 / 2) * (n1 * d2 - n2 * d1) -
      (1 / 2) * ((d1 * sin (θ + t) - d2 * cos (θ + t)) ^ 2 + (d1 * sin t - d2 * cos t) ^ 2)) -
    ξ * (wII θ t 0 * d2 - wII θ t 1 * d1) +
    ξ * ((3 / 2) * (etaS1d θ t * n2 + etaS1 θ t * d2 - etaS2d θ t * n1 - etaS2 θ t * d1)) +
    ξ ^ 2 / 2 * (wII θ t 0 * etaS2d θ t - wII θ t 1 * etaS1d θ t) := by
  have hc := cos_ne h hθ
  have hc1 := one_add_cos_ne h hθ
  rw [etaS1_eq, etaS2_eq, etaS1d, etaS2d, wII_zero', wII_one']
  simp only [Teardrop.R1x, Teardrop.R1y, Teardrop.R2x, Teardrop.R2y]
  rw [sin_add, cos_add]
  field_simp
  linear_combination (ξ*(-4*cos t^2*cos θ^2*Teardrop.ρA θ t^2*sin θ^2*ξ - 4*cos t^2*cos θ^2*Teardrop.ρC θ t^2*sin θ^2*ξ - 8*cos t^2*cos θ*Teardrop.ρA θ t^2*sin θ^2*ξ + 4*cos t^2*cos θ*Teardrop.ρA θ t*sin θ^2*ξ - 8*cos t^2*cos θ*Teardrop.ρC θ t^2*sin θ^2*ξ + 4*cos t^2*cos θ*Teardrop.ρC θ t*sin θ^2*ξ - 4*cos t^2*Teardrop.ρA θ t^2*sin θ^2*ξ + 4*cos t^2*Teardrop.ρA θ t*sin θ^2*ξ - 4*cos t^2*Teardrop.ρC θ t^2*sin θ^2*ξ + 4*cos t^2*Teardrop.ρC θ t*sin θ^2*ξ - 2*cos t^2*sin θ^2*ξ - 4*cos t*cos θ^4*d2*Teardrop.ρC θ t*sin θ + 4*cos t*cos θ^3*d1*Teardrop.ρC θ t*sin θ^2 + 4*cos t*cos θ^3*d2*Teardrop.ρA θ t*sin θ - 8*cos t*cos θ^3*d2*Teardrop.ρC θ t*sin θ + 2*cos t*cos θ^3*d2*sin θ + 8*cos t*cos θ^2*d1*Teardrop.ρC θ t*sin θ^2 - 2*cos t*cos θ^2*d1*sin θ^2 + 8*cos t*cos θ^2*d2*Teardrop.ρA θ t*sin θ - 4*cos t*cos θ^2*d2*Teardrop.ρC θ t*sin θ + 4*cos t*cos θ*d1*Teardrop.ρC θ t*sin θ^2 - 2*cos t*cos θ*d1*sin θ^2 + 4*cos t*cos θ*d2*Teardrop.ρA θ t*sin θ - 2*cos t*cos θ*d2*sin θ - 4*sin t^2*cos θ^2*Teardrop.ρA θ t^2*sin θ^2*ξ - 4*sin t^2*cos θ^2*Teardrop.ρC θ t^2*sin θ^2*ξ - 8*sin t^2*cos θ*Teardrop.ρA θ t^2*sin θ^2*ξ + 4*sin t^2*cos θ*Teardrop.ρA θ t*sin θ^2*ξ - 8*sin t^2*cos θ*Teardrop.ρC θ t^2*sin θ^2*ξ + 4*sin t^2*cos θ*Teardrop.ρC θ t*sin θ^2*ξ - 4*sin t^2*Teardrop.ρA θ t^2*sin θ^2*ξ + 4*sin t^2*Teardrop.ρA θ t*sin θ^2*ξ - 4*sin t^2*Teardrop.ρC θ t^2*sin θ^2*ξ + 4*sin t^2*Teardrop.ρC θ t*sin θ^2*ξ - 2*sin t^2*sin θ^2*ξ + 4*sin t*cos θ^4*d1*Teardrop.ρC θ t*sin θ - 4*sin t*cos θ^3*d1*Teardrop.ρA θ t*sin θ + 8*sin t*cos θ^3*d1*Teardrop.ρC θ t*sin θ - 2*sin t*cos θ^3*d1*sin θ + 4*sin t*cos θ^3*d2*Teardrop.ρC θ t*sin θ^2 - 8*sin t*cos θ^2*d1*Teardrop.ρA θ t*sin θ + 4*sin t*cos θ^2*d1*Teardrop.ρC θ t*sin θ + 8*sin t*cos θ^2*d2*Teardrop.ρC θ t*sin θ^2 - 2*sin t*cos θ^2*d2*sin θ^2 - 4*sin t*cos θ*d1*Teardrop.ρA θ t*sin θ + 2*sin t*cos θ*d1*sin θ + 4*sin t*cos θ*d2*Teardrop.ρC θ t*sin θ^2 - 2*sin t*cos θ*d2*sin θ^2 + 2*cos θ^4*Teardrop.ρA θ t*ξ + 2*cos θ^3*Teardrop.ρA θ t*ξ + 2*cos θ^3*Teardrop.ρC θ t*ξ - cos θ^3*ξ + 2*cos θ^2*Teardrop.ρA θ t*sin θ^2*ξ - 2*cos θ^2*Teardrop.ρA θ t*ξ + 2*cos θ^2*Teardrop.ρC θ t*ξ - cos θ^2*ξ + 2*cos θ*Teardrop.ρA θ t*sin θ^2*ξ - 2*cos θ*Teardrop.ρA θ t*ξ + 2*cos θ*Teardrop.ρC θ t*sin θ^2*ξ - 2*cos θ*Teardrop.ρC θ t*ξ - cos θ*sin θ^2*ξ + cos θ*ξ + 2*Teardrop.ρC θ t*sin θ^2*ξ - 2*Teardrop.ρC θ t*ξ - sin θ^2*ξ + ξ)) * sin_sq_add_cos_sq t + (-ξ*(cos θ + 1)*(2*cos t*cos θ*d1 + 2*sin t*cos θ*d2 - 2*cos θ*Teardrop.ρA θ t*ξ - 2*Teardrop.ρC θ t*ξ + ξ)) * sin_sq_add_cos_sq θ

/-- `w × η*' = (2/(1 + c) − 2(ϱ_A + ϱ_C))/a`. -/
theorem wcross_etaS (t : ℝ) :
    wII θ t 0 * etaS2d θ t - wII θ t 1 * etaS1d θ t =
      (2 / (1 + cos θ) - 2 * (Teardrop.ρA θ t + Teardrop.ρC θ t)) / -cos θ := by
  have hc := cos_ne h hθ
  have hc1 := one_add_cos_ne h hθ
  rw [etaS1d, etaS2d, wII_zero', wII_one']
  rw [sin_add, cos_add]
  field_simp
  linear_combination (2 * cos θ ^ 3 * Teardrop.ρA θ t + 4 * cos θ ^ 2 * Teardrop.ρA θ t +
      2 * cos θ ^ 2 * Teardrop.ρC θ t - cos θ ^ 2 + 2 * cos θ * Teardrop.ρA θ t * sin θ ^ 2 +
      2 * cos θ * Teardrop.ρA θ t + 4 * cos θ * Teardrop.ρC θ t - 2 * cos θ +
      2 * Teardrop.ρA θ t * sin θ ^ 2 + 2 * Teardrop.ρC θ t - sin θ ^ 2 - 1) *
      sin_sq_add_cos_sq t +
    (2 * cos θ * Teardrop.ρA θ t + 2 * Teardrop.ρA θ t - 1) * sin_sq_add_cos_sq θ

/-- **Lemma 17.9.2**, (17.x): `−(a/2) B(η*) = 2T − ℓ − γ/(1 − a)`. -/
theorem value_etaS :
    -(-cos θ) / 2 * Bw θ (etaS1 θ) (etaS2 θ) =
      2 * Tarea θ - sin θ * Teardrop.ρA θ 0 - (π - θ) / (1 + cos θ) := by
  have hc := cos_ne h hθ
  have hc1 := one_add_cos_ne h hθ
  have hs := h.sin_ne
  rw [Bw, deriv_etaS1 hs, deriv_etaS2 hs]
  simp_rw [wcross_etaS h hθ]
  have cA := Teardrop.continuous_ρA θ
  have cC := Teardrop.continuous_ρC θ
  have cAC : Continuous fun x => 2 * (Teardrop.ρA θ x + Teardrop.ρC θ x) := by fun_prop
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
    (cAC.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (cA.intervalIntegrable _ _) (cC.intervalIntegrable _ _),
    h.integral_ρC, intervalIntegral.integral_const, h.Tarea_eq_integral, h.edge_length.1]
  simp only [sub_zero, smul_eq_mul]
  field_simp
  ring

/-- **Lemma 17.9.2**, (17.x): `Ψ(η) − ξ B(η) = Ψ(η − ξ η*) − ½ ξ² B(η*)` for `η ∈ 𝒴`. -/
theorem midpoint_identity {η1 η2 : ℝ → ℝ} (l1 : LipI (π - θ) η1) (l2 : LipI (π - θ) η2)
    (a2 : η2 0 = 0) (b2 : η2 (π - θ) = 0) (ξ : ℝ) :
    Psi θ η1 η2 - ξ * Bw θ η1 η2 =
      Psi θ (fun t => η1 t - ξ * etaS1 θ t) (fun t => η2 t - ξ * etaS2 θ t) -
        ξ ^ 2 / 2 * Bw θ (etaS1 θ) (etaS2 θ) := by
  have hγ := h.gamma_pos.le
  have hs := h.sin_ne
  have lE1 : LipI (π - θ) (etaS1 θ) := lipI_etaS1 hs
  have lE2 : LipI (π - θ) (etaS2 θ) := lipI_etaS2 hs
  set ζ1 : ℝ → ℝ := fun t => η1 t - ξ * etaS1 θ t with hζ1
  set ζ2 : ℝ → ℝ := fun t => η2 t - ξ * etaS2 θ t with hζ2
  have lz1 : LipI (π - θ) ζ1 := l1.sub (lE1.const_mul ξ)
  have lz2 : LipI (π - θ) ζ2 := l2.sub (lE2.const_mul ξ)
  rw [psi_eq_integral hγ l1 l2, psi_eq_integral hγ lz1 lz2]
  have htip : ζ1 (π - θ) - ζ1 0 = η1 (π - θ) - η1 0 := by
    simp only [hζ1]; rw [etaS1_gamma h]; ring
  rw [htip]
  -- the boundary term
  set H : ℝ → ℝ := fun t => (3 / 2) * (etaS1 θ t * η2 t - etaS2 θ t * η1 t) with hH
  set Z : ℝ → ℝ := fun t => (3 / 2) * (etaS1d θ t * η2 t + etaS1 θ t * deriv η2 t -
    etaS2d θ t * η1 t - etaS2 θ t * deriv η1 t) with hZ
  have hd : ∀ᵐ t, t ∈ Ioo 0 (π - θ) → DifferentiableAt ℝ η1 t ∧ DifferentiableAt ℝ η2 t := by
    filter_upwards [l1.ae_diff hγ, l2.ae_diff hγ] with t d1 d2 ht using ⟨d1 ht, d2 ht⟩
  have hZ0 : ∫ t in (0 : ℝ)..(π - θ), Z t = 0 := by
    have hHd : ∀ᵐ t, t ∈ Ioo 0 (π - θ) → HasDerivAt H (Z t) t := by
      filter_upwards [hd] with t ht ht'
      obtain ⟨d1, d2⟩ := ht ht'
      have hh := ((((hasDerivAt_etaS1 hs t).mul d2.hasDerivAt).sub
        ((hasDerivAt_etaS2 hs t).mul d1.hasDerivAt)).const_mul (3 / 2))
      refine hh.congr_deriv ?_
      simp only [hZ]; ring
    have lH : LipI (π - θ) H := ((lE1.mul l2).sub (lE2.mul l1)).const_mul _
    rw [ftc hγ lH hHd]
    simp only [hH, a2, b2, etaS2_zero h hθ, etaS2_gamma h hθ]
    ring
  -- the pointwise identity
  have hpt : ∀ᵐ t, t ∈ Ioo 0 (π - θ) → Fint θ ζ1 ζ2 t =
      Fint θ η1 η2 t - ξ * (wII θ t 0 * deriv η2 t - wII θ t 1 * deriv η1 t) + ξ * Z t +
        ξ ^ 2 / 2 * (wII θ t 0 * deriv (etaS2 θ) t - wII θ t 1 * deriv (etaS1 θ) t) := by
    filter_upwards [hd] with t ht ht'
    obtain ⟨d1, d2⟩ := ht ht'
    have k1 : deriv ζ1 t = deriv η1 t - ξ * etaS1d θ t :=
      (d1.hasDerivAt.sub ((hasDerivAt_etaS1 hs t).const_mul ξ)).deriv
    have k2 : deriv ζ2 t = deriv η2 t - ξ * etaS2d θ t :=
      (d2.hasDerivAt.sub ((hasDerivAt_etaS2 hs t).const_mul ξ)).deriv
    simp only [Fint, k1, k2, deriv_etaS1 hs, deriv_etaS2 hs, hZ]
    exact fint_pt h hθ t (η1 t) (η2 t) (deriv η1 t) (deriv η2 t) ξ
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM (π - θ) f := fun f hf => BM.of_continuous hf
  have bZ : BM (π - θ) Z :=
    (((((bc _ (continuous_etaS1d θ)).mul (BM.of_lip l2)).add
      ((BM.of_lip lE1).mul (BM.deriv l2))).sub ((bc _ (continuous_etaS2d θ)).mul
        (BM.of_lip l1))).sub ((BM.of_lip lE2).mul (BM.deriv l1))).const_mul _
  have iη := (bm_Fint (θ := θ) l1 l2).ii hγ
  have iB := (bm_armIntegrand (θ := θ) l1 l2).ii hγ
  have iE := (bm_armIntegrand (θ := θ) lE1 lE2).ii hγ
  have iZ := bZ.ii hγ
  have hZ0' : ∫ t in (0 : ℝ)..(π - θ), ξ * Z t = 0 := by
    rw [intervalIntegral.integral_const_mul, hZ0, mul_zero]
  rw [integral_congr_ioo hγ hpt, intervalIntegral.integral_add ((iη.sub (iB.const_mul _)).add
    (iZ.const_mul _)) (iE.const_mul _), intervalIntegral.integral_add (iη.sub (iB.const_mul _))
    (iZ.const_mul _), hZ0', intervalIntegral.integral_sub iη (iB.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, Bw, Bw]
  ring

end Angle

/-- **Lemma 17.9.2** (the midpoint variation). -/
theorem lem1792 : Lem1792 := by
  intro θ h0 h1
  have h := FullTurn.angle h0 h1
  exact ⟨⟨lipI_etaS1 h.sin_ne, lipI_etaS2 h.sin_ne, etaS2_zero h h0, etaS2_gamma h h0,
    etaS1_gamma h⟩, fun η1 η2 l1 l2 a2 b2 ξ => midpoint_identity h h0 l1 l2 a2 b2 ξ,
    value_etaS h h0⟩

end LossRescale

end AngledSofa.Obtuse
