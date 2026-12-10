import SofaProof.Obtuse.PartialII.Result
import SofaProof.Obtuse.PatternII.Concavity

/-!
# Chapter 18: the stationary radii (Section 18.5)

The radii `ϱ_A(t) = r₀ + m φ(t − ϰ/2)`, `ϱ_C(t) = ϱ_A(ϰ − t)` of the stationary data, with
`φ(x) = cos νx + χ sin νx`, `r₀ = 1/(2 + c)`, `ϰ = γ − ε`.

## Main results

* `hasDerivAt_rhoAK`, `hasDerivAt_rhoCK`: **Proposition 18.5.1(a)**,
  `s ϱ_A′ = 2ϱ_C + cϱ_A − 1` and `s ϱ_C′ = −2ϱ_A − cϱ_C + 1`.
* `rhoAK_zero`: `ϱ_A(0) = r₀ + mΦ₋`, the end radius of (18.3).
* `integral_rhoAK`, `integral_rhoCK`: `∫₀^ϰ ϱ_A = ∫₀^ϰ ϱ_C = r₀ϰ + (2m/ν) sin X_ϰ`
  (proof of Proposition 18.5.1(f)).
* `QstarII_eq_integral`: the second equality of **Proposition 18.5.1(f)**,
  `½ ∫₀^ϰ (ϱ_A + ϱ_C) + ℓ_ε = Q*_II(θ, ε)`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set MeasureTheory intervalIntegral

/-- `φ(x) = cos νx + χ sin νx` (Definition 14.1.2, Section 18.5). -/
def phiII (θ x : ℝ) : ℝ := cos (Teardrop.ν θ * x) + Teardrop.χ θ * sin (Teardrop.ν θ * x)

/-- The stationary radius `ϱ_A(t) = r₀ + m φ(t − ϰ/2)` (Section 18.5), `ϰ = γ − ε`. -/
def rhoAK (θ ε t : ℝ) : ℝ := 1 / (2 + cos θ) + mII θ ε * phiII θ (t - (π - θ - ε) / 2)

/-- The stationary radius `ϱ_C(t) = ϱ_A(ϰ − t)` (Section 18.5). -/
def rhoCK (θ ε t : ℝ) : ℝ := rhoAK θ ε (π - θ - ε - t)

variable {θ : ℝ} (ε : ℝ)

/-- `ϱ_A(0) = r₀ + mΦ₋`. -/
theorem rhoAK_zero : rhoAK θ ε 0 = rhoA0II θ ε := by
  have e : Teardrop.ν θ * (0 - (π - θ - ε) / 2) = -XkII θ ε := by rw [XkII]; ring
  rw [rhoAK, phiII, e, cos_neg, sin_neg, rhoA0II, PhiMinusII]
  ring

theorem rhoCK_eq (t : ℝ) : rhoCK θ ε t = 1 / (2 + cos θ) + mII θ ε *
    (cos (Teardrop.ν θ * (t - (π - θ - ε) / 2)) -
      Teardrop.χ θ * sin (Teardrop.ν θ * (t - (π - θ - ε) / 2))) := by
  have e : Teardrop.ν θ * (π - θ - ε - t - (π - θ - ε) / 2) =
      -(Teardrop.ν θ * (t - (π - θ - ε) / 2)) := by ring
  rw [rhoCK, rhoAK, phiII, e, cos_neg, sin_neg]
  ring

section Ode

variable (h : Teardrop.Angle θ)
include h

omit h in
theorem hasDerivAt_phase_K (t : ℝ) :
    HasDerivAt (fun t => Teardrop.ν θ * (t - (π - θ - ε) / 2)) (Teardrop.ν θ) t := by
  simpa using ((hasDerivAt_id t).sub_const ((π - θ - ε) / 2)).const_mul (Teardrop.ν θ)

/-- **Proposition 18.5.1(a)**, first equation: `s ϱ_A′ = 2ϱ_C + cϱ_A − 1`. -/
theorem hasDerivAt_rhoAK (t : ℝ) :
    HasDerivAt (rhoAK θ ε)
      ((2 * rhoCK θ ε t + cos θ * rhoAK θ ε t - 1) / sin θ) t := by
  have hτ := hasDerivAt_phase_K (θ := θ) ε t
  have hd := ((hτ.cos.add (hτ.sin.const_mul (Teardrop.χ θ))).const_mul (mII θ ε)).const_add
    (1 / (2 + cos θ))
  refine hd.congr_deriv ?_
  rw [rhoCK_eq, rhoAK, phiII]
  have hs := h.sin_ne
  have h2 := (Teardrop.two_add_cos_pos θ).ne'
  have hνχ := Concavity.nu_chi h
  have hνs := Concavity.nu_sin h
  set a := Teardrop.ν θ * (t - (π - θ - ε) / 2)
  rw [eq_div_iff hs]
  field_simp
  linear_combination (mII θ ε * cos a * (2 + cos θ)) * hνχ -
    (mII θ ε * sin a * (2 + cos θ)) * hνs

/-- **Proposition 18.5.1(a)**, second equation: `s ϱ_C′ = −2ϱ_A − cϱ_C + 1`. -/
theorem hasDerivAt_rhoCK (t : ℝ) :
    HasDerivAt (rhoCK θ ε)
      ((-2 * rhoAK θ ε t - cos θ * rhoCK θ ε t + 1) / sin θ) t := by
  have hτ := hasDerivAt_phase_K (θ := θ) ε t
  have hd := ((hτ.cos.sub (hτ.sin.const_mul (Teardrop.χ θ))).const_mul (mII θ ε)).const_add
    (1 / (2 + cos θ))
  have he : rhoCK θ ε = fun t => 1 / (2 + cos θ) + mII θ ε *
      (cos (Teardrop.ν θ * (t - (π - θ - ε) / 2)) -
        Teardrop.χ θ * sin (Teardrop.ν θ * (t - (π - θ - ε) / 2))) := funext (rhoCK_eq ε)
  rw [he]
  refine hd.congr_deriv ?_
  rw [rhoAK, phiII]
  beta_reduce
  have hs := h.sin_ne
  have h2 := (Teardrop.two_add_cos_pos θ).ne'
  have hνχ := Concavity.nu_chi h
  have hνs := Concavity.nu_sin h
  set a := Teardrop.ν θ * (t - (π - θ - ε) / 2)
  rw [eq_div_iff hs]
  field_simp
  linear_combination (-(mII θ ε * cos a * (2 + cos θ))) * hνχ -
    (mII θ ε * sin a * (2 + cos θ)) * hνs

/-- `∫₀^ϰ ϱ_A = ϰ/(2 + c) + (2m/ν) sin X_ϰ` (proof of Proposition 18.5.1(f)). -/
theorem integral_rhoAK :
    ∫ t in (0 : ℝ)..(π - θ - ε), rhoAK θ ε t =
      (π - θ - ε) / (2 + cos θ) + 2 * mII θ ε / Teardrop.ν θ * sin (XkII θ ε) := by
  have hν := h.ν_pos.ne'
  set F : ℝ → ℝ := fun t => t / (2 + cos θ) + mII θ ε *
    (sin (Teardrop.ν θ * (t - (π - θ - ε) / 2)) -
      Teardrop.χ θ * cos (Teardrop.ν θ * (t - (π - θ - ε) / 2))) / Teardrop.ν θ
  have hF : ∀ t, HasDerivAt F (rhoAK θ ε t) t := by
    intro t
    have hτ := hasDerivAt_phase_K (θ := θ) ε t
    have hd := ((hasDerivAt_id t).div_const (2 + cos θ)).add
      (((hτ.sin.sub (hτ.cos.const_mul (Teardrop.χ θ))).const_mul (mII θ ε)).div_const
        (Teardrop.ν θ))
    refine hd.congr_deriv ?_
    rw [rhoAK, phiII]
    field_simp
    ring
  have hc : Continuous (rhoAK θ ε) := by unfold rhoAK phiII; fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hc.intervalIntegrable _ _)]
  have e1 : Teardrop.ν θ * (π - θ - ε - (π - θ - ε) / 2) = XkII θ ε := by rw [XkII]; ring
  have e2 : Teardrop.ν θ * (0 - (π - θ - ε) / 2) = -XkII θ ε := by rw [XkII]; ring
  simp only [F]
  rw [e1, e2, sin_neg, cos_neg]
  field_simp
  ring

/-- `∫₀^ϰ ϱ_C = ∫₀^ϰ ϱ_A` (proof of Proposition 18.5.1(f)). -/
theorem integral_rhoCK :
    ∫ t in (0 : ℝ)..(π - θ - ε), rhoCK θ ε t =
      (π - θ - ε) / (2 + cos θ) + 2 * mII θ ε / Teardrop.ν θ * sin (XkII θ ε) := by
  rw [← integral_rhoAK ε h]
  simp only [rhoCK]
  rw [intervalIntegral.integral_comp_sub_left (fun t => rhoAK θ ε t) (π - θ - ε)]
  simp

/-- **Proposition 18.5.1(f)**, second equality: `½ ∫₀^ϰ (ϱ_A + ϱ_C) + ℓ_ε = Q*_II(θ, ε)`. -/
theorem QstarII_eq_integral :
    QstarII θ ε =
      1 / 2 * (∫ t in (0 : ℝ)..(π - θ - ε), (rhoAK θ ε t + rhoCK θ ε t)) + ellII θ ε := by
  have hcA : Continuous (rhoAK θ ε) := by unfold rhoAK phiII; fun_prop
  have hcC : Continuous (rhoCK θ ε) := by unfold rhoCK rhoAK phiII; fun_prop
  rw [intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcC.intervalIntegrable _ _),
    integral_rhoAK ε h, integral_rhoCK ε h, QstarII]
  ring

end Ode

end AngledSofa.Obtuse
