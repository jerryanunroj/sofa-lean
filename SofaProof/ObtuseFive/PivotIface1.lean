import SofaProof.ObtuseFive.InterfaceRed2

/-!
# The Gerver and obtuse systems near the interface: exact identities (Section 16.4.3)

"Regularity at the switch" (Section 16.4.3) compares the Gerver system `PhiG` and the obtuse
system `PhiO` at a root on the interface `ψ = θ/2`. We first record exact identities, valid at
every parameter point `p = (θ, φ, ψ, λ)`. Write `k = cot θ`, and let
`Δ = fMid(θ - ψ) - gII(ψ)` be the mismatch of the two middle arms at the cut.

* On `[φ, ψ]` the reflected phase-IV arm and the phase-II arm solve the same equation
  `D' = -k D`, so `fIV(θ - t) - gII(t) = e^{-k(t - ψ)} Δ` (`fIV_refl_sub`). At `t = φ` this
  gives `JG = e^{k(ψ - φ)} Δ` (`JG_eq`).
* Hence the Gerver moments are the obtuse moments plus `(Δ/s) K` plus an integral over the
  folded middle piece `[ψ, θ - ψ]` (`MIG_eq_iface`, `MRG_eq_iface`), with
  `K_I = ∫_φ^ψ e^{-k(t-ψ)} sin(t - φ) dt` and `K_R` the same with `cos`, which have closed forms
  (`KI_eq`, `KR_eq`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- The mismatch `Δ = fMid(θ - ψ) - gII(ψ)` of the two middle arms. -/
def DeltaI (p : P) : ℝ := fMid p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1) - gII p.1 p.2.1 p.2.2.2 p.2.2.1

/-- The weight `K = ∫_φ^ψ e^{-k(t - ψ)} w(t) dt` of the mismatch in a Gerver moment. -/
def KW (w : ℝ → ℝ) (p : P) : ℝ :=
  ∫ t in p.2.1..p.2.2.1, exp (-(cos p.1 / sin p.1) * (t - p.2.2.1)) * w t

/-- The integral over the folded middle piece `[ψ, θ - ψ]`. -/
def RW (w : ℝ → ℝ) (p : P) : ℝ :=
  ∫ t in p.2.2.1..p.1 - p.2.2.1,
    (fMid p.1 p.2.1 p.2.2.2 (p.1 - t) - gII p.1 p.2.1 p.2.2.2 t) / sin p.1 * w t

theorem fIV_refl_sub (θ φ ψ lam t : ℝ) :
    fIV θ φ ψ lam (θ - t) - gII θ φ lam t =
      exp (-(cos θ / sin θ) * (t - ψ)) * (fMid θ φ lam (θ - ψ) - gII θ φ lam ψ) := by
  set k := cos θ / sin θ with hk
  set Δ := fMid θ φ lam (θ - ψ) - gII θ φ lam ψ with hΔ
  have hD : ∀ t, HasDerivAt
      (fun t => fIV θ φ ψ lam (θ - t) - gII θ φ lam t - exp (-k * (t - ψ)) * Δ)
      (-k * (fIV θ φ ψ lam (θ - t) - gII θ φ lam t - exp (-k * (t - ψ)) * Δ)) t := by
    intro t
    have h1 := HasDerivAt.comp t (hasDerivAt_fIV θ φ ψ lam (θ - t))
      ((hasDerivAt_id t).const_sub θ)
    have h2 := h1.sub (hasDerivAt_gII θ φ lam t)
    have h3 : HasDerivAt (fun t => exp (-k * (t - ψ)) * Δ) (exp (-k * (t - ψ)) * (-k) * Δ) t := by
      have := (((hasDerivAt_id t).sub_const ψ).const_mul (-k)).exp
      simpa using this.mul_const Δ
    refine (h2.sub h3).congr_deriv ?_
    simp only [sub_sub_cancel]
    ring
  have h0 : fIV θ φ ψ lam (θ - ψ) - gII θ φ lam ψ - exp (-k * (ψ - ψ)) * Δ = 0 := by
    rw [fIV_self, sub_self, mul_zero, exp_zero, one_mul, hΔ, sub_self]
  have := eq_zero_of_hasDerivAt_mul hD h0 t
  linarith

theorem JG_eq (p : P) : JG p = exp (cos p.1 / sin p.1 * (p.2.2.1 - p.2.1)) * DeltaI p := by
  have h := fIV_refl_sub p.1 p.2.1 p.2.2.1 p.2.2.2 p.2.1
  rw [gII_self] at h
  simp only [JG, DeltaI]
  rw [h]
  congr 2
  ring

theorem continuous_fIV (θ φ ψ lam : ℝ) : Continuous (fIV θ φ ψ lam) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fIV θ φ ψ lam t).continuousAt

/-- **The Gerver moments are the obtuse moments plus the mismatch terms.** -/
theorem moment_split (p : P) {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ t in p.2.1..p.2.2.1, yIV p t * w t) + (∫ t in p.2.2.1..p.1 - p.2.2.1, yM p t * w t) =
      (∫ t in p.2.1..p.1 - p.2.2.1,
        ((gII p.1 p.2.1 p.2.2.2 t - tan (p.1 / 2)) / sin p.1 - 1) * w t) +
        DeltaI p / sin p.1 * KW w p + RW w p := by
  obtain ⟨θ, φ, ψ, lam⟩ := p
  simp only [yIV, yM, KW, RW, DeltaI]
  have hf := continuous_fIV θ φ ψ lam
  have hm := continuous_fMid θ φ lam
  have hg := continuous_gII θ φ lam
  have split : (∫ t in φ..θ - ψ, ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * w t) =
      (∫ t in φ..ψ, ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * w t) +
        ∫ t in ψ..θ - ψ, ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * w t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)).symm
  have e1 : (∫ t in φ..ψ, ((fIV θ φ ψ lam (θ - t) - tan (θ / 2)) / sin θ - 1) * w t) =
      (∫ t in φ..ψ, ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * w t) +
        (fMid θ φ lam (θ - ψ) - gII θ φ lam ψ) / sin θ *
          ∫ t in φ..ψ, exp (-(cos θ / sin θ) * (t - ψ)) * w t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h := fIV_refl_sub θ φ ψ lam t
    have : fIV θ φ ψ lam (θ - t) = gII θ φ lam t +
        exp (-(cos θ / sin θ) * (t - ψ)) * (fMid θ φ lam (θ - ψ) - gII θ φ lam ψ) := by
      linarith
    rw [this]
    ring
  have e2 : (∫ t in ψ..θ - ψ, ((fMid θ φ lam (θ - t) - tan (θ / 2)) / sin θ - 1) * w t) =
      (∫ t in ψ..θ - ψ, ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * w t) +
        ∫ t in ψ..θ - ψ, (fMid θ φ lam (θ - t) - gII θ φ lam t) / sin θ * w t := by
    rw [← intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [split, e1, e2]
  ring

theorem MIG_eq_iface (p : P) :
    MIG p = momentIO p.1 p.2.1 p.2.2.1 p.2.2.2 + DeltaI p / sin p.1 * KW (fun t => sin (t - p.2.1)) p +
      RW (fun t => sin (t - p.2.1)) p := by
  rw [MIG, moment_split p (w := fun t => sin (t - p.2.1)) (by fun_prop), momentIO]

theorem MRG_eq_iface (p : P) :
    MRG p = momentRO p.1 p.2.1 p.2.2.1 p.2.2.2 + DeltaI p / sin p.1 * KW (fun t => cos (t - p.2.1)) p +
      RW (fun t => cos (t - p.2.1)) p := by
  rw [MRG, moment_split p (w := fun t => cos (t - p.2.1)) (by fun_prop), momentRO]
  ring

theorem trig_derivs (k ψ φ t : ℝ) :
    HasDerivAt (fun t => exp (-k * (t - ψ))) (exp (-k * (t - ψ)) * (-k)) t ∧
      HasDerivAt (fun t => sin (t - φ)) (cos (t - φ)) t ∧
      HasDerivAt (fun t => cos (t - φ)) (-sin (t - φ)) t := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (((hasDerivAt_id t).sub_const ψ).const_mul (-k)).exp
  · have := ((hasDerivAt_id' t).sub_const φ).sin
    rw [mul_one] at this; exact this
  · have := ((hasDerivAt_id' t).sub_const φ).cos
    rw [mul_one] at this; exact this

/-- The closed form of `K_I`. -/
theorem KI_eq (p : P) :
    KW (fun t => sin (t - p.2.1)) p =
      (exp (cos p.1 / sin p.1 * (p.2.2.1 - p.2.1)) - cos p.1 / sin p.1 * sin (p.2.2.1 - p.2.1) -
        cos (p.2.2.1 - p.2.1)) / (1 + (cos p.1 / sin p.1) ^ 2) := by
  obtain ⟨θ, φ, ψ, lam⟩ := p
  simp only [KW]
  set k := cos θ / sin θ
  have hk : 1 + k ^ 2 ≠ 0 := by positivity
  have hF : ∀ t, HasDerivAt
      (fun t => exp (-k * (t - ψ)) * (-k * sin (t - φ) - cos (t - φ)) / (1 + k ^ 2))
      (exp (-k * (t - ψ)) * sin (t - φ)) t := by
    intro t
    obtain ⟨he, hs, hc⟩ := trig_derivs k ψ φ t
    refine ((he.mul ((hs.const_mul (-k)).sub hc)).div_const (1 + k ^ 2)).congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have : -k * (φ - ψ) = k * (ψ - φ) := by ring
  simp only [this, sub_self, sin_zero, cos_zero, mul_zero, exp_zero]
  field_simp
  ring

/-- The closed form of `K_R`. -/
theorem KR_eq (p : P) :
    KW (fun t => cos (t - p.2.1)) p =
      (sin (p.2.2.1 - p.2.1) - cos p.1 / sin p.1 * cos (p.2.2.1 - p.2.1) +
        cos p.1 / sin p.1 * exp (cos p.1 / sin p.1 * (p.2.2.1 - p.2.1))) /
        (1 + (cos p.1 / sin p.1) ^ 2) := by
  obtain ⟨θ, φ, ψ, lam⟩ := p
  simp only [KW]
  set k := cos θ / sin θ
  have hk : 1 + k ^ 2 ≠ 0 := by positivity
  have hF : ∀ t, HasDerivAt
      (fun t => exp (-k * (t - ψ)) * (sin (t - φ) - k * cos (t - φ)) / (1 + k ^ 2))
      (exp (-k * (t - ψ)) * cos (t - φ)) t := by
    intro t
    obtain ⟨he, hs, hc⟩ := trig_derivs k ψ φ t
    refine ((he.mul (hs.sub (hc.const_mul k))).div_const (1 + k ^ 2)).congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have : -k * (φ - ψ) = k * (ψ - φ) := by ring
  simp only [this, sub_self, sin_zero, cos_zero, mul_zero, exp_zero]
  field_simp
  ring

end AngledSofa.ObtuseFive
