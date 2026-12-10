import SofaProof.AcuteMono.ClosedForms

/-!
# The phases of the five-phase arm are smooth in all variables

On each phase the arm `fivePhaseArm θ φ ψ λ t` is one of `fI`, `fMid`, `fIV`, `gI(θ - t)`
(Definition 10.2.1 and Proposition 10.2.2). For `sin θ ≠ 0` and `cos θ ≠ 0`, `fMid` and `fIV`
are elementary in `(θ, φ, ψ, λ, t)`: `B(t)` and `C(t)` of Proposition 10.2.2 at a general
time `t` (`Bcoef_eq`, `Ccoef_eq`, extending `Bdiag_eq`, `Cdiag_eq` at `t = θ - φ`). So every
phase formula is a smooth function of `z = ((θ, φ, ψ, λ), t)` (`contDiffAt_armI`, ...).
Differentiating the area integrals in `θ` along `c(θ)` uses this smoothness.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real MeasureTheory intervalIntegral FivePhase

/-- `B(t)` of Proposition 10.2.2 at a general time, in closed form. -/
def BtE (θ φ ψ t : ℝ) : ℝ :=
  exp (cos θ / sin θ * (t - (θ - ψ))) * exp (cos θ / sin θ * (θ - ψ - φ)) +
    ((-exp (kk θ * (t - t) + kk θ * (θ - t - φ)) / (4 * kk θ * sin θ)) -
      (-exp (kk θ * (t - (θ - ψ)) + kk θ * (θ - (θ - ψ) - φ)) / (4 * kk θ * sin θ)))

/-- `C(t)` of Proposition 10.2.2 at a general time, in closed form. -/
def CtE (θ φ ψ t : ℝ) : ℝ :=
  exp (cos θ / sin θ * (t - (θ - ψ))) * F0e θ φ (θ - ψ) +
    ((-exp (kk θ * (t - t) + kk θ * (θ - t - φ)) / (4 * kk θ ^ 2 * sin θ) -
        exp (kk θ * (t - t)) * (1 / 2 - 1 / (2 * kk θ * sin θ)) / kk θ) -
      (-exp (kk θ * (t - (θ - ψ)) + kk θ * (θ - (θ - ψ) - φ)) / (4 * kk θ ^ 2 * sin θ) -
        exp (kk θ * (t - (θ - ψ))) * (1 / 2 - 1 / (2 * kk θ * sin θ)) / kk θ))

/-- The arm on phases II–III, in closed form. -/
def fMidE (θ φ lam t : ℝ) : ℝ :=
  tan (θ / 2) + exp (cos θ / sin θ * (t - φ)) * (fI θ lam φ - tan (θ / 2)) + F0e θ φ t

/-- The arm on phase IV, in closed form. -/
def fIVE (θ φ ψ lam t : ℝ) : ℝ :=
  tan (θ / 2) + (fI θ lam φ - tan (θ / 2)) * BtE θ φ ψ t + CtE θ φ ψ t

section

variable {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0)
include hs hc

theorem Bcoef_eq (φ ψ t : ℝ) : Bcoef θ φ ψ t = BtE θ φ ψ t := by
  have hk := kk_ne hs hc
  rw [Bcoef, linODE_def]
  have hd : ∀ y ∈ Set.uIcc (θ - ψ) t,
      HasDerivAt (fun y => -exp (kk θ * (t - y) + kk θ * (θ - y - φ)) / (4 * kk θ * sin θ))
      (exp (cos θ / sin θ * (t - y)) *
        (exp (cos θ / sin θ * (θ - y - φ)) / (2 * sin θ))) y := by
    intro y _
    have h1 := (((hasDerivAt_id' y).const_sub t).const_mul (kk θ)).add
      ((((hasDerivAt_id' y).const_sub θ).sub_const φ).const_mul (kk θ))
    have := (h1.exp.neg).div_const (4 * kk θ * sin θ)
    refine this.congr_deriv ?_
    simp only [Pi.add_apply]
    rw [exp_add]
    unfold kk at hk ⊢
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  rfl

theorem Ccoef_eq (φ ψ t : ℝ) : Ccoef θ φ ψ t = CtE θ φ ψ t := by
  have hk := kk_ne hs hc
  rw [Ccoef, linODE_def, F0_eq_F0e hs hc]
  have hF : ∀ x, F0 θ φ (θ - x) = F0e θ φ (θ - x) := fun x => F0_eq_F0e hs hc φ (θ - x)
  simp_rw [hF]
  have hd : ∀ y ∈ Set.uIcc (θ - ψ) t,
      HasDerivAt (fun y => -exp (kk θ * (t - y) + kk θ * (θ - y - φ)) / (4 * kk θ ^ 2 * sin θ) -
        exp (kk θ * (t - y)) * (1 / 2 - 1 / (2 * kk θ * sin θ)) / kk θ)
      (exp (cos θ / sin θ * (t - y)) * (F0e θ φ (θ - y) / (2 * sin θ) + 1 / 2)) y := by
    intro y _
    have h1 := (((hasDerivAt_id' y).const_sub t).const_mul (kk θ)).add
      ((((hasDerivAt_id' y).const_sub θ).sub_const φ).const_mul (kk θ))
    have h2 := (((hasDerivAt_id' y).const_sub t).const_mul (kk θ)).exp
    have := ((h1.exp.neg).div_const (4 * kk θ ^ 2 * sin θ)).sub
      ((h2.mul_const (1 / 2 - 1 / (2 * kk θ * sin θ))).div_const (kk θ))
    refine this.congr_deriv ?_
    unfold F0e
    simp only [Pi.add_apply]
    rw [exp_add]
    unfold kk at hk ⊢
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; unfold F0e; fun_prop)]
  rfl

theorem fMid_eq_E (φ lam t : ℝ) : fMid θ φ lam t = fMidE θ φ lam t := by
  have := fMid_sub_tan_half hs φ lam t
  rw [F0_eq_F0e hs hc] at this
  unfold fMidE; linarith

theorem fIV_eq_E (φ ψ lam t : ℝ) : fIV θ φ ψ lam t = fIVE θ φ ψ lam t := by
  have := fIV_sub_tan_half hs φ ψ lam t
  rw [Bcoef_eq hs hc, Ccoef_eq hs hc] at this
  unfold fIVE; linarith

end

/-! ## Smoothness in `z = ((θ, φ, ψ, λ), t)` -/

section Smooth

variable {z : (ℝ × ℝ × ℝ × ℝ) × ℝ} (hs : sin z.1.1 ≠ 0) (hc : cos z.1.1 ≠ 0)
  (hc2 : cos (z.1.1 / 2) ≠ 0)
include hs

omit hs in
theorem contDiffAt_tan_half_z (hc2 : cos (z.1.1 / 2) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ => tan (z.1.1 / 2)) z := by
  have : ContDiffAt ℝ ⊤ tan (z.1.1 / 2) := contDiffAt_tan.2 hc2
  exact ContDiffAt.comp (g := Real.tan) (f := fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ => z.1.1 / 2) z this
    (by fun_prop)

theorem contDiffAt_kk_z : ContDiffAt ℝ ⊤ (fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ => kk z.1.1) z := by
  unfold kk; fun_prop (disch := exact hs)

theorem contDiffAt_armI :
    ContDiffAt ℝ ⊤ (fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ => fI z.1.1 z.1.2.2.2 z.2) z := by
  have h2 : 2 * sin z.1.1 ≠ 0 := by positivity
  unfold fI; fun_prop (disch := exact h2)

theorem contDiffAt_armV :
    ContDiffAt ℝ ⊤ (fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ => gI z.1.1 z.1.2.2.2 (z.1.1 - z.2)) z := by
  have h2 : 2 * sin z.1.1 ≠ 0 := by positivity
  unfold gI; fun_prop (disch := exact h2)

include hc hc2

theorem contDiffAt_armM :
    ContDiffAt ℝ ⊤ (fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ => fMidE z.1.1 z.1.2.1 z.1.2.2.2 z.2) z := by
  have ht := contDiffAt_tan_half_z hc2
  have hk := contDiffAt_kk_z hs
  have hk0 : kk z.1.1 ≠ 0 := kk_ne hs hc
  have h2 : 2 * sin z.1.1 ≠ 0 := by positivity
  unfold fMidE fI F0e; fun_prop (disch := assumption)

theorem contDiffAt_armIV :
    ContDiffAt ℝ ⊤
      (fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ => fIVE z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) z := by
  have ht := contDiffAt_tan_half_z hc2
  have hk := contDiffAt_kk_z hs
  have hk0 : kk z.1.1 ≠ 0 := kk_ne hs hc
  have h2 : 2 * sin z.1.1 ≠ 0 := by positivity
  have h3 : 4 * kk z.1.1 * sin z.1.1 ≠ 0 := by positivity
  have h4 : 4 * kk z.1.1 ^ 2 * sin z.1.1 ≠ 0 := by positivity
  have h5 : 2 * kk z.1.1 * sin z.1.1 ≠ 0 := by positivity
  unfold fIVE BtE CtE fI F0e; fun_prop (disch := assumption)

end Smooth

end AngledSofa.AcuteMono
