import SofaProof.FivePhase.Crossing

/-!
# Elementary closed forms of the five-phase residuals

For `sin θ ≠ 0` and `cos θ ≠ 0` (so `k = cot θ ≠ 0`) the primitives `F₀`, `B(θ - φ)` and
`C(θ - φ)` of Proposition 10.2.2 are elementary functions of `(θ, φ, ψ)`. Substituting them in
the closed forms `NC`, `TC` of Section 10.5 gives the residuals `N` and `T`, and the phase-I
constant `λ`, as elementary functions of all three variables. They are therefore jointly smooth,
which is what the implicit function theorem needs (Theorem 10.5.1: the solution is analytic in
`θ`).
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real MeasureTheory intervalIntegral FivePhase

/-- `k = cot θ`. -/
def kk (θ : ℝ) : ℝ := cos θ / sin θ

/-- `F₀(θ, φ, x) = (e^{k(x-φ)} - 1)/k`. -/
def F0e (θ φ x : ℝ) : ℝ := (exp (kk θ * (x - φ)) - 1) / kk θ

/-- `B(θ - φ) = e^{k(θ-2φ)} + (e^{2k(ψ-φ)} - 1)/(4ks)`. -/
def Bde (θ φ ψ : ℝ) : ℝ :=
  exp (kk θ * (θ - 2 * φ)) + (exp (2 * kk θ * (ψ - φ)) - 1) / (4 * kk θ * sin θ)

/-- `C(θ - φ)`. -/
def Cde (θ φ ψ : ℝ) : ℝ :=
  exp (kk θ * (ψ - φ)) * F0e θ φ (θ - ψ) +
    (exp (2 * kk θ * (ψ - φ)) - 1) / (4 * kk θ ^ 2 * sin θ) +
    (1 / 2 - 1 / (2 * kk θ * sin θ)) * ((exp (kk θ * (ψ - φ)) - 1) / kk θ)

section

variable {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0)
include hs hc

theorem kk_ne : kk θ ≠ 0 := div_ne_zero hc hs

theorem F0_eq_F0e (φ x : ℝ) : F0 θ φ x = F0e θ φ x := by
  have hk := kk_ne hs hc
  rw [F0, linODE_def, mul_zero, zero_add]
  have hd : ∀ y ∈ Set.uIcc φ x, HasDerivAt (fun y => -exp (kk θ * (x - y)) / kk θ)
      (exp (cos θ / sin θ * (x - y)) * 1) y := by
    intro y _
    have := ((((hasDerivAt_id' y).const_sub x).const_mul (kk θ)).exp.neg).div_const (kk θ)
    refine this.congr_deriv ?_
    unfold kk at hk ⊢
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold F0e
  simp only [sub_self, mul_zero, exp_zero]
  field_simp
  ring

theorem Bdiag_eq (φ ψ : ℝ) : Bcoef θ φ ψ (θ - φ) = Bde θ φ ψ := by
  have hk := kk_ne hs hc
  rw [Bcoef, linODE_def]
  have hd : ∀ y ∈ Set.uIcc (θ - ψ) (θ - φ),
      HasDerivAt (fun y => -exp (kk θ * (θ - φ - y) + kk θ * (θ - y - φ)) / (4 * kk θ * sin θ))
      (exp (cos θ / sin θ * (θ - φ - y)) *
        (exp (cos θ / sin θ * (θ - y - φ)) / (2 * sin θ))) y := by
    intro y _
    have h1 := (((hasDerivAt_id' y).const_sub (θ - φ)).const_mul (kk θ)).add
      ((((hasDerivAt_id' y).const_sub θ).sub_const φ).const_mul (kk θ))
    have := (h1.exp.neg).div_const (4 * kk θ * sin θ)
    refine this.congr_deriv ?_
    simp only [Pi.add_apply]
    rw [exp_add]
    unfold kk at hk ⊢
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold Bde
  rw [← exp_add,
    show kk θ * (θ - φ - (θ - φ)) + kk θ * (θ - (θ - φ) - φ) = 0 by ring,
    show kk θ * (θ - φ - (θ - ψ)) + kk θ * (θ - (θ - ψ) - φ) = 2 * kk θ * (ψ - φ) by ring,
    show cos θ / sin θ * (θ - φ - (θ - ψ)) + cos θ / sin θ * (θ - ψ - φ) = kk θ * (θ - 2 * φ) by
      unfold kk; ring, exp_zero]
  field_simp
  ring

theorem Cdiag_eq (φ ψ : ℝ) : Ccoef θ φ ψ (θ - φ) = Cde θ φ ψ := by
  have hk := kk_ne hs hc
  rw [Ccoef, linODE_def]
  have hF : ∀ x, F0 θ φ (θ - x) = F0e θ φ (θ - x) := fun x => F0_eq_F0e hs hc φ (θ - x)
  simp_rw [hF]
  have hd : ∀ y ∈ Set.uIcc (θ - ψ) (θ - φ),
      HasDerivAt (fun y => -exp (kk θ * (θ - φ - y) + kk θ * (θ - y - φ)) / (4 * kk θ ^ 2 * sin θ) -
        exp (kk θ * (θ - φ - y)) * (1 / 2 - 1 / (2 * kk θ * sin θ)) / kk θ)
      (exp (cos θ / sin θ * (θ - φ - y)) * (F0e θ φ (θ - y) / (2 * sin θ) + 1 / 2)) y := by
    intro y _
    have h1 := (((hasDerivAt_id' y).const_sub (θ - φ)).const_mul (kk θ)).add
      ((((hasDerivAt_id' y).const_sub θ).sub_const φ).const_mul (kk θ))
    have h2 := (((hasDerivAt_id' y).const_sub (θ - φ)).const_mul (kk θ)).exp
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
  unfold Cde
  rw [show kk θ * (θ - φ - (θ - φ)) + kk θ * (θ - (θ - φ) - φ) = 0 by ring,
    show kk θ * (θ - φ - (θ - ψ)) + kk θ * (θ - (θ - ψ) - φ) = 2 * kk θ * (ψ - φ) by ring,
    show kk θ * (θ - φ - (θ - ψ)) = kk θ * (ψ - φ) by ring,
    show kk θ * (θ - φ - (θ - φ)) = 0 by ring,
    show cos θ / sin θ * (θ - φ - (θ - ψ)) = kk θ * (ψ - φ) by unfold kk; ring, exp_zero]
  field_simp
  ring

end

/-! ## The residuals and `λ` -/

/-- The offset `d = f(φ) - τ` solving (P). -/
def dE (θ φ ψ : ℝ) : ℝ :=
  (Cde θ φ ψ * sin φ + cos (θ - φ) + (1 - cos φ) / 2) / (sin (θ - φ) - Bde θ φ ψ * sin φ)

/-- `s F(ψ)`. -/
def midE (θ φ ψ : ℝ) : ℝ := exp (kk θ * (ψ - φ)) * dE θ φ ψ + F0e θ φ ψ

/-- The residual `N`. -/
def NE (θ φ ψ : ℝ) : ℝ :=
  (dE θ φ ψ * Bde θ φ ψ + Cde θ φ ψ) -
    midE θ φ ψ * (cos (θ - φ - ψ) + cos (θ + φ - ψ) / 2) - dE θ φ ψ * cos θ / 2 +
    (sin (ψ - φ) / 2 - sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2 + sin (ψ + φ) - sin θ / 2)

/-- The residual `T`. -/
def TE (θ φ ψ : ℝ) : ℝ :=
  midE θ φ ψ * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) - dE θ φ ψ * sin θ / 2 +
    (cos (ψ - φ) / 2 - cos (θ - φ - ψ) - cos (ψ + φ) + 1 / 2 + cos θ / 2 + cos (θ + φ - ψ) / 2)

/-- The phase-I constant `λ`. -/
def lamE (θ φ ψ : ℝ) : ℝ :=
  (tan (θ / 2) + dE θ φ ψ - (1 + cos φ) / (2 * sin θ)) / sin φ

section

variable {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0)
include hs hc

theorem dOf_eq : dOf θ φ ψ = dE θ φ ψ := by
  rw [dOf, Bdiag_eq hs hc, Cdiag_eq hs hc]; rfl

theorem Nres_eq_NE (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) : Nres θ φ ψ = NE θ φ ψ := by
  rw [Nres_eq_NC hs hφψ hψ, NC, midArm, dOf_eq hs hc, Bdiag_eq hs hc, Cdiag_eq hs hc,
    F0_eq_F0e hs hc]
  rfl

theorem Tres_eq_TE (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) : Tres θ φ ψ = TE θ φ ψ := by
  rw [Tres_eq_TC hs hφψ hψ, TC, midArm, dOf_eq hs hc, F0_eq_F0e hs hc]
  rfl

theorem lamOf_eq : lamOf θ φ ψ = lamE θ φ ψ := by
  rw [lamOf, lamE, ← dOf_eq hs hc]; rfl

end

/-! ## Smoothness -/

section Smooth

variable {q : ℝ × ℝ × ℝ} (hs : sin q.1 ≠ 0) (hc : cos q.1 ≠ 0)
  (hm : sin (q.1 - q.2.1) - Bde q.1 q.2.1 q.2.2 * sin q.2.1 ≠ 0)
include hs hc

omit hc in
theorem contDiffAt_kk : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => kk q.1) q := by
  unfold kk; fun_prop (disch := exact hs)

theorem contDiffAt_F0e_psi : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => F0e q.1 q.2.1 q.2.2) q := by
  have hk := contDiffAt_kk hs
  have hk0 : kk q.1 ≠ 0 := kk_ne hs hc
  unfold F0e; fun_prop (disch := exact hk0)

theorem contDiffAt_Bde : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => Bde q.1 q.2.1 q.2.2) q := by
  have hk := contDiffAt_kk hs
  have h0 : 4 * kk q.1 * sin q.1 ≠ 0 := by have := kk_ne hs hc; positivity
  unfold Bde; fun_prop (disch := exact h0)

theorem contDiffAt_Cde : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => Cde q.1 q.2.1 q.2.2) q := by
  have hk := contDiffAt_kk hs
  have hk0 : kk q.1 ≠ 0 := kk_ne hs hc
  have h0 : 4 * kk q.1 ^ 2 * sin q.1 ≠ 0 := by positivity
  have h1 : 2 * kk q.1 * sin q.1 ≠ 0 := by positivity
  unfold Cde F0e; fun_prop (disch := assumption)

include hm

theorem contDiffAt_dE : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => dE q.1 q.2.1 q.2.2) q := by
  have hB := contDiffAt_Bde hs hc
  have hC := contDiffAt_Cde hs hc
  unfold dE; fun_prop (disch := exact hm)

theorem contDiffAt_NE : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => NE q.1 q.2.1 q.2.2) q := by
  have hB := contDiffAt_Bde hs hc
  have hC := contDiffAt_Cde hs hc
  have hd := contDiffAt_dE hs hc hm
  have hF := contDiffAt_F0e_psi hs hc
  have hk := contDiffAt_kk hs
  unfold NE midE; fun_prop

theorem contDiffAt_TE : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => TE q.1 q.2.1 q.2.2) q := by
  have hd := contDiffAt_dE hs hc hm
  have hF := contDiffAt_F0e_psi hs hc
  have hk := contDiffAt_kk hs
  unfold TE midE; fun_prop

theorem contDiffAt_lamE (hφ : sin q.2.1 ≠ 0) (hc2 : cos (q.1 / 2) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => lamE q.1 q.2.1 q.2.2) q := by
  have hd := contDiffAt_dE hs hc hm
  have ht : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => tan (q.1 / 2)) q := by
    have : ContDiffAt ℝ ⊤ tan (q.1 / 2) := contDiffAt_tan.2 hc2
    exact ContDiffAt.comp (g := Real.tan) (f := fun q : ℝ × ℝ × ℝ => q.1 / 2) q this (by fun_prop)
  have h2 : 2 * sin q.1 ≠ 0 := by positivity
  unfold lamE; fun_prop (disch := assumption)

end Smooth

end AngledSofa.AcuteMono
