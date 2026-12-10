import SofaProof.FivePhase.Partials
import SofaProof.FivePhase.Boundary

/-!
# Proposition A.1.1: a single formula for the two moments

Proposition A.1.1 puts `χ = θ − φ`, `ℓ = ψ − φ` and `E_α(t) = ∫_0^t e^{αx} dx` for real or
complex `α`, sets `D(x) = F_m(x) − 1` with the middle arm `F_m` of Proposition 10.2.2, and
states
`N + iT = ∫_ψ^χ D(x) e^{i(x+φ)} dx − s F_m(φ) e^{iθ}
    + (1/(2s)) ∫_0^ℓ D(ψ − x) e^{i(θ−ℓ+x)} E_{k+i}(ℓ − x) dx`.
It adds that the residual and the phase equation are affine in `κ`.

In this formalization `F = (f − τ)/s`. The middle arm is `F_m(x) = midArm θ φ d x / s` (`FmA`),
with the offset `d = f(φ) − τ = s F_m(φ)`. The arm on phases II–IV is `Fx θ φ ψ d`, and the
residuals for the offset `d` are `NresD`/`TresD`. The residuals `Nres`/`Tres` of Section 10.5
are the case `d = dOf θ φ ψ` fixed by the continuity equation (P).

We prove the formula for every offset `d`, for `sin θ ≠ 0` and cuts with `φ ≤ ψ ≤ θ − ψ` (the
range on which the arm `Fx` is the five-phase arm). We also prove that `NresD` and `TresD`
are affine in `d`. Since `d = s F_m(φ)` and `F_m = F₁ + κ e^{kt}/s`, `d` is itself affine in
`κ`. The proof follows the printed one, using the variation-of-constants formula for the
correction `δ = s(F − F_m)` on phase IV. Integrating by parts in place of interchanging the
two integrals gives the same second line.

Not formalized here: the printed claim that the residual and the phase equation are real
analytic in the angles, including at `θ = π/2` and at vanishing phase lengths.
-/

noncomputable section

namespace AngledSofa.Paper.PA11

open Real Set Complex FivePhase

/-- `E_α(t) = ∫_0^t e^{αx} dx` for complex `α`. -/
def Ecx (α : ℂ) (t : ℝ) : ℂ := ∫ x in (0 : ℝ)..t, cexp (α * x)

/-- The middle arm `F_m(x) = (f(x) − τ)/s` of Proposition 10.2.2, for the offset `d = s F_m(φ)`. -/
def FmA (θ φ d x : ℝ) : ℝ := midArm θ φ d x / Real.sin θ

/-- The rotated residual `N` for the offset `d`. -/
def NresD (θ φ ψ d : ℝ) : ℝ :=
  (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * Real.cos (x + φ)) - d * Real.cos θ

/-- The rotated residual `T` for the offset `d`. -/
def TresD (θ φ ψ d : ℝ) : ℝ :=
  (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * Real.sin (x + φ)) - d * Real.sin θ

theorem NresD_dOf (θ φ ψ : ℝ) : NresD θ φ ψ (dOf θ φ ψ) = Nres θ φ ψ := rfl

theorem TresD_dOf (θ φ ψ : ℝ) : TresD θ φ ψ (dOf θ φ ψ) = Tres θ φ ψ := rfl

/-- `E_α(t) = (e^{αt} − 1)/α` for `α ≠ 0`. -/
theorem Ecx_eq {α : ℂ} (hα : α ≠ 0) (t : ℝ) : Ecx α t = (cexp (α * t) - 1) / α := by
  rw [Ecx, integral_exp_mul_complex hα]; simp

theorem cexp_ofReal_mul_I (y : ℝ) :
    cexp ((y : ℂ) * I) = (Real.cos y : ℂ) + (Real.sin y : ℂ) * I := by
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- A real function times `e^{i(x+φ)}` integrates to the cosine moment plus `i` times the sine
moment. -/
theorem integral_mul_cexp {f : ℝ → ℝ} (hf : Continuous f) (a b φ : ℝ) :
    (∫ x in a..b, (f x : ℂ) * cexp ((x + φ : ℝ) * I)) =
      ((∫ x in a..b, f x * Real.cos (x + φ) : ℝ) : ℂ) +
        ((∫ x in a..b, f x * Real.sin (x + φ) : ℝ) : ℂ) * I := by
  have h1 : ∀ x, (f x : ℂ) * cexp ((x + φ : ℝ) * I) =
      ((f x * Real.cos (x + φ) : ℝ) : ℂ) + ((f x * Real.sin (x + φ) : ℝ) : ℂ) * I := by
    intro x; rw [cexp_ofReal_mul_I]; push_cast; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  · exact (by fun_prop : Continuous fun x => ((f x * Real.cos (x + φ) : ℝ) : ℂ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x => ((f x * Real.sin (x + φ) : ℝ) : ℂ) * I).intervalIntegrable _ _

/-- **Proposition A.1.1** (a single formula for the two moments): for every offset `d`, with
`χ = θ − φ`, `ℓ = ψ − φ`, `k = cot θ` and `D = F_m − 1`,
`N + iT = ∫_ψ^χ D(x) e^{i(x+φ)} dx − s F_m(φ) e^{iθ}
  + (1/(2s)) ∫_0^ℓ D(ψ − x) e^{i(θ−ℓ+x)} E_{k+i}(ℓ − x) dx`. -/
theorem propA11 {θ φ ψ : ℝ} (hs : Real.sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) (d : ℝ) :
    (NresD θ φ ψ d : ℂ) + (TresD θ φ ψ d : ℂ) * I =
      (∫ x in ψ..θ - φ, ((FmA θ φ d x - 1 : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I))
        - ((Real.sin θ * FmA θ φ d φ : ℝ) : ℂ) * cexp ((θ : ℂ) * I)
        + 1 / (2 * (Real.sin θ : ℂ)) * ∫ x in (0 : ℝ)..ψ - φ,
            ((FmA θ φ d (ψ - x) - 1 : ℝ) : ℂ) * cexp ((θ - (ψ - φ) + x : ℝ) * I) *
              Ecx ((Real.cos θ / Real.sin θ : ℝ) + I) (ψ - φ - x) := by
  set k := Real.cos θ / Real.sin θ with hk
  set m := midArm θ φ d with hm
  set a := θ - ψ with ha
  set χ := θ - φ with hχ
  set β : ℂ := (k : ℂ) + I with hβ
  have hβ0 : β ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [hβ] at this
  set δ : ℝ → ℝ := fun y => armIV θ φ ψ d y - m y with hδ
  set g : ℝ → ℝ := fun y => (m (θ - y) / Real.sin θ - 1) / 2 with hg
  have hmc : Continuous m := continuous_midArm θ φ d
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hδc : Continuous δ := by
    have := continuous_armIV θ φ ψ d
    simp only [hδ]; fun_prop
  have hδa : δ a = 0 := by
    show armIV θ φ ψ d (θ - ψ) - midArm θ φ d (θ - ψ) = 0
    rw [armIV_junction, sub_self]
  have hδ' : ∀ y, HasDerivAt δ (k * δ y + g y) y := by
    intro y
    refine ((hasDerivAt_armIV θ φ ψ d y).sub (hasDerivAt_midArm θ φ d y)).congr_deriv ?_
    simp only [armIVd, hδ, hg, hk, hm]
    field_simp
    ring
  have hac : a ≤ χ := by simp only [ha, hχ]; linarith
  -- the variation-of-constants formula for `δ`
  have hvoc : δ χ = ∫ y in a..χ, Real.exp (k * (χ - y)) * g y := by
    have hder : ∀ y ∈ uIcc a χ, HasDerivAt (fun y => Real.exp (-(k * y)) * δ y)
        (Real.exp (-(k * y)) * g y) y := by
      intro y _
      have hE : HasDerivAt (fun y => Real.exp (-(k * y))) (Real.exp (-(k * y)) * -(k * 1)) y :=
        ((hasDerivAt_id' y).const_mul k).neg.exp
      refine (hE.mul (hδ' y)).congr_deriv ?_
      ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun y => Real.exp (-(k * y)) * g y).intervalIntegrable _ _)
    simp only [hδa, mul_zero, sub_zero] at hint
    have e1 : ∀ y, Real.exp (k * (χ - y)) * g y =
        Real.exp (k * χ) * (Real.exp (-(k * y)) * g y) := by
      intro y; rw [← mul_assoc, ← Real.exp_add]; ring_nf
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul, hint, ← mul_assoc, ← Real.exp_add]
    simp
  -- the complex integration by parts for `δ e^{i(y+φ)}`
  have hcexp : ∀ y : ℝ, HasDerivAt (fun y : ℝ => cexp ((y + φ : ℝ) * I))
      (cexp ((y + φ : ℝ) * I) * I) y := by
    intro y
    have h0 : HasDerivAt (fun y : ℝ => ((y + φ : ℝ) : ℂ) * I) (1 * I) y := by
      have := ((hasDerivAt_id y).add_const φ).ofReal_comp
      simpa using this.mul_const I
    simpa using h0.cexp
  have hibp : (∫ y in a..χ, (δ y : ℂ) * cexp ((y + φ : ℝ) * I)) =
      1 / β * ((δ χ : ℂ) * cexp ((χ + φ : ℝ) * I) -
        ∫ y in a..χ, (g y : ℂ) * cexp ((y + φ : ℝ) * I)) := by
    have hder : ∀ y ∈ uIcc a χ, HasDerivAt (fun y : ℝ => (δ y : ℂ) * cexp ((y + φ : ℝ) * I))
        (β * ((δ y : ℂ) * cexp ((y + φ : ℝ) * I)) + (g y : ℂ) * cexp ((y + φ : ℝ) * I)) y := by
      intro y _
      refine ((hδ' y).ofReal_comp.mul (hcexp y)).congr_deriv ?_
      simp only [hβ]; push_cast; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun y : ℝ =>
        β * ((δ y : ℂ) * cexp ((y + φ : ℝ) * I)) + (g y : ℂ) * cexp ((y + φ : ℝ) * I)
        ).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul] at hint
    · simp only [hδa, ofReal_zero, zero_mul, sub_zero] at hint
      rw [eq_comm, one_div_mul_eq_div, div_eq_iff hβ0, ← hint]
      ring
    · exact (by fun_prop : Continuous fun y : ℝ =>
        β * ((δ y : ℂ) * cexp ((y + φ : ℝ) * I))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun y : ℝ =>
        (g y : ℂ) * cexp ((y + φ : ℝ) * I)).intervalIntegrable _ _
  -- the second line, after the substitution `y = θ − ψ + x`
  have hsub : (∫ x in (0 : ℝ)..ψ - φ,
      ((FmA θ φ d (ψ - x) - 1 : ℝ) : ℂ) * cexp ((θ - (ψ - φ) + x : ℝ) * I) *
        Ecx β (ψ - φ - x)) =
      ∫ y in a..χ, (2 * (g y : ℂ)) * cexp ((y + φ : ℝ) * I) * Ecx β (χ - y) := by
    have := intervalIntegral.integral_comp_add_right
      (fun y => (2 * (g y : ℂ)) * cexp ((y + φ : ℝ) * I) * Ecx β (χ - y)) (a := 0)
      (b := ψ - φ) a
    rw [zero_add, show ψ - φ + a = χ by simp only [ha, hχ]; ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hg, FmA, ha, hχ]
    rw [show θ - (x + (θ - ψ)) = ψ - x by ring, show θ - φ - (x + (θ - ψ)) = ψ - φ - x by ring,
      show x + (θ - ψ) + φ = θ - (ψ - φ) + x by ring]
    push_cast
    ring
  have hsecond : (∫ y in a..χ, (2 * (g y : ℂ)) * cexp ((y + φ : ℝ) * I) * Ecx β (χ - y)) =
      2 * ∫ y in a..χ, (δ y : ℂ) * cexp ((y + φ : ℝ) * I) := by
    have e1 : ∀ y : ℝ, (2 * (g y : ℂ)) * cexp ((y + φ : ℝ) * I) * Ecx β (χ - y) =
        2 / β * (cexp ((χ + φ : ℝ) * I) * ((Real.exp (k * (χ - y)) * g y : ℝ) : ℂ) -
          (g y : ℂ) * cexp ((y + φ : ℝ) * I)) := by
      intro y
      rw [Ecx_eq hβ0]
      have : cexp ((y + φ : ℝ) * I) * cexp (β * ((χ - y : ℝ) : ℂ)) =
          cexp ((χ + φ : ℝ) * I) * ((Real.exp (k * (χ - y)) : ℝ) : ℂ) := by
        rw [← Complex.exp_add, ofReal_exp, ← Complex.exp_add]
        congr 1
        simp only [hβ]; push_cast; ring
      push_cast at this ⊢
      linear_combination (2 * (g y : ℂ) / β) * this
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, ← hvoc, hibp]
    · ring
    · exact (by fun_prop : Continuous fun y : ℝ => cexp ((χ + φ : ℝ) * I) *
        ((Real.exp (k * (χ - y)) * g y : ℝ) : ℂ)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun y : ℝ =>
        (g y : ℂ) * cexp ((y + φ : ℝ) * I)).intervalIntegrable _ _
  -- the first line: splitting the arm into the middle arm and the correction
  have hFx : Continuous (Fx θ φ ψ d) := continuous_Fx θ φ ψ d
  have hfirst : (∫ x in ψ..χ, ((Fx θ φ ψ d x - 1 : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I)) =
      (∫ x in ψ..χ, ((FmA θ φ d x - 1 : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I)) +
        1 / (Real.sin θ : ℂ) * ∫ y in a..χ, (δ y : ℂ) * cexp ((y + φ : ℝ) * I) := by
    have hFmc : Continuous (FmA θ φ d) := (continuous_midArm θ φ d).div_const _
    have hsplit : (∫ x in ψ..χ, ((Fx θ φ ψ d x - 1 : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I)) =
        (∫ x in ψ..χ, ((FmA θ φ d x - 1 : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I)) +
          ∫ x in ψ..χ, ((Fx θ φ ψ d x - FmA θ φ d x : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I) := by
      rw [← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun x _ => ?_
        push_cast; ring
      · exact (by fun_prop : Continuous fun x : ℝ =>
          ((FmA θ φ d x - 1 : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I)).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun x : ℝ =>
          ((Fx θ φ ψ d x - FmA θ φ d x : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I)).intervalIntegrable _ _
    have hc4 : Continuous fun x : ℝ =>
        ((Fx θ φ ψ d x - FmA θ φ d x : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I) := by fun_prop
    rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals (hc4.intervalIntegrable ψ a)
      (hc4.intervalIntegrable a χ)]
    · have h0 : (∫ x in ψ..a, ((Fx θ φ ψ d x - FmA θ φ d x : ℝ) : ℂ) *
          cexp ((x + φ : ℝ) * I)) = 0 := by
        rw [← intervalIntegral.integral_zero]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hψ] at hx
        simp only [Fx_of_le hx.2, FmA, sub_self, ofReal_zero, zero_mul]
      have h1 : (∫ x in a..χ, ((Fx θ φ ψ d x - FmA θ φ d x : ℝ) : ℂ) *
          cexp ((x + φ : ℝ) * I)) = ∫ y in a..χ, 1 / (Real.sin θ : ℂ) * ((δ y : ℂ) *
            cexp ((y + φ : ℝ) * I)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hac] at hx
        simp only [Fx_eq_armIV hx.1, FmA, hδ, hm]
        push_cast
        field_simp
      rw [h0, h1, intervalIntegral.integral_const_mul, zero_add]
  -- assembling
  have hL : (NresD θ φ ψ d : ℂ) + (TresD θ φ ψ d : ℂ) * I =
      (∫ x in ψ..χ, ((Fx θ φ ψ d x - 1 : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I)) -
        (d : ℂ) * cexp ((θ : ℂ) * I) := by
    have hmom := integral_mul_cexp (f := fun x => Fx θ φ ψ d x - 1)
      (hFx.sub (continuous_const (y := (1 : ℝ)))) ψ χ φ
    rw [hmom, cexp_ofReal_mul_I, NresD, TresD]
    push_cast
    ring
  have hd : Real.sin θ * FmA θ φ d φ = d := by
    rw [FmA, midArm_self, mul_div_cancel₀ _ hs]
  rw [hL, hd, hsub, hsecond, hfirst]
  ring

/-- **Proposition A.1.1** for the residuals `N`, `T` of Section 10.5, i.e. at the offset
`d = dOf θ φ ψ` fixed by the continuity equation (P). -/
theorem propA11_res {θ φ ψ : ℝ} (hs : Real.sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    (Nres θ φ ψ : ℂ) + (Tres θ φ ψ : ℂ) * I =
      (∫ x in ψ..θ - φ, ((FmA θ φ (dOf θ φ ψ) x - 1 : ℝ) : ℂ) * cexp ((x + φ : ℝ) * I))
        - ((Real.sin θ * FmA θ φ (dOf θ φ ψ) φ : ℝ) : ℂ) * cexp ((θ : ℂ) * I)
        + 1 / (2 * (Real.sin θ : ℂ)) * ∫ x in (0 : ℝ)..ψ - φ,
            ((FmA θ φ (dOf θ φ ψ) (ψ - x) - 1 : ℝ) : ℂ) * cexp ((θ - (ψ - φ) + x : ℝ) * I) *
              Ecx ((Real.cos θ / Real.sin θ : ℝ) + I) (ψ - φ - x) :=
  propA11 hs hφψ hψ _

/-- **Proposition A.1.1**, the affine dependence: the residuals `N` and `T` are affine in the
offset `d = s F_m(φ)`, hence in the displacement `κ`. -/
theorem propA11_affine {θ φ ψ : ℝ} (hs : Real.sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ)
    (d : ℝ) :
    NresD θ φ ψ d = NresD θ φ ψ 0 + d * (NresD θ φ ψ 1 - NresD θ φ ψ 0) ∧
      TresD θ φ ψ d = TresD θ φ ψ 0 + d * (TresD θ φ ψ 1 - TresD θ φ ψ 0) := by
  simp only [NresD, TresD, Ngen_eq_NC hs hφψ hψ, Tgen_eq_TC hs hφψ hψ, NC, TC, midArm]
  constructor <;> ring

end AngledSofa.Paper.PA11
