import SofaProof.FivePhase.Reduce

/-!
# Remark 10.2.5: the continuity equation (P)

Remark 10.2.5 says that phase I enters only through continuity of the two arms at `φ`, and that
eliminating `λ` from their phase-I formulas gives

`(P)  sin(θ − φ) (f(φ) − (1 + cos φ)/(2s)) = sin φ (g(φ) + sin φ / 2 + c (1 + cos φ)/(2s))`.

Here `fI`, `gI` are the phase-I formulas of the specification and `fivePhaseArm` is the
five-phase arm `f`, with `g(t) = f(θ − t)`.

* `remark1025_P_phaseI`: (P) holds for the phase-I formulas `f = fI θ λ`, `g = gI θ λ`, for
  every `λ` (this is the elimination of `λ`; `FivePhase.sin_mul_fI_sub` is the same identity in
  the form `sin(θ − φ) f_I(φ) − sin φ g_I(φ) = (1 + cos φ)/2`);
* `remark1025_P`: for the five-phase arm (whose value at `φ` is given by phase I),
  if `g` is continuous at `φ`, i.e. `g(φ) = f(θ − φ)` agrees with its phase-I value
  `g_I(φ)`, then (P) holds with `f(φ) = fivePhaseArm θ φ ψ λ φ` and
  `g(φ) = fivePhaseArm θ φ ψ λ (θ − φ)`.

The statement that (P), (I) and (R) determine `(κ, φ, ψ)` (equivalently `(λ, φ, ψ)`) is
`FivePhase.gerverTypeMatch_iff` (`SofaProof/FivePhase/Reduce.lean`): for `0 < θ ≤ π/2` and
`0 < φ < ψ < θ/2` the five-phase system is equivalent to `λ = lamOf θ φ ψ` (the unique solution
of the continuity equation, which is affine in the unknown) together with (I) and (R).
-/

noncomputable section

namespace AngledSofa.Paper.R1025

open Real

/-- **Remark 10.2.5**, equation (P), for the phase-I formulas: eliminating `λ` between
`f_I(φ)` and `g_I(φ)` gives (P), for every `λ`. -/
theorem remark1025_P_phaseI {θ : ℝ} (hs : sin θ ≠ 0) (lam φ : ℝ) :
    sin (θ - φ) * (fI θ lam φ - (1 + cos φ) / (2 * sin θ)) =
      sin φ * (gI θ lam φ + sin φ / 2 + cos θ * (1 + cos φ) / (2 * sin θ)) := by
  rw [fI, gI]
  have e : sin (θ - φ) = sin θ * cos φ - cos θ * sin φ := sin_sub θ φ
  rw [e]
  field_simp
  ring

/-- **Remark 10.2.5**, equation (P), for the five-phase arm: if `g` is continuous at `φ`
(its value `f(θ − φ)` equals the phase-I value `g_I(φ)`), then (P) holds with `f(φ)` and `g(φ) = f(θ − φ)` the values of the five-phase arm. -/
theorem remark1025_P {θ φ ψ lam : ℝ} (hs : sin θ ≠ 0)
    (hcont : fivePhaseArm θ φ ψ lam (θ - φ) = gI θ lam φ) :
    sin (θ - φ) * (fivePhaseArm θ φ ψ lam φ - (1 + cos φ) / (2 * sin θ)) =
      sin φ * (fivePhaseArm θ φ ψ lam (θ - φ) + sin φ / 2 +
        cos θ * (1 + cos φ) / (2 * sin θ)) := by
  have hf : fivePhaseArm θ φ ψ lam φ = fI θ lam φ := by
    rw [fivePhaseArm, if_pos le_rfl]
  rw [hf, hcont]
  exact remark1025_P_phaseI hs lam φ

end AngledSofa.Paper.R1025
