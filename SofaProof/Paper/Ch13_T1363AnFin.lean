import SofaProof.Paper.Ch13_T1363Ana
import SofaProof.Paper.Ch13_T1363AnIngr

/-!
# Theorem 13.6.3(a): piecewise real analyticity, unconditionally

`Ch13_T1363Ana.lean` derives the piecewise real analyticity of the five-phase family (on
`[π/2, θ₁]` and on `[θ₁, θ₂]`, Section 16.4.3) from the named hypothesis `SystemsAnalytic`.
Here that hypothesis is proved (`systemsAnalytic`) from `Ch13_T1363AnIngr.lean`, so the
analytic dependence clause of Theorem 13.6.3 holds without hypotheses
(`piecewise_analytic_uncond`).
-/

noncomputable section

namespace AngledSofa.Paper.T1363

open Real Set AngledSofa.ObtuseFive
open scoped ContDiff

/-- **Analyticity of the matching systems** (the hypothesis `SystemsAnalytic`, proved): the
Gerver and obtuse systems are real analytic on `SP`, and the regularized moments and the junction
are real analytic at the end point `bQ`. -/
theorem systemsAnalytic : SystemsAnalytic :=
  ⟨fun p hp => T1363An.an_PhiG p hp, fun p hp => T1363An.an_PhiO p hp,
    T1363An.an_Mreg bQ bQ_mem, T1363An.an_jq bQ bQ_mem⟩

/-- **Theorem 13.6.3(a), piecewise real analyticity** (unconditional): the five-phase family
`fiveBranch` is real analytic on `[π/2, θ₁]` and on `[θ₁, θ₂]` (`C^ω` up to the endpoints, that
is, each piece is the restriction of a function analytic near every point of the closed
interval), in particular analytic at every interior point of either piece. -/
theorem piecewise_analytic_uncond :
    ContDiffOn ℝ ω fiveBranch (Icc (π / 2) θ₁) ∧ ContDiffOn ℝ ω fiveBranch (Icc θ₁ θ₂) ∧
      AnalyticOn ℝ fiveBranch (Icc (π / 2) θ₁) ∧ AnalyticOn ℝ fiveBranch (Icc θ₁ θ₂) ∧
      (∀ x ∈ Ioo (π / 2) θ₁, AnalyticAt ℝ fiveBranch x) ∧
      (∀ x ∈ Ioo θ₁ θ₂, AnalyticAt ℝ fiveBranch x) :=
  piecewise_analytic systemsAnalytic

end AngledSofa.Paper.T1363
