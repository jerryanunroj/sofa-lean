import SofaProof.Paper.Ch13_T1363Full
import SofaProof.Paper.Ch13_T1363Mono
import SofaProof.Paper.Ch13_T1363AnFin
import SofaProof.Paper.Ch13_T1363C2
import SofaProof.Paper.Ch13_T1363E

/-!
# Theorem 13.6.3 (The five-phase family), all clauses together

`theorem_13_6_3_printed` collects every clause of Theorem 13.6.3, with no open hypothesis:

* `theorem_13_6_3` (`Ch13_T1363.lean`), all of (a)–(e) in their first-round form;
* (a) piecewise real analyticity, `piecewise_analytic_uncond` (`Ch13_T1363AnFin.lean`);
* (a) `L < π/4` on `[θ₁, θ₂]`, `π/4 < L_G` (`Ch13_T1363Quarter.lean`, `Ch13_T1363Full.lean`);
* (d) no solution at `θ₂`, `clause_d_none` (`Ch13_T1363End*.lean`), and the extended system
  `extSys` is real analytic (`extSys_analytic`, below);
* (e) as printed, with the Jordan-domain `S` and `(P1)` as `F' > 0` (`T1363E.theorem_13_6_3_e`,
  `Ch13_T1363E.lean`);
* (a) `L` strictly decreasing on `[π/2, θ₁]` and `L ≤ L_G` on `[π/2, θ₂]`, with `L < L_G` on
  `(π/2, θ₂]` (`clause_a_mono`, `clause_a_LG_all`, `Ch13_T1363Mono.lean`);
* (a) the map fails to be `C²` at `θ₁` (`not_contDiffAt_two_θ₁`, `Ch13_T1363C2.lean`).

Here `L(θ) = θ − ψ − φ` and the family is `fiveBranch θ = (φ, ψ, λ)`.
-/

noncomputable section

namespace AngledSofa.Paper.T1363

open Real Set Filter Topology MeasureTheory AngledSofa.ObtuseFive AngledSofa.FiveSofa
open AngledSofa.FivePhase AngledSofa.Ch13
open scoped ContDiff

local notation "E3" => ℝ × ℝ × ℝ

/-- **Theorem 13.6.3(d)**: the extended system `(J_O, R, I/L²)` in `(λ, φ, L)` is real analytic
(everywhere, since its angle is fixed at `θ₂`; in particular near the end point `xEnd`). -/
theorem extSys_analytic : AnalyticOnNhd ℝ extSys univ := by
  intro x _
  have hι : AnalyticAt ℝ ιE x := by
    unfold ιE
    exact (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)).prod
      ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_fst)
  have hm : ιE x ∈ ObtuseFive.UQ := ObtuseFive.bQ_mem
  exact ((T1363An.an_jq _ hm).comp hι).prod
    (((T1363An.an_MRreg _ hm).comp hι).prod ((T1363An.an_MIreg _ hm).comp hι))

/-- **Theorem 13.6.3** (The five-phase family), every clause, unconditionally: the first
component is `theorem_13_6_3` (the C¹ branch; (a) existence, uniqueness, bounds, `L_G`,
invertible Jacobians; (b); (c); (d) end point and extended system; (e)), the rest are the
second-round clauses of (a) and (d). -/
theorem theorem_13_6_3_printed :
    (ContDiffOn ℝ 1 fiveBranch (Icc (π / 2) θ₂) ∧ IsGerverBranch fiveBranch ∧
    -- (a)
    (∀ θ ∈ Ico (π / 2) θ₂, obtuseTriple θ (fiveBranch θ) ∧
      ∀ c : E3, obtuseTriple θ c → c = fiveBranch θ) ∧
    (∀ θ ∈ Ico (π / 2) θ₂,
      0 < θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 ∧
      θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < θ₂ / 2 ∧
      0 < (fiveBranch θ).1 ∧ (fiveBranch θ).1 < 1 / 4 ∧
      2 ≤ (fiveBranch θ).2.2 ∧ (fiveBranch θ).2.2 < 11 / 4) ∧
    (0 < LG ∧ LG < θ₂ / 2) ∧
    ((∀ θ ∈ Ico (π / 2) θ₁, PhiG (θ, fiveBranch θ) = 0 ∧
      LinearMap.det (partialC PhiG (θ, fiveBranch θ) : E3 →ₗ[ℝ] E3) ≠ 0) ∧
    (∀ θ ∈ Ioo θ₁ θ₂, PhiO (θ, fiveBranch θ) = 0 ∧
      LinearMap.det (partialC PhiO (θ, fiveBranch θ) : E3 →ₗ[ℝ] E3) ≠ 0) ∧
    (PhiG (θ₁, fiveBranch θ₁) = 0 ∧ PhiO (θ₁, fiveBranch θ₁) = 0 ∧
      LinearMap.det (partialC PhiG (θ₁, fiveBranch θ₁) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
      LinearMap.det (partialC PhiO (θ₁, fiveBranch θ₁) : E3 →ₗ[ℝ] E3) ≠ 0)) ∧
    -- (b)
    (fiveBranch (π / 2) = fivePhaseConstants (π / 2) ∧
      obtuseFivePhaseSofa (π / 2) (fiveBranch (π / 2)).1 (fiveBranch (π / 2)).2.1
        (fiveBranch (π / 2)).2.2 = G (π / 2) ∧
      G (π / 2) = GerverFormula.sofa ∧ GerverFormula.sofa = MovingSofa.gerversSofa) ∧
    -- (c)
    ((∀ θ ∈ Ico (π / 2) θ₁, (fiveBranch θ).2.1 - θ / 2 < 0) ∧
      (∀ θ ∈ Ioc θ₁ θ₂, 0 < (fiveBranch θ).2.1 - θ / 2) ∧
      (∀ θ ∈ Icc (π / 2) θ₂, (fiveBranch θ).2.1 - θ / 2 = 0 ↔ θ = θ₁)) ∧
    -- (d)
    (fiveBranch θ₂ = (ObtuseMono.t₂, θ₂ - ObtuseMono.t₂, lam3 θ₂ ObtuseMono.t₂) ∧
      ObtuseMono.t₂ = threePhaseAngle θ₂ ∧ ThreePhaseSpec θ₂ ObtuseMono.t₂ ∧
      Gobtuse θ₂ = threePhaseSofa θ₂ ObtuseMono.t₂ ∧
      xEnd = ((fiveBranch θ₂).2.2, (fiveBranch θ₂).1,
        θ₂ - (fiveBranch θ₂).2.1 - (fiveBranch θ₂).1) ∧
      extSys xEnd = 0 ∧
      (∀ lam φ : ℝ, 0 < φ → φ < θ₂ / 2 → extSys (lam, φ, 0) = 0 → (lam, φ, (0 : ℝ)) = xEnd) ∧
      (fderiv ℝ extSys xEnd).IsInvertible) ∧
    -- (e)
    (∀ θ ∈ Ioo (π / 2) θ₂,
      FiveConditions θ (fiveBranch θ).1 (fiveBranch θ).2.1 (fiveBranch θ).2.2 ∧
      Gobtuse θ = obtuseFivePhaseSofa θ (fiveBranch θ).1 (fiveBranch θ).2.1 (fiveBranch θ).2.2 ∧
      (∃ m, IsMovingSofa θ (Gobtuse θ) m) ∧
      (volume (Gobtuse θ)).toReal = ∫ t in (0 : ℝ)..θ,
        ObtuseMono.rhoB θ (fiveBranch θ).1 (fiveBranch θ).2.1
          (obtuseFivePhaseArm θ (fiveBranch θ).1 (fiveBranch θ).2.1 (fiveBranch θ).2.2) t *
          (1 + cos t))) ∧
    -- (a) piecewise real analytic, not `C²` at `θ₁`
    (ContDiffOn ℝ ω fiveBranch (Icc (π / 2) θ₁) ∧ ContDiffOn ℝ ω fiveBranch (Icc θ₁ θ₂) ∧
      AnalyticOn ℝ fiveBranch (Icc (π / 2) θ₁) ∧ AnalyticOn ℝ fiveBranch (Icc θ₁ θ₂) ∧
      (∀ x ∈ Ioo (π / 2) θ₁, AnalyticAt ℝ fiveBranch x) ∧
      (∀ x ∈ Ioo θ₁ θ₂, AnalyticAt ℝ fiveBranch x)) ∧
    ¬ ContDiffAt ℝ 2 fiveBranch θ₁ ∧
    -- (a) the length `L`
    StrictAntiOn (fun θ => θ - (fiveBranch θ).2.1 - (fiveBranch θ).1) (Icc (π / 2) θ₁) ∧
    (∀ θ ∈ Icc θ₁ θ₂, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < π / 4) ∧
    π / 4 < LG ∧
    (∀ θ ∈ Icc (π / 2) θ₂, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 ≤ LG) ∧
    (∀ θ ∈ Ioc (π / 2) θ₂, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < LG) ∧
    -- (d) no solution at `θ₂`
    (∀ c : E3, ¬ obtuseTriple θ₂ c) ∧
    -- (d) the extended system is analytic
    AnalyticOnNhd ℝ extSys univ ∧
    -- (e) as printed: (P0)–(P4) of Theorem 13.5.4 (with (P1) as `F' > 0`), and `G_θ := S` (the
    -- Jordan-domain set of Definition 13.3.4) is a pattern-I moving sofa with its area
    (∀ θ (hθ : θ ∈ Ioo (π / 2) θ₂),
      let φ := (fiveBranch θ).1
      let ψ := (fiveBranch θ).2.1
      let lam := (fiveBranch θ).2.2
      let f := obtuseFivePhaseArm θ φ ψ lam
      -- the type, by Theorem 13.6.3(c)
      (ψ ≤ θ / 2 ↔ θ ≤ θ₁) ∧ (θ / 2 ≤ ψ ↔ θ₁ ≤ θ) ∧
      -- the hypotheses of Theorem 13.5.4, including (P0)–(P4)
      (θ ≤ θ₁ → f = gerverArmO θ φ ψ lam ∧ T1363E.GerverHyps θ φ ψ lam) ∧
      (θ₁ ≤ θ → f = obtuseTypeArm θ φ ψ lam ∧ T1363E.ObtuseHyps θ φ ψ lam) ∧
      -- (P1): `F' > 0` off the breaks, with (13.16)
      (∀ t ∈ Ioo φ (θ - ψ), HasDerivAt (Fa θ f) ((cos θ * Fa θ f t + 1) / sin θ) t ∧
        0 < (cos θ * Fa θ f t + 1) / sin θ) ∧
      (∀ t ∈ Ioo (θ - ψ) (θ - φ),
        HasDerivAt (Fa θ f) (((1 + Ga θ f t) / 2 + cos θ * Fa θ f t) / sin θ) t ∧
        0 < ((1 + Ga θ f t) / 2 + cos θ * Fa θ f t) / sin θ) ∧
      -- the conclusion of Theorem 13.5.4: `S` is a pattern-I moving sofa, with its area
      BalancedDatum θ f (armRHS θ φ ψ f) φ ψ (breaks θ φ ψ) ∧
      T1354.Concl θ φ ψ f ∧ T1354.SimpleArc θ φ ψ f ∧
      P1335.JordanAssembly θ φ ψ f (armRHS θ φ ψ f) ∧
      -- `G_θ := S`
      Gobtuse θ = P1335.sofaJ θ φ ψ f) :=
  ⟨theorem_13_6_3, piecewise_analytic_uncond, not_contDiffAt_two_θ₁, clause_a_mono,
    clause_a_quarter, LG_gt_quarter, clause_a_LG_all.1, clause_a_LG_all.2, clause_d_none,
    extSys_analytic, fun _ hθ => T1363E.theorem_13_6_3_e hθ⟩

end AngledSofa.Paper.T1363
