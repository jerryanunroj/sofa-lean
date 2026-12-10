import SofaProof.Paper.Ch13_T1363
import SofaProof.Paper.Ch13_T1363End
import SofaProof.Paper.Ch13_T1363Quarter
import SofaProof.Paper.Ch10Thm1051Bounds

/-!
# Theorem 13.6.3 (The five-phase family), combined with the second-round clauses

`theorem_13_6_3_full` adds to `theorem_13_6_3` (`Ch13_T1363.lean`):

* (a) `L < π/4` on `[θ₁, θ₂]` (`clause_a_quarter`, `Ch13_T1363Quarter.lean`);
* (a) `L_G > π/4` (from (V1) of Theorem 10.5.1 at the right angle: `φ + ψ < π/4`), hence
  `L ≤ L_G` on `[θ₁, θ₂]` (`clause_a_LG_right`);
* (d) no five-phase root at all at `θ₂` (`clause_d_none`, `Ch13_T1363End.lean`), unconditionally;
* piecewise real analyticity under the named hypothesis `SystemsAnalytic`
  (`piecewise_analytic`, `Ch13_T1363Ana.lean`).

The strict decrease of `L` on `[π/2, θ₁]` and `L ≤ L_G` there are proved in
`Ch13_T1363Mono.lean` (`clause_a_mono`, `clause_a_LG_left`, `clause_a_LG_all`). `SystemsAnalytic` is proved in `Ch13_T1363AnFin.lean` (`systemsAnalytic`,
`piecewise_analytic_uncond`). The failure of `C²` at `θ₁` is in `Ch13_T1363C2.lean`;
all clauses are combined in `Ch13_T1363Printed.lean` (`theorem_13_6_3_printed`).
-/

noncomputable section

namespace AngledSofa.Paper.T1363

open Real Set Filter Topology MeasureTheory AngledSofa.ObtuseFive AngledSofa.FiveSofa
open scoped ContDiff

local notation "E3" => ℝ × ℝ × ℝ

/-- **`L_G > π/4`** (proof of Theorem 13.6.3, Section 16.4.3: "At the right angle (V1) of
Theorem 10.5.1 gives `φ + ψ < π/4`, so `L_G = π/2 − φ − ψ > π/4`"). The root of Theorem 10.5.1
at `π/2` is `fiveBranch (π/2)` by uniqueness (`clause_a_unique`). -/
theorem LG_gt_quarter : π / 4 < LG := by
  obtain ⟨φ, ψ, lam, hG, -, -, -, hV1⟩ :=
    Acute.thm1051Bounds (π / 2) φStar_lt_pi_div_two' le_rfl
  have hc : obtuseTriple (π / 2) (φ, ψ, lam) := Or.inl hG
  have he := (clause_a_unique pi_div_two_mem).2 _ hc
  rw [LG, ← he]
  simp only
  linarith

/-- **Theorem 13.6.3(a), `L ≤ L_G` on `[θ₁, θ₂]`**, from `L < π/4 < L_G`. -/
theorem clause_a_LG_right :
    ∀ θ ∈ Icc θ₁ θ₂, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < LG := fun θ hθ =>
  (clause_a_quarter θ hθ).trans LG_gt_quarter

/-- **Theorem 13.6.3 (The five-phase family)**, all clauses proved so far: `theorem_13_6_3`
together with

* (a) `L < π/4` on `[θ₁, θ₂]`, `π/4 < L_G`, hence `L < L_G` on `[θ₁, θ₂]`;
* (d) there is no five-phase root of either type at `θ₂` (so in particular no positive-length
  solution);
* (a) piecewise real analyticity (`ContDiffOn ω`/`AnalyticOn` on `[π/2, θ₁]` and `[θ₁, θ₂]`,
  `AnalyticAt` at interior points) under the named hypothesis `SystemsAnalytic` (analyticity of
  the two matching systems on their domains and of the regularized system at the end point).

Departures from the printed statement: the strict decrease of `L` on `[π/2, θ₁]` and
`L ≤ L_G` are in `Ch13_T1363Mono.lean`; `SystemsAnalytic` is proved in `Ch13_T1363AnFin.lean`; the failure of
`C²` at `θ₁` is in `Ch13_T1363C2.lean`; see `theorem_13_6_3_printed` for every clause. -/
theorem theorem_13_6_3_full :
    (ContDiffOn ℝ 1 fiveBranch (Icc (π / 2) θ₂) ∧ IsGerverBranch fiveBranch) ∧
    (∀ θ ∈ Icc θ₁ θ₂, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < π / 4) ∧
    π / 4 < LG ∧
    (∀ θ ∈ Icc θ₁ θ₂, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < LG) ∧
    (∀ c : E3, ¬ obtuseTriple θ₂ c) ∧
    (SystemsAnalytic →
      ContDiffOn ℝ ω fiveBranch (Icc (π / 2) θ₁) ∧ ContDiffOn ℝ ω fiveBranch (Icc θ₁ θ₂) ∧
      AnalyticOn ℝ fiveBranch (Icc (π / 2) θ₁) ∧ AnalyticOn ℝ fiveBranch (Icc θ₁ θ₂) ∧
      (∀ x ∈ Ioo (π / 2) θ₁, AnalyticAt ℝ fiveBranch x) ∧
      (∀ x ∈ Ioo θ₁ θ₂, AnalyticAt ℝ fiveBranch x)) ∧
    -- the first-round statement, clauses (a)–(e)
    (∀ θ ∈ Ico (π / 2) θ₂, obtuseTriple θ (fiveBranch θ) ∧
      ∀ c : E3, obtuseTriple θ c → c = fiveBranch θ) ∧
    (∀ θ ∈ Ico (π / 2) θ₂,
      0 < θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 ∧
      θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < θ₂ / 2 ∧
      0 < (fiveBranch θ).1 ∧ (fiveBranch θ).1 < 1 / 4 ∧
      2 ≤ (fiveBranch θ).2.2 ∧ (fiveBranch θ).2.2 < 11 / 4) ∧
    (0 < LG ∧ LG < θ₂ / 2) ∧
    ((∀ θ ∈ Ico (π / 2) θ₁, (fiveBranch θ).2.1 - θ / 2 < 0) ∧
      (∀ θ ∈ Ioc θ₁ θ₂, 0 < (fiveBranch θ).2.1 - θ / 2) ∧
      (∀ θ ∈ Icc (π / 2) θ₂, (fiveBranch θ).2.1 - θ / 2 = 0 ↔ θ = θ₁)) := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, -, -⟩ := theorem_13_6_3
  exact ⟨⟨h1, h2⟩, clause_a_quarter, LG_gt_quarter, clause_a_LG_right, clause_d_none,
    piecewise_analytic, h3, h4, h5, h8⟩

end AngledSofa.Paper.T1363
