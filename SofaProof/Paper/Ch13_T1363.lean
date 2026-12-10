import SofaProof.Paper.Ch13_T1363Basic
import SofaProof.Paper.Ch13_T1363Reg
import SofaProof.Paper.Ch13_T1363Ana

/-!
# Theorem 13.6.3 (The five-phase family), combined

The map of the theorem is `fiveBranch : ℝ → ℝ × ℝ × ℝ`, in the order `(φ, ψ, λ)` of the
specification (the paper writes `(λ, φ, ψ)`), with `L = θ - ψ - φ`. Clause by clause:

* the opening sentence, a `C¹` map on `[π/2, θ₂]`: `fiveBranch_contDiffOn` (`Ch13_T1363C1.lean`);
  it is also a Gerver branch in the sense of the specification (`fiveBranch_isGerverBranch`);
* (a) uniqueness on the full domain, `0 < L < θ₂/2`, `0 < L_G < θ₂/2`, `0 < φ < 1/4`,
  `2 ≤ λ < 11/4`, the Jacobians (`Ch13_T1363Basic.lean`); piecewise real analyticity from the
  named hypothesis `SystemsAnalytic` (`Ch13_T1363Ana.lean`);
* (b) Gerver's sofa at `π/2`; (c) the sign of `ψ - θ/2`; (e) (P0)–(P4), the moving sofa, the
  area (`Ch13_T1363Basic.lean`);
* (d) the end point, the extended system `(J_O, R, I/L²)`, its unique zero at `L = 0` and its
  invertible Jacobian (`Ch13_T1363Reg.lean`); "no positive-length solution at `θ₂`" from
  simplicity at `θ₂` (`clause_d_none_of`).

The clauses not in this first-round statement (`L` strictly decreasing on `[π/2, θ₁]`,
`L < π/4` on `[θ₁, θ₂]`, `L ≤ L_G`, piecewise analyticity, the failure of `C²` at `θ₁`, the
exclusion of positive-length roots at `θ₂`, analyticity of the extended system) are proved in
later files; every clause together is `theorem_13_6_3_printed` (`Ch13_T1363Printed.lean`).
-/

noncomputable section

namespace AngledSofa.Paper.T1363

open Real Set Filter Topology MeasureTheory AngledSofa.ObtuseFive AngledSofa.FiveSofa

local notation "E3" => ℝ × ℝ × ℝ

/-- `fiveBranch` is a Gerver branch in the sense of the specification (`IsGerverBranch`). -/
theorem fiveBranch_isGerverBranch : IsGerverBranch fiveBranch := by
  refine ⟨fiveBranch_contDiffOn.continuousOn.mono Ico_subset_Icc_self, ?_, fun θ hθ => ?_⟩
  · rw [fiveBranch_of_lt pi_div_two_mem.2]; exact Obtuse.Ch21.po.branch.2.1
  · rw [fiveBranch_of_lt hθ.2]; exact Obtuse.Ch21.po.branch.2.2 θ hθ

/-- **Theorem 13.6.3 (The five-phase family)**, the proved clauses, for the map
`fiveBranch θ = (φ, ψ, λ)(θ)` with `L = θ - ψ - φ`:

* `fiveBranch` is `C¹` on `[π/2, θ₂]` and is a Gerver branch;
* (a) for `π/2 ≤ θ < θ₂` it is the unique five-phase root on the full domain, with
  `0 < L < θ₂/2`, `0 < φ < 1/4`, `2 ≤ λ < 11/4`; `0 < L_G < θ₂/2`; the Jacobian of the applicable
  system is invertible, of both at `θ₁`;
* (b) at `π/2` it is Gerver's datum and its sofa is Gerver's sofa (`clause_b`);
* (c) `ψ - θ/2 < 0` on `[π/2, θ₁)`, `= 0` exactly at `θ₁`, `> 0` on `(θ₁, θ₂]` (`clause_c`);
* (d) it ends at `L = 0`, `ψ = θ₂ - φ`, `(λ, φ) = (lam3 θ₂ t₁, t₁)` of `G_{θ₂}`
  (`clause_d_end`); this point is the unique zero at `L = 0`, `0 < φ < θ₂/2` of the extended system
  `(J_O, R, I/L²)` (`extSys`), and its Jacobian is invertible;
* (e) for `θ ∈ (π/2, θ₂)`: (P0)–(P4), `G_θ` is a moving sofa, `|G_θ| = ∫₀^θ ρ_β (1 + cos t)`.

This first-round statement omits the clauses listed in the module docstring (piecewise
analyticity here is `piecewise_analytic` under `SystemsAnalytic`; "no positive-length five-phase
solution at `θ₂`" is `clause_d_none_of`); all of them are proved, unconditionally, in later files
and collected in `theorem_13_6_3_printed` (`Ch13_T1363Printed.lean`). -/
theorem theorem_13_6_3 :
    ContDiffOn ℝ 1 fiveBranch (Icc (π / 2) θ₂) ∧ IsGerverBranch fiveBranch ∧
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
          (1 + cos t)) := by
  obtain ⟨-, -, hc1, -, hc2, hc3, -, -⟩ := clause_c
  obtain ⟨hb1, -, hb2, hb3, hb4, -⟩ := clause_b
  obtain ⟨hd1, hd2, hd3, hd4, -, -, -, -⟩ := clause_d_end
  obtain ⟨-, hJ1, hJ2⟩ := clause_d_jacobian
  refine ⟨fiveBranch_contDiffOn, fiveBranch_isGerverBranch, fun θ hθ => clause_a_unique hθ,
    fun θ hθ => clause_a_bounds hθ, clause_a_LG, clause_a_jacobian, ⟨hb1, hb2, hb3, hb4⟩,
    ⟨hc1, hc2, hc3⟩, ⟨hd1, hd2, hd3, hd4, xEnd_eq, clause_d_zero,
      fun lam φ h0 h1 h => clause_d_unique h0 h1 h, hJ1 ▸ hJ2⟩, fun θ hθ => clause_e hθ⟩

end AngledSofa.Paper.T1363
