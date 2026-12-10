import SofaProof.Paper.Ch13_T1363C1

/-!
# Theorem 13.6.3(a): piecewise real analyticity, from analyticity of the systems

"The map is piecewise real analytic": on `[π/2, θ₁]` and on `[θ₁, θ₂]`. The proof of Section 16.4.3
("The implicit function theorem gives real analyticity on each open branch and one-sided
extensions at the endpoints") is the argument of `Ch13_T1363C1.lean` with the analytic implicit
function theorem in place of the `C¹` one: the local statements there (`local_gerver`,
`local_obtuse`, `interface_left`, `interface_right`, `local_end`) hold for every smoothness class
`n ≠ 0`, including `n = ω`.

What is not proved here is the analyticity of the systems themselves: of the Gerver and obtuse
systems `PhiG`, `PhiO` on `SP`, and of the regularized moments `Mreg` and the junction `jq` at the
end point. Their ingredients are integrals of analytic functions over analytic limits (the arms
`fMid`, `gII`, `fIV` and the moments), and Mathlib has no theorem on analyticity of parametric
integrals. The repository proves these maps `C¹` (`RootSmooth.lean`, `RegEnd1.lean`). The
hypothesis is the named `Prop` `SystemsAnalytic`; it is proved as `systemsAnalytic`
(`Ch13_T1363AnFin.lean`, with analytic parametric integrals in `ParamIntegralAnalytic.lean`), and
`piecewise_analytic_uncond` is the unconditional result.
-/

noncomputable section

namespace AngledSofa.Paper.T1363

open Real Set Filter Topology AngledSofa.ObtuseFive
open scoped ContDiff

local notation "E3" => ℝ × ℝ × ℝ

/-- **Analyticity of the matching systems** (open obligation): the Gerver and obtuse systems are
real analytic on the open strip `SP` (`π/3 < θ < 2π/3`), and the regularized moments and the
junction are real analytic at the end point `bQ`. -/
def SystemsAnalytic : Prop :=
  (∀ p ∈ SP, AnalyticAt ℝ PhiG p) ∧ (∀ p ∈ SP, AnalyticAt ℝ PhiO p) ∧
    AnalyticAt ℝ Mreg bQ ∧ AnalyticAt ℝ jq bQ

theorem omega_ne_zero : (ω : WithTop ℕ∞) ≠ 0 := by decide

theorem omega_ne_top : (ω : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by decide

/-- The implicit function `ObtuseFive.ψ` of the regularized moments is analytic if they are (it
is the same function as the analytic implicit function). -/
theorem ψ_contDiffAt_omega (hM : AnalyticAt ℝ Mreg bQ) :
    ContDiffAt ℝ ω ObtuseFive.ψ ((θ₂, 0) : ℝ × ℝ) := by
  have hC : ContDiffAt ℝ ω Mreg bQ := hM.contDiffAt
  exact hC.contDiffAt_implicitFunction omega_ne_zero Tb_inv

theorem local_models_left (h : SystemsAnalytic) :
    ∀ x ∈ Icc (π / 2) θ₁, ∃ g : ℝ → E3, ContDiffAt ℝ ω g x ∧
      ∀ᶠ y in 𝓝[Icc (π / 2) θ₁] x, fiveBranch y = g y := by
  have hG : ∀ p ∈ SP, ContDiffAt ℝ ω PhiG p := fun p hp => (h.1 p hp).contDiffAt
  have hsub : Icc (π / 2) θ₁ ⊆ Ico (π / 2) θ₂ := fun y hy => ⟨hy.1, hy.2.trans_lt θ₁_lt_θ₂⟩
  intro x hx
  rcases eq_or_lt_of_le hx.2 with e | e
  · subst e
    obtain ⟨g, hg, -, he⟩ := interface_left omega_ne_zero hG
    refine ⟨g, hg, ?_⟩
    have he' := nhdsWithin_mono _ (fun y (hy : y ∈ Icc (π / 2) θ₁) => (hy.2 : y ≤ θ₁)) he
    filter_upwards [he', self_mem_nhdsWithin] with y h1 h2
    rw [fiveBranch_of_lt (h2.2.trans_lt θ₁_lt_θ₂), h1]
  · obtain ⟨g, hg, he⟩ := local_gerver omega_ne_zero hG ⟨hx.1, e⟩
    refine ⟨g, hg, ?_⟩
    filter_upwards [nhdsWithin_mono _ hsub he, self_mem_nhdsWithin] with y h1 h2
    rw [fiveBranch_of_lt (h2.2.trans_lt θ₁_lt_θ₂), h1]

theorem local_models_right (h : SystemsAnalytic) :
    ∀ x ∈ Icc θ₁ θ₂, ∃ g : ℝ → E3, ContDiffAt ℝ ω g x ∧
      ∀ᶠ y in 𝓝[Icc θ₁ θ₂] x, fiveBranch y = g y := by
  have hO : ∀ p ∈ SP, ContDiffAt ℝ ω PhiO p := fun p hp => (h.2.1 p hp).contDiffAt
  have hsub : Icc θ₁ θ₂ ⊆ Icc (π / 2) θ₂ := fun y hy => ⟨pi_div_two_lt_θ₁.le.trans hy.1, hy.2⟩
  intro x hx
  rcases eq_or_lt_of_le hx.1 with e | e
  · subst e
    obtain ⟨g, hg, -, he⟩ := interface_right omega_ne_zero hO
    refine ⟨g, hg, ?_⟩
    have hnear : ∀ᶠ y in 𝓝 θ₁, fiveBranch y = obtuseFivePhaseConstants y := by
      filter_upwards [Iio_mem_nhds θ₁_lt_θ₂] with y hy
      exact fiveBranch_of_lt hy
    have he' := nhdsWithin_mono _ (fun y (hy : y ∈ Icc θ₁ θ₂) => (hy.1 : θ₁ ≤ y)) he
    filter_upwards [he', nhdsWithin_le_nhds hnear] with y h1 h2
    rw [h2, h1]
  · rcases eq_or_lt_of_le hx.2 with e2 | e2
    · subst e2
      obtain ⟨g, hg, he⟩ := local_end omega_ne_zero (ψ_contDiffAt_omega h.2.2.1)
        h.2.2.2.contDiffAt
      exact ⟨g, hg, nhdsWithin_mono _ hsub he⟩
    · obtain ⟨g, hg, he⟩ := local_obtuse omega_ne_zero hO ⟨e, e2⟩
      refine ⟨g, hg, ?_⟩
      have hnear : ∀ᶠ y in 𝓝 x, fiveBranch y = obtuseFivePhaseConstants y := by
        filter_upwards [Iio_mem_nhds e2] with y hy
        exact fiveBranch_of_lt hy
      have hIco : Ioo θ₁ θ₂ ⊆ Ico (π / 2) θ₂ :=
        fun y hy => ⟨pi_div_two_lt_θ₁.le.trans hy.1.le, hy.2⟩
      have hloc : ∀ᶠ y in 𝓝 x, y ∈ Ioo θ₁ θ₂ := isOpen_Ioo.mem_nhds ⟨e, e2⟩
      have he' : ∀ᶠ y in 𝓝 x, obtuseFivePhaseConstants y = g y := by
        have := (nhdsWithin_eq_nhds.mpr (mem_of_superset (isOpen_Ioo.mem_nhds ⟨e, e2⟩)
          hIco)) ▸ he
        exact this
      filter_upwards [nhdsWithin_le_nhds hnear, nhdsWithin_le_nhds he'] with y h1 h2
      rw [h1, h2]

/-- **Theorem 13.6.3(a), piecewise real analyticity**, from `SystemsAnalytic`: the five-phase
family is real analytic on `[π/2, θ₁]` and on `[θ₁, θ₂]` (`C^ω` up to the endpoints, i.e. each
piece is the restriction of a function analytic near every point of the closed interval),
in particular analytic at every interior point of either piece. -/
theorem piecewise_analytic (h : SystemsAnalytic) :
    ContDiffOn ℝ ω fiveBranch (Icc (π / 2) θ₁) ∧ ContDiffOn ℝ ω fiveBranch (Icc θ₁ θ₂) ∧
      AnalyticOn ℝ fiveBranch (Icc (π / 2) θ₁) ∧ AnalyticOn ℝ fiveBranch (Icc θ₁ θ₂) ∧
      (∀ x ∈ Ioo (π / 2) θ₁, AnalyticAt ℝ fiveBranch x) ∧
      (∀ x ∈ Ioo θ₁ θ₂, AnalyticAt ℝ fiveBranch x) := by
  have h1 : ContDiffOn ℝ ω fiveBranch (Icc (π / 2) θ₁) :=
    contDiffOn_of_local omega_ne_top (local_models_left h)
  have h2 : ContDiffOn ℝ ω fiveBranch (Icc θ₁ θ₂) :=
    contDiffOn_of_local omega_ne_top (local_models_right h)
  have a1 := (contDiffOn_omega_iff_analyticOn (uniqueDiffOn_Icc pi_div_two_lt_θ₁)).mp h1
  have a2 := (contDiffOn_omega_iff_analyticOn (uniqueDiffOn_Icc θ₁_lt_θ₂)).mp h2
  refine ⟨h1, h2, a1, a2, fun x hx => ?_, fun x hx => ?_⟩
  · exact (h1.contDiffAt (Icc_mem_nhds hx.1 hx.2)).analyticAt
  · exact (h2.contDiffAt (Icc_mem_nhds hx.1 hx.2)).analyticAt

end AngledSofa.Paper.T1363
