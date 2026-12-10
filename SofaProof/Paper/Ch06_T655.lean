import SofaProof.Acute.Defect

/-!
# Theorem 6.5.5, in the form of the definition of a balanced polygon cap

"Every balanced polygon cap `K` contains its polygon niche: `N_Θ(K) ⊆ K`." A polygon cap is
balanced (Section 6.5) if `σ_K({φ}) = τ_K(φ)` for every `φ ∈ Θ⋄` (`IsBalancedθ`).

The repository proves the graph form `polyNiche_subset_of_balancedθ` (`PolyBalance.lean`):
the hypothesis is `σ_H = τ_H` on `Θ⋄` for the support function. Here `thm655` states the
theorem with `IsBalancedθ`, via `edgeLength_eq_sigmaHθ` (`σ_K({φ}) = σ_H(φ)`) and
`tauθ_eq_tauHθ` (`τ_K(φ) = τ_H(φ)`) of `Defect.lean`. The standing hypotheses of Section 6.5
(`PolySetupθ θ ω Θ`) are as in `polyNiche_subset_of_balancedθ`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa

variable {θ ω : ℝ} {Θ : Finset ℝ} {K : Set ℝ²}

/-- **Theorem 6.5.5**: every balanced polygon cap contains its polygon niche,
`N_Θ(K) ⊆ K`. -/
theorem thm655 (hP : PolySetupθ θ ω Θ) (hK : IsPolyCapθ θ ω Θ K) (hbal : IsBalancedθ θ ω Θ K) :
    polyNicheθ θ ω Θ K ⊆ K :=
  polyNiche_subset_of_balancedθ hP hK fun s hs => by
    rw [← edgeLength_eq_sigmaHθ hP hK hs, ← tauθ_eq_tauHθ hP hK hs]
    exact hbal s hs

end AngledSofa.Acute
