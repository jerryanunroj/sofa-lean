import SofaProof.Paper.Ch13_T1363EndG
import SofaProof.Paper.Ch13_T1363EndO
import SofaProof.Paper.Ch13_T1363Reg

/-!
# Theorem 13.6.3(d): at `θ₂` there is no positive-length five-phase solution

The three simplicity statements at the closed end `θ₂` (`ObtuseFive.GerverSimpleθ₂`,
`ObtuseSimpleθ₂`, `InterfaceTransversalθ₂`) follow from the proofs on `[π/2, θ₂)`, which use
`θ < θ₂` only through `θ ≤ θ₂` (`Ch13_T1363EndG.lean`, `Ch13_T1363EndO.lean`: the same proofs on
`[π/2, θ₂]`). With `clause_d_none_of` (continuation to the left from a root at `θ₂`, the
regularized endpoint and uniqueness below `θ₂`: "At `θ₂` only the regularized zero remains") they
exclude every five-phase root at `θ₂`. Every five-phase root has positive length `L = θ - ψ - φ`,
so this is the statement "at `θ₂` there is no positive-length five-phase solution".
-/

noncomputable section

namespace AngledSofa.Paper.T1363

open Real Set AngledSofa.ObtuseFive

local notation "E3" => ℝ × ℝ × ℝ

theorem θ₂_mem_Icc : θ₂ ∈ Icc (π / 2) θ₂ := ⟨pi_div_two_lt_θ₂'.le, le_rfl⟩

/-- **Lemma 16.4.2 at `θ₂`.** -/
theorem gerverSimpleθ₂ : GerverSimpleθ₂ := fun c h => gerverSimple_icc θ₂ θ₂_mem_Icc c h

/-- **The pivots of the obtuse system at `θ₂`.** -/
theorem obtuseSimpleθ₂ : ObtuseSimpleθ₂ := fun c h hψ => obtuseSimple_icc θ₂ θ₂_mem_Icc c h hψ

/-- **The regularity at the switch at `θ₂`** (Lemma 16.3.1 at an interface point at `θ₂`). -/
theorem interfaceTransversalθ₂ : InterfaceTransversalθ₂ := fun c h he =>
  interfaceTransversal'_of_gap_icc
    (FiveSofa.L1623.interfaceGapCrossingO_of_gain_icc
      (FiveSofa.L1621.gainAtInterface_of_icc FiveSofa.L1621.lem1621_icc
        FiveSofa.L1621.endpointFormula1621_icc FiveSofa.L1621.cheb1613_icc
        FiveSofa.L1621.chord1622_icc FiveSofa.L1621.phase1623_icc FiveSofa.L1621.kLmL1608))
    θ₂ θ₂_mem_Icc c h he

/-- Every five-phase root has positive length. -/
theorem length_pos_of_root {θ : ℝ} {c : E3} (h : obtuseTriple θ c) : 0 < θ - c.2.1 - c.1 := by
  rcases h with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;> linarith

/-- **Theorem 13.6.3(d), first sentence**: at `θ₂` there is no five-phase solution (of either
type, on the full domain); in particular none of positive length. -/
theorem clause_d_none : ∀ c : E3, ¬ obtuseTriple θ₂ c :=
  clause_d_none_of gerverSimpleθ₂ obtuseSimpleθ₂ interfaceTransversalθ₂

end AngledSofa.Paper.T1363
