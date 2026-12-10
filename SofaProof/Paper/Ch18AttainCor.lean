import SofaProof.Paper.Ch18AttainArea
import SofaProof.Obtuse.PartialII.PsiK
import SofaProof.Obtuse.PartialII.Thm1834
import SofaProof.Obtuse.PartialII.Translate

/-!
# Corollary 18.7.1 (attainment of the partial-rotation bound)

For `π/2 < θ < π` and `0 < ε < γ = π − θ`, put `ϰ = γ − ε`. The curve `Γ_{d*}` of the stationary
data (`gammaK θ ε`) bounds a convex body (`bodyK θ ε`) that is full in `U_ϰ`. Its area is
`Q*_II(θ, ε)`, the maximum among full sets (`cor1871`).

The ingredients:

* `Std.bodyK_mem_classU`, `Std.isFullU_bodyK`: membership and fullness (Ch18AttainMem);
* `Std.convexHull_gammaK`, `Std.gammaK_subset_frontier`: `Γ_{d*}` bounds the body;
* `Std.volume_bodyK`: the area (Ch18AttainArea);
* `volume_le_of_isFullU`: the bound of Theorem 18.5.2 (and Theorem 18.3.4), from `thm1834`,
  `PartialQ.thm1852_of PartialQ.psiKNonpos` and `qKTranslate`.
-/

noncomputable section

namespace AngledSofa.Obtuse.Attain

open Real Set MeasureTheory

/-- **Corollary 18.7.1** (attainment of the partial-rotation bound). For `π/2 < θ < π` and
`0 < ε < γ`, with `ϰ = γ − ε`, the curve `Γ_{d*}` bounds a convex body `S` that is full in
`U_ϰ`. Its area is `Q*_II(θ, ε)`, and this is the maximum of `|S′|` over full `S′ ∈ U_ϰ`. -/
theorem cor1871 {θ ε : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ) :
    Convex ℝ (bodyK θ ε) ∧ IsCompact (bodyK θ ε) ∧
      convexHull ℝ (gammaK θ ε) = bodyK θ ε ∧ gammaK θ ε ⊆ frontier (bodyK θ ε) ∧
      bodyK θ ε ∈ classU θ (π - θ - ε) ∧ IsFullU θ (π - θ - ε) (bodyK θ ε) ∧
      volume (bodyK θ ε) = ENNReal.ofReal (QstarII θ ε) ∧
      ∀ S ∈ classU θ (π - θ - ε), IsFullU θ (π - θ - ε) S → volume S ≤ volume (bodyK θ ε) := by
  have h : Std θ ε := ⟨h0, h1, hε0, hε1⟩
  refine ⟨h.convex_bodyK, h.isCompact_bodyK, h.convexHull_gammaK, h.gammaK_subset_frontier,
    h.bodyK_mem_classU, h.isFullU_bodyK, h.volume_bodyK, fun S hU hF => ?_⟩
  have hle := volume_le_of_isFullU thm1834 (PartialQ.thm1852_of PartialQ.psiKNonpos) qKTranslate
    h0 h1 (by linarith) (by linarith) hU hF
  have e : π - θ - (π - θ - ε) = ε := by ring
  rw [e] at hle
  rw [h.volume_bodyK]
  exact hle

end AngledSofa.Obtuse.Attain
