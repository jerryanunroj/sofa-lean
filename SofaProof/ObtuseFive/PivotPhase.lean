import SofaProof.ObtuseFive.JacobianO
import SofaProof.FiveSofa.MomentsMiddle

/-!
# The phase pivot at obtuse-type roots, without hypotheses

`phasePivotO_of` (`JacobianO.lean`) derives the phase pivot from `LamBounds`, the bound
`2 ≤ λ < 11/4` of Lemma 16.1.2 at every root, which in turn rests on `GerverLengthBound`
(through `FiveBoundsAll`). At an **obtuse-type** root this bound needs no hypothesis: the
moment bounds of Lemma 16.1.2 hold unconditionally for the obtuse order (`d = L`,
`momentSetup_obtuse`), and the middle piece is monotone (`obtuseMiddleMono`, Lemma 13.4.2).
So `FiveBoundsMain` holds at every obtuse-type root (`fiveBoundsMain_obtuse`), and the
derivation of `λ ≥ 2` in Lemma 16.1.2 (identity (16.1.5) with `v > 1`) applies
(`lamBounds_obtuse`). Hence the phase pivot holds with no hypothesis (`phasePivotO`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set AngledSofa.FivePhase AngledSofa.FiveSofa

local notation "E3" => ℝ × ℝ × ℝ

/-- **Lemma 16.1.2, the moment bounds, at an obtuse-type root**, with no hypothesis. -/
theorem fiveBoundsMain_obtuse {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hO : ObtuseTypeRoot θ φ ψ lam) : FiveBoundsMain θ φ ψ lam := by
  have hc : obtuseTriple θ (φ, ψ, lam) := Or.inr hO
  have hL' : ψ < θ / 2 → θ - ψ - φ ≤ θ₂ / 2 := fun hψ => absurd hO.2.1 (not_le.mpr hψ)
  obtain ⟨h1, h2, h3, h4⟩ := moment_bounds_of_root hθ hc hL'
  exact ⟨h1, h2, h3, h4, hL', fun _ => obtuseMiddleMono θ hθ φ ψ lam hO⟩

/-- **Lemma 16.1.2, `2 ≤ λ < 11/4`, at an obtuse-type root**, with no hypothesis. -/
theorem lamBounds_obtuse {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hO : ObtuseTypeRoot θ φ ψ lam) : 2 ≤ lam ∧ lam < 11 / 4 := by
  have hc : obtuseTriple θ (φ, ψ, lam) := Or.inr hO
  have hB := fiveBoundsCore_of_main hθ hc (fiveBoundsMain_obtuse hθ hO)
  refine ⟨?_, hB.lam_lt⟩
  rcases eq_or_lt_of_le hθ.1 with e | e
  · exact hB.lam_ge_right e.symm
  · exact lam_ge_of_core ⟨e, hθ.2⟩ hc hB

/-- **The phase pivot at the obtuse roots**, with no hypothesis: the change of coordinates
`(φ, ψ, λ) ↦ (L, u, v)` is a local diffeomorphism at every obtuse-type root with `ψ > θ/2`. -/
theorem phasePivotO : PhasePivotO := by
  intro θ hθ c hc _
  have hW := Ico_sub_W hθ
  have hs := (sin_pos_W hW).ne'
  have hl : c.2.2 ≠ 0 := by linarith [(lamBounds_obtuse hθ hc).1]
  have hφ : sin c.1 ≠ 0 := by
    have h1 := hc.1
    have h2 : c.1 < π := by linarith [hc.2.1, hc.2.2.1, hθ.2.trans θ₂_lt_pi']
    exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  exact det_ne_zero_of_injective (sig_injective hs hl hφ)

end AngledSofa.ObtuseFive
