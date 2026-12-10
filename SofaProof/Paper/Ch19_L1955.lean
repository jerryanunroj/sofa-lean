import SofaProof.Obtuse.PatternI.S1955Main
import SofaProof.Assembly

/-!
# Lemma 19.5.5 (length of the reference core), as printed

"The excess length of the core and the angle remaining at the cut satisfy
`H − H₀ ≤ min{λ², δ}/4`, `(δ − φ_G)₊ ≤ max{δ/2, θ₂ − π/2} < π/6`. We have `λH ≤ P`, and
`H > H₀` implies `λH < 2/3`. If `φ_G > δ` then `θ < θ₂` and `φ_G < 1/4`." Here
`δ = θ − π/2`, `λ = |c|/s`, `H₀ = π/2`, `H = max(H₀, θ − 2φ_G)`, `P = capPI`, and
`π/2 < θ ≤ θc` (Section 19.5).

The repository's `PhiGFacts1959 θ (phiG θ)` (proved by `phiGFacts1959_of`, from Theorem 13.6.3(b)
and Lemma 16.1.2, both proved, `obtuseFiveInputs`) has the bounds on `H`, the bound
`δ − φ_G < π/6`, and "`φ_G > δ ⇒ φ_G < 1/4`". Here `lem1955_full` adds the two missing parts,
following the printed proof: on the three-phase range `θ₂ ≤ θ ≤ θc`, (15.20) gives
`δ/2 < φ_G < δ` (`t₁_bounds1520`), so `(δ − φ_G)₊ ≤ δ/2` and `φ_G > δ` is impossible; on the
five-phase range `θ < θ₂` and `φ_G > 0`, so `(δ − φ_G)₊ ≤ θ₂ − π/2`. Finally
`max{δ/2, θ₂ − π/2} < π/6` since `θ₂ < 2π/3` and `θ < 5π/6`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set AngledSofa.FiveSofa AngledSofa.ObtuseFive ThreePhaseMatch Theta3

/-- `θ < 5π/6` for `θ ≤ θc` (from `cos θc ≥ −4/5 > −√3/2`). -/
theorem lt_five_pi_div_six1955 {θ : ℝ} (hθc : θ ≤ θc) : θ < 5 * π / 6 := by
  have hR := mem_range_bounds θc_mem_range1955
  have hπ : θ < π := hθc.trans_lt hR.2.1
  by_contra hle
  push Not at hle
  have hcθ : -(4 / 5) ≤ cos θ := by
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) hθc
    linarith [hR.2.2.1]
  have hc56 : cos θ ≤ cos (5 * π / 6) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hπ.le hle
  have e : cos (5 * π / 6) = -(√3 / 2) := by
    rw [show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]
  have h3 : (1.7 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- **Lemma 19.5.5** (length of the reference core), all of it, for `π/2 < θ ≤ θc`, with
`δ = θ − π/2`: the facts `PhiGFacts1959` (`H − H₀ ≤ min{λ², δ}/4`, `λH ≤ P`,
`H > H₀ ⇒ λH < 2/3`, `0 < φ_G < θ/2`), `(δ − φ_G)₊ ≤ max{δ/2, θ₂ − π/2} < π/6`, and
`φ_G > δ ⇒ θ < θ₂ ∧ φ_G < 1/4`. -/
theorem lem1955_full {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ ≤ θc) :
    PhiGFacts1959 θ (phiG θ) ∧
      max (θ - π / 2 - phiG θ) 0 ≤ max ((θ - π / 2) / 2) (θ₂ - π / 2) ∧
      max ((θ - π / 2) / 2) (θ₂ - π / 2) < π / 6 ∧
      (θ - π / 2 < phiG θ → θ < θ₂ ∧ phiG θ < 1 / 4) := by
  have hF := phiGFacts1959_of obtuseFiveInputs.unique obtuseFiveInputs.fiveBoundsAll θ h1 h2
  have h56 := lt_five_pi_div_six1955 h2
  have h23 := ObtuseFive.θ₂_lt_two_pi_div_three
  have hφ0 : 0 < phiG θ := hF.1
  have hδθ₂ : θ₂ - π / 2 < π / 6 := by linarith
  refine ⟨hF, ?_, max_lt (by linarith) hδθ₂, fun hδφ => ?_⟩
  · rcases lt_or_ge θ θ₂ with h | h
    · exact max_le (le_max_of_le_right (by linarith)) (le_max_of_le_right (by linarith))
    · have hb := t₁_bounds1520 h h2
      have e : phiG θ = threePhaseAngle θ := by unfold phiG; rw [if_neg (not_lt.2 h)]
      rw [e]
      exact max_le (le_max_of_le_left (by linarith [hb.1])) (le_max_of_le_left (by linarith))
  · have hθ₂ : θ < θ₂ := by
      by_contra h
      push Not at h
      have hb := t₁_bounds1520 h h2
      have e : phiG θ = threePhaseAngle θ := by unfold phiG; rw [if_neg (not_lt.2 h)]
      rw [e] at hδφ
      linarith [hb.2]
    exact ⟨hθ₂, hF.2.2.2.2 hδφ⟩

end AngledSofa.Obtuse.PatternI
