import SofaProof.Obtuse.PatternI.S1959Main

/-!
# The upper-overlap step of Proposition 19.5.9

`step1959O_of` proves `Step1959O θ φ` (condition (O) at the adapted cuts, in the proof of
**Proposition 19.5.9**) from Lemma 19.5.2 and the named step `Height1959`. The paper argues:
if `θ − a + b < π`, then `a + (θ − b) > 2δ`; since `φ_F, θ − χ_G ≤ t* ≤ u < δ`, this forces
`a = θ − b = φ > δ`. In that case `Height1959` (the estimate `sG(a) > a` from Lemma 19.5.6
and the outer-radius bound (19.14), which give `q₂(a) > 1 − cos a`) yields (O).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set

variable {θ φ : ℝ}

/-- The height estimate in the upper-overlap step of **Proposition 19.5.9**: at `φ = φ_G`,
when the adapted cuts are `a = θ − b = φ > δ` (that is, `φ_F ≤ φ`, `θ − χ_G ≤ φ` and
`θ − π/2 < φ`), the corner satisfies `q₂(φ) > 1 − cos φ`. (In the paper: Lemma 19.5.6 gives
`sG(a) > a`, and (19.14) bounds the drop of the outer contact, so
`q₂(a) = 1 − cos a − ∫_0^a ρ_β sin + sG(a) sin a > 1 − cos a`.) -/
def Height1959 (θ φ : ℝ) : Prop :=
  PhiGFacts1959 θ φ → ∀ K : Set ℝ², IsStructuredMax θ K → ∀ φF χG : ℝ, ZerosI θ K φF χG →
    φF ≤ φ → θ - χG ≤ φ → θ - π / 2 < φ → 1 - cos φ < cornerH θ K φ

/-- **The upper-overlap step of Proposition 19.5.9** from Lemma 19.5.2 and `Height1959`. -/
theorem step1959O_of (hθ1 : π / 2 < θ) (hθπ : θ < π) (h52 : Lem1952 θ)
    (hH : Height1959 θ φ) : Step1959O θ φ := by
  intro hφ K hK φF χG hZ
  obtain ⟨hφ0, hφm, -, -, -⟩ := id hφ
  obtain ⟨hF, hG⟩ := h52 K hK φF χG hZ
  have htu := tStarI_le hθ1 hθπ
  have hud := abs_cos_lt_delta hθ1 hθπ
  by_cases hπ : π ≤ θ - max φ φF + min (θ - φ) χG
  · exact Or.inl hπ
  right
  push Not at hπ
  -- `a = θ − b = φ > δ`
  have hφδ : θ - π / 2 < φ := by
    by_contra h
    push Not at h
    have h1 : max φ φF ≤ θ - π / 2 := max_le h (by linarith)
    have h2 : θ - min (θ - φ) χG ≤ θ - π / 2 := by
      rcases le_total (θ - φ) χG with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    linarith
  have hφF : φF ≤ φ := by linarith
  have hχG : θ - χG ≤ φ := by linarith
  have ha : max φ φF = φ := max_eq_left hφF
  have hb : min (θ - φ) χG = θ - φ := min_eq_left (by linarith)
  rw [ha, hb]
  refine ⟨φ, ⟨le_rfl, by linarith⟩, ?_⟩
  rw [show θ - (θ - φ) = φ by ring, min_self]
  exact (hH hφ K hK φF χG hZ hφF hχG hφδ).le

end AngledSofa.Obtuse.PatternI
