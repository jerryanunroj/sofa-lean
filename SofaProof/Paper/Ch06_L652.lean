import SofaProof.Acute.PolyBalance

/-!
# Lemma 6.5.2 (translation reduction), as printed

Lemma 6.5.2: if `h⁺ ∈ H_Θ` is such that `K⁺ = C_Θ(h⁺)` is a cap translate, then
`A_Θ(h⁺) ≤ A_Θ(h_{K⁺})`.

* `IsCapTranslateθ θ ω Θ X`: `X = K₀ + v` for some `K₀ ∈ K_Θ` and `v ∈ ℝ²` (a *cap translate*,
  Section 6.5).
* `lemma652`: the lemma, for every `h⁺ : ℝ → ℝ` (only its values on `Θ⋄` enter `C_Θ(h⁺)`,
  `N_Θ(h⁺)` and `A_Θ(h⁺)`, so this is `H_Θ`).
* `areaH_supportFn_translate`: `A_Θ(h_{K + v}) = A_Θ(K)` (translation equivariance, Section 6.5).

The proof follows the printed one. Translating back by `−v` gives a function `h₀` with
`C_Θ(h₀) = K₀`; since `K₀` has width `1` in both fixed directions and lies in the two unit strips
of `h₀`, `h₀ = 1` on `Φ`, and the untranslated case `areaH_le_areaH_supportFnθ` applies.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {Θ : Finset ℝ}

/-- A *cap translate* (Section 6.5): a translate `K₀ + v` of a polygon cap `K₀ ∈ K_Θ`. -/
def IsCapTranslateθ (θ ω : ℝ) (Θ : Finset ℝ) (X : Set ℝ²) : Prop :=
  ∃ K₀ : Set ℝ², ∃ v : ℝ², IsPolyCapθ θ ω Θ K₀ ∧ X = (fun p => p + v) '' K₀

theorem l652_supportFn_translate_eq {K₀ : Set ℝ²} (hK₀ : IsPolyCapθ θ ω Θ K₀) (v : ℝ²) :
    supportFn ((fun p => p + v) '' K₀) = transH (supportFn K₀) v := by
  funext s
  rw [supportFn_translate hK₀.1.isCompact hK₀.1.nonempty, transH]

/-- Translation equivariance: `A_Θ(h_{K₀ + v}) = A_Θ(h_{K₀}) = A_Θ(K₀)`. -/
theorem areaH_supportFn_translate (hP : PolySetupθ θ ω Θ) {K₀ : Set ℝ²}
    (hK₀ : IsPolyCapθ θ ω Θ K₀) (v : ℝ²) :
    areaHθ θ ω Θ hP.nonempty (supportFn ((fun p => p + v) '' K₀)) = polyAreaθ θ ω Θ K₀ := by
  rw [l652_supportFn_translate_eq hK₀, areaH_transHθ hP, polyAreaθ_eq_areaHθ hP hK₀.1]

/-- A point of a cap on the lower wall of the strip with normal `s ∈ Φ`. -/
theorem l652_exists_floor_point {K₀ : Set ℝ²} (hK₀ : IsCapθ θ ω K₀) {s : ℝ}
    (hs : s ∈ fanθFin θ ω) : ∃ q ∈ K₀, ⟪q, u s⟫ = 0 := by
  rcases mem_fanθFin.1 hs with hs' | hs'
  · obtain ⟨q, hq, hqs⟩ := exists_supportFn_eq hK₀.isCompact hK₀.nonempty (al θ ω + π)
    refine ⟨q, hq, ?_⟩
    rw [hs', ← neg_eq_zero, ← inner_neg_right, ← u_add_pi, hqs, hK₀.supp_end_pi]
  · obtain ⟨q, hq, hqs⟩ := exists_supportFn_eq hK₀.isCompact hK₀.nonempty (3 * π / 2)
    refine ⟨q, hq, ?_⟩
    rw [hs', ← neg_eq_zero, ← inner_neg_right, ← u_three_pi_div_two, hqs, hK₀.supp_floor]

theorem l652_supportFn_fan {K₀ : Set ℝ²} (hK₀ : IsCapθ θ ω K₀) {s : ℝ}
    (hs : s ∈ fanθFin θ ω) : supportFn K₀ s = 1 := by
  rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
  exacts [hK₀.supp_end, hK₀.supp_top]

/-- **Lemma 6.5.2**, as printed: if `K⁺ = C_Θ(h⁺)` is a cap translate, then
`A_Θ(h⁺) ≤ A_Θ(h_{K⁺})`. -/
theorem lemma652 (hP : PolySetupθ θ ω Θ) {hplus : ℝ → ℝ}
    (htr : IsCapTranslateθ θ ω Θ (capHθ θ ω Θ hplus)) :
    areaHθ θ ω Θ hP.nonempty hplus ≤
      areaHθ θ ω Θ hP.nonempty (supportFn (capHθ θ ω Θ hplus)) := by
  obtain ⟨K₀, v, hK₀, hcap⟩ := htr
  set h₀ := transH hplus (-v) with h₀_def
  have hcap₀ : capHθ θ ω Θ h₀ = K₀ := by
    rw [h₀_def, capH_transHθ hP, hcap]
    ext p
    simp only [mem_preimage, mem_image, sub_neg_eq_add]
    constructor
    · rintro ⟨q, hq, hqe⟩
      rwa [add_right_cancel hqe] at hq
    · intro hp
      exact ⟨p, hp, rfl⟩
  -- `h₀ = 1` on `Φ`
  have hfan : ∀ s ∈ fanθFin θ ω, h₀ s = 1 := by
    intro s hs
    refine le_antisymm ?_ ?_
    · obtain ⟨q, hq, hqs⟩ := l652_exists_floor_point hK₀.1 hs
      rw [← hcap₀] at hq
      have := ((mem_capH_iffθ hP).1 hq).1 s hs
      linarith
    · obtain ⟨q, hq, hqs⟩ := exists_supportFn_eq hK₀.1.isCompact hK₀.1.nonempty s
      rw [l652_supportFn_fan hK₀.1 hs] at hqs
      rw [← hcap₀] at hq
      have := ((mem_capH_iffθ hP).1 hq).2 s (mem_diamondθFin_of_fan hs)
      linarith
  have key := areaH_le_areaH_supportFnθ hP (hfan _ (al_mem_fanθFin θ ω))
    (hfan _ (pi_div_two_mem_fanθFin θ ω)) (by rw [hcap₀]; exact hK₀)
  rw [hcap₀] at key
  rw [h₀_def, areaH_transHθ hP] at key
  rw [hcap, areaH_supportFn_translate hP hK₀ v]
  rwa [← polyAreaθ_eq_areaHθ hP hK₀.1] at key

/-- **Lemma 6.5.2**, with the value of the right side: `A_Θ(h⁺) ≤ A_Θ(h_{K⁺}) = A_Θ(K₀)` for
`K⁺ = K₀ + v`. -/
theorem lemma652_eq (hP : PolySetupθ θ ω Θ) {hplus : ℝ → ℝ} {K₀ : Set ℝ²} {v : ℝ²}
    (hK₀ : IsPolyCapθ θ ω Θ K₀) (hcap : capHθ θ ω Θ hplus = (fun p => p + v) '' K₀) :
    areaHθ θ ω Θ hP.nonempty hplus ≤
        areaHθ θ ω Θ hP.nonempty (supportFn (capHθ θ ω Θ hplus)) ∧
      areaHθ θ ω Θ hP.nonempty (supportFn (capHθ θ ω Θ hplus)) = polyAreaθ θ ω Θ K₀ :=
  ⟨lemma652 hP ⟨K₀, v, hK₀, hcap⟩, by rw [hcap, areaH_supportFn_translate hP hK₀ v]⟩

end AngledSofa.Paper
