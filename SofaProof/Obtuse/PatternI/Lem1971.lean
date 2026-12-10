import SofaProof.Obtuse.PatternI.Cor1976
import SofaProof.Obtuse.PartialII.Extend

/-!
# Lemma 19.7.1 (turning further)

`lem1971 : Lem1971`. The proof follows the paper: apply Lemma 3.3.2 (`lem332_widths`) to the
turn `[0, ω]`, `ω = θ − ε`, with total length `L = θ`, extending the width condition in the
direction `u_α` forward from `ω` and the width condition in the direction `u_β` backward from
`0`. By the strip lemma the set fits the hallway at every time of the extended turn
`[−d₁, ω + d₀]`. The rigid motion `g = rotateTranslate d₁ p₀` moves the starting time to zero
and translates the image vertically into `P`. If the extended turn has length `θ`, then
`g(S) ∈ S_I`; otherwise both new end widths are one and `g(S)` is a full set of `S_{θ−ε'}`
with `ε' = ε − d₀ − d₁ ∈ (0, ε]`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-- **Lemma 19.7.1** (turning further). -/
theorem lem1971 : Lem1971 := by
  intro θ h0 h1 ε hε0 hε1 S hS hne
  obtain ⟨⟨hSc, hSP, hfit⟩, h, hh⟩ := hS
  have hpi := pi_pos
  set ω := θ - ε with hωdef
  have hω0 : 0 < ω := by linarith
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) h1).ne'
  rw [uIcc_of_le hω0.le] at hfit
  -- the widths at the two ends of the turn
  have hw0 : width S (be 0) ≤ 1 := by
    rw [width_le_one_iff hSc hne]
    intro p hp q hq
    rw [show be 0 = π / 2 by simp [be], inner_u_pi_div_two]
    have h1' := hSP hp
    have h2' := hSP hq
    simp only [Hstrip, mem_ofPred_eq] at h1' h2'
    simp only [PiLp.sub_apply]
    linarith
  have hw1 : width S (al θ ω) ≤ 1 := by
    rw [width_le_one_iff hSc hne]
    intro p hp q hq
    have h1' := hh hp
    have h2' := hh hq
    simp only [exitStrip, mem_ofPred_eq] at h1' h2'
    rw [inner_sub_left]
    linarith
  have hcw := continuous_width hSc hne
  obtain ⟨d₀, d₁, hd₀, hd₁, hlen, hext₀, hext₁, hcase⟩ :=
    lem332_widths (w₀ := fun t => width S (al θ t)) (w₁ := fun t => width S (be t))
      (hcw.comp (continuous_id.add continuous_const))
      (hcw.comp (continuous_id.add continuous_const)) (a := 0) (b := ω) (L := θ)
      (by linarith) hw1 hw0
  simp only [sub_zero, zero_sub] at hext₁ hlen hcase
  -- `S` fits the hallway at every time of `[−d₁, ω + d₀]`
  have hfit' : ∀ t ∈ Icc (-d₁) (ω + d₀), ∃ y, S ⊆ hallAt θ t y := by
    intro t ht
    by_cases ht1 : t < 0
    · exact ⟨_, subset_hallAt_of_width_be hsθ hSc hne (hext₁ t ⟨ht.1, ht1.le⟩)⟩
    by_cases ht2 : ω < t
    · exact ⟨_, subset_hallAt_of_width_al hsθ hSc hne (hext₀ t ⟨ht2.le, ht.2⟩)⟩
    · exact hfit t ⟨not_lt.1 ht1, not_lt.1 ht2⟩
  -- the rigid motion
  set M := supportFn S (be (-d₁)) with hM
  set p₀ : ℝ² := (1 - M) • u (be (-d₁)) with hp₀d
  set g : E(2) := rotateTranslate ((d₁ : ℝ) : Real.Angle) p₀ with hg
  have hgu : ∀ x φ, ⟪g x, u φ⟫ = ⟪x, u (φ - d₁)⟫ + ⟪p₀, u (φ - d₁)⟫ := by
    intro x φ; rw [hg, inner_rotateTranslate_u, inner_add_left]
  have hp₀ : ⟪p₀, u (be (-d₁))⟫ = 1 - M := by
    rw [hp₀d, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_u]; ring
  have hg1 : ∀ x, (g x) 1 = ⟪x, u (be (-d₁))⟫ + (1 - M) := by
    intro x
    rw [← inner_u_pi_div_two, hgu, show π / 2 - d₁ = be (-d₁) by simp [be]; ring, hp₀]
  have hwd₁ : width S (be (-d₁)) ≤ 1 := hext₁ (-d₁) ⟨le_rfl, by linarith⟩
  have hgP : g '' S ⊆ Hstrip := by
    rintro _ ⟨x, hx, rfl⟩
    have e1 := le_supportFn hSc hx (be (-d₁))
    have e2 := sub_le_of_width_le hSc hne hwd₁ hx
    simp only [Hstrip, mem_ofPred_eq, hg1]
    constructor <;> linarith
  have hgfit : ∀ τ ∈ Icc 0 (ω + d₀ + d₁), ∃ y, g '' S ⊆ hallAt θ τ y := by
    intro τ hτ
    obtain ⟨y, hy⟩ := hfit' (τ - d₁) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨g y, ?_⟩
    have := image_mono (f := g) hy
    rw [hg, rotateTranslate_image_hallAt, show τ - d₁ + d₁ = τ by ring] at this
    exact this
  have hgc : IsCompact (g '' S) := hSc.image g.continuous
  by_cases hT : ω + d₀ + d₁ = θ
  · -- the extended turn is a full pattern-I turn
    left
    refine ⟨g, hgc, hgP, fun τ hτ => hgfit τ ⟨hτ.1, by linarith [hτ.2]⟩⟩
  · -- both new end widths equal one: a full set of `S_{θ−ε'}`
    right
    obtain ⟨hW₀, hW₁⟩ := hcase.resolve_left hT
    have hlt : ω + d₀ + d₁ < θ := by
      rcases hlen.lt_or_eq with h' | h'
      · linarith
      · exact absurd h' hT
    set ω' := ω + d₀ + d₁ with hω'
    have hal : al θ ω' - d₁ = al θ (ω + d₀) := by simp only [al, hω']; ring
    refine ⟨θ - ω', ⟨by linarith, by linarith⟩, g, ?_, ?_⟩
    · rw [sub_sub_cancel]
      refine ⟨⟨hgc, hgP, ?_⟩, ?_⟩
      · rw [uIcc_of_le (by linarith)]
        exact hgfit
      · refine ⟨supportFn S (al θ (ω + d₀)) + ⟪p₀, u (al θ (ω + d₀))⟫, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have e1 := le_supportFn hSc hx (al θ (ω + d₀))
        have e2 := sub_le_of_width_le hSc hne (le_of_eq hW₀) hx
        simp only [exitStrip, mem_ofPred_eq]
        rw [hgu, hal]
        constructor <;> linarith
    · rw [sub_sub_cancel]
      refine ⟨?_, ?_, supportFn S (al θ (ω + d₀)) + ⟪p₀, u (al θ (ω + d₀))⟫, ?_, ?_, ?_⟩
      · obtain ⟨x, hx, hx'⟩ := exists_eq_sub_one_of_width_eq hSc hne hW₁
        exact ⟨g x, ⟨x, hx, rfl⟩, by rw [hg1, hx']; ring⟩
      · obtain ⟨x, hx, hx'⟩ := exists_supportFn_eq hSc hne (be (-d₁))
        exact ⟨g x, ⟨x, hx, rfl⟩, by rw [hg1, hx']; ring⟩
      · rintro _ ⟨x, hx, rfl⟩
        have e1 := le_supportFn hSc hx (al θ (ω + d₀))
        have e2 := sub_le_of_width_le hSc hne (le_of_eq hW₀) hx
        simp only [exitStrip, mem_ofPred_eq]
        rw [hgu, hal]
        constructor <;> linarith
      · obtain ⟨x, hx, hx'⟩ := exists_supportFn_eq hSc hne (al θ (ω + d₀))
        refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
        rw [hgu, hal, hx']
      · obtain ⟨x, hx, hx'⟩ := exists_eq_sub_one_of_width_eq hSc hne hW₀
        refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
        rw [hgu, hal, hx']
        ring

/-- **Corollary 19.7.6** from Theorem 19.7.4 alone (Lemma 19.7.1 is `lem1971`). -/
theorem cor1976_of_thm1974 (h1974 : Thm1974) (po : ObtuseParameters) (hl : ObtuseLower)
    (hb : Bounds1527) : Cor1976 :=
  cor1976_of' lem1971 h1974 po hl hb

end AngledSofa.Obtuse.PatternI
