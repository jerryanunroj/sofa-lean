import SofaProof.Obtuse.PatternI.Ch20Step

/-!
# Theorem 20.9.4 from the remaining Chapter 20 inputs

This collects the Chapter 20 work. The following are proved:

* Lemma 20.1.1(b) (`lem2011b`);
* Lemma 20.1.2(a) and (b) (`lem2012a`, `lem2012b`);
* the floor point and the connectedness of `G_θ` (`gobtuse_floor`, `gobtuse_preconnected`,
  given the five-phase curve facts `FiveSofa.ObtuseSigma`);
* the compactness step (`ext2094_of`) and the translation step (`step2065_of`).

Theorem 20.9.4 then follows from:

* `Lem2093`: Lemma 20.9.3;
* `Lem2092`: Lemma 20.9.2;
* `ExtLimit2094`: the limit statement in the proof of Theorem 20.9.4;
* `Lem2065`: Lemmas 20.6.4 and 20.6.5;
* `FiveSofa.ObtuseSigma θ` for `π/2 < θ < θ₂`, an existing assembly input.

The bound `|G_θ| > 0` of `thm2094_of` is not needed: `µ*_I(θ) > 0` is proved (`muI_pos`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse

/-- Every maximizer in `S_I` is a horizontal translate of `G_θ` (the proof of Theorem 20.9.4),
with `µ*_I(θ) > 0` from `muI_pos`. -/
theorem maximizer_isHTranslateG' (h2093 : Lem2093) (h2092 : Lem2092) (hext : Ext2094)
    (hstep : Step2065) {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ ≤ θc) (hθπ : θ < π)
    (hfloor : ∃ p ∈ Gobtuse θ, p 1 = 0) {S : Set ℝ²} (hS : S ∈ classI θ)
    (hmax : volume S = muI θ) : IsHTranslateG θ S := by
  by_contra hnot
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ).ne'
  have hne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have := muI_pos hs
    rw [← hmax, measure_empty] at this
    exact lt_irrefl _ this
  obtain ⟨S₀, hS₀⟩ := normalize lem2011b lem2012a h2093 h0 h1 hθπ hfloor hS hne hmax hnot
  obtain ⟨S₁, hS₁, hsupp, hbest⟩ := hext θ h0 h1 ⟨S₀, hS₀⟩
  obtain ⟨S₂, hS₂, hlt⟩ := hstep θ h0 h1 S₁ hS₁ hsupp (h2092 θ h0 h1 S₁ hS₁)
  exact absurd (hbest S₂ hS₂) (not_le.2 hlt)

/-- **Theorem 20.9.4** (uniqueness in the relaxed pattern-I class), from Lemma 20.9.3,
Lemma 20.9.2, the limit statement `ExtLimit2094`, Lemmas 20.6.4 and 20.6.5, and the five-phase
curve facts below `θ₂`. -/
theorem thm2094_of_ch20 (h2093 : Lem2093) (h2092 : Lem2092) (hL : ExtLimit2094)
    (h2065 : Lem2065) (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) :
    Thm2094 := by
  have hfloor := gobtuse_floor hσ
  have hext := ext2094_of hL h2093 hfloor
  have hstep := step2065_of h2065 h2093 hfloor (gobtuse_preconnected hσ)
  intro θ h0 h1
  have hθπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have key : ∀ S ∈ classI θ, volume S = muI θ → IsHTranslateG θ S := fun S hS hmax =>
    maximizer_isHTranslateG' h2093 h2092 hext hstep h0 h1 hθπ (hfloor θ h0 h1) hS hmax
  obtain ⟨S, hS, hmax⟩ := lem2012b θ h0 h1
  obtain ⟨x, hx⟩ := key S hS hmax
  have hmu : muI θ = volume (Gobtuse θ) := by rw [← hmax, hx, volume_translate]
  exact ⟨hmu, fun S hS hv => key S hS (hv.trans hmu.symm)⟩

end AngledSofa.Obtuse.PatternI
