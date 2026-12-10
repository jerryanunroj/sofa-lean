import SofaProof.Obtuse.PatternI.S1959Adm
import SofaProof.Obtuse.PatternI.S1959TStar

/-!
# Proposition 19.5.9 from its named steps

`prop1959_of` proves `Prop1959 θ φ` (Proposition 19.5.9 with Theorem 19.4.8) at a general
cut `φ` satisfying `PhiGFacts1959 θ φ` (the facts of Lemma 19.5.5), following the proof of
Proposition 19.5.9. Its inputs are the named steps of `S1959Defs.lean`:
Theorem 19.4.8 (`Thm1948O`), Lemma 19.5.2 (`Lem1952`), Corollary 19.5.3 (`Cor1953`),
Lemma 19.5.4 (`Lem1954b`, `Lem1954c`), Proposition 19.5.7 (`Prop1957`), and the two steps
of the proof of Proposition 19.5.9 (`Step1959O`, `Step1959Fix`).

The parts of the proof of Proposition 19.5.9 proved here:

* the adapted cuts are `a = max(φ, φ_F)` and `b = min(θ − φ, χ_G)`, with `a < θ/2 < b`
  (`adaptL_eq`, `adaptR_eq`, from (K4) and Lemma 19.5.2 with `t* ≤ u < θ/2`);
* `E_end(K) = 0` at `m = θ/2` (`EendI_eq_zero`, from (K4));
* (H) from (K6) and Corollary 19.5.3, (M) from Proposition 19.5.7 (as `b − a ≤ θ − 2φ ≤ H`),
  (V) and admissibility at the adapted cuts from Lemma 19.5.4, admissibility at the fixed
  cuts from Lemma 19.5.4 (c) or the fixed-cut step;
* `(K, B_K, D_K) ∈ L_θ(φ, θ − φ)` from admissibility (Definition 19.4.1, `inTriplesI_of_adm`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²} {φF χG : ℝ}

theorem ZerosI.armF_neg (hZ : ZerosI θ K φF χG) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < φF) :
    armF θ K x < 0 := by
  have hm : x ∈ Ico 0 φF := ⟨hx0, hx⟩
  rw [← hZ.2.2.1] at hm
  exact hm.2

theorem ZerosI.armF_nonneg (hZ : ZerosI θ K φF χG) {x : ℝ} (hx : x ∈ Icc 0 θ) (hxF : φF ≤ x) :
    0 ≤ armF θ K x := by
  by_contra h
  have hm : x ∈ {t | t ∈ Icc 0 θ ∧ armF θ K t < 0} := ⟨hx, lt_of_not_ge h⟩
  rw [hZ.2.2.1] at hm
  exact absurd hm.2 (not_lt.2 hxF)

theorem ZerosI.armG_neg (hZ : ZerosI θ K φF χG) {x : ℝ} (hxθ : x ≤ θ) (hx : χG < x) :
    armG θ K x < 0 := by
  have hm : x ∈ Ioc χG θ := ⟨hx, hxθ⟩
  rw [← hZ.2.2.2.1] at hm
  exact hm.2

theorem ZerosI.armG_nonneg (hZ : ZerosI θ K φF χG) {x : ℝ} (hx : x ∈ Icc 0 θ) (hxG : x ≤ χG) :
    0 ≤ armG θ K x := by
  by_contra h
  have hm : x ∈ {t | t ∈ Icc 0 θ ∧ armG θ K t < 0} := ⟨hx, lt_of_not_ge h⟩
  rw [hZ.2.2.2.1] at hm
  exact absurd hm.1 (not_lt.2 hxG)

/-- The adapted cut `φ'` at `m = θ/2` is `max(φ, φ_F)`. -/
theorem adaptL_eq (hZ : ZerosI θ K φF χG) {φ : ℝ} (hφ0 : 0 < φ) (hφm : φ < θ / 2)
    (hFm : φF < θ / 2) : adaptL θ K φ (θ / 2) = max φ φF := by
  have hθ : 0 < θ := by linarith
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨le_max_left _ _, max_le hφm.le hFm.le⟩, fun x hx => ?_⟩, fun t ht => ?_⟩
  · have hxF : x < φF := by
      rcases le_total φ φF with h | h
      · rw [max_eq_right h] at hx; exact hx.2
      · rw [max_eq_left h] at hx; exact absurd hx.2 (not_lt.2 hx.1)
    exact hZ.armF_neg (by linarith [hx.1]) hxF
  · by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have h1 := ht.2 (max φ φF) ⟨le_max_left _ _, hlt⟩
    have h2 := hZ.armF_nonneg (x := max φ φF) ⟨by linarith [le_max_left φ φF],
      by linarith [max_le hφm.le hFm.le]⟩ (le_max_right _ _)
    linarith

/-- The adapted cut `χ'` at `m = θ/2` is `min(θ − φ, χ_G)`. -/
theorem adaptR_eq (hZ : ZerosI θ K φF χG) {φ : ℝ} (hφ0 : 0 < φ) (hφm : φ < θ / 2)
    (hGm : θ / 2 < χG) : adaptR θ K (θ - φ) (θ / 2) = min (θ - φ) χG := by
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨le_min (by linarith) hGm.le, min_le_left _ _⟩, fun x hx => ?_⟩, fun t ht => ?_⟩
  · have hxG : χG < x := by
      rcases le_total (θ - φ) χG with h | h
      · rw [min_eq_left h] at hx; exact absurd hx.2 (not_le.2 hx.1)
      · rw [min_eq_right h] at hx; exact hx.1
    exact hZ.armG_neg (by linarith [hx.2]) hxG
  · by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have h1 := ht.2 (min (θ - φ) χG) ⟨hlt, min_le_left _ _⟩
    have h2 := hZ.armG_nonneg (x := min (θ - φ) χG)
      ⟨by linarith [le_min (show θ / 2 ≤ θ - φ by linarith) hGm.le],
        by linarith [min_le_left (θ - φ) χG]⟩ (min_le_right _ _)
    linarith

/-- `E_end(K) = 0` at `m = θ/2`, since `G ≥ 0` on `[0, θ/2]` and `F ≥ 0` on `[θ/2, θ]` (K4). -/
theorem EendI_eq_zero (hZ : ZerosI θ K φF χG) (hθ : 0 < θ) : EendI θ K (θ / 2) = 0 := by
  have h1 : (∫ t in (0 : ℝ)..θ / 2, max (-armG θ K t) 0 ^ 2) = 0 := by
    have hc : EqOn (fun t => max (-armG θ K t) 0 ^ 2) (fun _ => (0 : ℝ)) (uIcc 0 (θ / 2)) := by
      intro t ht
      simp only
      rw [uIcc_of_le (by linarith)] at ht
      have := hZ.armG_nonneg (x := t) ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2, hZ.2.1])
      simp [max_eq_right (by linarith : -armG θ K t ≤ 0)]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  have h2 : (∫ t in θ / 2..θ, max (-armF θ K t) 0 ^ 2) = 0 := by
    have hc : EqOn (fun t => max (-armF θ K t) 0 ^ 2) (fun _ => (0 : ℝ)) (uIcc (θ / 2) θ) := by
      intro t ht
      simp only
      rw [uIcc_of_le (by linarith)] at ht
      have := hZ.armF_nonneg (x := t) ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1, hZ.1])
      simp [max_eq_right (by linarith : -armF θ K t ≤ 0)]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  unfold EendI
  rw [h1, h2]; ring

/-- **Proposition 19.5.9** (with Theorem 19.4.8) at a cut `φ` with the facts of
Lemma 19.5.5, from the named steps of Theorem 19.4.8, Lemma 19.5.2, Corollary 19.5.3,
Lemma 19.5.4, Proposition 19.5.7, and the upper-overlap and fixed-cut steps of the proof of
Proposition 19.5.9. -/
theorem prop1959_of {φ : ℝ} (hθ1 : π / 2 < θ) (hθπ : θ < π) (hφ : PhiGFacts1959 θ φ)
    (h48 : Thm1948O θ) (h52 : Lem1952 θ) (h53 : Cor1953 θ) (h54b : Lem1954b θ)
    (h54c : Lem1954c θ) (h57 : Prop1957 θ) (hO : Step1959O θ φ) (hFix : Step1959Fix θ φ) :
    Prop1959 θ φ := by
  intro K hK
  obtain ⟨hφ0, hφm, hH, -, -⟩ := id hφ
  obtain ⟨φF, χG, hz⟩ := hK.zeros
  have hZ : ZerosI θ K φF χG := hz
  have hθ : 0 < θ := by linarith [pi_pos]
  -- Lemma 19.5.2 with `t* ≤ u < δ < θ/2`
  obtain ⟨hF52, hG52⟩ := h52 K hK φF χG hZ
  have htu := tStarI_le hθ1 hθπ
  have hud := abs_cos_lt_delta hθ1 hθπ
  have hFm : φF < θ / 2 := by linarith
  have hGm : θ / 2 < χG := by linarith
  -- the adapted cuts
  have hadL := adaptL_eq hZ hφ0 hφm hFm
  have hadR := adaptR_eq hZ hφ0 hφm hGm
  set a := max φ φF with ha
  set b := min (θ - φ) χG with hb
  have ha1 : φ ≤ a := le_max_left _ _
  have ha2 : φF ≤ a := le_max_right _ _
  have ha3 : a < θ / 2 := max_lt hφm hFm
  have hb1 : b ≤ θ - φ := min_le_left _ _
  have hb2 : b ≤ χG := min_le_right _ _
  have hb3 : θ / 2 < b := lt_min (by linarith) hGm
  -- admissibility (Lemma 19.5.4 (c) and the fixed-cut step)
  have h54 := h54c K hK φF χG hZ
  have hFx := hFix hφ K hK φF χG hZ
  have hAφ : AdmAl θ φ K := by
    rcases lt_or_ge φ φF with h | h
    · exact hFx.1 h
    · exact h54.1 φ h hφ0 (by linarith)
  have hBχ : AdmBe θ (θ - φ) K := by
    rcases lt_or_ge χG (θ - φ) with h | h
    · exact hFx.2 h
    · exact h54.2 (θ - φ) h (by linarith) (by linarith)
  have hAa : AdmAl θ a K := h54.1 a ha2 (by linarith) (by linarith)
  have hBb : AdmBe θ b K := h54.2 b hb2 (by linarith) (by linarith)
  refine ⟨inTriplesI_of_adm hθ1 hθπ hK.regular.isCap hK.regular.grounded (by linarith)
    (by linarith) hAφ hBχ, ?_⟩
  -- Theorem 19.4.8
  have h48' := h48 K φ (θ - φ) (θ / 2) hK.tight hK.regular hφ0 (by linarith) (by linarith)
    ⟨hφm.le, by linarith⟩
  rw [hadL, hadR] at h48'
  have hE := EendI_eq_zero hZ hθ
  have key := h48' (by linarith) hAφ hBχ hAa hBb
    (fun t ht => hK.floor t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => h53 K hK.regular.isCap hK.regular.grounded hK.top t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun r t har hrt htb => h57 _ hH K hK r t (by linarith) hrt (by linarith)
      (by linarith [le_max_right (π / 2) (θ - 2 * φ)])
      (fun x hx => ⟨hZ.armF_nonneg ⟨by linarith [hx.1], by linarith [hx.2]⟩
          (by linarith [hx.1]),
        hZ.armG_nonneg ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith [hx.2])⟩))
    (fun t ht => h54b K hK t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (hO hφ K hK φF χG hZ)
  rw [hE, add_zero] at key
  exact key

end AngledSofa.Obtuse.PatternI
