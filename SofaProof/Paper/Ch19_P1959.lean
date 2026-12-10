import SofaProof.Obtuse.PatternI.S1959Main
import SofaProof.Paper.Ch19T1948
import SofaProof.Assembly

/-!
# Proposition 19.5.9 (The defect bound for structured maximizers), as printed

Let `K` be a structured maximizer, `φ = φ_G`, `χ = θ − φ_G` and `m = θ/2`. Then the adapted
cuts are `a = max(φ, φ_F)` and `b = min(χ, χ_G)`. All hypotheses of Theorem 19.4.8 hold,
including (O), and `E_end(K) = 0`.

Here `φ_F`, `χ_G` are the switches of (K4) (`ZerosI θ K φ_F χ_G`; every structured maximizer
has them, `IsStructuredMax.zeros`), and the hypotheses of Theorem 19.4.8 are those of
`Thm1948` (`Paper/Ch19T1948.lean`) together with (O) (`CondOI`). The range is that of
Section 19.5, `π/2 < θ ≤ θc`.

The repository's `Prop1959` (`S1961Defs.lean`) is the combination with Theorem 19.4.8 used by
Theorems 19.6.1 and 19.6.2; this file states the proposition itself. The proof is that of
`prop1959_of` (`S1959Main.lean`), with the proved inputs of `Sec1959Inputs.prop1959`
(`Assembly.lean`). With `thm1948_of` (Theorem 19.4.8 as printed) and `setJI_eq_empty_of_O`
these hypotheses give the defect bound `A(K) ≤ Q^pen_{θ/2}(K, B_K, D_K)`; that combination is
`prop1959_bound`.

## Main results

* `Ch19P1959.prop1959_full`: **Proposition 19.5.9**.
* `Ch19P1959.prop1959_bound`: with Theorem 19.4.8 as printed, `(K, B_K, D_K) ∈ L_θ` and
  `A(K) ≤ Q^pen_{θ/2}(K, B_K, D_K)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19P1959

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-- **Proposition 19.5.9 (The defect bound for structured maximizers).** Let
`π/2 < θ ≤ θc`, let `K` be a structured maximizer with switches `φ_F`, `χ_G` (K4), and put
`φ = φ_G`, `χ = θ − φ_G`, `m = θ/2`. Then the adapted cuts are `a = max(φ, φ_F)` and
`b = min(χ, χ_G)`, with `a < m < b`. All hypotheses of Theorem 19.4.8 hold at `(φ, χ, m)`,
including (O), and `E_end(K) = 0`. -/
theorem prop1959_full {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ ≤ θc) {K : Set ℝ²}
    (hK : IsStructuredMax θ K) {φF χG : ℝ} (hZ : ZerosI θ K φF χG) :
    adaptL θ K (phiG θ) (θ / 2) = max (phiG θ) φF ∧
    adaptR θ K (θ - phiG θ) (θ / 2) = min (θ - phiG θ) χG ∧
    adaptL θ K (phiG θ) (θ / 2) < θ / 2 ∧ θ / 2 < adaptR θ K (θ - phiG θ) (θ / 2) ∧
    -- the hypotheses of Theorem 19.4.8
    IsTight θ K ∧ IsRegularCapI θ K ∧
    0 < phiG θ ∧ phiG θ < θ - phiG θ ∧ θ - phiG θ < θ ∧ θ / 2 ∈ Icc (phiG θ) (θ - phiG θ) ∧
    adaptL θ K (phiG θ) (θ / 2) < adaptR θ K (θ - phiG θ) (θ / 2) ∧
    -- (A)
    AdmAl θ (phiG θ) K ∧ AdmBe θ (θ - phiG θ) K ∧
    AdmAl θ (adaptL θ K (phiG θ) (θ / 2)) K ∧ AdmBe θ (adaptR θ K (θ - phiG θ) (θ / 2)) K ∧
    -- (H)
    (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ cornerH θ K t) ∧
    (∀ t ∈ Icc (adaptL θ K (phiG θ) (θ / 2)) (adaptR θ K (θ - phiG θ) (θ / 2)),
      cornerH θ K t ≤ 1) ∧
    -- (M), (V), (O)
    TwoTimeM θ K (adaptL θ K (phiG θ) (θ / 2)) (adaptR θ K (θ - phiG θ) (θ / 2)) ∧
    CondVI θ K (adaptL θ K (phiG θ) (θ / 2)) (adaptR θ K (θ - phiG θ) (θ / 2)) ∧
    CondOI θ K (adaptL θ K (phiG θ) (θ / 2)) (adaptR θ K (θ - phiG θ) (θ / 2)) ∧
    EendI θ K (θ / 2) = 0 := by
  have hθπ : θ < π := θ_lt_pi_of_le_θc h2
  set φ := phiG θ with hφdef
  have hφ : PhiGFacts1959 θ φ := phiGFacts1959_of obtuseFiveInputs.unique
    obtuseFiveInputs.fiveBoundsAll θ h1 h2
  have h52 := lem1952_of h1 hθπ (eq1913 θ h1 h2)
  have h53 := cor1953 h1 h2
  have h54b := sec1959Inputs.lem1954b θ h1 h2
  have h54c := sec1959Inputs.lem1954c θ h1 h2
  have h57 := S1957.prop1957_of h1 hθπ (S1957.kernel1958 θ h1 h2)
  have hO := step1959O_of h1 hθπ h52 (height1959 θ h1 h2)
  have hFix := step1959Fix_of h1 hθπ (lem1911 θ h1 h2) (contactV1954 θ h1 h2) h54b h53
    (chordE1959 θ h1 h2)
  obtain ⟨hφ0, hφm, hH, -, -⟩ := id hφ
  have hθ : 0 < θ := by linarith [pi_pos]
  obtain ⟨hF52, hG52⟩ := h52 K hK φF χG hZ
  have htu := tStarI_le h1 hθπ
  have hud := abs_cos_lt_delta h1 hθπ
  have hFm : φF < θ / 2 := by linarith
  have hGm : θ / 2 < χG := by linarith
  have hadL := adaptL_eq hZ hφ0 hφm hFm
  have hadR := adaptR_eq hZ hφ0 hφm hGm
  have ha1 : φ ≤ max φ φF := le_max_left _ _
  have ha2 : φF ≤ max φ φF := le_max_right _ _
  have ha3 : max φ φF < θ / 2 := max_lt hφm hFm
  have hb1 : min (θ - φ) χG ≤ θ - φ := min_le_left _ _
  have hb2 : min (θ - φ) χG ≤ χG := min_le_right _ _
  have hb3 : θ / 2 < min (θ - φ) χG := lt_min (by linarith) hGm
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
  have hAa : AdmAl θ (max φ φF) K := h54.1 _ ha2 (by linarith) (by linarith)
  have hBb : AdmBe θ (min (θ - φ) χG) K := h54.2 _ hb2 (by linarith) (by linarith)
  rw [hadL, hadR]
  refine ⟨rfl, rfl, ha3, hb3, hK.tight, hK.regular, hφ0, by linarith, by linarith,
    ⟨hφm.le, by linarith⟩, by linarith, hAφ, hBχ, hAa, hBb,
    fun t ht => hK.floor t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun t ht => h53 K hK.regular.isCap hK.regular.grounded hK.top t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun r t har hrt htb => h57 _ hH K hK r t (by linarith) hrt (by linarith)
      (by linarith [le_max_right (π / 2) (θ - 2 * φ)])
      (fun x hx => ⟨hZ.armF_nonneg ⟨by linarith [hx.1], by linarith [hx.2]⟩
          (by linarith [hx.1]),
        hZ.armG_nonneg ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith [hx.2])⟩),
    fun t ht => h54b K hK t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    hO hφ K hK φF χG hZ, EendI_eq_zero hZ hθ⟩

/-- Proposition 19.5.9 with Theorem 19.4.8 as printed (`thm1948_of`): `(K, B_K, D_K) ∈ L_θ` and
`A(K) ≤ Q^pen_{θ/2}(K, B_K, D_K)`, since `E_end(K) = 0` and (O) gives `|J| = 0`. -/
theorem prop1959_bound {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ ≤ θc) {K : Set ℝ²}
    (hK : IsStructuredMax θ K) :
    InTriplesI θ (phiG θ) (θ - phiG θ) K (Bcut θ (phiG θ) K) (DcutI (θ - phiG θ) K) ∧
      (areaI θ K).toReal ≤
        Qpen θ (phiG θ) (θ - phiG θ) (θ / 2) K (Bcut θ (phiG θ) K) (DcutI (θ - phiG θ) K) := by
  have hθπ : θ < π := θ_lt_pi_of_le_θc h2
  obtain ⟨φF, χG, hZ⟩ := hK.zeros
  obtain ⟨-, -, -, -, hT, hR, h0, h01, h02, hm, hab, hA1, hA2, hA3, hA4, hH1, hH2, hM, hV, hO,
    hE⟩ := prop1959_full h1 h2 hK hZ
  obtain ⟨hL, hb⟩ := thm1948_of h1 hθπ (lem1911 θ h1 h2) K _ _ _ hT hR h0 h01 h02 hm hab
    hA1 hA2 hA3 hA4 hH1 hH2 hM hV
  refine ⟨hL, ?_⟩
  have hφa := (adaptL_mem (θ := θ) (K := K) hm.1).1
  have hbχ := (adaptR_mem (θ := θ) (K := K) hm.2).2
  rw [hE, add_zero, setJI_eq_empty_of_O h1 hθπ hR (by linarith) hab (by linarith) hA3 hA4 hM hO,
    measureReal_empty, add_zero] at hb
  exact hb

end AngledSofa.Obtuse.PatternI.Ch19P1959
