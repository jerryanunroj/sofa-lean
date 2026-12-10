import SofaProof.Paper.Ch20_L2092
import SofaProof.Paper.Ch08_T813Cap
import SofaProof.Obtuse.PatternI.S1961

/-!
# Theorem 19.6.2 (Equality for a structured maximizer), as printed

"For `π/2 < θ ≤ θc`, every structured maximizer gives a maximizing triple for `Q_θ` at the
reference cuts. Its cap and niche are horizontal translates of `K*` and `N(K*)` by the same
vector. Thus `q_K − q_K*` is that vector, `F = F*` and `G = G*` throughout `[0, θ]`, and the
adapted cuts agree with the reference cuts."

Here `K* = capOf θ (Gobtuse θ)` (`Kstar θ`), the reference cuts are `φ = φ_G` (`phiG θ`) and
`χ = θ − φ_G` (Lemma 19.3.3), and the triple of a structured maximizer is
`(K, B_K, D_K) = (K, Bcut θ φ K, Dcut θ φ K)` (Proposition 19.5.9). "Maximizing triple" means
`(K, B_K, D_K) ∈ L_θ(φ, χ)` and `Q_θ(K, B_K, D_K) = G(θ) ≥ Q_θ` on all of `L_θ(φ, χ)`. The
adapted cuts of Section 19.4 at a split `m ∈ [φ, χ]` are
`φ' = sup{t ∈ [φ, m] : F < 0 on [φ, t)}` and `χ' = inf{t ∈ [m, χ] : G < 0 on (t, χ]}`
(`adaptedCutL`, `adaptedCutR`); we show `φ' = φ` and `χ' = χ` for every `m`, and, as in the
printed proof, that the zeros `φ_F`, `χ_G` of (K4) satisfy `φ_F ≤ φ` and `χ ≤ χ_G`, so the
cuts `max(φ, φ_F)`, `min(χ, χ_G)` of Proposition 19.5.9 are `φ`, `χ`.

The repository's `Thm1962` has the translation of the cap and the niche. The new parts follow
the printed proof: the equality `Q^pen_{θ/2} = G` gives `Q_θ = G` (Corollary 19.3.5); the
translation carries the inner corner and preserves the arms (`innerC_translate`,
`armF_translate`, `armG_translate`); and `F*(φ), G*(χ) ≥ 0` by Lemma 19.3.3(a).

## Main statements

* `theorem_19_6_2`: **Theorem 19.6.2**, all of it, unconditionally.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19T1962

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Translation invariance of the corner and the arms -/

theorem edge_translate (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²) (t : ℝ) :
    edge ((· + q) '' K) t = (· + q) '' edge K t := by
  ext p
  rw [mem_image_add_iff]
  simp only [edge, supportLine, line, mem_inter_iff, mem_ofPred_eq,
    supportFn_translate hK hne, inner_sub_left, mem_image_add_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

theorem edgeMin_translate (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²) (t : ℝ) :
    edgeMin ((· + q) '' K) t = edgeMin K t + ⟪q, v t⟫ := by
  unfold edgeMin
  rw [edge_translate hK hne, supportFn_translate (isCompact_edge hK t) (edge_nonempty hK hne t),
    u_add_pi_div_two_add_pi, inner_neg_right]
  ring

theorem edgeMax_translate (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²) (t : ℝ) :
    edgeMax ((· + q) '' K) t = edgeMax K t + ⟪q, v t⟫ := by
  unfold edgeMax
  rw [edge_translate hK hne, supportFn_translate (isCompact_edge hK t) (edge_nonempty hK hne t),
    u_add_pi_div_two]

theorem innerC_translate (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (q : ℝ²)
    (t : ℝ) : innerC θ ((· + q) '' K) t = innerC θ K t + q := by
  unfold innerC
  rw [Paper.t813cap_outerC_translate hK hne hs]
  abel

theorem armF_translate (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (q : ℝ²)
    (t : ℝ) : armF θ ((· + q) '' K) t = armF θ K t := by
  unfold armF
  rw [innerC_translate hK hne hs, edgeMin_translate hK hne, inner_add_left]
  ring

theorem armG_translate (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (q : ℝ²)
    (t : ℝ) : armG θ ((· + q) '' K) t = armG θ K t := by
  unfold armG
  rw [innerC_translate hK hne hs, edgeMax_translate hK hne, inner_add_left]
  ring

/-! ## Adapted cuts -/

/-- The left adapted cut of Section 19.4: `φ' = sup{t ∈ [φ, m] : F < 0 on [φ, t)}`. -/
def adaptedCutL (θ : ℝ) (K : Set ℝ²) (φ m : ℝ) : ℝ :=
  sSup {t | t ∈ Icc φ m ∧ ∀ x ∈ Ico φ t, armF θ K x < 0}

/-- The right adapted cut of Section 19.4: `χ' = inf{t ∈ [m, χ] : G < 0 on (t, χ]}`. -/
def adaptedCutR (θ : ℝ) (K : Set ℝ²) (χ m : ℝ) : ℝ :=
  sInf {t | t ∈ Icc m χ ∧ ∀ x ∈ Ioc t χ, armG θ K x < 0}

/-- `φ' = φ` if `F(φ) ≥ 0`. -/
theorem adaptedCutL_eq {φ m : ℝ} (hφm : φ ≤ m) (hF : 0 ≤ armF θ K φ) :
    adaptedCutL θ K φ m = φ := by
  have : {t | t ∈ Icc φ m ∧ ∀ x ∈ Ico φ t, armF θ K x < 0} = {φ} := by
    ext t
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨ht, hneg⟩
      by_contra hne
      have hlt : φ < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
      exact absurd (hneg φ ⟨le_rfl, hlt⟩) (not_lt.2 hF)
    · rintro rfl
      exact ⟨⟨le_rfl, hφm⟩, fun x hx => absurd hx.2 (not_lt.2 hx.1)⟩
  rw [adaptedCutL, this, csSup_singleton]

/-- `χ' = χ` if `G(χ) ≥ 0`. -/
theorem adaptedCutR_eq {χ m : ℝ} (hmχ : m ≤ χ) (hG : 0 ≤ armG θ K χ) :
    adaptedCutR θ K χ m = χ := by
  have : {t | t ∈ Icc m χ ∧ ∀ x ∈ Ioc t χ, armG θ K x < 0} = {χ} := by
    ext t
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨ht, hneg⟩
      by_contra hne
      have hlt : t < χ := lt_of_le_of_ne ht.2 hne
      exact absurd (hneg χ ⟨hlt, le_rfl⟩) (not_lt.2 hG)
    · rintro rfl
      exact ⟨⟨hmχ, le_rfl⟩, fun x hx => absurd hx.2 (not_le.2 hx.1)⟩
  rw [adaptedCutR, this, csInf_singleton]

/-! ## The reference cut, unconditionally -/

open AngledSofa.Obtuse.Ch21T in
/-- `RefCut θ φ_G` and Lemma 19.3.3(a) at `φ_G`, unconditionally, for `π/2 < θ ≤ θc`. -/
theorem refCut_phiG_closed (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    RefCut θ (phiG θ) ∧ (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armF θ (Kstar θ) t) ∧
      (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armG θ (Kstar θ) t) := by
  have hπ : θ < π := lt_of_le_of_lt hc (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  obtain ⟨ψ, h32, B, D, h33, h34⟩ := rest.refTriple Ch21.po' θ h0 hc
  exact ⟨refCut_phiG h0 hπ h32 (sec1959Inputs.prop1959 rest.phiGFacts θ h0 hc)
    ⟨B, D, h33, h34⟩, h33.armF_nonneg, h33.armG_nonneg⟩

/-! ## Theorem 19.6.2 -/

/-- **Theorem 19.6.2** (Equality for a structured maximizer), as printed, for
`π/2 < θ ≤ θc`, with the reference cuts `φ = φ_G`, `χ = θ − φ_G`. For a structured maximizer
`K`:

(i) `(K, B_K, D_K) ∈ L_θ(φ, χ)` is a maximizing triple: `Q_θ(K, B_K, D_K) = G(θ)` and
  `Q_θ ≤ G(θ)` on `L_θ(φ, χ)`;
(ii) for some `x`, `K = K* + (x, 0)` and `N(K) = N(K*) + (x, 0)`;
(iii) `q_K − q_{K*} = (x, 0)` at every time, `F = F*` and `G = G*` on `[0, θ]`, the adapted
  cuts at every split `m ∈ [φ, χ]` are `φ` and `χ`, and for the zeros `φ_F`, `χ_G` of (K4),
  `max(φ, φ_F) = φ` and `min(χ, χ_G) = χ`. -/
theorem theorem_19_6_2 (h0 : π / 2 < θ) (hc : θ ≤ θc) (hK : IsStructuredMax θ K) :
    (InTriplesI θ (phiG θ) (θ - phiG θ) K (Bcut θ (phiG θ) K) (Dcut θ (phiG θ) K) ∧
      QθI θ (phiG θ) (θ - phiG θ) K (Bcut θ (phiG θ) K) (Dcut θ (phiG θ) K) = Gval θ ∧
      ∀ K' B' D' : Set ℝ², InTriplesI θ (phiG θ) (θ - phiG θ) K' B' D' →
        QθI θ (phiG θ) (θ - phiG θ) K' B' D' ≤ Gval θ) ∧
    ∃ x : ℝ,
      K = (· + !₂[x, 0]) '' Kstar θ ∧
      nicheI θ K = (· + !₂[x, 0]) '' nicheI θ (Kstar θ) ∧
      (∀ t, innerC θ K t - innerC θ (Kstar θ) t = !₂[x, 0]) ∧
      (∀ t ∈ Icc 0 θ, armF θ K t = armF θ (Kstar θ) t ∧ armG θ K t = armG θ (Kstar θ) t) ∧
      (∀ m ∈ Icc (phiG θ) (θ - phiG θ),
        adaptedCutL θ K (phiG θ) m = phiG θ ∧ adaptedCutR θ K (θ - phiG θ) m = θ - phiG θ) ∧
      (∀ φF χG : ℝ, {t | t ∈ Icc 0 θ ∧ armF θ K t < 0} = Ico 0 φF →
        {t | t ∈ Icc 0 θ ∧ armG θ K t < 0} = Ioc χG θ →
        max (phiG θ) φF = phiG θ ∧ min (θ - phiG θ) χG = θ - phiG θ) := by
  have hπ : θ < π := lt_of_le_of_lt hc (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  obtain ⟨hRef, hF0, hG0⟩ := refCut_phiG_closed h0 hc
  have hRef' := hRef
  obtain ⟨hφ0, hφθ, h59, h35, h63⟩ := hRef'
  have F := Ch21T.rest.gobtuseFacts Ch21.po' θ h0 hc
  have hmu : muI θ = volume (Gobtuse θ) :=
    thm1961_of (fun θ' h0' hc' => ⟨phiG θ', (refCut_phiG_closed h0' hc').1⟩) θ h0 hc ⟨K, hK⟩
  have hGc : IsCompact (Gobtuse θ) := (gobtuseMem θ h0 hc).1
  have hGfin : volume (Gobtuse θ) ≠ ∞ := hGc.measure_lt_top.ne
  obtain ⟨hT, hA⟩ := h59 K hK
  have hm : θ / 2 ∈ Icc (phiG θ) (θ - phiG θ) := ⟨by linarith, by linarith⟩
  obtain ⟨-, hle, heq⟩ := h35 (θ / 2) hm K _ _ hT
  have hge : Gval θ ≤ Qpen θ (phiG θ) (θ - phiG θ) (θ / 2) K (Bcut θ (phiG θ) K)
      (Dcut θ (phiG θ) K) := by
    have h1 : volume (Gobtuse θ) ≤ ENNReal.ofReal
        (Qpen θ (phiG θ) (θ - phiG θ) (θ / 2) K (Bcut θ (phiG θ) K) (Dcut θ (phiG θ) K)) := by
      rw [← hmu, ← hK.area]; exact hA
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal'] at h2
    have h3 : Gval θ ≤ max (Qpen θ (phiG θ) (θ - phiG θ) (θ / 2) K (Bcut θ (phiG θ) K)
        (Dcut θ (phiG θ) K)) 0 := h2
    rcases le_total 0 (Qpen θ (phiG θ) (θ - phiG θ) (θ / 2) K (Bcut θ (phiG θ) K)
      (Dcut θ (phiG θ) K)) with hq | hq
    · rwa [max_eq_left hq] at h3
    · rw [max_eq_right hq] at h3
      have hGpos : 0 < Gval θ := by
        obtain ⟨VL, hVL, -⟩ := F.floor
        have hint : (interior (Gobtuse θ)).Nonempty := by
          by_contra hne
          rw [not_nonempty_iff_eq_empty] at hne
          have := F.regular
          rw [hne, closure_empty] at this
          rw [← this] at hVL
          exact hVL
        have h1 := isOpen_interior.measure_pos volume hint
        have h2 : 0 < volume (Gobtuse θ) := lt_of_lt_of_le h1 (measure_mono interior_subset)
        exact ENNReal.toReal_pos h2.ne' hGfin
      linarith
  have hQ := heq (le_antisymm hle hge)
  have hmax : ∀ K' B' D' : Set ℝ², InTriplesI θ (phiG θ) (θ - phiG θ) K' B' D' →
      QθI θ (phiG θ) (θ - phiG θ) K' B' D' ≤ Gval θ := fun K' B' D' hP' =>
    (h35 (θ / 2) hm K' B' D' hP').1.trans (h35 (θ / 2) hm K' B' D' hP').2.1
  obtain ⟨v, hv⟩ := h63 K _ _ hT hQ
  have hKx : K = (· + !₂[v, 0]) '' Kstar θ :=
    eq_translate_of_supports hK.regular.isCap F.isCap (supports_J_of hv)
  have hKc : IsCompact (Kstar θ) := F.isCap.isCompact
  have hKne : (Kstar θ).Nonempty := F.isCap.nonempty
  have hFeq : ∀ t, armF θ K t = armF θ (Kstar θ) t := fun t => by
    rw [hKx, armF_translate hKc hKne hs]
  have hGeq : ∀ t, armG θ K t = armG θ (Kstar θ) t := fun t => by
    rw [hKx, armG_translate hKc hKne hs]
  have hφ : 0 ≤ armF θ K (phiG θ) := by
    rw [hFeq]; exact hF0 _ ⟨le_rfl, by linarith⟩
  have hχ : 0 ≤ armG θ K (θ - phiG θ) := by
    rw [hGeq]; exact hG0 _ ⟨by linarith, le_rfl⟩
  refine ⟨⟨hT, hQ, hmax⟩, v, hKx, ?_, fun t => ?_, fun t _ => ⟨hFeq t, hGeq t⟩,
    fun m hm' => ⟨adaptedCutL_eq hm'.1 hφ, adaptedCutR_eq hm'.2 hχ⟩,
    fun φF χG hZF hZG => ⟨?_, ?_⟩⟩
  · rw [hKx, nicheI_translate hKc hKne]
  · rw [hKx, innerC_translate hKc hKne hs]
    abel
  · refine max_eq_left (not_lt.1 fun hlt => ?_)
    have hmem : phiG θ ∈ Ico 0 φF := ⟨hφ0.le, hlt⟩
    rw [← hZF] at hmem
    exact absurd hmem.2 (not_lt.2 hφ)
  · refine min_eq_left (not_lt.1 fun hlt => ?_)
    have hmem : θ - phiG θ ∈ Ioc χG θ := ⟨hlt, by linarith⟩
    rw [← hZG] at hmem
    exact absurd hmem.2 (not_lt.2 hχ)

end AngledSofa.Obtuse.PatternI.Ch19T1962
