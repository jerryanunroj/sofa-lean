import SofaProof.Paper.Ch19T1948Main
import SofaProof.Paper.Ch19T1948Tail
import SofaProof.Obtuse.PatternI.S1959Adm

/-!
# Theorem 19.4.8 (defect bound), as printed

* `Thm1948 θ`: **Theorem 19.4.8** as printed, under (A), (H), (M), (V) only, with the overlap
  term `|J|`, `J = Δ↑ ∩ R_{B'} ∩ R_{D'} ∩ N(K)` (`setJI`, in `Ch19T1948Point.lean`).
* `thm1948_of`: the proof, from Lemma 19.1.1 (`Lem1911`), as `thm1948O_of` for `Thm1948O`.
* `measurableSet_deltaUpI`, `measurableSet_setJI`: `Δ↑` and `J` are measurable.
* `volume_setJI_ne_top`: `|J| < ∞`.
* `setJI_eq_empty_of_O`: under the sufficient condition (O), `J = ∅` (the paragraph "Excluding
  upper overlap" of the proof of Theorem 19.4.8). Hence `volume_setJI_eq_zero_of_O`.
* `thm1948O_of_thm1948`: `Thm1948 θ` implies `Thm1948O θ` (the form with (O) used downstream);
  `thm1948O_of'` derives `Thm1948O` from Lemma 19.1.1 through the printed theorem.
* `deltaUpI_eq_sSup_of_cap`: `Δ↑` with the maximum of `q₂` written as `sSup`.
* `EendI_eq_zero_of_signs`: `E_end(K) = 0` if `G ≥ 0` on `[0, m]` and `F ≥ 0` on `[m, θ]`.

## The proof

The count of the proof of Theorem 19.4.8 is the count of `S1948Count.lean` with the term
`2·1_J`: in the upper part `Δ↑` of `D`, a point of both `R_{B'} ∩ N(K)` and `R_{D'} ∩ N(K)`
is counted twice by the tails, and lies in `J` (in the wall form `setJwI` of Lemma 19.4.3).
Integrating gives `T1948.areaI_le_of_hyp`, with `|J_w|` in place of `|J|`. Finally
`J_w ⊆ J` by Lemma 19.4.3 at the adapted cuts (`tailB'_sub_tailB`, `tailD'_sub_tailD`), which
uses admissibility at `(φ', χ')` from (A).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## The statement -/

/-- **Theorem 19.4.8** (defect bound), as printed. Let `K` be a tight regular cap,
`0 < φ < χ < θ` fixed cuts, `m ∈ [φ, χ]`, and `a = φ'`, `b = χ'` the adapted cuts, with
`a < b`. Assume
(A) `K` is admissible at `(φ, χ)` and at `(a, b)`;
(H) `q₂ ≥ 0` on `[φ, χ]` and `q₂ ≤ 1` on `[a, b]`;
(M) the two-time wall inequality of Lemma 19.4.6 on `[a, b]`;
(V) `A_{V_R}(t) ≥ 0` and `B_{V_L}(t) ≥ 0` for `t ∈ [a, b]`.
Let `J = Δ↑ ∩ R_{B'} ∩ R_{D'} ∩ N(K)`. Then `(K, B_K, D_K) ∈ L_θ(φ, χ)` and
`A(K) ≤ Q^pen_m(K, B_K, D_K) + E_end(K) + |J|`.

Here `A(K) = |K ∖ N(K)|` is finite (`K` is compact) and is written `(areaI θ K).toReal`;
`|J|` is `volume.real (setJI θ K a b)`, also finite (`volume_setJI_ne_top`). -/
def Thm1948 (θ : ℝ) : Prop :=
  ∀ (K : Set ℝ²) (φ χ m : ℝ), IsTight θ K → IsRegularCapI θ K →
    0 < φ → φ < χ → χ < θ → m ∈ Icc φ χ →
    adaptL θ K φ m < adaptR θ K χ m →
    AdmAl θ φ K → AdmBe θ χ K → AdmAl θ (adaptL θ K φ m) K → AdmBe θ (adaptR θ K χ m) K →
    (∀ t ∈ Icc φ χ, 0 ≤ cornerH θ K t) →
    (∀ t ∈ Icc (adaptL θ K φ m) (adaptR θ K χ m), cornerH θ K t ≤ 1) →
    TwoTimeM θ K (adaptL θ K φ m) (adaptR θ K χ m) →
    CondVI θ K (adaptL θ K φ m) (adaptR θ K χ m) →
    InTriplesI θ φ χ K (Bcut θ φ K) (DcutI χ K) ∧
      (areaI θ K).toReal ≤ Qpen θ φ χ m K (Bcut θ φ K) (DcutI χ K) + EendI θ K m +
        volume.real (setJI θ K (adaptL θ K φ m) (adaptR θ K χ m))

/-! ## Finiteness and measurability -/

theorem areaI_ne_top (hK : IsCapI θ K) : areaI θ K ≠ ⊤ :=
  ((measure_mono sdiff_subset).trans_lt hK.isCompact.measure_lt_top).ne

/-- `J ⊆ K`, given the feet `X_α(a), X_β(b) ∈ K` (through `R_{B'} ⊆ K`). -/
theorem setJI_subset (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) {a b : ℝ} (ha : 0 < a)
    (haθ : a < θ) (hadm : AdmAl θ a K) : setJI θ K a b ⊆ K := fun _ hz =>
  (tailB_sub hθ1 hθπ hK ha haθ hadm hz.1.1.2).1

theorem volume_setJI_ne_top (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) {a b : ℝ}
    (ha : 0 < a) (haθ : a < θ) (hadm : AdmAl θ a K) : volume (setJI θ K a b) ≠ ⊤ :=
  ((measure_mono (setJI_subset hθ1 hθπ hK ha haθ hadm)).trans_lt
    hK.isCompact.measure_lt_top).ne

theorem measurableSet_deltaUpI (θ : ℝ) (K : Set ℝ²) (a b : ℝ) :
    MeasurableSet (deltaUpI θ K a b) := by
  have hS : MeasurableSet {y : ℝ | ∀ t ∈ Icc a b, cornerH θ K t < y} := by
    refine Set.OrdConnected.measurableSet ⟨fun x hx y _ w hw t ht => ?_⟩
    exact lt_of_lt_of_le (hx t ht) hw.1
  have e : deltaUpI θ K a b =
      halfA θ K a ∩ halfB θ K b ∩ (fun z : ℝ² => z 1) ⁻¹' {y | ∀ t ∈ Icc a b, cornerH θ K t < y} := by
    ext z; simp only [deltaUpI, halfA, halfB, mem_inter_iff, mem_ofPred_eq, mem_preimage, and_assoc]
  rw [e]
  exact ((measurableSet_halfA θ K a).inter (measurableSet_halfB θ K b)).inter (measurable_p1 hS)

theorem isCompact_convexHull_insert' {S : Set ℝ²} (hS : IsCompact S) (hc : Convex ℝ S) (x : ℝ²) :
    IsCompact (convexHull ℝ (insert x S)) := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, insert_empty_eq]; exact (Set.finite_singleton x).isCompact_convexHull ℝ
  · exact isCompact_convexHull_insert hS hc h x

theorem measurableSet_tailB (hK : IsCapI θ K) (a : ℝ) : MeasurableSet (tailB θ a K) :=
  (isCompact_convexHull_insert' (isCompact_Bcut_of hK.isCompact) (convex_Bcut_of hK.convex)
    _).isClosed.measurableSet.diff (isCompact_Bcut_of hK.isCompact).isClosed.measurableSet

theorem measurableSet_tailD (hK : IsCapI θ K) (b : ℝ) : MeasurableSet (tailD θ b K) :=
  (isCompact_convexHull_insert' (isCompact_DcutI_of hK.isCompact) (convex_DcutI_of hK.convex)
    _).isClosed.measurableSet.diff (isCompact_DcutI_of hK.isCompact).isClosed.measurableSet

/-- The overlap set `J` of Theorem 19.4.8 is measurable. -/
theorem measurableSet_setJI (hK : IsCapI θ K) (a b : ℝ) : MeasurableSet (setJI θ K a b) :=
  (((measurableSet_deltaUpI θ K a b).inter (measurableSet_tailB hK a)).inter
    (measurableSet_tailD hK b)).inter (isOpen_nicheI θ K).measurableSet

/-! ## Remarks after the statement -/

/-- For a cap, `Δ↑` is `D ∩ {z₂ > max_{[a, b]} q₂}` with the maximum written as `sSup`. -/
theorem deltaUpI_eq_sSup_of_cap (hK : IsCapI θ K) {a b : ℝ} (hab : a ≤ b) :
    deltaUpI θ K a b = {z | 0 < wallAz θ K z a ∧ 0 < wallBz θ K z b ∧
      sSup (cornerH θ K '' Icc a b) < z 1} :=
  deltaUpI_eq_sSup hab
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_innerC_of hK)).continuousOn)

/-- The end error vanishes if `G ≥ 0` on `[0, m]` and `F ≥ 0` on `[m, θ]` (the last sentence
of Theorem 19.4.8: under (O) the bound then reduces to `A(K) ≤ Q^pen_m(K, B_K, D_K)`). -/
theorem EendI_eq_zero_of_signs {m : ℝ} (hm0 : 0 ≤ m) (hmθ : m ≤ θ)
    (hG : ∀ t ∈ Icc 0 m, 0 ≤ armG θ K t) (hF : ∀ t ∈ Icc m θ, 0 ≤ armF θ K t) :
    EendI θ K m = 0 := by
  have h1 : (∫ t in (0 : ℝ)..m, max (-armG θ K t) 0 ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    rw [uIcc_of_le hm0] at ht
    simp [max_eq_right (neg_nonpos.2 (hG t ht))]
  have h2 : (∫ t in m..θ, max (-armF θ K t) 0 ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    rw [uIcc_of_le hmθ] at ht
    simp [max_eq_right (neg_nonpos.2 (hF t ht))]
  unfold EendI; rw [h1, h2]; ring

/-! ## The proof -/

/-- The wall form of `J` lies in `J`, by Lemma 19.4.3 at the adapted cuts. -/
theorem setJwI_subset_setJI (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < θ) (hA : AdmAl θ a K) (hB : AdmBe θ b K) :
    setJwI θ K a b ⊆ setJI θ K a b := by
  rintro z ⟨⟨hup, hzB, hN⟩, hzD, -⟩
  exact ⟨⟨⟨hup, tailB'_sub_tailB hθ1 hθπ hK ha (by linarith) hA hzB⟩,
    tailD'_sub_tailD hθ1 hθπ hK (by linarith) hb hB hzD⟩, hN⟩

/-- **Theorem 19.4.8** (defect bound), as printed, from Lemma 19.1.1. -/
theorem thm1948_of (hθ1 : π / 2 < θ) (hθπ : θ < π) (h1911 : Lem1911 θ) : Thm1948 θ := by
  intro K φ χ m hT hK hφ hφχ hχ hm hab hAφ hBχ hAa hBb hfloor htop hM hV
  have hφa := (adaptL_mem (θ := θ) (K := K) hm.1).1
  have hbχ := (adaptR_mem (θ := θ) (K := K) hm.2).2
  have H : T1948.Hyp1948 θ K φ χ (adaptL θ K φ m) (adaptR θ K χ m) :=
    { hθ1 := hθ1
      hθπ := hθπ
      tight := hT
      reg := hK
      h11 := h1911
      hφ := hφ
      hφa := hφa
      hab := hab
      hbχ := hbχ
      hχ := hχ
      admA := hAφ
      admB := hBχ
      floor := hfloor
      top := htop
      M := hM
      V := hV
      Fneg := fun t ht => armF_neg_of_lt_adaptL hm.1 ht
      Gneg := fun t ht => armG_neg_of_adaptR_lt hm.2 ht }
  refine ⟨inTriplesI_of_adm hθ1 hθπ hK.isCap hK.grounded (by linarith) (by linarith) hAφ hBχ, ?_⟩
  have ha : 0 < adaptL θ K φ m := by linarith
  have hb : adaptR θ K χ m < θ := by linarith
  have hle := T1948.areaI_le_of_hyp H hm
  have hJ : volume.real (setJwI θ K (adaptL θ K φ m) (adaptR θ K χ m)) ≤
      volume.real (setJI θ K (adaptL θ K φ m) (adaptR θ K χ m)) :=
    measureReal_mono (setJwI_subset_setJI hθ1 hθπ hK.isCap ha hab hb hAa hBb)
      (volume_setJI_ne_top hθ1 hθπ hK.isCap ha (by linarith) hAa)
  linarith

/-! ## Under (O), `J = ∅` -/

/-- **Excluding upper overlap** (proof of Theorem 19.4.8): under the sufficient condition (O),
`J = ∅`. For `z ∈ Δ↑`, (M) gives `A_z, B_z > 0` on `[a, b]`; if `z₂ ≥ 1 − cos a`, then
`B_z > 0` on `(0, a]` and `z ∉ R_{D'}`; if `z₂ ≥ 1 − cos(θ − b)`, then `A_z > 0` on `[b, θ)` and
`z ∉ R_{B'}`. -/
theorem setJI_eq_empty_of_O (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < θ) (hA : AdmAl θ a K) (hB : AdmBe θ b K)
    (hM : TwoTimeM θ K a b) (hO : CondOI θ K a b) : setJI θ K a b = ∅ := by
  ext z
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨⟨hAa, hBb, hup⟩, hzB⟩, hzD⟩, -⟩
  obtain ⟨-, -, -, t1, ht1, hAt1⟩ := tailB_sub hθ1 hθπ hK.isCap ha (by linarith) hA hzB
  obtain ⟨-, -, -, t2, ht2, hBt2⟩ := tailD_sub hθ1 hθπ hK.isCap (by linarith) hb hB hzD
  have hθ0 : 0 < θ := by linarith [pi_pos]
  rcases D_split hθ0 hθπ ha hab.le hb hM hAa hBb with ⟨hκ, -⟩ | ⟨-, hlow⟩
  · have hκ' : θ - a + b < π :=
      lt_pi_of_sin_pos (by linarith) (by linarith [pi_pos]) hκ
    have hpos := fun t ht => upper_pos hθ0 hM hκ' hAa hBb (t := t) ht
    rcases hO with hO | ⟨t0, ht0, hq⟩
    · linarith
    have hz := lt_of_le_of_lt hq (hup t0 ht0)
    rcases min_choice a (θ - b) with hm | hm
    · rw [hm] at hz
      by_cases hta : t2 ≤ a
      · have := wallBz_pos_of_high hθ1 hθπ hK (by linarith)
          (hpos a ⟨le_rfl, hab.le⟩).2 hz ⟨ht2.1, hta⟩
        linarith
      · push Not at hta
        have := (hpos t2 ⟨hta.le, ht2.2.le⟩).2
        linarith
    · rw [hm] at hz
      by_cases htb : t1 ≤ b
      · have := (hpos t1 ⟨ht1.1.le, htb⟩).1
        linarith
      · push Not at htb
        have := wallAz_pos_of_high hθ1 hθπ hK (by linarith)
          (hpos b ⟨hab.le, le_rfl⟩).1 hz ⟨htb.le, ht1.2⟩
        linarith
  · have h1 := hlow a ⟨le_rfl, hab.le⟩
    have h2 := hup a ⟨le_rfl, hab.le⟩
    linarith

/-- Under (O), `|J| = 0`. -/
theorem volume_setJI_eq_zero_of_O (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < θ) (hA : AdmAl θ a K) (hB : AdmBe θ b K)
    (hM : TwoTimeM θ K a b) (hO : CondOI θ K a b) : volume (setJI θ K a b) = 0 := by
  rw [setJI_eq_empty_of_O hθ1 hθπ hK ha hab hb hA hB hM hO, measure_empty]

/-- **Theorem 19.4.8 under (O)**: the printed theorem gives the form `Thm1948O` (with (O),
`|J| = 0`), which is the form used in Section 19.5. -/
theorem thm1948O_of_thm1948 (hθ1 : π / 2 < θ) (hθπ : θ < π) (h : Thm1948 θ) : Thm1948O θ := by
  intro K φ χ m hT hK hφ hφχ hχ hm hab hAφ hBχ hAa hBb hfloor htop hM hV hO
  obtain ⟨-, hle⟩ := h K φ χ m hT hK hφ hφχ hχ hm hab hAφ hBχ hAa hBb hfloor htop hM hV
  have hφa := (adaptL_mem (θ := θ) (K := K) hm.1).1
  have hbχ := (adaptR_mem (θ := θ) (K := K) hm.2).2
  rw [setJI_eq_empty_of_O hθ1 hθπ hK (by linarith) hab (by linarith) hAa hBb hM hO,
    measureReal_empty, add_zero] at hle
  rw [← ENNReal.ofReal_toReal (areaI_ne_top hK.isCap)]
  exact ENNReal.ofReal_le_ofReal hle

/-- `Thm1948O` again, now as a corollary of the printed Theorem 19.4.8. -/
theorem thm1948O_of' (hθ1 : π / 2 < θ) (hθπ : θ < π) (h1911 : Lem1911 θ) : Thm1948O θ :=
  thm1948O_of_thm1948 hθ1 hθπ (thm1948_of hθ1 hθπ h1911)

end AngledSofa.Obtuse.PatternI

