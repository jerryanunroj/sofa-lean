import SofaProof.Obtuse.PatternI.Ch20Lem2012b

/-!
# Lemma 20.1.2 (Bounded maximizers), as printed

Let `Θ ⊂ [0, θ]` with `θ/2 ∈ Θ`; `dθ = 2 cot(θ/4)` and `τ⁻¹ = cot(θ/2) < 1`.

* (a) If `S ∈ S(Θ)` has an interval as its projection to the first axis, then this interval has
  length at most `dθ`. Every nonempty `S ∈ S(Θ)` has an image `Φ(S) ∈ S(Θ)` under the map of
  Lemma 20.1.1(b) with `|Φ(S)| = |S|` and `Φ(S) ⊂ [0, dθ] × [0, 1]`.
* (b) `µ*(Θ)` is attained by a set `S ∈ S(Θ)` with `S ⊂ [0, dθ] × [0, 1]` and `max_S z₂ = 1`,
  whose projection is an interval.
* (c) For `S` as in (b) let `K = P ∩ ⋂_{t∈Θ} (H_S(α(t)) ∩ H_S(β(t)))`. Then `K` is compact and
  convex, `h_K(π/2) = 1`, `h_K = h_S` on `α(Θ) ∪ β(Θ)`, `K ⊂ [−τ⁻¹, dθ + τ⁻¹] × [0, 1]`, and
  `S ⊂ K ∖ ⋃_{t∈Θ} W_K(t)`.

Conventions: `S(Θ)` is `relaxed θ Θ` (Definition 3.1.2), `µ*(Θ) = sup{|S| : S ∈ S(Θ)}` is
`muStar θ Θ` below, `Φ` is `hcontr (phiS S)` (Lemma 20.1.1(b)), the box `[0, dθ] × [0, 1]` is
`boxθ θ`, `H_S(ψ) = {z : z · u_ψ ≤ h_S(ψ)}` is `hpLe ψ (supportFn S ψ)`, `P` is `Hstrip`, and
`W_K(t)` is `wedgeS θ K t`. The angle range is that of Chapter 20, `π/2 < θ < π` (the chapter
uses `θ ≤ θc`; `τ⁻¹ < 1` needs `θ > π/2`). The hypothesis `Θ ⊂ [0, θ]` is not used by the
proofs, so the statements below omit it (they are stronger). In (c), of "S as in (b)" the proof
uses only `S ∈ S(Θ)`, `S ⊂ [0, dθ] × [0, 1]` and `max_S z₂ = 1`; these are the hypotheses.

The existing `lem2012a`, `normalize_box`, `lem2012b_of_lt` (`Ch20Lem2012a.lean`,
`Ch20Lem2012b.lean`) are the case `Θ = [0, θ]`; the proofs below are the same printed arguments
for a general `Θ` (they use the hallway at the midpoint `θ/2 ∈ Θ`), together with the Hausdorff
limit tools of `Ch20Lem2012b.lean` (`wb_limit`, `volume_le_of_tendsto`).

## Main results

* `AngledSofa.Obtuse.PatternI.Ch20L2012.lem2012a`: **Lemma 20.1.2(a)**.
* `AngledSofa.Obtuse.PatternI.Ch20L2012.lem2012b`: **Lemma 20.1.2(b)**.
* `AngledSofa.Obtuse.PatternI.Ch20L2012.lem2012c`: **Lemma 20.1.2(c)**.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch20L2012

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
  Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

/-- `µ*(Θ) = sup{|S| : S ∈ S(Θ)}` (Chapter 20, before Lemma 20.1.1). -/
def muStar (θ : ℝ) (Θ : Set ℝ) : ℝ≥0∞ := ⨆ S ∈ relaxed θ Θ, volume S

/-- The set `K = P ∩ ⋂_{t∈Θ} (H_S(α(t)) ∩ H_S(β(t)))` of Lemma 20.1.2(c). -/
def capOfSet (θ : ℝ) (Θ : Set ℝ) (S : Set ℝ²) : Set ℝ² :=
  Hstrip ∩ ⋂ t ∈ Θ, (hpLe (al θ t) (supportFn S (al θ t)) ∩ hpLe (be t) (supportFn S (be t)))

theorem empty_mem_relaxed (θ : ℝ) (Θ : Set ℝ) : (∅ : Set ℝ²) ∈ relaxed θ Θ :=
  ⟨isCompact_empty, empty_subset _, fun _ _ => ⟨0, empty_subset _⟩⟩

theorem singleton_zero_mem_relaxed {θ : ℝ} (hs : sin θ ≠ 0) (Θ : Set ℝ) :
    ({0} : Set ℝ²) ∈ relaxed θ Θ := by
  refine ⟨isCompact_singleton, ?_, fun t _ => ?_⟩
  · intro z hz
    rw [mem_singleton_iff.1 hz]
    simp [Hstrip]
  · refine (exists_subset_hallAt_iff_wb hs isCompact_singleton (singleton_nonempty _)).2
      fun p hp => Or.inl fun r hr => ?_
    rw [mem_singleton_iff.1 hp, mem_singleton_iff.1 hr, sub_self, inner_zero_left]
    exact zero_le_one

theorem translate_mem_relaxed {θ : ℝ} {Θ : Set ℝ} {S : Set ℝ²} (hS : S ∈ relaxed θ Θ) (v : ℝ²)
    (hv : (· + v) '' S ⊆ Hstrip) : (· + v) '' S ∈ relaxed θ Θ := by
  obtain ⟨hc, -, hfit⟩ := hS
  refine ⟨hc.image (continuous_add_const v), hv, fun t ht => ?_⟩
  obtain ⟨y, hy⟩ := hfit t ht
  exact ⟨y + v, translate_mem_hallAt hy v⟩

/-! ## Lemma 20.1.2(a) -/

/-- **Lemma 20.1.2(a)**, first sentence: if `S ∈ S(Θ)` (with `θ/2 ∈ Θ`) projects onto an
interval `[a, b]`, then `b − a ≤ dθ`. -/
theorem lem2012a_span {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) {Θ : Set ℝ} (hmid : θ / 2 ∈ Θ)
    {S : Set ℝ²} (hS : S ∈ relaxed θ Θ) {a b : ℝ} (hab : projX S = Icc a b) : b - a ≤ dθ θ := by
  have h0 : 0 < θ := by linarith [pi_pos]
  have hσ : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hκ : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hL : 0 ≤ (1 + cos (θ / 2)) / sin (θ / 2) := by positivity
  rw [dθ_eq h0 hθ2]
  rcases lt_or_ge b a with hba | hab'
  · linarith
  obtain ⟨y, hy⟩ := hS.2.2 (θ / 2) hmid
  set A := ⟪y, u (al θ (θ / 2))⟫
  set B := ⟪y, u (be (θ / 2))⟫
  set I₁ := Icc ((A - 1 - cos (θ / 2)) / sin (θ / 2)) (A / sin (θ / 2))
  set I₂ := Icc (-B / sin (θ / 2)) ((cos (θ / 2) + 1 - B) / sin (θ / 2))
  have hsub : Icc a b ⊆ I₁ ∪ I₂ := by
    rw [← hab]
    rintro _ ⟨z, hzS, rfl⟩
    exact mem_arm_intervals hσ hκ (hy hzS) (hS.2.1 hzS)
  have hI₁ : volume I₁ = ENNReal.ofReal ((1 + cos (θ / 2)) / sin (θ / 2)) := by
    rw [Real.volume_Icc]; congr 1; field_simp; ring
  have hI₂ : volume I₂ = ENNReal.ofReal ((1 + cos (θ / 2)) / sin (θ / 2)) := by
    rw [Real.volume_Icc]; congr 1; field_simp; ring
  have hvol : ENNReal.ofReal (b - a) ≤
      ENNReal.ofReal (2 * ((1 + cos (θ / 2)) / sin (θ / 2))) := by
    calc ENNReal.ofReal (b - a) = volume (Icc a b) := (Real.volume_Icc).symm
      _ ≤ volume (I₁ ∪ I₂) := measure_mono hsub
      _ ≤ volume I₁ + volume I₂ := measure_union_le _ _
      _ = ENNReal.ofReal (2 * ((1 + cos (θ / 2)) / sin (θ / 2))) := by
        rw [hI₁, hI₂, ← ENNReal.ofReal_add hL hL]; ring_nf
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hvol


theorem dθ_nonneg {θ : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) : 0 ≤ dθ θ := by
  rw [dθ_eq (by linarith [pi_pos]) hπ]
  have : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  positivity

/-- **Lemma 20.1.2(a)**, second sentence: every nonempty `S ∈ S(Θ)` has an image
`Φ(S) ∈ S(Θ)` under the map `Φ` of Lemma 20.1.1(b) with `|Φ(S)| = |S|` and
`Φ(S) ⊂ [0, dθ] × [0, 1]`. Its projection is `[0, |π(S)|]`. -/
theorem lem2012a_image {θ : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) {Θ : Set ℝ} (hmid : θ / 2 ∈ Θ)
    {S : Set ℝ²} (hS : S ∈ relaxed θ Θ) (hne : S.Nonempty) :
    hcontr (phiS S) '' S ∈ relaxed θ Θ ∧ volume (hcontr (phiS S) '' S) = volume S ∧
      hcontr (phiS S) '' S ⊆ boxθ θ ∧
      projX (hcontr (phiS S) '' S) = Icc 0 (volume (projX S)).toReal := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  set T := hcontr (phiS S) '' S
  have hT : T ∈ relaxed θ Θ :=
    hcontr_mem_relaxed hs (phiS_monotone hS.1) (phiS_lipschitz hS.1) hS
  obtain ⟨hv, hp⟩ := lem2011b S hS.1 hne hS.2.1
  have hL := lem2012a_span h0 hπ hmid hT hp
  refine ⟨hT, hv, fun z hz => ?_, hp⟩
  have hz0 : z 0 ∈ projX T := ⟨z, hz, rfl⟩
  rw [hp] at hz0
  obtain ⟨h1, h2⟩ := hT.2.1 hz
  exact ⟨hz0.1, by linarith [hz0.2], h1, h2⟩

/-- **Lemma 20.1.2(a)**. Let `π/2 < θ < π` and `θ/2 ∈ Θ`. If `S ∈ S(Θ)` has an interval
`[a, b]` as its projection to the first axis, then `b − a ≤ dθ`. Every nonempty `S ∈ S(Θ)` has
an image `Φ(S) ∈ S(Θ)` under the map of Lemma 20.1.1(b) with `|Φ(S)| = |S|` and
`Φ(S) ⊂ [0, dθ] × [0, 1]`. -/
theorem lem2012a {θ : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) {Θ : Set ℝ} (hmid : θ / 2 ∈ Θ) :
    (∀ S ∈ relaxed θ Θ, ∀ a b : ℝ, projX S = Icc a b → b - a ≤ dθ θ) ∧
    (∀ S ∈ relaxed θ Θ, S.Nonempty →
      hcontr (phiS S) '' S ∈ relaxed θ Θ ∧ volume (hcontr (phiS S) '' S) = volume S ∧
        hcontr (phiS S) '' S ⊆ boxθ θ) :=
  ⟨fun _ hS _ _ hab => lem2012a_span h0 hπ hmid hS hab,
    fun _ hS hne => let h := lem2012a_image h0 hπ hmid hS hne; ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- Every `S ∈ S(Θ)` has a nonempty image in `S(Θ)` of the same area inside the box (for empty
`S` take `{0}`); used for the maximizing sequence of (b). -/
theorem normalize_box_rel {θ : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) {Θ : Set ℝ} (hmid : θ / 2 ∈ Θ)
    {S : Set ℝ²} (hS : S ∈ relaxed θ Θ) :
    ∃ T ∈ relaxed θ Θ, T.Nonempty ∧ volume T = volume S ∧ T ⊆ boxθ θ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨{0}, singleton_zero_mem_relaxed hs Θ, singleton_nonempty _, by simp, ?_⟩
    intro z hz
    rw [mem_singleton_iff.1 hz]
    simp [boxθ, dθ_nonneg h0 hπ]
  · obtain ⟨h1, h2, h3, -⟩ := lem2012a_image h0 hπ hmid hS hne
    exact ⟨_, h1, hne.image _, h2, h3⟩

/-! ## Lemma 20.1.2(b) -/

/-- `µ*(Θ)` is attained (the compactness argument of the proof of Lemma 20.1.2(b)). -/
theorem muStar_attained {θ : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) {Θ : Set ℝ} (hmid : θ / 2 ∈ Θ) :
    ∃ S ∈ relaxed θ Θ, S.Nonempty ∧ volume S = muStar θ Θ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  set A := (fun S : Set ℝ² => volume S) '' relaxed θ Θ
  have hmu : muStar θ Θ = sSup A := by rw [muStar, sSup_image]
  have hAne : A.Nonempty := ⟨_, ∅, empty_mem_relaxed θ Θ, rfl⟩
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sSup hAne (OrderTop.bddAbove A)
  choose S hS hSv using huA
  choose T hT hTne hTv hTbox using fun n => normalize_box_rel h0 hπ hmid (hS n)
  let X : ℕ → TopologicalSpace.NonemptyCompacts ℝ² := fun n => ⟨⟨T n, (hT n).1⟩, hTne n⟩
  obtain ⟨L, hLA, φ, hφ, hlim⟩ :=
    (TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_boxθ θ)).tendsto_subseq
      (x := X) (fun n => hTbox n)
  have hlim' : Tendsto (fun n => hausdorffDist (T (φ n)) (L : Set ℝ²)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hlim
  have hLI : (L : Set ℝ²) ∈ relaxed θ Θ := by
    refine ⟨L.isCompact, (show (L : Set ℝ²) ⊆ boxθ θ from hLA).trans (boxθ_subset_Hstrip θ),
      fun t ht => ?_⟩
    rw [exists_subset_hallAt_iff_wb hs L.isCompact L.nonempty]
    exact wb_limit (fun n => (hT (φ n)).1) (fun n => hTne (φ n)) L.isCompact hlim'
      (fun n => (exists_subset_hallAt_iff_wb hs (hT (φ n)).1 (hTne (φ n))).1 ((hT (φ n)).2.2 t ht))
  refine ⟨L, hLI, L.nonempty, le_antisymm ?_ ?_⟩
  · exact le_iSup₂ (f := fun S (_ : S ∈ relaxed θ Θ) => volume S) (L : Set ℝ²) hLI
  · have hv : Tendsto (fun n => volume (T (φ n))) atTop (𝓝 (muStar θ Θ)) := by
      rw [hmu]
      simp_rw [hTv, hSv]
      exact hu.comp hφ.tendsto_atTop
    exact volume_le_of_tendsto L.isCompact L.nonempty (fun n => (hT (φ n)).1)
      (fun n => hTne (φ n)) hlim' hv


/-- **Lemma 20.1.2(b)**. Let `π/2 < θ < π` and `θ/2 ∈ Θ`. Then `µ*(Θ)` is attained by a set
`S ∈ S(Θ)` with `S ⊂ [0, dθ] × [0, 1]` and `max_S z₂ = 1`, whose projection is an interval. -/
theorem lem2012b {θ : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) {Θ : Set ℝ} (hmid : θ / 2 ∈ Θ) :
    ∃ S ∈ relaxed θ Θ, volume S = muStar θ Θ ∧ S ⊆ boxθ θ ∧
      IsGreatest ((fun z : ℝ² => z 1) '' S) 1 ∧ ∃ a b : ℝ, projX S = Icc a b := by
  obtain ⟨L, hL, hLne, hLv⟩ := muStar_attained h0 hπ hmid
  obtain ⟨hT, hTv, hTbox, hTp⟩ := lem2012a_image h0 hπ hmid hL hLne
  set T := hcontr (phiS L) '' L with hTdef
  have hTne : T.Nonempty := hLne.image _
  have hTc : IsCompact T := hT.1
  obtain ⟨p, hp, hpmax⟩ := hTc.exists_isMaxOn hTne
    ((by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn)
  have hp01 := hT.2.1 hp
  simp only [Hstrip, mem_ofPred_eq] at hp01
  set v : ℝ² := !₂[0, 1 - p 1] with hv
  set S := (· + v) '' T with hS
  have hshift : ∀ z : ℝ², (z + v) 0 = z 0 ∧ (z + v) 1 = z 1 + (1 - p 1) := fun z => by
    simp [hv]
  have hSP : S ⊆ Hstrip := by
    rintro _ ⟨z, hz, rfl⟩
    have hz01 := hT.2.1 hz
    have hzp : z 1 ≤ p 1 := hpmax hz
    simp only [Hstrip, mem_ofPred_eq] at hz01 ⊢
    rw [(hshift z).2]
    constructor <;> linarith
  refine ⟨S, translate_mem_relaxed hT v hSP, ?_, ?_, ⟨⟨p + v, ⟨p, hp, rfl⟩, ?_⟩, ?_⟩,
    ⟨0, (volume (projX L)).toReal, ?_⟩⟩
  · rw [hS, volume_translate, hTv, hLv]
  · rintro _ ⟨z, hz, rfl⟩
    have hzb := hTbox hz
    have hz2 := hSP ⟨z, hz, rfl⟩
    simp only [Hstrip, mem_ofPred_eq] at hz2
    obtain ⟨h1, h2, -, -⟩ := hzb
    exact ⟨by rw [(hshift z).1]; exact h1, by rw [(hshift z).1]; exact h2, hz2.1, hz2.2⟩
  · show (p + v) 1 = 1
    rw [(hshift p).2]; ring
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hSP ⟨z, hz, rfl⟩).2
  · rw [hS, hv, projX_translate, hTp]

/-! ## Lemma 20.1.2(c) -/

/-- **Lemma 20.1.2(c)**. Let `π/2 < θ < π`, `θ/2 ∈ Θ`, and let `S ∈ S(Θ)` with
`S ⊂ [0, dθ] × [0, 1]` and `max_S z₂ = 1` (as in (b)). Let
`K = P ∩ ⋂_{t∈Θ} (H_S(α(t)) ∩ H_S(β(t)))`. Then `K` is compact and convex, `h_K(π/2) = 1`,
`h_K = h_S` on `α(Θ) ∪ β(Θ)`, `K ⊂ [−τ⁻¹, dθ + τ⁻¹] × [0, 1]` with `τ⁻¹ = cot(θ/2)`, and
`S ⊂ K ∖ ⋃_{t∈Θ} W_K(t)`. -/
theorem lem2012c {θ : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) {Θ : Set ℝ} (hmid : θ / 2 ∈ Θ)
    {S : Set ℝ²} (hS : S ∈ relaxed θ Θ) (hbox : S ⊆ boxθ θ)
    (htop : IsGreatest ((fun z : ℝ² => z 1) '' S) 1) :
    IsCompact (capOfSet θ Θ S) ∧ Convex ℝ (capOfSet θ Θ S) ∧
      supportFn (capOfSet θ Θ S) (π / 2) = 1 ∧
      (∀ t ∈ Θ, supportFn (capOfSet θ Θ S) (al θ t) = supportFn S (al θ t) ∧
        supportFn (capOfSet θ Θ S) (be t) = supportFn S (be t)) ∧
      capOfSet θ Θ S ⊆ {z : ℝ² | -cot (θ / 2) ≤ z 0 ∧ z 0 ≤ dθ θ + cot (θ / 2) ∧
        0 ≤ z 1 ∧ z 1 ≤ 1} ∧
      S ⊆ capOfSet θ Θ S \ ⋃ t ∈ Θ, wedgeS θ (capOfSet θ Θ S) t := by
  set K := capOfSet θ Θ S with hK
  have hSc : IsCompact S := hS.1
  obtain ⟨⟨ztop, hztop, hztop1⟩, -⟩ := htop
  have hne : S.Nonempty := ⟨ztop, hztop⟩
  have hσ : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hκ : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  -- `S ⊆ K`
  have hSK : S ⊆ K := by
    intro z hz
    refine ⟨hS.2.1 hz, ?_⟩
    simp only [mem_iInter₂]
    exact fun t _ => ⟨le_supportFn hSc hz _, le_supportFn hSc hz _⟩
  have hKne : K.Nonempty := hne.mono hSK
  have hmemK : ∀ z ∈ K, ∀ t ∈ Θ, ⟪z, u (al θ t)⟫ ≤ supportFn S (al θ t) ∧
      ⟪z, u (be t)⟫ ≤ supportFn S (be t) := by
    intro z hz t ht
    have := hz.2
    simp only [mem_iInter₂] at this
    exact this t ht
  have hα : ∀ z : ℝ², ⟪z, u (al θ (θ / 2))⟫ = z 0 * sin (θ / 2) + z 1 * cos (θ / 2) := by
    intro z; rw [u_al_eq_nv, inner_nv, show θ - θ / 2 = θ / 2 by ring]
  have hβ : ∀ z : ℝ², ⟪z, u (be (θ / 2))⟫ = -(z 0 * sin (θ / 2)) + z 1 * cos (θ / 2) := by
    intro z; rw [u_be_eq_nv, inner_nv, sin_neg, cos_neg]; ring
  -- the box bound
  have hbd : K ⊆ {z : ℝ² | -cot (θ / 2) ≤ z 0 ∧ z 0 ≤ dθ θ + cot (θ / 2) ∧
      0 ≤ z 1 ∧ z 1 ≤ 1} := by
    intro z hz
    obtain ⟨hz0, hz1⟩ : 0 ≤ z 1 ∧ z 1 ≤ 1 := hz.1
    obtain ⟨ha, hb⟩ := hmemK z hz (θ / 2) hmid
    have hA : supportFn S (al θ (θ / 2)) ≤ dθ θ * sin (θ / 2) + cos (θ / 2) := by
      rw [supportFn_le_iff hSc hne]
      intro p hp
      obtain ⟨-, hp1, -, hp3⟩ := hbox hp
      rw [hα]
      nlinarith
    have hB : supportFn S (be (θ / 2)) ≤ cos (θ / 2) := by
      rw [supportFn_le_iff hSc hne]
      intro p hp
      obtain ⟨hp0, -, -, hp3⟩ := hbox hp
      rw [hβ]
      nlinarith
    rw [hα] at ha
    rw [hβ] at hb
    have hzc : 0 ≤ z 1 * cos (θ / 2) := mul_nonneg hz0 hκ.le
    rw [cot_eq_cos_div_sin]
    refine ⟨?_, ?_, hz0, hz1⟩
    · rw [neg_le, le_div_iff₀ hσ]; linarith
    · rw [← sub_le_iff_le_add', le_div_iff₀ hσ]; nlinarith
  have hKcl : IsClosed K :=
    isClosed_Hstrip.inter (isClosed_biInter fun t _ => (isClosed_hpLe _ _).inter
      (isClosed_hpLe _ _))
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hKcl ?_
    refine isBounded_iff_forall_norm_le.2 ⟨|dθ θ + cot (θ / 2)| + |cot (θ / 2)| + 1,
      fun z hz => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hbd hz
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    have k1 : |z 0| ≤ |dθ θ + cot (θ / 2)| + |cot (θ / 2)| := by
      rw [abs_le]
      constructor
      · linarith [le_abs_self (cot (θ / 2)), abs_nonneg (dθ θ + cot (θ / 2))]
      · linarith [le_abs_self (dθ θ + cot (θ / 2)), abs_nonneg (cot (θ / 2))]
    rw [sqrt_le_left (by positivity)]
    have k2 : z 0 ^ 2 ≤ (|dθ θ + cot (θ / 2)| + |cot (θ / 2)|) ^ 2 := by
      rw [← sq_abs (z 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) k1 2
    nlinarith [abs_nonneg (dθ θ + cot (θ / 2)), abs_nonneg (cot (θ / 2))]
  have hKcv : Convex ℝ K :=
    convex_Hstrip.inter (convex_iInter₂ fun t _ => (convex_hpLe _ _).inter (convex_hpLe _ _))
  -- the support functions
  have hsupp : ∀ t ∈ Θ, supportFn K (al θ t) = supportFn S (al θ t) ∧
      supportFn K (be t) = supportFn S (be t) := by
    intro t ht
    constructor
    · refine le_antisymm ((supportFn_le_iff hKc hKne _ _).2 fun z hz => (hmemK z hz t ht).1) ?_
      exact supportFn_mono hKc hne hSK _
    · refine le_antisymm ((supportFn_le_iff hKc hKne _ _).2 fun z hz => (hmemK z hz t ht).2) ?_
      exact supportFn_mono hKc hne hSK _
  have hup : ∀ z : ℝ², ⟪z, u (π / 2)⟫ = z 1 := by
    intro z; rw [inner_u_decomp, cos_pi_div_two, sin_pi_div_two]; ring
  refine ⟨hKc, hKcv, le_antisymm ?_ ?_, hsupp, hbd, fun z hz => ⟨hSK hz, ?_⟩⟩
  · rw [supportFn_le_iff hKc hKne]
    intro z hz
    rw [hup]
    exact hz.1.2
  · have := le_supportFn hKc (hSK hztop) (π / 2)
    rw [hup] at this
    have e : ztop 1 = 1 := hztop1
    linarith
  · simp only [mem_iUnion₂, not_exists]
    intro t ht hzW
    obtain ⟨y, hy⟩ := hS.2.2 t ht
    have hmem := subset_suppHall hSc hy hz
    apply hmem.2
    obtain ⟨h1, h2⟩ := hzW
    obtain ⟨e1, e2⟩ := hsupp t ht
    refine ⟨?_, ?_⟩
    · show ⟪z, u (al θ t)⟫ < supportFn S (al θ t) - 1
      have : ⟪z, u (al θ t)⟫ < supportFn K (al θ t) - 1 := h1
      rwa [e1] at this
    · show ⟪z, u (be t)⟫ < supportFn S (be t) - 1
      have : ⟪z, u (be t)⟫ < supportFn K (be t) - 1 := h2
      rwa [e2] at this

/-- **Lemma 20.1.2** for `Θ = [0, θ]`: `µ*_I = µ*([0, θ])`. -/
theorem muStar_Icc (θ : ℝ) : muStar θ (Icc 0 θ) = muI θ := rfl

end AngledSofa.Obtuse.PatternI.Ch20L2012
