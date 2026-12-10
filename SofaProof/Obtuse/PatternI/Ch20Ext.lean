import SofaProof.Obtuse.PatternI.Ch20Lem2012b

/-!
# The compactness step of the proof of Theorem 20.9.4

We reduce `Ext2094` to a single limit statement (`ExtLimit2094`) and Lemma 20.9.3
(`ext2094_of`). The proof follows the second and third paragraphs of the proof of
Theorem 20.9.4.

* The family `OtherMax` is closed under Hausdorff limits (`otherMax_of_tendsto`). The class
  `S_I` passes to the limit by the wedge criterion. Maximality passes by upper semicontinuity of
  area. The box, the top contact and the interval projection pass to the limit by elementary
  arguments. The one exception is the exclusion of `G_θ`. In the paper it comes from the
  witnesses (20.18) of Lemma 20.9.2 and the strict reverse inequality for `G_θ`. We keep it as
  the named hypothesis `ExtLimit2094`.
* `Jv` is upper semicontinuous, so it attains its maximum on the family
  (`exists_Jv_max`). `Jv` is the measure `ν = z₂ dz` on the box (`Jv_eq_toReal`), and the
  upper semicontinuity of measures applies.
* Restriction to the support of the area measure, closing gaps and translating up
  (`support_normalize`). These preserve area. They do not decrease `Jv`: `Φ` preserves `Jv`
  because it preserves the area of every measurable subset (`volume_hcontr_image_of_subset`,
  `Jv_hcontr`). They keep the exclusion of `G_θ` by Lemma 20.9.3, used twice, the second time
  with `φ = id`. The result is the support of its area measure.
* The area bound `µ*_I(θ) > 0`: the disk of diameter one centered at `(0, 1/2)` lies in `S_I`
  (`muI_pos`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

/-! ## The limit hypothesis -/

/-- The closedness of the family `OtherMax` under Hausdorff limits, as far as the exclusion of
`G_θ` is concerned (proof of **Theorem 20.9.4**, second paragraph). A Hausdorff limit `L` of
members of the family that is itself a maximizer in the box, with a top contact and an interval
projection, is not a horizontal translate of `G_θ`. In the paper: by Lemma 20.9.2 each member has
a witness `(u, ν)` to (20.18); along a subsequence the witnesses converge and
`h_L(ν) ≤ q_L(u) · u_ν` in the limit, which the strict reverse inequality for `G_θ` excludes. -/
def ExtLimit2094 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ (Ss : ℕ → Set ℝ²) (L : Set ℝ²), (∀ n, OtherMax θ (Ss n)) →
    IsCompact L → L.Nonempty → Tendsto (fun n => hausdorffDist (Ss n) L) atTop (𝓝 0) →
    L ∈ classI θ → volume L = muI θ → L ⊆ boxθ θ → (∃ p ∈ L, p 1 = 1) →
    (∃ a b : ℝ, projX L = Icc a b) → ¬ IsHTranslateG θ L

/-! ## `Φ` preserves the area of measurable subsets and `Jv` -/

/-- **Lemma 20.1.1(b)**, last sentence: `|Φ(A)| = |A|` for every measurable `A ⊆ S`. -/
theorem volume_hcontr_image_of_subset {S A : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty)
    (hP : S ⊆ Hstrip) (hA : MeasurableSet A) (hAS : A ⊆ S) :
    volume (hcontr (phiS S) '' A) = volume A := by
  set φ := phiS S
  have hlip : LipschitzWith 1 φ := phiS_lipschitz hS
  have himg := phiS_image_projX hS hne
  refine le_antisymm (volume_hcontr_image_le hlip A) ?_
  set K := projX S
  have hK : IsCompact K := isCompact_projX hS
  have hKfin : volume K ≠ ∞ := hK.measure_lt_top.ne
  set B := {z : ℝ² | z 0 ∈ K ∧ z ∈ Hstrip}
  have hAB : A ⊆ B := fun z hz => ⟨⟨z, hAS hz, rfl⟩, hP (hAS hz)⟩
  have hB : volume B = volume K := volume_prod_unit hK.measurableSet
  have hAfin : volume A ≠ ∞ := ((measure_mono hAS).trans_lt hS.measure_lt_top).ne
  have hΦB : {z : ℝ² | z 0 ∈ Icc 0 (volume K).toReal ∧ z ∈ Hstrip} ⊆ hcontr φ '' B := by
    intro w ⟨hw0, hw1⟩
    rw [← himg] at hw0
    obtain ⟨x, hx, hxw⟩ := hw0
    refine ⟨!₂[x, w 1], ⟨by simpa using hx, by simpa [Hstrip] using hw1⟩, ?_⟩
    ext i
    fin_cases i
    · simpa [hcontr] using hxw
    · simp [hcontr]
  have hvolΦB : volume K ≤ volume (hcontr φ '' B) := by
    calc volume K = ENNReal.ofReal (volume K).toReal := (ENNReal.ofReal_toReal hKfin).symm
      _ = volume (Icc 0 (volume K).toReal) := by rw [Real.volume_Icc, sub_zero]
      _ = volume {z : ℝ² | z 0 ∈ Icc 0 (volume K).toReal ∧ z ∈ Hstrip} :=
        (volume_prod_unit measurableSet_Icc).symm
      _ ≤ volume (hcontr φ '' B) := measure_mono hΦB
  have hsplit : hcontr φ '' B = hcontr φ '' A ∪ hcontr φ '' (B \ A) := by
    rw [← image_union, union_sdiff_cancel hAB]
  have hdiff : volume (B \ A) = volume K - volume A := by
    rw [measure_sdiff hAB hA.nullMeasurableSet hAfin, hB]
  have hAK : volume A ≤ volume K := hB ▸ measure_mono hAB
  have h1 : volume K ≤ volume (hcontr φ '' A) + (volume K - volume A) := by
    calc volume K ≤ volume (hcontr φ '' B) := hvolΦB
      _ ≤ volume (hcontr φ '' A) + volume (hcontr φ '' (B \ A)) := by
        rw [hsplit]; exact measure_union_le _ _
      _ ≤ volume (hcontr φ '' A) + volume (B \ A) :=
        add_le_add le_rfl (volume_hcontr_image_le hlip _)
      _ = volume (hcontr φ '' A) + (volume K - volume A) := by rw [hdiff]
  have h2 : volume K + volume A ≤ volume (hcontr φ '' A) + volume K := by
    calc volume K + volume A ≤ volume (hcontr φ '' A) + (volume K - volume A) + volume A := by
          gcongr
      _ = volume (hcontr φ '' A) + volume K := by
        rw [add_assoc, tsub_add_cancel_of_le hAK]
  rw [add_comm (volume (hcontr φ '' A))] at h2
  exact (ENNReal.add_le_add_iff_left hKfin).1 h2

/-- Closing the gaps preserves the vertical moment `Jv` (remark after Lemma 20.1.1). -/
theorem Jv_hcontr {S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty) (hP : S ⊆ Hstrip) :
    Jv (hcontr (phiS S) '' S) = Jv S := by
  set Φ := hcontr (phiS S)
  have hΦc : Continuous Φ := continuous_hcontr (phiS_lipschitz hS).continuous
  have hΦm : Measurable Φ := hΦc.measurable
  have hmap : Measure.map Φ (volume.restrict S) = volume.restrict (Φ '' S) := by
    ext B hB
    rw [Measure.map_apply hΦm hB, Measure.restrict_apply (hΦm hB), Measure.restrict_apply hB]
    have hA : MeasurableSet (Φ ⁻¹' B ∩ S) := (hΦm hB).inter hS.measurableSet
    rw [← volume_hcontr_image_of_subset hS hne hP hA inter_subset_right]
    congr 1
    rw [inter_comm (Φ ⁻¹' B), image_inter_preimage, inter_comm]
  unfold Jv
  rw [← hmap, integral_map hΦm.aemeasurable
    (by fun_prop : Continuous fun z : ℝ² => z 1).aestronglyMeasurable]
  simp only [Φ, hcontr_apply_one]

/-- The vertical moment of a translate. -/
theorem Jv_translate {X : Set ℝ²} (hX : IsCompact X) (v : ℝ²) :
    Jv ((· + v) '' X) = Jv X + v 1 * (volume X).toReal := by
  unfold Jv
  rw [(measurePreserving_add_right volume v).setIntegral_image_emb
    (measurableEmbedding_addRight v)]
  simp only [PiLp.add_apply]
  have hint : IntegrableOn (fun z : ℝ² => z 1) X :=
    (by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn.integrableOn_compact hX
  rw [integral_add hint (integrableOn_const hX.measure_lt_top.ne), setIntegral_const,
    smul_eq_mul, Measure.real, mul_comm]

/-! ## The support of the area measure -/

section Support

variable {S : Set ℝ²}

theorem supp_subset (hS : IsClosed S) : (volume.restrict S).support ⊆ S :=
  Measure.support_restrict_subset.trans (by rw [hS.closure_eq]; exact inter_subset_left)

theorem volume_sdiff_supp : volume (S \ (volume.restrict S).support) = 0 := by
  have h := Measure.measure_compl_support (μ := volume.restrict S)
  rw [Measure.restrict_apply Measure.isClosed_support.isOpen_compl.measurableSet] at h
  rwa [sdiff_eq, inter_comm]

theorem volume_supp (hS : IsClosed S) : volume (volume.restrict S).support = volume S := by
  have e : (volume.restrict S).support = S \ (S \ (volume.restrict S).support) := by
    rw [sdiff_sdiff_right_self]
    exact (inter_eq_right.2 (supp_subset hS)).symm
  rw [e, measure_sdiff_null volume_sdiff_supp]

theorem supp_ae_eq (hS : IsClosed S) : (volume.restrict S).support =ᵐ[volume] S := by
  refine (ae_eq_set).2 ⟨?_, volume_sdiff_supp⟩
  rw [sdiff_eq_empty.2 (supp_subset hS), measure_empty]

theorem Jv_supp (hS : IsClosed S) : Jv (volume.restrict S).support = Jv S :=
  setIntegral_congr_set (supp_ae_eq hS)

theorem isAreaSupport_supp : IsAreaSupport (volume.restrict S).support := by
  intro z hz U hU hzU
  have h := (Measure.mem_support_iff_forall z).1 hz U (hU.mem_nhds hzU)
  rw [Measure.restrict_apply hU.measurableSet] at h
  refine h.trans_le ?_
  calc volume (U ∩ S) ≤ volume ((U ∩ (volume.restrict S).support) ∪
        (S \ (volume.restrict S).support)) := by
        refine measure_mono fun w ⟨hwU, hwS⟩ => ?_
        by_cases hw : w ∈ (volume.restrict S).support
        · exact Or.inl ⟨hwU, hw⟩
        · exact Or.inr ⟨hwS, hw⟩
    _ ≤ volume (U ∩ (volume.restrict S).support) + volume (S \ (volume.restrict S).support) :=
        measure_union_le _ _
    _ = volume (U ∩ (volume.restrict S).support) := by rw [volume_sdiff_supp, add_zero]

end Support

/-- A compact subset of a member of `S_I` lies in `S_I`. -/
theorem classI_of_subset {θ : ℝ} {S T : Set ℝ²} (hS : S ∈ classI θ) (hT : IsCompact T)
    (hTS : T ⊆ S) : T ∈ classI θ := by
  refine ⟨hT, hTS.trans hS.2.1, fun t ht => ?_⟩
  obtain ⟨y, hy⟩ := hS.2.2 t ht
  exact ⟨y, hTS.trans hy⟩

/-! ## `µ*_I(θ) > 0` -/

theorem norm_nv (γ : ℝ) : ‖nv γ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [nv, sin_sq_add_cos_sq]

/-- The disk of diameter one centered at `(0, 1/2)` lies in `S_I`, so `µ*_I(θ) > 0`. -/
theorem muI_pos {θ : ℝ} (hs : sin θ ≠ 0) : 0 < muI θ := by
  set c : ℝ² := !₂[0, 1 / 2]
  set D := closedBall c (1 / 2)
  have hD : D ∈ classI θ := by
    refine ⟨isCompact_closedBall c _, fun z hz => ?_, fun t _ => ?_⟩
    · have h := (PiLp.norm_apply_le (z - c) 1).trans (mem_closedBall_iff_norm.1 hz)
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h
      have h' := abs_le.1 h
      simp only [c] at h'
      simp at h'
      exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    · refine (exists_subset_hallAt_iff_wb hs (isCompact_closedBall c _)
        ⟨c, mem_closedBall_self (by norm_num)⟩).2 fun p hp => Or.inl fun r hr => ?_
      calc ⟪r - p, nv (θ - t)⟫ ≤ ‖r - p‖ * ‖nv (θ - t)‖ := real_inner_le_norm _ _
        _ = dist r p := by rw [norm_nv, mul_one, dist_eq_norm]
        _ ≤ dist r c + dist p c := dist_triangle_right r p c
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hr hp
        _ = 1 := by norm_num
  have hpos : 0 < volume D := measure_closedBall_pos volume c (by norm_num)
  exact hpos.trans_le (le_iSup₂ (f := fun S (_ : S ∈ classI θ) => volume S) D hD)

/-! ## `Jv` as a finite measure on the box -/

/-- The measure `z₂ dz` on the box. -/
def nuBox (θ : ℝ) : Measure ℝ² :=
  (volume.restrict (boxθ θ)).withDensity fun z => ENNReal.ofReal (z 1)

instance (θ : ℝ) : IsFiniteMeasure (nuBox θ) := by
  refine ⟨?_⟩
  rw [nuBox, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ z in boxθ θ, ENNReal.ofReal (z 1) ≤ ∫⁻ _ in boxθ θ, 1 :=
        setLIntegral_mono' (isCompact_boxθ θ).measurableSet fun z hz =>
          ENNReal.ofReal_le_one.2 hz.2.2.2
    _ = volume (boxθ θ) := by rw [setLIntegral_const, one_mul]
    _ < ∞ := (isCompact_boxθ θ).measure_lt_top

theorem Jv_eq_toReal {θ : ℝ} {S : Set ℝ²} (hS : MeasurableSet S) (hSb : S ⊆ boxθ θ) :
    Jv S = (nuBox θ S).toReal := by
  rw [nuBox, withDensity_apply _ hS, Measure.restrict_restrict hS, inter_eq_left.2 hSb, Jv,
    integral_eq_lintegral_of_nonneg_ae]
  · exact (ae_restrict_iff' hS).2 (Eventually.of_forall fun z hz => (hSb hz).2.2.1)
  · exact (by fun_prop : Continuous fun z : ℝ² => z 1).aestronglyMeasurable

/-- **Upper semicontinuity of a measure** finite on compacts under Hausdorff convergence. -/
theorem measure_le_of_tendsto (μ : Measure ℝ²) [IsFiniteMeasureOnCompacts μ]
    {Ks : ℕ → Set ℝ²} {K : Set ℝ²} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKs : ∀ n, IsCompact (Ks n)) (hne : ∀ n, (Ks n).Nonempty)
    (hlim : Tendsto (fun n => hausdorffDist (Ks n) K) atTop (𝓝 0)) {m : ℝ≥0∞}
    (hv : Tendsto (fun n => μ (Ks n)) atTop (𝓝 m)) : m ≤ μ K := by
  by_contra h
  push Not at h
  obtain ⟨c, hc1, hc2⟩ := exists_between h
  have h1 := tendsto_measure_cthickening_of_isCompact (μ := μ) hK
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hc1))
  set r := ε / 2
  have hr0 : 0 < r := by positivity
  have hr : μ (cthickening r K) < c :=
    hε' (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; simp only [r]; linarith)
  have h3 : ∀ᶠ n in atTop, Ks n ⊆ cthickening r K := by
    filter_upwards [(tendsto_order.1 hlim).2 r hr0] with n hn
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hn
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (hne n) hKne (hKs n).isBounded hK.isBounded)
    exact mem_cthickening_of_dist_le x y r K hy hxy.le
  have h4 : ∀ᶠ n in atTop, c < μ (Ks n) := hv.eventually (lt_mem_nhds hc2)
  obtain ⟨n, hn1, hn2⟩ := (h3.and h4).exists
  exact lt_asymm hn2 ((measure_mono hn1).trans_lt hr)

/-! ## Hausdorff limits of the family -/

section Limits

variable {Ks : ℕ → Set ℝ²} {K : Set ℝ²}

/-- A limit of points along a subsequence lies in the Hausdorff limit. -/
theorem mem_of_tendsto_hausdorff (hKs : ∀ n, IsCompact (Ks n)) (hne : ∀ n, (Ks n).Nonempty)
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hlim : Tendsto (fun n => hausdorffDist (Ks n) K) atTop (𝓝 0)) {ys : ℕ → ℝ²}
    (hys : ∀ n, ys n ∈ Ks n) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {y : ℝ²}
    (hy : Tendsto (ys ∘ ψ) atTop (𝓝 y)) : y ∈ K := by
  rw [hK.isClosed.mem_iff_infDist_zero hKne]
  refine le_antisymm ?_ infDist_nonneg
  have h1 : Tendsto (fun k => infDist (ys (ψ k)) K) atTop (𝓝 (infDist y K)) :=
    ((continuous_infDist_pt K).tendsto y).comp hy
  have h2 : Tendsto (fun k => hausdorffDist (Ks (ψ k)) K) atTop (𝓝 0) :=
    hlim.comp hψ.tendsto_atTop
  refine le_of_tendsto_of_tendsto' h1 h2 fun k => ?_
  exact infDist_le_hausdorffDist_of_mem (hys (ψ k))
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (hne _) hKne (hKs _).isBounded hK.isBounded)

variable {θ : ℝ}

theorem top_of_tendsto (hKs : ∀ n, IsCompact (Ks n)) (hne : ∀ n, (Ks n).Nonempty)
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hlim : Tendsto (fun n => hausdorffDist (Ks n) K) atTop (𝓝 0))
    (hbox : ∀ n, Ks n ⊆ boxθ θ) (htop : ∀ n, ∃ p ∈ Ks n, p 1 = 1) : ∃ p ∈ K, p 1 = 1 := by
  choose ps hps hps1 using htop
  obtain ⟨p, -, ψ, hψ, hpt⟩ := (isCompact_boxθ θ).tendsto_subseq (x := ps)
    (fun n => hbox n (hps n))
  refine ⟨p, mem_of_tendsto_hausdorff hKs hne hK hKne hlim hps hψ hpt, ?_⟩
  have h : Tendsto (fun k => (ps (ψ k)) 1) atTop (𝓝 (p 1)) :=
    ((by fun_prop : Continuous fun z : ℝ² => z 1).tendsto p).comp hpt
  simp only [hps1] at h
  exact (tendsto_nhds_unique tendsto_const_nhds h).symm

theorem interval_of_tendsto (hKs : ∀ n, IsCompact (Ks n)) (hne : ∀ n, (Ks n).Nonempty)
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hlim : Tendsto (fun n => hausdorffDist (Ks n) K) atTop (𝓝 0))
    (hbox : ∀ n, Ks n ⊆ boxθ θ) (hI : ∀ n, ∃ a b : ℝ, projX (Ks n) = Icc a b) :
    ∃ a b : ℝ, projX K = Icc a b := by
  have hc0 : Continuous fun z : ℝ² => z 0 := by fun_prop
  obtain ⟨z, hz, hzmin⟩ := hK.exists_isMinOn hKne hc0.continuousOn
  obtain ⟨w, hw, hwmax⟩ := hK.exists_isMaxOn hKne hc0.continuousOn
  refine ⟨z 0, w 0, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hzmin hp, hwmax hp⟩
  intro x ⟨hzx, hxw⟩
  obtain ⟨zs, hzs, hzt⟩ := exists_seq_of_tendsto_hausdorff hKs hne hK hlim hz
  obtain ⟨ws, hws, hwt⟩ := exists_seq_of_tendsto_hausdorff hKs hne hK hlim hw
  set xs : ℕ → ℝ := fun n => max (min x (max (zs n 0) (ws n 0))) (min (zs n 0) (ws n 0))
  have hxs : ∀ n, ∃ y ∈ Ks n, y 0 = xs n := by
    intro n
    obtain ⟨a, b, hab⟩ := hI n
    have hz' : zs n 0 ∈ Icc a b := hab ▸ ⟨zs n, hzs n, rfl⟩
    have hw' : ws n 0 ∈ Icc a b := hab ▸ ⟨ws n, hws n, rfl⟩
    have hmem : xs n ∈ Icc a b := by
      simp only [xs]
      constructor
      · exact le_max_of_le_right (le_min hz'.1 hw'.1)
      · exact max_le (min_le_of_right_le (max_le hz'.2 hw'.2)) (min_le_of_left_le hz'.2)
    rw [← hab] at hmem
    obtain ⟨y, hy, hy0⟩ := hmem
    exact ⟨y, hy, hy0⟩
  choose ys hys hys0 using hxs
  obtain ⟨y, -, ψ, hψ, hyt⟩ := (isCompact_boxθ θ).tendsto_subseq (x := ys)
    (fun n => hbox n (hys n))
  refine ⟨y, mem_of_tendsto_hausdorff hKs hne hK hKne hlim hys hψ hyt, ?_⟩
  have h1 : Tendsto (fun k => (ys (ψ k)) 0) atTop (𝓝 (y 0)) := (hc0.tendsto y).comp hyt
  have h2 : Tendsto xs atTop (𝓝 (max (min x (max (z 0) (w 0))) (min (z 0) (w 0)))) := by
    have hz0 : Tendsto (fun n => zs n 0) atTop (𝓝 (z 0)) := (hc0.tendsto z).comp hzt
    have hw0 : Tendsto (fun n => ws n 0) atTop (𝓝 (w 0)) := (hc0.tendsto w).comp hwt
    exact ((tendsto_const_nhds.min (hz0.max hw0)).max (hz0.min hw0))
  have e : max (min x (max (z 0) (w 0))) (min (z 0) (w 0)) = x := by
    have hzw : z 0 ≤ w 0 := hzx.trans hxw
    rw [max_eq_right hzw, min_eq_left hxw, min_eq_left hzw, max_eq_left hzx]
  rw [e] at h2
  simp only [hys0] at h1
  exact tendsto_nhds_unique h1 (h2.comp hψ.tendsto_atTop)

end Limits

/-- **The family `OtherMax` is closed under Hausdorff limits** (proof of Theorem 20.9.4),
given the limit hypothesis `ExtLimit2094`. -/
theorem otherMax_of_tendsto (hL : ExtLimit2094) {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc)
    (hπ : θ < π) {Ss : ℕ → Set ℝ²} (hSs : ∀ n, OtherMax θ (Ss n)) {L : Set ℝ²}
    (hLc : IsCompact L) (hLne : L.Nonempty) (hLb : L ⊆ boxθ θ)
    (hlim : Tendsto (fun n => hausdorffDist (Ss n) L) atTop (𝓝 0)) : OtherMax θ L := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  have hKs : ∀ n, IsCompact (Ss n) := fun n => (hSs n).1.1
  have hne : ∀ n, (Ss n).Nonempty := fun n => by
    obtain ⟨p, hp, -⟩ := (hSs n).2.2.2.1
    exact ⟨p, hp⟩
  have hLI : L ∈ classI θ := by
    refine ⟨hLc, hLb.trans (boxθ_subset_Hstrip θ), fun t ht => ?_⟩
    rw [exists_subset_hallAt_iff_wb hs hLc hLne]
    exact wb_limit hKs hne hLc hlim
      (fun n => (exists_subset_hallAt_iff_wb hs (hKs n) (hne n)).1 ((hSs n).1.2.2 t ht))
  have hvol : volume L = muI θ := by
    refine le_antisymm (le_iSup₂ (f := fun S (_ : S ∈ classI θ) => volume S) L hLI) ?_
    refine volume_le_of_tendsto hLc hLne hKs hne hlim ?_
    simp only [fun n => (hSs n).2.1]
    exact tendsto_const_nhds
  have htop := top_of_tendsto hKs hne hLc hLne hlim (fun n => (hSs n).2.2.1)
    (fun n => (hSs n).2.2.2.1)
  have hint := interval_of_tendsto hKs hne hLc hLne hlim (fun n => (hSs n).2.2.1)
    (fun n => (hSs n).2.2.2.2.1)
  exact ⟨hLI, hvol, hLb, htop, hint, hL θ h0 hc Ss L hSs hLc hLne hlim hLI hvol hLb htop hint⟩

/-- `Jv` attains its maximum on a nonempty family `OtherMax`. -/
theorem exists_Jv_max (hL : ExtLimit2094) {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc)
    (hπ : θ < π) (hF : ∃ S, OtherMax θ S) :
    ∃ S, OtherMax θ S ∧ ∀ S', OtherMax θ S' → Jv S' ≤ Jv S := by
  set F := {S | OtherMax θ S}
  set A := Jv '' F
  have hJ : ∀ S ∈ F, Jv S = (nuBox θ S).toReal := fun S hS =>
    Jv_eq_toReal hS.1.1.measurableSet hS.2.2.1
  have hbdd : BddAbove A := by
    refine ⟨(nuBox θ univ).toReal, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    rw [hJ S hS]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  obtain ⟨S₀, hS₀⟩ := hF
  have hAne : A.Nonempty := ⟨_, S₀, hS₀, rfl⟩
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sSup hAne hbdd
  choose Ss hSs hJs using huA
  have hne : ∀ n, (Ss n).Nonempty := fun n => by
    obtain ⟨p, hp, -⟩ := (hSs n).2.2.2.1
    exact ⟨p, hp⟩
  let X : ℕ → TopologicalSpace.NonemptyCompacts ℝ² := fun n => ⟨⟨Ss n, (hSs n).1.1⟩, hne n⟩
  obtain ⟨L, hLA, φ, hφ, hlim⟩ :=
    (TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact
      (isCompact_boxθ θ)).tendsto_subseq (x := X) (fun n => (hSs n).2.2.1)
  have hlim' : Tendsto (fun n => hausdorffDist (Ss (φ n)) (L : Set ℝ²)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hlim
  have hLb : (L : Set ℝ²) ⊆ boxθ θ := hLA
  have hLF : OtherMax θ L :=
    otherMax_of_tendsto hL h0 hc hπ (fun n => hSs (φ n)) L.isCompact L.nonempty hLb hlim'
  refine ⟨L, hLF, fun S' hS' => ?_⟩
  have hle : Jv S' ≤ sSup A := le_csSup hbdd ⟨S', hS', rfl⟩
  refine hle.trans ?_
  -- upper semicontinuity of `Jv`
  have hv : Tendsto (fun n => nuBox θ (Ss (φ n))) atTop (𝓝 (ENNReal.ofReal (sSup A))) := by
    have e : ∀ n, nuBox θ (Ss (φ n)) = ENNReal.ofReal (u (φ n)) := fun n => by
      rw [← hJs, hJ _ (hSs _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp only [e]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hu.comp hφ.tendsto_atTop)
  have := measure_le_of_tendsto (nuBox θ) L.isCompact L.nonempty (fun n => (hSs (φ n)).1.1)
    (fun n => hne (φ n)) hlim' hv
  rw [hJ _ hLF]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 this

/-- `hcontr id` is the identity. -/
theorem hcontr_id_image (S : Set ℝ²) : hcontr id '' S = S := by
  have : hcontr id = id := by
    funext z; ext i; fin_cases i <;> simp [hcontr]
  rw [this, image_id]

/-- **Restriction to the support, closing gaps and translating up** (proof of Theorem 20.9.4,
third paragraph): a member of the family yields a member that is the support of its area
measure, with no smaller `Jv`. -/
theorem support_normalize (h2093 : Lem2093) {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc)
    (hπ : θ < π) (hfloor : ∃ p ∈ Gobtuse θ, p 1 = 0) {L : Set ℝ²} (hL : OtherMax θ L) :
    ∃ T, OtherMax θ T ∧ IsAreaSupport T ∧ Jv L ≤ Jv T := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  obtain ⟨hLI, hLvol, hLb, -, -, hLnot⟩ := hL
  have hLc : IsClosed L := hLI.1.isClosed
  -- the support
  set S' := (volume.restrict L).support with hS'
  have hS'L : S' ⊆ L := supp_subset hLc
  have hS'c : IsCompact S' := hLI.1.of_isClosed_subset Measure.isClosed_support hS'L
  have hS'I : S' ∈ classI θ := classI_of_subset hLI hS'c hS'L
  have hS'vol : volume S' = muI θ := by rw [hS', volume_supp hLc, hLvol]
  have hS'ne : S'.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    have := muI_pos hs
    rw [← hS'vol, he, measure_empty] at this
    exact lt_irrefl _ this
  have hS'J : Jv S' = Jv L := Jv_supp hLc
  have hS'supp : IsAreaSupport S' := isAreaSupport_supp
  have hS'P : S' ⊆ Hstrip := hS'I.2.1
  -- close the gaps
  set φ := phiS S'
  have hmono := phiS_monotone hS'c
  have hlip := phiS_lipschitz hS'c
  obtain ⟨hvol₁, hproj₁⟩ := lem2011b S' hS'c hS'ne hS'P
  set S₁ := hcontr φ '' S' with hS₁
  have hS₁I : S₁ ∈ classI θ := hcontr_mem_relaxed hs hmono hlip hS'I
  have hS₁c : IsCompact S₁ := hS₁I.1
  have hS₁P : S₁ ⊆ Hstrip := hS₁I.2.1
  have hS₁ne : S₁.Nonempty := hS'ne.image _
  have hJ₁ : Jv S₁ = Jv S' := Jv_hcontr hS'c hS'ne hS'P
  -- translate up
  obtain ⟨p, hp, hpmax⟩ := hS₁c.exists_isMaxOn hS₁ne
    ((by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn)
  set hgt := p 1 with hhgt
  have hp01 := hS₁P hp
  simp only [Hstrip, mem_ofPred_eq] at hp01
  set v : ℝ² := !₂[0, 1 - hgt] with hv
  set T := (· + v) '' S₁ with hT
  have hTP : T ⊆ Hstrip := by
    rintro _ ⟨z, hz, rfl⟩
    have hz01 := hS₁P hz
    have hzp : z 1 ≤ hgt := hpmax hz
    simp only [Hstrip, mem_ofPred_eq, PiLp.add_apply, hv, Matrix.cons_val_one,
      Matrix.cons_val_zero] at hz01 ⊢
    constructor <;> linarith
  have hTI : T ∈ classI θ := translate_mem_classI hS₁I _ hTP
  have hprojT : projX T = Icc 0 (volume (projX S')).toReal := by
    rw [hT, hv, projX_translate, hS₁, hproj₁]
  have hTvol : volume T = muI θ := by rw [hT, volume_translate, hS₁, hvol₁, hS'vol]
  have hTJ : Jv L ≤ Jv T := by
    rw [hT, Jv_translate hS₁c, hJ₁, hS'J]
    have h1 : 0 ≤ v 1 := by simp [hv]; linarith [hp01.2]
    have := mul_nonneg h1 (ENNReal.toReal_nonneg (a := volume S₁))
    linarith
  refine ⟨T, ⟨hTI, hTvol, ?_, ?_, ⟨_, _, hprojT⟩, ?_⟩, ?_, hTJ⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz2 := hTP ⟨z, hz, rfl⟩
    have hzx : (z + v) 0 ∈ projX T := ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hprojT] at hzx
    have hspan := lem2012a θ h0 hπ T hTI _ _ hprojT
    simp only [Hstrip, mem_ofPred_eq] at hz2
    exact ⟨hzx.1, by linarith [hzx.2], hz2.1, hz2.2⟩
  · exact ⟨p + v, ⟨p, hp, rfl⟩, by simp [hv, hhgt]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨V, hV, hV0⟩ := hfloor
    have hVT : V + !₂[x, 0] ∈ T := by rw [hx]; exact ⟨V, hV, rfl⟩
    obtain ⟨w, hw, hw'⟩ := hVT
    have hw01 := hS₁P hw
    simp only [Hstrip, mem_ofPred_eq] at hw01
    have hw1 : w 1 + (1 - hgt) = 0 := by
      have := congrArg (fun z : ℝ² => z 1) hw'
      simpa [hV0, hv] using this
    have hg1 : hgt = 1 := by linarith
    have hS₁eq : S₁ = (· + !₂[x, 0]) '' Gobtuse θ := by
      have e : T = S₁ := by
        rw [hT, hv, hg1, sub_self]
        have : (fun z : ℝ² => z + !₂[(0 : ℝ), 0]) = id := by
          funext z; ext i; fin_cases i <;> simp
        rw [this, image_id]
      rw [← e, hx]
    -- Lemma 20.9.3 for `S'`, then its identity case for `L`
    obtain ⟨x', hx'⟩ := h2093 θ h0 hc S' hS'I φ hmono hlip ⟨x, hS₁eq.symm.subset⟩
    refine hLnot (h2093 θ h0 hc L hLI id monotone_id LipschitzWith.id ⟨x', ?_⟩)
    rw [hcontr_id_image, ← hx']
    exact hS'L
  · -- `T` is the support of its area measure
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ U hU hzU
    have hΦc : Continuous (hcontr φ) := continuous_hcontr hlip.continuous
    set V := hcontr φ ⁻¹' ((· + v) ⁻¹' U)
    have hVo : IsOpen V := (hU.preimage (continuous_add_const v)).preimage hΦc
    have hA : MeasurableSet (V ∩ S') := hVo.measurableSet.inter hS'c.measurableSet
    have hApos : 0 < volume (V ∩ S') := hS'supp z hz V hVo hzU
    have hsub : (· + v) '' (hcontr φ '' (V ∩ S')) ⊆ U ∩ T := by
      rintro _ ⟨_, ⟨y, ⟨hyV, hyS⟩, rfl⟩, rfl⟩
      exact ⟨hyV, ⟨_, ⟨y, hyS, rfl⟩, rfl⟩⟩
    calc 0 < volume (V ∩ S') := hApos
      _ = volume (hcontr φ '' (V ∩ S')) :=
        (volume_hcontr_image_of_subset hS'c hS'ne hS'P hA inter_subset_right).symm
      _ = volume ((· + v) '' (hcontr φ '' (V ∩ S'))) := (volume_translate _ _).symm
      _ ≤ volume (U ∩ T) := measure_mono hsub

/-- **The compactness step of the proof of Theorem 20.9.4** (`Ext2094`), from the limit
hypothesis `ExtLimit2094`, Lemma 20.9.3 and a floor point of `G_θ`. -/
theorem ext2094_of (hL : ExtLimit2094) (h2093 : Lem2093)
    (hfloor : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ p ∈ Gobtuse θ, p 1 = 0) : Ext2094 := by
  intro θ h0 hc hF
  have hπ : θ < π := hc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  obtain ⟨S, hS, hbest⟩ := exists_Jv_max hL h0 hc hπ hF
  obtain ⟨T, hT, hTsupp, hTJ⟩ := support_normalize h2093 h0 hc hπ (hfloor θ h0 hc) hS
  exact ⟨T, hT, hTsupp, fun S' hS' => (hbest S' hS').trans hTJ⟩

end AngledSofa.Obtuse.PatternI
