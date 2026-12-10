import SofaProof.Obtuse.PatternI.Ch20Lem2012a
import SofaProof.Obtuse.PatternI.Ch20Lem2011b
import SofaProof.ThreePhase.G3Mono

/-!
# Lemma 20.1.2(b): the pattern-I maximum is attained

For `π/2 < θ ≤ θc` some `S ∈ S_I` has `|S| = µ*_I(θ)` (`lem2012b : Lem2012b`).

Following the printed proof:

* take a maximizing sequence and close the gaps of each projection (Lemma 20.1.1, `lem2011b`).
  By Lemma 20.1.2(a) (`lem2012a`) the sets then lie in the fixed box
  `[0, dθ] × [0, 1]` (`normalize_box`);
* by the compactness of the nonempty compact subsets of the box in the Hausdorff metric
  (Blaschke selection), a subsequence converges to a nonempty compact `L`;
* the pairwise wedge criterion (Lemma 4.1.1, `exists_subset_hallAt_iff_wb`) passes to the
  Hausdorff limit (`wb_limit`), so `L ∈ S_I`;
* area is upper semicontinuous under Hausdorff convergence (`volume_le_of_tendsto`), so
  `|L| ≥ µ*_I(θ)`.

The argument works for every `0 < θ < π`, with `θ ≥ π/2` used only through Lemma 20.1.2(a)
(`lem2012b_of_lt`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

/-! ## The box -/

theorem isCompact_boxθ (θ : ℝ) : IsCompact (boxθ θ) := by
  have hc0 : Continuous fun z : ℝ² => z 0 := by fun_prop
  have hc1 : Continuous fun z : ℝ² => z 1 := by fun_prop
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have e : boxθ θ = ({z : ℝ² | 0 ≤ z 0} ∩ {z | z 0 ≤ dθ θ}) ∩ ({z | 0 ≤ z 1} ∩ {z | z 1 ≤ 1}) := by
      ext z; simp [boxθ, and_assoc]
    rw [e]
    exact ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const))
  · refine isBounded_iff_forall_norm_le.2 ⟨|dθ θ| + 1, fun z hz => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    have hd : z 0 ≤ |dθ θ| := h2.trans (le_abs_self _)
    have hd0 : 0 ≤ |dθ θ| := abs_nonneg _
    rw [sqrt_le_left (by positivity)]
    nlinarith

theorem boxθ_subset_Hstrip (θ : ℝ) : boxθ θ ⊆ Hstrip := fun _ hz => ⟨hz.2.2.1, hz.2.2.2⟩

theorem empty_mem_classI (θ : ℝ) : (∅ : Set ℝ²) ∈ classI θ :=
  ⟨isCompact_empty, empty_subset _, fun _ _ => ⟨0, empty_subset _⟩⟩

theorem singleton_zero_mem_classI {θ : ℝ} (hs : sin θ ≠ 0) : ({0} : Set ℝ²) ∈ classI θ := by
  refine ⟨isCompact_singleton, ?_, fun t _ => ?_⟩
  · intro z hz
    rw [mem_singleton_iff.1 hz]
    simp [Hstrip]
  · refine (exists_subset_hallAt_iff_wb hs isCompact_singleton (singleton_nonempty _)).2
      fun p hp => Or.inl fun r hr => ?_
    rw [mem_singleton_iff.1 hp, mem_singleton_iff.1 hr, sub_self, inner_zero_left]
    exact zero_le_one

/-- Every `S ∈ S_I` has a nonempty image in `S_I` of the same area inside `[0, dθ] × [0, 1]`
(Lemma 20.1.2(a), second sentence). -/
theorem normalize_box {θ : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) {S : Set ℝ²} (hS : S ∈ classI θ) :
    ∃ T ∈ classI θ, T.Nonempty ∧ volume T = volume S ∧ T ⊆ boxθ θ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  have hd : 0 ≤ dθ θ := by
    rw [dθ_eq (by linarith [pi_pos]) hπ]
    have : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
    have : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    positivity
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨{0}, singleton_zero_mem_classI hs, singleton_nonempty _, by simp, ?_⟩
    intro z hz
    rw [mem_singleton_iff.1 hz]
    simp [boxθ, hd]
  · set T := hcontr (phiS S) '' S
    have hT : T ∈ classI θ :=
      hcontr_mem_relaxed hs (phiS_monotone hS.1) (phiS_lipschitz hS.1) hS
    obtain ⟨hv, hp⟩ := lem2011b S hS.1 hne hS.2.1
    have hL := lem2012a θ h0 hπ T hT 0 _ hp
    refine ⟨T, hT, hne.image _, hv, fun z hz => ?_⟩
    have hz0 : z 0 ∈ projX T := ⟨z, hz, rfl⟩
    rw [hp] at hz0
    obtain ⟨h1, h2⟩ := hT.2.1 hz
    exact ⟨hz0.1, by linarith [hz0.2], h1, h2⟩

/-! ## Hausdorff limits -/

section Limits

variable {Ks : ℕ → Set ℝ²} {K : Set ℝ²}

/-- Every point of the Hausdorff limit is a limit of points of the sets. -/
theorem exists_seq_of_tendsto_hausdorff (hKs : ∀ n, IsCompact (Ks n))
    (hne : ∀ n, (Ks n).Nonempty) (hK : IsCompact K)
    (hlim : Tendsto (fun n => hausdorffDist (Ks n) K) atTop (𝓝 0)) {z : ℝ²} (hz : z ∈ K) :
    ∃ zs : ℕ → ℝ², (∀ n, zs n ∈ Ks n) ∧ Tendsto zs atTop (𝓝 z) := by
  have hfin : ∀ n, hausdorffEDist K (Ks n) ≠ ⊤ := fun n =>
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨z, hz⟩ (hne n) hK.isBounded
      (hKs n).isBounded
  have h : ∀ n : ℕ, ∃ y ∈ Ks n, dist z y < hausdorffDist K (Ks n) + 1 / ((n : ℝ) + 1) := by
    intro n
    refine exists_dist_lt_of_hausdorffDist_lt hz ?_ (hfin n)
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose zs hzs hd using h
  refine ⟨zs, hzs, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hb : Tendsto (fun n : ℕ => hausdorffDist K (Ks n) + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := hlim.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at this
    simpa only [hausdorffDist_comm] using this
  exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [dist_comm]; exact (hd n).le) hb

/-- A wall bound holding frequently along approximating points holds in the limit. -/
theorem wb_of_frequently (hKs : ∀ n, IsCompact (Ks n)) (hne : ∀ n, (Ks n).Nonempty)
    (hK : IsCompact K) (hlim : Tendsto (fun n => hausdorffDist (Ks n) K) atTop (𝓝 0))
    {zs : ℕ → ℝ²} {z : ℝ²} (hz : Tendsto zs atTop (𝓝 z)) {γ : ℝ}
    (hfr : ∃ᶠ n in atTop, WB (Ks n) (zs n) γ 1) : WB K z γ 1 := by
  intro r hr
  obtain ⟨rs, hrs, hrt⟩ := exists_seq_of_tendsto_hausdorff hKs hne hK hlim hr
  by_contra hlt
  push Not at hlt
  have hcont : Tendsto (fun n => ⟪rs n - zs n, nv γ⟫) atTop (𝓝 ⟪r - z, nv γ⟫) :=
    (hrt.sub hz).inner tendsto_const_nhds
  have hev : ∀ᶠ n in atTop, 1 < ⟪rs n - zs n, nv γ⟫ := hcont.eventually (lt_mem_nhds hlt)
  obtain ⟨n, hn1, hn2⟩ := (hfr.and_eventually hev).exists
  exact absurd (hn1 (rs n) (hrs n)) (not_le.2 hn2)

/-- **The wedge criterion passes to Hausdorff limits.** -/
theorem wb_limit (hKs : ∀ n, IsCompact (Ks n)) (hne : ∀ n, (Ks n).Nonempty)
    (hK : IsCompact K) (hlim : Tendsto (fun n => hausdorffDist (Ks n) K) atTop (𝓝 0))
    {γ₁ γ₂ : ℝ} (hW : ∀ n, ∀ p ∈ Ks n, WB (Ks n) p γ₁ 1 ∨ WB (Ks n) p γ₂ 1) :
    ∀ z ∈ K, WB K z γ₁ 1 ∨ WB K z γ₂ 1 := by
  intro z hz
  obtain ⟨zs, hzs, hzt⟩ := exists_seq_of_tendsto_hausdorff hKs hne hK hlim hz
  by_cases hfr : ∃ᶠ n in atTop, WB (Ks n) (zs n) γ₁ 1
  · exact Or.inl (wb_of_frequently hKs hne hK hlim hzt hfr)
  · right
    refine wb_of_frequently hKs hne hK hlim hzt ?_
    rw [not_frequently] at hfr
    exact (hfr.mono fun n hn => (hW n (zs n) (hzs n)).resolve_left hn).frequently

/-- **Upper semicontinuity of area** under Hausdorff convergence. -/
theorem volume_le_of_tendsto (hK : IsCompact K) (hKne : K.Nonempty)
    (hKs : ∀ n, IsCompact (Ks n)) (hne : ∀ n, (Ks n).Nonempty)
    (hlim : Tendsto (fun n => hausdorffDist (Ks n) K) atTop (𝓝 0)) {m : ℝ≥0∞}
    (hv : Tendsto (fun n => volume (Ks n)) atTop (𝓝 m)) : m ≤ volume K := by
  by_contra h
  push Not at h
  obtain ⟨c, hc1, hc2⟩ := exists_between h
  have h1 := tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure ℝ²)) hK
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hc1))
  set r := ε / 2
  have hr0 : 0 < r := by positivity
  have hr : volume (cthickening r K) < c :=
    hε' (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; simp only [r]; linarith)
  have h3 : ∀ᶠ n in atTop, Ks n ⊆ cthickening r K := by
    filter_upwards [(tendsto_order.1 hlim).2 r hr0] with n hn
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hn
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (hne n) hKne (hKs n).isBounded hK.isBounded)
    exact mem_cthickening_of_dist_le x y r K hy hxy.le
  have h4 : ∀ᶠ n in atTop, c < volume (Ks n) := hv.eventually (lt_mem_nhds hc2)
  obtain ⟨n, hn1, hn2⟩ := (h3.and h4).exists
  exact lt_asymm hn2 ((measure_mono hn1).trans_lt hr)

end Limits

/-! ## Lemma 20.1.2(b) -/

/-- **Lemma 20.1.2(b)** for every `π/2 < θ < π`: `µ*_I(θ)` is attained. -/
theorem lem2012b_of_lt {θ : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) :
    ∃ S ∈ classI θ, volume S = muI θ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  set A := (fun S : Set ℝ² => volume S) '' classI θ
  have hmu : muI θ = sSup A := by rw [muI, sSup_image]
  have hAne : A.Nonempty := ⟨_, ∅, empty_mem_classI θ, rfl⟩
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sSup hAne (OrderTop.bddAbove A)
  choose S hS hSv using huA
  choose T hT hTne hTv hTbox using fun n => normalize_box h0 hπ (hS n)
  let X : ℕ → TopologicalSpace.NonemptyCompacts ℝ² := fun n => ⟨⟨T n, (hT n).1⟩, hTne n⟩
  obtain ⟨L, hLA, φ, hφ, hlim⟩ :=
    (TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_boxθ θ)).tendsto_subseq
      (x := X) (fun n => hTbox n)
  have hlim' : Tendsto (fun n => hausdorffDist (T (φ n)) (L : Set ℝ²)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hlim
  have hLI : (L : Set ℝ²) ∈ classI θ := by
    refine ⟨L.isCompact, (show (L : Set ℝ²) ⊆ boxθ θ from hLA).trans (boxθ_subset_Hstrip θ),
      fun t ht => ?_⟩
    rw [exists_subset_hallAt_iff_wb hs L.isCompact L.nonempty]
    exact wb_limit (fun n => (hT (φ n)).1) (fun n => hTne (φ n)) L.isCompact hlim'
      (fun n => (exists_subset_hallAt_iff_wb hs (hT (φ n)).1 (hTne (φ n))).1 ((hT (φ n)).2.2 t ht))
  refine ⟨L, hLI, le_antisymm ?_ ?_⟩
  · exact le_iSup₂ (f := fun S (_ : S ∈ classI θ) => volume S) (L : Set ℝ²) hLI
  · have hv : Tendsto (fun n => volume (T (φ n))) atTop (𝓝 (muI θ)) := by
      rw [hmu]
      simp_rw [hTv, hSv]
      exact hu.comp hφ.tendsto_atTop
    exact volume_le_of_tendsto L.isCompact L.nonempty (fun n => (hT (φ n)).1)
      (fun n => hTne (φ n)) hlim' hv

/-- **Lemma 20.1.2(b)** (for `Θ = [0, θ]`): `µ*_I(θ)` is attained. -/
theorem lem2012b : Lem2012b := fun _ h0 hc =>
  lem2012b_of_lt h0 (hc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti))

end AngledSofa.Obtuse.PatternI
