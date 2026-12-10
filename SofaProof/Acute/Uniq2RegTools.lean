import SofaProof.Acute.UniqTools

/-!
# Tools for Corollary 12.4.3 (regular closedness of `G_θ`)

* `regClosed_of_graph`: **Lemma 12.4.2**, in the form used for `G_θ`. Instead of "the open graph
  lies in `int K`" we ask that every point just above an open graph point lies in `int K`. This
  is implied by the hypothesis of Lemma 12.4.2 (`eventually_above_of_mem_interior`), and it also
  covers a rectangle `[x_L, x_R] × [0, 1] ⊆ K` with `0 ≤ Y < 1` (`eventually_above_of_box`), which
  is how the paper treats the five-phase niche (Proposition 8.4.2(ii)).
* `continuousOn_invFunOn_image`: the inverse of a continuous injective map on a compact set is
  continuous on the image.
* `mem_interior_of_forall_lt`: a point that satisfies a compact family of continuous strict
  inequalities is interior to the set they define with `≤`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-- **Lemma 12.4.2** (variant). Let `K ⊆ {p₂ ≥ 0}` be closed and convex, let `x_L < x_R`, and let
`Y` be continuous on `[x_L, x_R]` with `Y(x_L) = Y(x_R) = 0`. If for every `x ∈ (x_L, x_R)` the
points `(x, Y(x) + δ)`, `δ > 0` small, lie in `int K`, then `S = K ∖ D_f`, with
`D_f = {x_L < x < x_R, 0 ≤ y < Y(x)}`, satisfies `S = cl(int S)`. -/
theorem regClosed_of_graph {K : Set ℝ²} {Y : ℝ → ℝ} {xL xR : ℝ} (hK : IsClosed K)
    (hKc : Convex ℝ K) (hfan : ∀ p ∈ K, 0 ≤ p 1) (hxLR : xL < xR)
    (hY : ContinuousOn Y (Icc xL xR)) (hYL : Y xL = 0) (hYR : Y xR = 0)
    (hgr : ∀ x ∈ Ioo xL xR, ∀ᶠ δ in 𝓝[>] (0 : ℝ), pt x (Y x + δ) ∈ interior K) :
    closure (interior (K \ {p | p 0 ∈ Ioo xL xR ∧ 0 ≤ p 1 ∧ p 1 < Y (p 0)})) =
      K \ {p | p 0 ∈ Ioo xL xR ∧ 0 ≤ p 1 ∧ p 1 < Y (p 0)} := by
  set Df := {p : ℝ² | p 0 ∈ Ioo xL xR ∧ 0 ≤ p 1 ∧ p 1 < Y (p 0)} with hDf
  set S := K \ Df with hS
  have hKi : (interior K).Nonempty := by
    obtain ⟨x, hx⟩ := exists_between hxLR
    obtain ⟨δ, hδ⟩ := (hgr x hx).exists
    exact ⟨_, hδ⟩
  set U := {p : ℝ² | p 0 ∈ Ioo xL xR ∧ p 1 < Y (p 0)} with hU
  have hc0 : Continuous fun p : ℝ² => p 0 := by fun_prop
  have hc1 : Continuous fun p : ℝ² => p 1 := by fun_prop
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun p hp => by
    have hYa : ContinuousAt Y (p 0) := hY.continuousAt (Icc_mem_nhds hp.1.1 hp.1.2)
    have h1 : ∀ᶠ q in 𝓝 p, q 0 ∈ Ioo xL xR :=
      hc0.continuousAt.eventually (isOpen_Ioo.mem_nhds hp.1)
    have hp2 : p 1 < Y (p 0) := hp.2
    have hcont : ContinuousAt (fun q : ℝ² => q 1 - Y (q 0)) p :=
      hc1.continuousAt.sub (ContinuousAt.comp (g := Y) (f := fun q : ℝ² => q 0) hYa
        hc0.continuousAt)
    have h2 : ∀ᶠ q in 𝓝 p, q 1 - Y (q 0) < 0 :=
      hcont.eventually (Iio_mem_nhds (show p 1 - Y (p 0) < 0 by linarith))
    filter_upwards [h1, h2] with q a b
    exact ⟨a, by linarith⟩
  have hSU : S = K \ U := by
    ext p
    simp only [hS, hDf, hU, Set.mem_sdiff, mem_ofPred_eq]
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, fun ⟨a, b⟩ => h ⟨a, hfan p hp, b⟩⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, fun hh => h ⟨hh.1, hh.2.2⟩⟩
  have hSc : IsClosed S := by rw [hSU]; exact hK.sdiff hUo
  set Db := {p : ℝ² | p 0 ∈ Icc xL xR ∧ 0 ≤ p 1 ∧ p 1 ≤ Y (p 0)} with hDb
  have hDbc : IsClosed Db := by
    have hpre : IsClosed ((fun p : ℝ² => p 0) ⁻¹' Icc xL xR) := isClosed_Icc.preimage hc0
    have h1 : IsClosed ({p : ℝ² | 0 ≤ p 1}) := isClosed_le continuous_const hc1
    have h2 := ContinuousOn.preimage_isClosed_of_isClosed
      (f := fun p : ℝ² => Y (p 0) - p 1) (s := (fun p : ℝ² => p 0) ⁻¹' Icc xL xR)
      (t := Ici 0) ((hY.comp hc0.continuousOn fun p hp => hp).sub hc1.continuousOn) hpre
      isClosed_Ici
    have e : Db = ((fun p : ℝ² => p 0) ⁻¹' Icc xL xR ∩
        (fun p : ℝ² => Y (p 0) - p 1) ⁻¹' Ici 0) ∩ {p : ℝ² | 0 ≤ p 1} := by
      ext p
      simp only [hDb, mem_inter_iff, mem_preimage, mem_Ici, mem_ofPred_eq, sub_nonneg]
      tauto
    rw [e]; exact h2.inter h1
  set O := interior K \ Db with hO
  have hOo : IsOpen O := isOpen_interior.sdiff hDbc
  have hOS : O ⊆ S := fun p hp => ⟨interior_subset hp.1, fun h => hp.2
    ⟨Ioo_subset_Icc_self h.1, h.2.1, h.2.2.le⟩⟩
  have hOi : O ⊆ interior S := hOo.subset_interior_iff.2 hOS
  have hKcl : closure (interior K) = K := by
    rw [hKc.closure_interior_eq_closure_of_nonempty_interior hKi, hK.closure_eq]
  have hA : ∀ p ∈ K, p ∉ Db → p ∈ closure O := by
    intro p hp hpD
    rw [_root_.mem_closure_iff]
    intro V hV hpV
    have hp' : p ∈ closure (interior K) := by rw [hKcl]; exact hp
    obtain ⟨w, ⟨hwV, hwD⟩, hwI⟩ :=
      _root_.mem_closure_iff.1 hp' (V ∩ Dbᶜ) (hV.inter hDbc.isOpen_compl) ⟨hpV, hpD⟩
    exact ⟨w, hwV, hwI, hwD⟩
  have hB : ∀ x ∈ Ioo xL xR, pt x (Y x) ∈ closure O := by
    intro x hx
    have ht : Tendsto (fun δ : ℝ => pt x (Y x + δ)) (𝓝[>] 0) (𝓝 (pt x (Y x))) := by
      have : Continuous fun δ : ℝ => pt x (Y x + δ) :=
        (continuous_pt_right x).comp (continuous_const.add continuous_id)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [hgr x hx, self_mem_nhdsWithin] with δ h1 h2
    refine ⟨h1, fun h => ?_⟩
    have := h.2.2
    simp only [pt_one, pt_zero] at this
    exact absurd this (not_le.2 (by linarith [mem_Ioi.1 h2]))
  have hE : ∀ e ∈ Icc xL xR, Y e = 0 → pt e 0 ∈ closure O := by
    intro e heI hYe
    have hne : (𝓝[Ioo xL xR] e).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hxLR.ne]; exact heI
    have hYt : Tendsto Y (𝓝[Ioo xL xR] e) (𝓝 0) := by
      rw [← hYe]
      exact ((hY e heI).mono Ioo_subset_Icc_self).tendsto
    have ht : Tendsto (fun x => pt x (Y x)) (𝓝[Ioo xL xR] e) (𝓝 (pt e 0)) := by
      have h1 : Tendsto (fun x : ℝ => x) (𝓝[Ioo xL xR] e) (𝓝 e) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      exact (continuous_pt.tendsto (e, 0)).comp (h1.prodMk_nhds hYt)
    exact isClosed_closure.mem_of_tendsto ht (eventually_nhdsWithin_of_forall fun x hx => hB x hx)
  refine (closure_minimal interior_subset hSc).antisymm fun p hp => ?_
  refine closure_mono hOi ?_
  by_cases hpD : p ∈ Db
  · obtain ⟨h1, h2, h3⟩ := hpD
    have hpDf : p ∉ Df := hp.2
    rcases eq_or_lt_of_le h1.1 with h0 | h0
    · have : Y (p 0) = 0 := by rw [← h0, hYL]
      have hp1 : p 1 = 0 := by linarith
      rw [← pt_eta p, ← h0, hp1]
      exact hE xL ⟨le_rfl, hxLR.le⟩ hYL
    rcases eq_or_lt_of_le h1.2 with h4 | h4
    · have : Y (p 0) = 0 := by rw [h4, hYR]
      have hp1 : p 1 = 0 := by linarith
      rw [← pt_eta p, h4, hp1]
      exact hE xR ⟨hxLR.le, le_rfl⟩ hYR
    have hp1 : p 1 = Y (p 0) := by
      by_contra hne
      exact hpDf ⟨⟨h0, h4⟩, h2, lt_of_le_of_ne h3 hne⟩
    rw [← pt_eta p, hp1]
    exact hB (p 0) ⟨h0, h4⟩
  · exact hA p hp.1 hpD

/-- The hypothesis of Lemma 12.4.2 (the open graph lies in `int K`) implies that of
`regClosed_of_graph`. -/
theorem eventually_above_of_mem_interior {K : Set ℝ²} {x y : ℝ} (h : pt x y ∈ interior K) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), pt x (y + δ) ∈ interior K := by
  have ht : Tendsto (fun δ : ℝ => pt x (y + δ)) (𝓝[>] 0) (𝓝 (pt x y)) := by
    have : Continuous fun δ : ℝ => pt x (y + δ) :=
      (continuous_pt_right x).comp (continuous_const.add continuous_id)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ht.eventually (isOpen_interior.mem_nhds h)

/-- If the open box `(a, b) × (0, 1)` lies in `K`, then the points just above `(x, y)`,
`a < x < b`, `0 ≤ y < 1`, are interior to `K`. -/
theorem eventually_above_of_box {K : Set ℝ²} {a b x y : ℝ}
    (hbox : {p : ℝ² | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo 0 1} ⊆ K) (hx : x ∈ Ioo a b) (hy0 : 0 ≤ y)
    (hy1 : y < 1) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), pt x (y + δ) ∈ interior K := by
  have ho : IsOpen {p : ℝ² | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo 0 1} :=
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : ℝ² => p 0)).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : ℝ² => p 1))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - y by linarith)] with δ hδ
  refine interior_maximal hbox ho ⟨?_, ?_⟩
  · simp only [pt_zero]; exact hx
  · simp only [pt_one]; exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩

/-- The inverse of a continuous injective map on a compact set is continuous on the image. -/
theorem continuousOn_invFunOn_image {f : ℝ → ℝ} {s : Set ℝ} (hs : IsCompact s)
    (hf : ContinuousOn f s) (hinj : InjOn f s) :
    ContinuousOn (Function.invFunOn f s) (f '' s) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (C ∩ s), ((hs.inter_left hC).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hyC, hy⟩
    refine ⟨⟨_, ⟨hyC, (surjOn_image f s).mapsTo_invFunOn hy⟩, ?_⟩, hy⟩
    exact (surjOn_image f s).rightInvOn_invFunOn hy
  · rintro ⟨⟨x, ⟨hxC, hxs⟩, rfl⟩, hy⟩
    refine ⟨?_, hy⟩
    rw [hinj.leftInvOn_invFunOn hxs]; exact hxC

/-- A point satisfying, for every `t` in a compact set `T`, the strict inequality `F t p < 0`
for a jointly continuous `F`, has a neighborhood on which all these inequalities hold. -/
theorem eventually_forall_lt {T : Set ℝ} (hT : IsCompact T) {F : ℝ → ℝ² → ℝ}
    (hF : Continuous fun z : ℝ × ℝ² => F z.1 z.2) {p : ℝ²} (hp : ∀ t ∈ T, F t p < 0) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ T, F t q < 0 := by
  have := hT.eventually_forall_of_forall_eventually (x₀ := p) (P := fun q t => F t q < 0)
    fun t ht => by
      have hc : ContinuousAt (fun z : ℝ² × ℝ => F z.2 z.1) (p, t) :=
        (hF.comp continuous_swap).continuousAt
      exact hc.eventually (Iio_mem_nhds (hp t ht))
  exact this

end AngledSofa.Acute
