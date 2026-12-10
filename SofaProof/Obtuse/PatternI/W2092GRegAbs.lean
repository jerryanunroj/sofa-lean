import SofaProof.FiveSofa.Connected

/-!
# Regular closedness of a cap minus a niche bounded by two horizontal graphs

This is the abstract step behind **Proposition 20.9.1**. It is the analogue, for horizontal
slices, of Lemma 12.4.2 ("the recovery of a regularly closed set"), which the paper uses in
the acute range.

Let `K` be a closed convex set with interior points. Let `σ` be continuous on `[0, H]`, with
`H > 0` and `σ(H) = M/2`. Suppose that for `0 < y < H` the points `(σ(y) − δ, y)` and
`(M − σ(y) + δ, y)` are interior to `K` for small `δ > 0`. This holds, for example, when `K`
contains the rectangle `[a, M − a] × [0, 1]`, `H ≤ 1` and `a < σ(y) < M − a`
(`beside_of_rect`). The *niche* is
`N = {(x, y) : 0 ≤ y < H, σ(y) < x < M − σ(y)}`, the region between the left half
`x = σ(y)` and the right half `x = M − σ(y)` of the curve `Σ`. If `S = K ∖ N` is closed, then
`S = cl(int S)`.

The proof follows the proof of Lemma 12.4.2.
* A point of `S` off the closed region `C` bounded by `Σ` is a limit of interior points of
  `K`, because `K` is a convex body. These points lie off `C` too.
* A point `(σ(y), y)` of the left half of `Σ` with `0 < y < H` is the limit of the points
  `(σ(y) − δ, y)`. These are interior to `K`, and by continuity of `σ` they have
  a neighborhood that misses `N`. The right half is symmetric. The endpoints `y = 0` and
  `y = H` follow by continuity of `σ`.

## Main statements

* `regClosed_of_niche`, with `beside_of_rect` and `interior_nonempty_of_rect` for a
  rectangle.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Filter Topology
open AngledSofa.FiveSofa (pt pt_zero pt_one continuous_pt)

theorem pt_eta' (p : EuclideanSpace ℝ (Fin 2)) : pt (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp [AngledSofa.FiveSofa.pt]

/-- The niche between the two halves `x = σ(y)` and `x = M − σ(y)` of `Σ`. -/
def nicheOf (σ : ℝ → ℝ) (H M : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 1 ∧ p 1 < H ∧ σ (p 1) < p 0 ∧ p 0 < M - σ (p 1)}

/-- The open box `(a, M − a) × (0, 1)`. -/
theorem isOpen_box (a M : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo a (M - a) ∧ p 1 ∈ Ioo 0 1} :=
  (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))

/-- A point of the open box of a rectangle in `K` is interior to `K`. -/
theorem mem_interior_of_rect {K : Set (EuclideanSpace ℝ (Fin 2))} {a M : ℝ}
    (hrect : ∀ x ∈ Icc a (M - a), ∀ y ∈ Icc (0 : ℝ) 1, pt x y ∈ K) {x y : ℝ}
    (hx : x ∈ Ioo a (M - a)) (hy : y ∈ Ioo (0 : ℝ) 1) : pt x y ∈ interior K := by
  refine interior_maximal (fun p hp => ?_) (isOpen_box a M) ?_
  · rw [← pt_eta' p]
    exact hrect _ ⟨hp.1.1.le, hp.1.2.le⟩ _ ⟨hp.2.1.le, hp.2.2.le⟩
  · simp only [mem_ofPred_eq, pt_zero, pt_one]; exact ⟨hx, hy⟩

/-- The points beside `Σ` are interior to `K` when `Σ` lies inside the open box of a rectangle
in `K`. -/
theorem beside_of_rect {K : Set (EuclideanSpace ℝ (Fin 2))} {σ : ℝ → ℝ} {H M a : ℝ}
    (hH1 : H ≤ 1) (hrect : ∀ x ∈ Icc a (M - a), ∀ y ∈ Icc (0 : ℝ) 1, pt x y ∈ K)
    (ha : ∀ y ∈ Ioo 0 H, a < σ y ∧ σ y < M - a) :
    ∀ y ∈ Ioo 0 H, ∃ ε > 0, ∀ δ ∈ Ioo 0 ε,
      pt (σ y - δ) y ∈ interior K ∧ pt (M - σ y + δ) y ∈ interior K := by
  intro y hy
  obtain ⟨h1, h2⟩ := ha y hy
  refine ⟨σ y - a, by linarith, fun δ hδ => ⟨?_, ?_⟩⟩
  · exact mem_interior_of_rect hrect ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
      ⟨hy.1, hy.2.trans_le hH1⟩
  · exact mem_interior_of_rect hrect ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
      ⟨hy.1, hy.2.trans_le hH1⟩

/-- A rectangle with a point of `Σ` strictly inside gives `K` interior points. -/
theorem interior_nonempty_of_rect {K : Set (EuclideanSpace ℝ (Fin 2))} {σ : ℝ → ℝ} {H M a : ℝ}
    (hH : 0 < H) (hrect : ∀ x ∈ Icc a (M - a), ∀ y ∈ Icc (0 : ℝ) 1, pt x y ∈ K)
    (ha : ∀ y ∈ Ioo 0 H, a < σ y ∧ σ y < M - a) : (interior K).Nonempty :=
  ⟨_, mem_interior_of_rect hrect (ha (H / 2) ⟨by linarith, by linarith⟩)
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)⟩

/-- **Regular closedness of `K ∖ N`** (the abstract step of Proposition 20.9.1). The
hypothesis `hint` says that the points just outside `Σ`, on the same horizontal line, are
interior to `K`. -/
theorem regClosed_of_niche {K S : Set (EuclideanSpace ℝ (Fin 2))} {σ : ℝ → ℝ} {H M : ℝ}
    (hK : IsClosed K) (hKc : Convex ℝ K) (hne : (interior K).Nonempty) (hH : 0 < H)
    (hσ : ContinuousOn σ (Icc 0 H)) (hσH : σ H = M / 2)
    (hint : ∀ y ∈ Ioo 0 H, ∃ ε > 0, ∀ δ ∈ Ioo 0 ε,
      pt (σ y - δ) y ∈ interior K ∧ pt (M - σ y + δ) y ∈ interior K)
    (hS : S = K \ nicheOf σ H M) (hSc : IsClosed S) :
    closure (interior S) = S := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := by fun_prop
  -- points beside the left half of `Σ`
  have hleft : ∀ y ∈ Ioo 0 H, pt (σ y) y ∈ closure (interior S) := by
    intro y hy
    obtain ⟨ε, hε, hεi⟩ := hint y hy
    have hσy : ContinuousAt σ y := hσ.continuousAt (Icc_mem_nhds hy.1 hy.2)
    have hin : ∀ δ ∈ Ioo 0 ε, pt (σ y - δ) y ∈ interior S := by
      intro δ hδ
      rw [mem_interior_iff_mem_nhds]
      have h1 : interior K ∈ 𝓝 (pt (σ y - δ) y) := isOpen_interior.mem_nhds (hεi δ hδ).1
      have h2 : ∀ᶠ r in 𝓝 (pt (σ y - δ) y), r 0 < σ y - δ / 2 := by
        have := (hc0.tendsto (pt (σ y - δ) y)).eventually
          (Iio_mem_nhds (show (pt (σ y - δ) y) 0 < σ y - δ / 2 by
            simp only [pt_zero]; linarith [hδ.1]))
        exact this
      have h3 : ∀ᶠ r in 𝓝 (pt (σ y - δ) y), σ y - δ / 2 < σ (r 1) := by
        have e : (pt (σ y - δ) y) 1 = y := pt_one _ _
        have := (hc1.tendsto (pt (σ y - δ) y)).eventually
          (e ▸ hσy.eventually (Ioi_mem_nhds (show σ y - δ / 2 < σ y by linarith [hδ.1])))
        exact this
      filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
      rw [hS]
      exact ⟨interior_subset hr1, fun hN => by linarith [hN.2.2.1]⟩
    have ht : Tendsto (fun δ : ℝ => pt (σ y - δ) y) (𝓝[>] 0) (𝓝 (pt (σ y) y)) := by
      have : Continuous fun δ : ℝ => pt (σ y - δ) y :=
        continuous_pt (continuous_const.sub continuous_id) continuous_const
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    exact hin δ hδ
  -- points beside the right half of `Σ`
  have hright : ∀ y ∈ Ioo 0 H, pt (M - σ y) y ∈ closure (interior S) := by
    intro y hy
    obtain ⟨ε, hε, hεi⟩ := hint y hy
    have hσy : ContinuousAt σ y := hσ.continuousAt (Icc_mem_nhds hy.1 hy.2)
    have hin : ∀ δ ∈ Ioo 0 ε, pt (M - σ y + δ) y ∈ interior S := by
      intro δ hδ
      rw [mem_interior_iff_mem_nhds]
      have h1 : interior K ∈ 𝓝 (pt (M - σ y + δ) y) := isOpen_interior.mem_nhds (hεi δ hδ).2
      have h2 : ∀ᶠ r in 𝓝 (pt (M - σ y + δ) y), M - σ y + δ / 2 < r 0 := by
        have := (hc0.tendsto (pt (M - σ y + δ) y)).eventually
          (Ioi_mem_nhds (show M - σ y + δ / 2 < (pt (M - σ y + δ) y) 0 by
            simp only [pt_zero]; linarith [hδ.1]))
        exact this
      have h3 : ∀ᶠ r in 𝓝 (pt (M - σ y + δ) y), σ y - δ / 2 < σ (r 1) := by
        have e : (pt (M - σ y + δ) y) 1 = y := pt_one _ _
        have := (hc1.tendsto (pt (M - σ y + δ) y)).eventually
          (e ▸ hσy.eventually (Ioi_mem_nhds (show σ y - δ / 2 < σ y by linarith [hδ.1])))
        exact this
      filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
      rw [hS]
      exact ⟨interior_subset hr1, fun hN => by linarith [hN.2.2.2]⟩
    have ht : Tendsto (fun δ : ℝ => pt (M - σ y + δ) y) (𝓝[>] 0) (𝓝 (pt (M - σ y) y)) := by
      have : Continuous fun δ : ℝ => pt (M - σ y + δ) y :=
        continuous_pt (continuous_const.add continuous_id) continuous_const
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    exact hin δ hδ
  -- the whole of `Σ`, endpoints included, by continuity
  have hcl : closure (Ioo 0 H) = Icc 0 H := closure_Ioo hH.ne
  have hSigL : ∀ y ∈ Icc 0 H, pt (σ y) y ∈ closure (interior S) := by
    intro y hy
    have hcont : ContinuousOn (fun y => pt (σ y) y) (Icc 0 H) := by
      have : Continuous fun z : ℝ × ℝ => pt z.1 z.2 := by
        unfold AngledSofa.FiveSofa.pt; fun_prop
      exact this.comp_continuousOn (hσ.prodMk continuousOn_id)
    have := ((hcont y hy).mono Ioo_subset_Icc_self).mem_closure_image (by rw [hcl]; exact hy)
    refine closure_minimal ?_ isClosed_closure this
    rintro _ ⟨z, hz, rfl⟩
    exact hleft z hz
  have hSigR : ∀ y ∈ Icc 0 H, pt (M - σ y) y ∈ closure (interior S) := by
    intro y hy
    have hcont : ContinuousOn (fun y => pt (M - σ y) y) (Icc 0 H) := by
      have : Continuous fun z : ℝ × ℝ => pt (M - z.1) z.2 := by
        unfold AngledSofa.FiveSofa.pt; fun_prop
      exact this.comp_continuousOn (hσ.prodMk continuousOn_id)
    have := ((hcont y hy).mono Ioo_subset_Icc_self).mem_closure_image (by rw [hcl]; exact hy)
    refine closure_minimal ?_ isClosed_closure this
    rintro _ ⟨z, hz, rfl⟩
    exact hright z hz
  -- the closed region bounded by `Σ`
  set C := {p : EuclideanSpace ℝ (Fin 2) | p 1 ∈ Icc 0 H} ∩
    (fun p : EuclideanSpace ℝ (Fin 2) => (σ (p 1) - p 0, p 0 + σ (p 1) - M)) ⁻¹'
      (Iic 0 ×ˢ Iic 0) with hC
  have hCc : IsClosed C := by
    have hs : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 1 ∈ Icc 0 H} :=
      isClosed_Icc.preimage hc1
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hs (isClosed_Iic.prod isClosed_Iic)
    have hσ1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) => σ (p 1))
        {p : EuclideanSpace ℝ (Fin 2) | p 1 ∈ Icc 0 H} :=
      hσ.comp hc1.continuousOn fun p hp => hp
    exact ((hσ1.sub hc0.continuousOn).prodMk ((hc0.continuousOn.add hσ1).sub continuousOn_const))
  have hNC : nicheOf σ H M ⊆ C := fun p hp => by
    refine ⟨⟨hp.1, hp.2.1.le⟩, ?_, ?_⟩
    · show σ (p 1) - p 0 ≤ 0; linarith [hp.2.2.1]
    · show p 0 + σ (p 1) - M ≤ 0; linarith [hp.2.2.2]
  -- `K` is a convex body
  have hKcl : closure (interior K) = K := by
    rw [hKc.closure_interior_eq_closure_of_nonempty_interior hne, hK.closure_eq]
  refine subset_antisymm (closure_minimal interior_subset hSc) fun p hp => ?_
  have hp' := hp
  rw [hS] at hp'
  obtain ⟨hpK, hpN⟩ := hp'
  by_cases hpC : p ∈ C
  · obtain ⟨hy, h1, h2⟩ := hpC
    change σ (p 1) - p 0 ≤ 0 at h1
    change p 0 + σ (p 1) - M ≤ 0 at h2
    rw [← pt_eta' p]
    rcases hy.2.lt_or_eq with hlt | heq
    · have : p 0 = σ (p 1) ∨ p 0 = M - σ (p 1) := by
        by_contra hne'
        push Not at hne'
        exact hpN ⟨hy.1, hlt, lt_of_le_of_ne (by linarith) (Ne.symm hne'.1),
          lt_of_le_of_ne (by linarith) hne'.2⟩
      rcases this with e | e
      · rw [e]; exact hSigL _ hy
      · rw [e]; exact hSigR _ hy
    · have e : p 0 = σ (p 1) := by rw [heq, hσH] at h1 h2 ⊢; linarith
      rw [e]; exact hSigL _ hy
  · have h1 : p ∈ Cᶜ ∩ closure (interior K) := ⟨hpC, hKcl.symm ▸ hpK⟩
    refine closure_mono ?_ (hCc.isOpen_compl.inter_closure h1)
    refine interior_maximal ?_ (hCc.isOpen_compl.inter isOpen_interior)
    rintro q ⟨hqC, hqK⟩
    rw [hS]
    exact ⟨interior_subset hqK, fun hqN => hqC (hNC hqN)⟩

end AngledSofa.Obtuse.PatternI
