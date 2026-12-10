import SofaProof.Acute.Thm931

/-!
# Theorem 9.3.1: convex arcs parametrized by arc length

For a convex body `K` and `a < b < a + π`, the convex arc
`u^{a,b}_K = {v⁺_K(a)} ∪ ⋃_{ψ ∈ (a,b)} e_K(ψ) ∪ {v⁻_K(b)}` is a point or a rectifiable Jordan
arc from `v⁺_K(a)` to `v⁻_K(b)`, and `J(u^{a,b}_K) = ½ ∫_{(a,b)} h_K dσ_K`
(**Theorem 9.3.1**, first equality; the second is `arcJ_eq_integral_cross_vtxP` in
`SofaProof/Acute/Thm931.lean`).

The proof follows the paper. With `ℓ = σ_K((a, b))`, let `ψ(r)` be the first angle `t` with
`σ_K((a, t]) ≥ r` (`qnt`). Then `ψ` pushes Lebesgue measure on `(0, ℓ)` to `σ_K|_{(a,b)}`
(`map_qnt`). Put `X(r) = v⁺_K(a) + ∫_0^r v_{ψ(u)} du` (`arcX`).

* By Proposition 2.3.2, `X(σ((a, t])) = v⁺_K(t)` and `X(σ((a, t))) = v⁻_K(t)`
  (`arcX_plus`, `arcX_minus`). Between these values `X` runs along the edge `e_K(t)` with
  velocity `v_t` (`arcX_affine`). So `X` traces exactly the arc.
* `X` is 1-Lipschitz. Its velocity has component at least `cos((b − a)/2) > 0` along `v_m`,
  `m = (a + b)/2`, so `X` is injective (`inner_arcX_sub`).
* Off the countably many jumps of `ψ`, `X′(r) = v_{ψ(r)}` and `X(r) × v_{ψ(r)} = h_K(ψ(r))`.
  Hence `2 J(X) = ∫_0^ℓ h_K(ψ(r)) dr = ∫_{(a,b)} h_K dσ_K`.

The quantile construction is done for a general Stieltjes function `f`, with
`σ = f.measure` (section `Quantile`).

## Main results

* `AngledSofa.Acute.Arc.map_qnt`: the quantile pushes Lebesgue measure to `σ|_{(a,b)}`.
* `AngledSofa.Acute.Arc.thm931`: **Theorem 9.3.1**, the interface `Thm931`.
-/

noncomputable section

open Real Set MeasureTheory Filter Topology Function

namespace AngledSofa.Acute.Arc

section Quantile

variable (f : StieltjesFunction ℝ) (a b : ℝ)

/-- The quantile `ψ(r)`: the first angle `t ∈ [a, b]` with `f(t) − f(a) ≥ r` (and `b` if there is
none). -/
def qnt (r : ℝ) : ℝ := sInf (insert b {t | t ∈ Icc a b ∧ r ≤ f t - f a})

/-- The total mass `σ((a, b)) = f(b⁻) − f(a)`. -/
def len : ℝ := leftLim f b - f a

variable {f a b} {r : ℝ}

theorem qnt_set_bdd : BddBelow (insert b {t | t ∈ Icc a b ∧ r ≤ f t - f a}) := by
  refine ⟨min a b, ?_⟩
  rintro t (rfl | ⟨ht, -⟩)
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans ht.1

theorem qnt_le_b (r : ℝ) : qnt f a b r ≤ b := csInf_le qnt_set_bdd (mem_insert _ _)

theorem a_le_qnt (hab : a ≤ b) (r : ℝ) : a ≤ qnt f a b r := by
  refine le_csInf ⟨b, mem_insert _ _⟩ ?_
  rintro t (rfl | ⟨ht, -⟩)
  · exact hab
  · exact ht.1

theorem qnt_mono (hab : a ≤ b) : Monotone (qnt f a b) := by
  intro r₁ r₂ h
  refine csInf_le_csInf qnt_set_bdd ⟨b, mem_insert _ _⟩ ?_
  rintro t (rfl | ⟨ht, hr⟩)
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨ht, h.trans hr⟩

theorem len_nonneg (hab : a < b) : 0 ≤ len f a b := by
  have := f.mono.le_leftLim hab; unfold len; linarith

theorem len_le : len f a b ≤ f b - f a := by
  have := f.mono.leftLim_le (le_refl b); unfold len; linarith

/-- The quantile attains its defining inequality. -/
theorem le_qnt_sub (hab : a < b) {r : ℝ} (hr : r ≤ f b - f a) :
    r ≤ f (qnt f a b r) - f a := by
  set q := qnt f a b r
  have hqb : q ≤ b := qnt_le_b r
  rcases hqb.lt_or_eq with hlt | heq
  · by_contra hcon
    push Not at hcon
    -- right continuity at `q`
    have hrc := f.right_continuous q
    have hev : ∀ᶠ t in 𝓝[≥] q, f t - f a < r :=
      (hrc.sub_const (f a)).eventually (gt_mem_nhds hcon)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 hev)
    have hlow : min (q + δ / 2) b ≤ q := by
      refine le_csInf ⟨b, mem_insert _ _⟩ ?_
      rintro t (rfl | ⟨ht, htr⟩)
      · exact min_le_right _ _
      · by_contra h'
        push Not at h'
        have hqt : q ≤ t := csInf_le qnt_set_bdd (mem_insert_of_mem _ ⟨ht, htr⟩)
        have hdist : dist t q < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          have := min_le_left (q + δ / 2) b
          linarith
        have := hball hdist hqt
        linarith
    have : q < min (q + δ / 2) b := lt_min (by linarith) hlt
    linarith
  · rw [heq]; exact hr

/-- **The Galois connection of the quantile**: for `0 < r ≤ f(b) − f(a)` and `t ∈ [a, b]`,
`ψ(r) ≤ t ↔ r ≤ f(t) − f(a)`. -/
theorem qnt_le_iff (hab : a < b) {r t : ℝ} (hr : r ≤ f b - f a) (ht : t ∈ Icc a b) :
    qnt f a b r ≤ t ↔ r ≤ f t - f a := by
  constructor
  · intro h
    have := le_qnt_sub hab hr
    have := f.mono h
    linarith
  · intro h
    exact csInf_le qnt_set_bdd (mem_insert_of_mem _ ⟨ht, h⟩)

theorem a_lt_qnt (hab : a < b) {r : ℝ} (hr0 : 0 < r) : a < qnt f a b r := by
  rcases le_or_gt r (f b - f a) with hr | hr
  · have h1 := a_le_qnt hab.le (f := f) r
    rcases h1.lt_or_eq with h | h
    · exact h
    · have := le_qnt_sub hab hr
      rw [← h] at this
      linarith
  · have : qnt f a b r = b := by
      refine le_antisymm (qnt_le_b r) (le_csInf ⟨b, mem_insert _ _⟩ ?_)
      rintro t (rfl | ⟨ht, htr⟩)
      · exact le_rfl
      · have := f.mono ht.2; linarith
    rw [this]; exact hab

/-- Below the total mass the quantile stays below `b`. -/
theorem qnt_lt_b (hab : a < b) {r : ℝ} (hr : r < len f a b) : qnt f a b r < b := by
  have hlim := f.mono.tendsto_leftLim b
  have hev : ∀ᶠ t in 𝓝[<] b, r + f a < f t :=
    hlim.eventually (lt_mem_nhds (by unfold len at hr; linarith))
  obtain ⟨t, htr, hta⟩ := ((hev.and (Ioo_mem_nhdsLT hab)).exists)
  have hr' : r ≤ f b - f a := hr.le.trans len_le
  exact lt_of_le_of_lt ((qnt_le_iff hab hr' ⟨hta.1.le, hta.2.le⟩).2 (by linarith)) hta.2

/-- Strictly below the left limit at `t`, the quantile is below `t`. -/
theorem qnt_lt_of_lt_leftLim (hab : a < b) {r t : ℝ} (hr : r ≤ f b - f a) (hat : a < t)
    (htb : t ≤ b) (h : r < leftLim f t - f a) : qnt f a b r < t := by
  have hlim := f.mono.tendsto_leftLim t
  have hev : ∀ᶠ s in 𝓝[<] t, r + f a < f s := hlim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨s, hsr, hs⟩ := ((hev.and (Ioo_mem_nhdsLT hat)).exists)
  exact lt_of_le_of_lt ((qnt_le_iff hab hr ⟨hs.1.le, by linarith [hs.2]⟩).2 (by linarith)) hs.2

/-- Below `t`, the quantile has `r ≤ f(t⁻) − f(a)`. -/
theorem le_leftLim_of_qnt_lt (hab : a < b) {r t : ℝ} (hr : r ≤ f b - f a)
    (h : qnt f a b r < t) : r ≤ leftLim f t - f a := by
  have h1 := le_qnt_sub hab hr
  have h2 := f.mono.le_leftLim h
  linarith

theorem measurable_qnt (hab : a ≤ b) : Measurable (qnt f a b) := (qnt_mono hab).measurable

/-- **The quantile pushes Lebesgue measure on `(0, ℓ)` to `σ|_{(a,b)}`.** -/
theorem map_qnt (hab : a < b) :
    Measure.map (qnt f a b) (volume.restrict (Ioo 0 (len f a b))) =
      f.measure.restrict (Ioo a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (len f a b))) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply (measurable_qnt hab.le) measurableSet_Iic,
    Measure.restrict_apply (measurable_qnt hab.le measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  have hl0 := len_nonneg hab (f := f)
  rcases lt_or_ge t a with hta | hta
  · have h1 : qnt f a b ⁻¹' Iic t ∩ Ioo 0 (len f a b) = ∅ := by
      ext r
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false,
        not_and]
      intro h hr0 _
      have := a_lt_qnt hab hr0 (f := f)
      linarith
    have h2 : Iic t ∩ Ioo a b = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    rw [h1, h2, measure_empty, measure_empty]
  rcases lt_or_ge t b with htb | htb
  · -- `a ≤ t < b`
    have hc : f t - f a ≤ len f a b := by
      have := f.mono.le_leftLim htb; unfold len; linarith
    have hsub1 : Ioo 0 (f t - f a) ⊆ qnt f a b ⁻¹' Iic t ∩ Ioo 0 (len f a b) := by
      intro r hr
      refine ⟨?_, hr.1, lt_of_lt_of_le hr.2 hc⟩
      exact (qnt_le_iff hab (by linarith [hr.2, len_le (f := f) (a := a) (b := b)])
        ⟨hta, htb.le⟩).2 hr.2.le
    have hsub2 : qnt f a b ⁻¹' Iic t ∩ Ioo 0 (len f a b) ⊆ Ioc 0 (f t - f a) := by
      rintro r ⟨hq, hr0, hrl⟩
      exact ⟨hr0, (qnt_le_iff hab (by linarith [len_le (f := f) (a := a) (b := b)])
        ⟨hta, htb.le⟩).1 hq⟩
    have h3 : Iic t ∩ Ioo a b = Ioc a t := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [h3, StieltjesFunction.measure_Ioc]
    refine le_antisymm ((measure_mono hsub2).trans (by simp)) ?_
    exact (by simp : ENNReal.ofReal (f t - f a) ≤ volume (Ioo 0 (f t - f a))).trans
      (measure_mono hsub1)
  · -- `t ≥ b`
    have h1 : qnt f a b ⁻¹' Iic t ∩ Ioo 0 (len f a b) = Ioo 0 (len f a b) := by
      refine inter_eq_right.2 fun r _ => ?_
      exact (qnt_le_b r).trans htb
    have h2 : Iic t ∩ Ioo a b = Ioo a b := inter_eq_right.2 fun x hx => by
      simp only [mem_Iic]; linarith [hx.2]
    rw [h1, h2, StieltjesFunction.measure_Ioo, Real.volume_Ioo, sub_zero]
    rfl

end Quantile

section Arc

open Sofa
open scoped RealInnerProductSpace

variable {K : Set ℝ²} {f : StieltjesFunction ℝ} {a b t : ℝ}

/-- The arc-length parametrization `X(r) = v⁺_K(a) + ∫_0^r v_{ψ(u)} du` (proof of
Theorem 9.3.1). -/
def arcX (K : Set ℝ²) (f : StieltjesFunction ℝ) (a b r : ℝ) : ℝ² :=
  vtxP K a + ∫ u in (0 : ℝ)..r, v (qnt f a b u)

theorem measurable_v_qnt (hab : a ≤ b) : Measurable fun u => v (qnt f a b u) :=
  continuous_v.measurable.comp (measurable_qnt (f := f) hab)

theorem intervalIntegrable_v_qnt (hab : a ≤ b) (c d : ℝ) :
    IntervalIntegrable (fun u => v (qnt f a b u)) volume c d := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) (by rw [uIoc]; exact measure_Ioc_lt_top.ne)
    (measurable_v_qnt hab).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [norm_v]

/-- Transfer of set integrals along the quantile. -/
theorem setIntegral_qnt (hab : a < b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Continuous g) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ r in qnt f a b ⁻¹' s ∩ Ioo 0 (len f a b), g (qnt f a b r) =
      ∫ y in s ∩ Ioo a b, g y ∂f.measure := by
  have h := setIntegral_map (μ := volume.restrict (Ioo 0 (len f a b))) hs
    hg.aestronglyMeasurable (measurable_qnt (f := f) hab.le).aemeasurable
  rw [map_qnt hab, Measure.restrict_restrict hs, Measure.restrict_restrict
    (measurable_qnt (f := f) hab.le hs)] at h
  exact h.symm

theorem ae_eq_of_squeeze {A : Set ℝ} {c : ℝ} (h1 : Ioo 0 c ⊆ A) (h2 : A ⊆ Ioc 0 c) :
    A =ᵐ[volume] Ioc 0 c := by
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.2 h2, measure_empty]
  · refine measure_mono_null (fun x hx => ?_) (measure_singleton c)
    rcases hx with ⟨⟨hx0, hxc⟩, hxA⟩
    rcases hxc.lt_or_eq with h | h
    · exact absurd (h1 ⟨hx0, h⟩) hxA
    · exact h

variable (hK : IsCompact K) (hne : K.Nonempty) (hf : sigmaK K = f.measure)
include hK hne hf

theorem edgeLength_eq (t : ℝ) : edgeLength K t = f t - leftLim f t := by
  have h1 := sigmaK_singleton hK hne t
  rw [hf, f.measure_singleton] at h1
  have h2 := edgeLength_nonneg hK hne t
  have h3 : 0 ≤ f t - leftLim f t := by have := f.mono.leftLim_le (le_refl t); linarith
  exact (ENNReal.ofReal_eq_ofReal_iff h2 h3).1 h1.symm

/-- `v⁻_K(t) = v⁺_K(a) + ∫_{(a,t)} v dσ_K` (Proposition 2.3.2 and Lemma 2.2.1). -/
theorem vtxM_eq (hat : a < t) : vtxM K t = vtxP K a + ∫ y in Ioo a t, v y ∂f.measure := by
  have h1 := vtxP_sub_eq_setIntegral hK hne hat.le
  have hI : IntegrableOn v (Ioc a t) f.measure := hf ▸ integrableOn_v K a t
  rw [hf, ← Ioo_insert_right hat, insert_eq, union_comm,
    setIntegral_union (disjoint_left.2 fun x hx hx' => by
      simp only [mem_Ioo] at hx; rw [mem_singleton_iff.1 hx'] at hx; exact lt_irrefl t hx.2)
      (measurableSet_singleton t) (hI.mono_set Ioo_subset_Ioc_self)
      (hI.mono_set (singleton_subset_iff.2 ⟨hat, le_rfl⟩)),
    integral_singleton] at h1
  have h2 := vtxP_sub_vtxM K t
  have h3 : f.measure.real {t} = edgeLength K t := by
    rw [measureReal_def, ← hf, sigmaK_singleton hK hne,
      ENNReal.toReal_ofReal (edgeLength_nonneg hK hne t)]
  rw [h3] at h1
  have : vtxM K t = vtxP K t - edgeLength K t • v t := by rw [← h2]; abel
  rw [this]
  have : vtxP K t = vtxP K a + ((∫ y in Ioo a t, v y ∂f.measure) + edgeLength K t • v t) := by
    rw [← h1]; abel
  rw [this]; abel

theorem arcX_plus (hab : a < b) {t : ℝ} (hat : a ≤ t) (htb : t < b) :
    arcX K f a b (f t - f a) = vtxP K t := by
  have hc0 : 0 ≤ f t - f a := sub_nonneg.2 (f.mono hat)
  have hcl : f t - f a ≤ len f a b := by
    have := f.mono.le_leftLim htb; unfold len; linarith
  have hfb : f t - f a ≤ f b - f a := hcl.trans len_le
  have hA : ((qnt f a b) ⁻¹' (Iic t) ∩ Ioo 0 (len f a b) : Set ℝ) =ᵐ[volume]
      (Ioc 0 (f t - f a) : Set ℝ) := by
    refine ae_eq_of_squeeze (fun r hr => ?_) ?_
    · exact ⟨(qnt_le_iff hab (by linarith [hr.2]) ⟨hat, htb.le⟩).2 hr.2.le, hr.1,
        lt_of_lt_of_le hr.2 hcl⟩
    · rintro r ⟨hq, hr0, hrl⟩
      exact ⟨hr0, (qnt_le_iff hab (by linarith [len_le (f := f) (a := a) (b := b)])
        ⟨hat, htb.le⟩).1 hq⟩
  have hI : Iic t ∩ Ioo a b = Ioc a t := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  unfold arcX
  rw [intervalIntegral.integral_of_le hc0, ← setIntegral_congr_set hA,
    setIntegral_qnt hab continuous_v measurableSet_Iic, hI, ← hf,
    ← vtxP_sub_eq_setIntegral hK hne hat]
  abel

omit hK hne hf in
theorem leftLim_sub_le_len {t : ℝ} (htb : t ≤ b) :
    leftLim f t - f a ≤ len f a b := by
  unfold len
  rcases htb.lt_or_eq with h | h
  · have h1 := f.mono.leftLim_le (le_refl t)
    have h2 := f.mono.le_leftLim h
    linarith
  · rw [h]

theorem arcX_minus (hab : a < b) {t : ℝ} (hat : a < t) (htb : t ≤ b) :
    arcX K f a b (leftLim f t - f a) = vtxM K t := by
  have hc0 : 0 ≤ leftLim f t - f a := sub_nonneg.2 (f.mono.le_leftLim hat)
  have hcl := leftLim_sub_le_len (f := f) (a := a) (b := b) htb
  have hfb := hcl.trans (len_le (f := f) (a := a) (b := b))
  have hA : ((qnt f a b) ⁻¹' (Iio t) ∩ Ioo 0 (len f a b) : Set ℝ) =ᵐ[volume]
      (Ioc 0 (leftLim f t - f a) : Set ℝ) := by
    refine ae_eq_of_squeeze (fun r hr => ?_) ?_
    · exact ⟨qnt_lt_of_lt_leftLim hab (by linarith [hr.2]) hat htb hr.2, hr.1,
        lt_of_lt_of_le hr.2 hcl⟩
    · rintro r ⟨hq, hr0, hrl⟩
      exact ⟨hr0, le_leftLim_of_qnt_lt hab (by linarith [len_le (f := f) (a := a) (b := b)]) hq⟩
  have hI : Iio t ∩ Ioo a b = Ioo a t := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  unfold arcX
  rw [intervalIntegral.integral_of_le hc0, ← setIntegral_congr_set hA,
    setIntegral_qnt hab continuous_v measurableSet_Iio, hI, vtxM_eq hK hne hf hat]

/-- On `[σ((a, t)), σ((a, t])]` the curve runs along the edge `e_K(t)` with velocity `v_t`. -/
theorem arcX_affine (hab : a < b) {t r : ℝ} (hat : a < t) (htb : t < b)
    (h1 : leftLim f t - f a ≤ r) (h2 : r ≤ f t - f a) :
    arcX K f a b r = vtxM K t + (r - (leftLim f t - f a)) • v t := by
  have hc0 : 0 ≤ leftLim f t - f a := sub_nonneg.2 (f.mono.le_leftLim hat)
  have hcl : f t - f a ≤ len f a b := by
    have := f.mono.le_leftLim htb; unfold len; linarith
  have hfb : f t - f a ≤ f b - f a := hcl.trans len_le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_v_qnt (f := f) hab.le 0 (leftLim f t - f a))
    (intervalIntegrable_v_qnt (f := f) hab.le (leftLim f t - f a) r)
  have hconst : ∫ u in (leftLim f t - f a)..r, v (qnt f a b u) =
      ∫ u in (leftLim f t - f a)..r, v t := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le h1] at hx
    have hxb : x ≤ f b - f a := by linarith [hx.2]
    have hq : qnt f a b x = t := by
      refine le_antisymm ((qnt_le_iff hab hxb ⟨hat.le, htb.le⟩).2 (by linarith [hx.2])) ?_
      by_contra hlt
      push Not at hlt
      have := le_leftLim_of_qnt_lt hab hxb hlt
      linarith [hx.1]
    rw [hq]
  have hm := arcX_minus hK hne hf hab hat htb.le
  unfold arcX at hm ⊢
  rw [← hsplit, hconst, intervalIntegral.integral_const, ← add_assoc, hm]

omit hK hne hf in
/-- For `0 < r < ℓ` the quantile `t = ψ(r)` lies in `(a, b)` and
`σ((a, t)) ≤ r ≤ σ((a, t])`. -/
theorem qnt_bracket (hab : a < b) {r : ℝ} (hr0 : 0 < r) (hrl : r < len f a b) :
    a < qnt f a b r ∧ qnt f a b r < b ∧ leftLim f (qnt f a b r) - f a ≤ r ∧
      r ≤ f (qnt f a b r) - f a := by
  have hfb : r ≤ f b - f a := hrl.le.trans len_le
  have ha := a_lt_qnt hab hr0 (f := f)
  have hb := qnt_lt_b hab hrl (f := f)
  refine ⟨ha, hb, ?_, le_qnt_sub hab hfb⟩
  by_contra h
  push Not at h
  have := qnt_lt_of_lt_leftLim hab hfb ha hb.le h
  exact lt_irrefl _ this

omit hK hne hf in
theorem mem_segment_add_smul (x d : ℝ²) {E l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ E) :
    x + l • d ∈ segment ℝ x (x + E • d) := by
  rw [segment_eq_image']
  rcases (h0.trans h1).lt_or_eq with hE | hE
  · refine ⟨l / E, ⟨div_nonneg h0 hE.le, (div_le_one hE).2 h1⟩, ?_⟩
    simp only [add_sub_cancel_left, smul_smul]
    rw [div_mul_cancel₀ _ hE.ne']
  · have : l = 0 := by linarith
    subst this
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

omit hK hne hf in
theorem exists_of_mem_segment_add_smul {x d z : ℝ²} {E : ℝ} (hE : 0 ≤ E)
    (hz : z ∈ segment ℝ x (x + E • d)) : ∃ l ∈ Icc 0 E, z = x + l • d := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  refine ⟨θ * E, ⟨mul_nonneg h0 hE, by nlinarith⟩, ?_⟩
  simp only [add_sub_cancel_left, smul_smul]

theorem vtxP_eq_vtxM_add (t : ℝ) :
    vtxP K t = vtxM K t + (f t - f a - (leftLim f t - f a)) • v t := by
  rw [show f t - f a - (leftLim f t - f a) = edgeLength K t by
    rw [edgeLength_eq hK hne hf]; ring, ← vtxP_sub_vtxM]
  abel

theorem arcX_mem_edge (hc : Convex ℝ K) (hab : a < b) {r : ℝ} (hr0 : 0 < r)
    (hrl : r < len f a b) : arcX K f a b r ∈ edge K (qnt f a b r) := by
  obtain ⟨ha, hb, h1, h2⟩ := qnt_bracket hab hr0 hrl (f := f)
  rw [edge_eq_segment hK hne hc, arcX_affine hK hne hf hab ha hb h1 h2,
    vtxP_eq_vtxM_add hK hne hf (a := a)]
  exact mem_segment_add_smul _ _ (by linarith) (by linarith)

omit hK hne hf in
theorem lipschitz_arcX (hab : a ≤ b) : LipschitzWith 1 (arcX K f a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, arcX, arcX, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_v_qnt hab 0 x)
      (intervalIntegrable_v_qnt hab 0 y), NNReal.coe_one, one_mul, Real.dist_eq]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
    (f := fun u => v (qnt f a b u)) (C := 1) fun u _ => by rw [norm_v]
  rw [one_mul] at this
  exact this

omit hK hne hf in
theorem inner_v_v (s t : ℝ) : ⟪v s, v t⟫ = cos (t - s) := by
  rw [inner_eq, cos_sub]; simp only [v_coord_zero, v_coord_one]; ring

omit hK hne hf in
/-- The tangent `v_{ψ(u)}` has a component at least `cos((b − a)/2)` along `v_m`. -/
theorem inner_arcX_sub (hab : a < b) (hba : b < a + π) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    (r₂ - r₁) * cos ((b - a) / 2) ≤
      ⟪v ((a + b) / 2), arcX K f a b r₂ - arcX K f a b r₁⟫ := by
  rw [arcX, arcX, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_v_qnt hab.le 0 r₂)
      (intervalIntegrable_v_qnt hab.le 0 r₁)]
  have hcomm := (innerSL ℝ (v ((a + b) / 2))).intervalIntegral_comp_comm
    (intervalIntegrable_v_qnt (f := f) hab.le r₁ r₂)
  simp only [innerSL_apply_apply] at hcomm
  have hconst : ∫ _ in r₁..r₂, cos ((b - a) / 2) = (r₂ - r₁) * cos ((b - a) / 2) := by simp
  have hI := intervalIntegrable_v_qnt (f := f) hab.le r₁ r₂
  rw [← hcomm, ← hconst]
  refine intervalIntegral.integral_mono_on h intervalIntegrable_const
    ⟨hI.1.const_inner _, hI.2.const_inner _⟩ fun x _ => ?_
  rw [inner_v_v, ← cos_abs (qnt f a b x - (a + b) / 2)]
  have h1 := a_le_qnt hab.le (f := f) x
  have h2 := qnt_le_b (f := f) (a := a) (b := b) x
  refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
  rw [abs_le]; constructor <;> linarith


omit hK hne hf in
theorem acuteCross_v (p : ℝ²) (t : ℝ) : Acute.cross p (v t) = ⟪p, u t⟫ := by
  rw [inner_eq]; simp only [Acute.cross, v_coord_zero, v_coord_one, u_coord_zero, u_coord_one]
  ring

omit hK hne hf in
/-- **Theorem 9.3.1** (first equality). For a convex body `K` and `a < b < a + π`, the convex arc
`u^{a,b}_K` is a point or a rectifiable Jordan arc from `v⁺_K(a)` to `v⁻_K(b)`, parametrized by
arc length, and `J(u^{a,b}_K) = ½ ∫_{(a,b)} h_K dσ_K`. The parametrization is
`X(r) = v⁺_K(a) + ∫_0^r v_{ψ(u)} du` on `[0, σ_K((a, b))]`, where `ψ` is the quantile of
`σ_K` on `(a, b)`. -/
theorem thm931 : Thm931 := by
  intro K a b hKb hab hba
  have hK := hKb.isCompact
  have hne := hKb.nonempty
  set f := arcSF hK hne
  have hf : sigmaK K = f.measure := sigmaK_eq hK hne
  set ℓ := len f a b with hℓ
  have hℓ0 : 0 ≤ ℓ := len_nonneg hab
  have hX0 : arcX K f a b 0 = vtxP K a := by simp [arcX]
  have hXℓ : arcX K f a b ℓ = vtxM K b := arcX_minus hK hne hf hab hab le_rfl
  refine ⟨ℓ, arcX K f a b, hℓ0, lipschitz_arcX hab.le, ?_, hX0, hXℓ, ?_, ?_⟩
  · -- the image is the convex arc
    ext z
    simp only [convexArc, mem_union, mem_singleton_iff, mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨r, ⟨hr0, hrl⟩, rfl⟩
      rcases hr0.lt_or_eq with hr0 | hr0
      · rcases hrl.lt_or_eq with hrl | hrl
        · obtain ⟨ha, hb, -, -⟩ := qnt_bracket hab hr0 hrl (f := f)
          exact Or.inl (Or.inr ⟨qnt f a b r, ⟨ha, hb⟩,
            arcX_mem_edge hK hne hf hKb.convex hab hr0 hrl⟩)
        · exact Or.inr (hrl ▸ hXℓ)
      · exact Or.inl (Or.inl (hr0 ▸ hX0))
    · rintro ((rfl | ⟨t, ⟨hat, htb⟩, hz⟩) | rfl)
      · exact ⟨0, ⟨le_rfl, hℓ0⟩, hX0⟩
      · rw [edge_eq_segment hK hne hKb.convex, vtxP_eq_vtxM_add hK hne hf (a := a)] at hz
        have hE : 0 ≤ f t - f a - (leftLim f t - f a) := by
          have := f.mono.leftLim_le (le_refl t); linarith
        obtain ⟨l, ⟨hl0, hlE⟩, rfl⟩ := exists_of_mem_segment_add_smul hE hz
        have hc0 : 0 ≤ leftLim f t - f a := sub_nonneg.2 (f.mono.le_leftLim hat)
        have hcl : f t - f a ≤ ℓ := by
          have := f.mono.le_leftLim htb; rw [hℓ]; unfold len; linarith
        refine ⟨leftLim f t - f a + l, ⟨by linarith, by linarith⟩, ?_⟩
        rw [arcX_affine hK hne hf hab hat htb (by linarith) (by linarith)]
        congr 2; ring
      · exact ⟨ℓ, ⟨hℓ0, le_rfl⟩, hXℓ⟩
  · -- injectivity
    right
    intro r₁ _ r₂ _ heq
    by_contra hne'
    have hC : 0 < cos ((b - a) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hne' with h | h
    · have := inner_arcX_sub (K := K) (f := f) hab hba h.le
      rw [heq, sub_self, inner_zero_right] at this
      nlinarith
    · have := inner_arcX_sub (K := K) (f := f) hab hba h.le
      rw [heq, sub_self, inner_zero_right] at this
      nlinarith
  · -- the curve-area functional
    have hD := (qnt_mono (f := f) hab.le).countable_not_continuousAt
    have hderiv : ∀ r, ContinuousAt (qnt f a b) r →
        HasDerivAt (arcX K f a b) (v (qnt f a b r)) r := fun r hr =>
      (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_v_qnt hab.le 0 r)
        (measurable_v_qnt (f := f) hab.le).stronglyMeasurable.stronglyMeasurableAtFilter
        (continuous_v.continuousAt.comp hr)).const_add _
    rw [curveJ, arcJ]
    congr 1
    rw [intervalIntegral.integral_congr_ae (g := fun r => supportFn K (qnt f a b r)) ?_]
    · rw [intervalIntegral.integral_of_le hℓ0, integral_Ioc_eq_integral_Ioo]
      have h := setIntegral_qnt (f := f) hab (continuous_supportFn hK hne) MeasurableSet.univ
      rw [preimage_univ, univ_inter, univ_inter] at h
      rw [h, hf]
    · filter_upwards [(hD.insert ℓ).ae_notMem volume] with r hr hrI
      rw [uIoc_of_le hℓ0] at hrI
      have hrl : r < ℓ := lt_of_le_of_ne hrI.2 fun h => hr (h ▸ mem_insert _ _)
      have hc : ContinuousAt (qnt f a b) r := by
        by_contra h; exact hr (mem_insert_of_mem _ h)
      rw [(hderiv r hc).deriv, acuteCross_v]
      have hm := arcX_mem_edge hK hne hf hKb.convex hab hrI.1 hrl
      exact hm.2

end Arc

end AngledSofa.Acute.Arc
