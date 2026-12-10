import SofaProof.Obtuse.PatternI.C2073Lost

/-!
# Lemma 20.7.3: the area comparison

"Use the supporting hallways of `S_K ∪ D_ε`. Keep the points of this union above or on the line
`z₂ = ε` that survive every new wedge. The resulting compact set translates down into `S_I`, so
its area cannot exceed `|S_K|`."

* `kept θ K η ε`: the kept set. `volume_kept_le`: it translates down by `ε` into `S_I`, so its
  area is at most `µ*_I`.
* `key_ineq`: since the layer survives, `|D_ε ∩ {z₂ > 1}| ≤ |S_K ∩ {z₂ < ε}| + |L_ε|`, where
  `L_ε` is the set of old points with `z₂ ≥ ε` lost to the new wedges.
* `lost_subset`: `L_ε` lies in two rectangles of height `O_η(ε)` and width `δ + O_η(ε)`, for
  every `δ ∈ (0, η]` and small `ε`. This replaces the dominated convergence argument of the
  paper by a direct estimate: at the left end every lost point has `z₁ > T_{L,1} + η`,
  `z₂ = O_η(ε)` and `A_{(z₁,0)}(0) = O_η(ε)`, and it lies within `δ` of a surviving floor point,
  which has `A_{(x,0)}(0) ≥ 0` (`floor_beta`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace L2073

variable {θ η ε : ℝ} {K : Set ℝ²}

/-- The kept set: the points of `S_K ∪ D_ε` on or above `z₂ = ε` that survive every wedge of
`K ∪ D_ε`. -/
def kept (θ : ℝ) (K : Set ℝ²) (η ε : ℝ) : Set ℝ² :=
  ((K \ nicheI θ K ∪ layer K η ε) ∩ {z | ε ≤ z 1}) \ nicheI θ (raised K η ε)

/-- "The resulting compact set translates down into `S_I`, so its area cannot exceed
`|S_K|`." -/
theorem volume_kept_le (h0 : 0 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hε : 0 ≤ ε) :
    volume (kept θ K η ε) ≤ muI θ := by
  set X := kept θ K η ε with hX_def
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hθπ).ne'
  have hY := isCompact_raised hK η ε
  have hXc : IsCompact X := by
    refine (((hK.isCompact.diff (isOpen_nicheI θ K)).union
      (isCompact_layer K η ε)).inter_right ?_).diff (isOpen_nicheI θ _)
    exact isClosed_le continuous_const (by fun_prop)
  have hXY : X ⊆ raised K η ε := fun z hz => by
    rcases hz.1.1 with h | h
    · exact Or.inl h.1
    · exact Or.inr h
  set v : ℝ² := !₂[0, -ε] with hv
  have hmem : (· + v) '' X ∈ classI θ := by
    refine ⟨hXc.image (by fun_prop), ?_, fun t ht => ⟨outerC θ (raised K η ε) t + v, ?_⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      have h1 : ε ≤ z 1 := hz.1.2
      have h2 : z 1 ≤ 1 + ε := by
        rcases hz.1.1 with h | h
        · linarith [(hK.subset h.1).2]
        · exact h.2.2
      have e : (z + v) 1 = z 1 - ε := by
        rw [PiLp.add_apply, hv, pt_one]; ring
      show 0 ≤ (z + v) 1 ∧ (z + v) 1 ≤ 1
      rw [e]
      constructor <;> linarith
    · apply translate_mem_hallAt
      rw [← suppHall_eq_hallAt hs]
      intro z hz
      exact ⟨subset_QplusSθ hY θ t (hXY hz), fun hw => hz.2 (mem_iUnion₂.2 ⟨t, ht, hw⟩)⟩
  have := volume_le_muI hmem
  rwa [volume_translate] at this

/-- The upper half `D_ε ∩ {z₂ > 1}` of the layer. -/
def upper (K : Set ℝ²) (η ε : ℝ) : Set ℝ² :=
  L2021.rect (Icc (topL K + η) (topR K - η)) (Ioc 1 (1 + ε))

/-- The old points on or above `z₂ = ε` that are lost to the new wedges. -/
def lost (θ : ℝ) (K : Set ℝ²) (η ε : ℝ) : Set ℝ² :=
  (K \ nicheI θ K ∩ {z | ε ≤ z 1}) ∩ nicheI θ (raised K η ε)

theorem volume_upper (η ε : ℝ) :
    volume (upper K η ε) = ENNReal.ofReal (topLen K - 2 * η) * ENNReal.ofReal ε := by
  rw [upper, L2021.volume_rect, Real.volume_Icc, Real.volume_Ioc, topLen]
  congr 2 <;> ring

/-- **The area comparison.** If the layer survives, then
`|D_ε ∩ {z₂ > 1}| ≤ |S_K ∩ {z₂ < ε}| + |L_ε|`. -/
theorem key_ineq (hK : IsCapI θ K)
    (hX : volume (kept θ K η ε) ≤ volume (K \ nicheI θ K)) (hε1 : ε ≤ 1)
    (hsurv : ∀ d ∈ layer K η ε, d ∉ nicheI θ (raised K η ε)) :
    volume (upper K η ε) ≤
      volume (K \ nicheI θ K ∩ {z | z 1 < ε}) + volume (lost θ K η ε) := by
  set SK := K \ nicheI θ K with hSK
  set A := SK ∩ {z : ℝ² | ε ≤ z 1} with hA
  set L := lost θ K η ε with hL
  set B := upper K η ε with hB
  have hsub : A \ L ∪ B ⊆ kept θ K η ε := by
    rintro z (⟨hzA, hzL⟩ | hzB)
    · refine ⟨⟨Or.inl hzA.1, hzA.2⟩, fun hn => hzL ⟨hzA, hn⟩⟩
    · have hzD : z ∈ layer K η ε := ⟨hzB.1, ⟨hzB.2.1.le, hzB.2.2⟩⟩
      exact ⟨⟨Or.inr hzD, show ε ≤ z 1 by linarith [hzB.2.1]⟩, hsurv z hzD⟩
  have hdisj : Disjoint (A \ L) B := by
    rw [Set.disjoint_left]
    rintro z ⟨hzA, -⟩ hzB
    have := (hK.subset hzA.1.1).2
    have := hzB.2.1
    linarith
  have hBm : MeasurableSet B := measurableSet_rect measurableSet_Icc measurableSet_Ioc
  have h1 : volume (A \ L) + volume B ≤ volume SK := by
    rw [← measure_union hdisj hBm]
    exact (measure_mono hsub).trans hX
  have h2 : volume SK ≤ volume (SK ∩ {z | z 1 < ε}) + volume A := by
    refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
    rcases lt_or_ge (z 1) ε with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have h3 : volume A ≤ volume (A \ L) + volume L := by
    refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
    by_cases h : z ∈ L
    · exact Or.inr h
    · exact Or.inl ⟨hz, h⟩
  have hfin : volume (A \ L) ≠ ⊤ :=
    (measure_mono (fun z hz => hz.1.1.1)).trans_lt hK.isCompact.measure_lt_top |>.ne
  refine ENNReal.le_of_add_le_add_left hfin ?_
  calc volume (A \ L) + volume B ≤ volume (SK ∩ {z | z 1 < ε}) + volume A := h1.trans h2
    _ ≤ volume (SK ∩ {z | z 1 < ε}) + (volume (A \ L) + volume L) := by gcongr
    _ = volume (A \ L) + (volume (SK ∩ {z | z 1 < ε}) + volume L) := by ring

/-! ## The lost points lie in two thin rectangles -/

/-- **The lost points.** For `δ ∈ (0, η]` with the compactness constant `c` of `floor_near`,
and `ε` small, every lost point lies in one of two rectangles of height `Hε` and width
`δ + Cε`, centered near the abscissae where `A_{(x,0)}(0)` and `B_{(x,0)}(θ)` vanish. -/
theorem lost_subset (h0 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K)
    {R : ℝ} (hR : ∀ k ∈ K, |k 0| ≤ R) (hR0 : 0 ≤ R) (hη : 0 < η) (hε : 0 < ε)
    (hεc : ε ≤ η * -cos θ) {δ c : ℝ} (hδη : δ ≤ η)
    (hc : ∀ z ∈ K \ nicheI θ K, z 1 < c →
      ∃ x, (!₂[x, 0] : ℝ²) ∈ K \ nicheI θ K ∧ |z 0 - x| < δ)
    (hεcη : (2 * R + η) * ε ≤ c * η) :
    lost θ K η ε ⊆
      L2021.rect (Icc ((supportFn K (al θ 0) - 1) / sin θ - δ)
          ((supportFn K (al θ 0) - 1) / sin θ + (6 * R + 4 + η) / (η * sin θ) * ε))
          (Icc 0 ((2 * R + η) / η * ε)) ∪
        L2021.rect (Icc (-(supportFn K (be θ) - 1) / sin θ - (6 * R + 4 + η) / (η * sin θ) * ε)
          (-(supportFn K (be θ) - 1) / sin θ + δ)) (Icc 0 ((2 * R + η) / η * ε)) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hηs : 0 < η * sin θ := mul_pos hη hs
  rintro z ⟨⟨hzS, hz1⟩, hzN⟩
  have hzP := hK.subset hzS.1
  have hheight : ∀ h : z 1 * η < (2 * R + η) * ε,
      z 1 ∈ Icc 0 ((2 * R + η) / η * ε) ∧ z 1 < c := fun h => by
    refine ⟨⟨hzP.1, ?_⟩, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
    · have : z 1 * η < c * η := by linarith
      exact lt_of_mul_lt_mul_right this hη.le
  rcases lost_cases h0 hθπ hK hR hR0 hη hε hεc hzS hz1 hzN with
    ⟨hL1, hL2, hL3⟩ | ⟨hR1, hR2, hR3⟩
  · left
    obtain ⟨hzh, hzc⟩ := hheight hL2
    refine ⟨⟨?_, ?_⟩, hzh⟩
    · -- `z₁ ≥ x₀ − δ`, since a surviving floor point near `z₁` has `A_{(x,0)}(0) ≥ 0`
      by_contra hlt
      push Not at hlt
      obtain ⟨x, hxS, hxd⟩ := hc z hzS hzc
      obtain ⟨hxd1, hxd2⟩ := abs_lt.1 hxd
      have hxT : topL K < x := by linarith
      have hfl := floor_beta (by linarith [pi_pos]) hθπ hK hR hxS hxT
      have : x < (supportFn K (al θ 0) - 1) / sin θ := by linarith
      rw [lt_div_iff₀ hs] at this
      linarith
    · have e : (z 0 - (supportFn K (al θ 0) - 1) / sin θ) * (η * sin θ) =
          η * (z 0 * sin θ - (supportFn K (al θ 0) - 1)) := by
        field_simp
      have : z 0 - (supportFn K (al θ 0) - 1) / sin θ < (6 * R + 4 + η) * ε / (η * sin θ) := by
        rw [lt_div_iff₀ hηs, e]; exact hL3
      rw [div_mul_eq_mul_div]
      linarith
  · right
    obtain ⟨hzh, hzc⟩ := hheight hR2
    refine ⟨⟨?_, ?_⟩, hzh⟩
    · have e : (-(supportFn K (be θ) - 1) / sin θ - z 0) * (η * sin θ) =
          η * (-(z 0 * sin θ) - (supportFn K (be θ) - 1)) := by
        field_simp
        ring
      have : -(supportFn K (be θ) - 1) / sin θ - z 0 < (6 * R + 4 + η) * ε / (η * sin θ) := by
        rw [lt_div_iff₀ hηs, e]; exact hR3
      rw [div_mul_eq_mul_div]
      linarith
    · -- `z₁ ≤ x₁ + δ`, since a surviving floor point near `z₁` has `B_{(x,0)}(θ) ≥ 0`
      by_contra hlt
      push Not at hlt
      obtain ⟨x, hxS, hxd⟩ := hc z hzS hzc
      obtain ⟨hxd1, hxd2⟩ := abs_lt.1 hxd
      have hxT : x < topR K := by linarith
      have hfl := floor_alpha (by linarith [pi_pos]) hθπ hK hR hxS hxT
      have : -(supportFn K (be θ) - 1) / sin θ < x := by linarith
      rw [div_lt_iff₀ hs] at this
      linarith

theorem volume_lost_le (h0 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K)
    {R : ℝ} (hR : ∀ k ∈ K, |k 0| ≤ R) (hR0 : 0 ≤ R) (hη : 0 < η) (hε : 0 < ε)
    (hεc : ε ≤ η * -cos θ) {δ c : ℝ} (hδ : 0 < δ) (hδη : δ ≤ η)
    (hc : ∀ z ∈ K \ nicheI θ K, z 1 < c →
      ∃ x, (!₂[x, 0] : ℝ²) ∈ K \ nicheI θ K ∧ |z 0 - x| < δ)
    (hεcη : (2 * R + η) * ε ≤ c * η) :
    volume (lost θ K η ε) ≤
      ENNReal.ofReal (2 * ((δ + (6 * R + 4 + η) / (η * sin θ) * ε) *
        ((2 * R + η) / η * ε))) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  refine (measure_mono (lost_subset h0 hθπ hK hR hR0 hη hε hεc hδη hc hεcη)).trans
    ((measure_union_le _ _).trans (le_of_eq ?_))
  rw [L2021.volume_rect, L2021.volume_rect, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
  have hC : 0 ≤ (6 * R + 4 + η) / (η * sin θ) * ε := by positivity
  have hH : 0 ≤ (2 * R + η) / η * ε := by positivity
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))]
  congr 1
  ring

end L2073

end AngledSofa.Obtuse.PatternI.C2076
