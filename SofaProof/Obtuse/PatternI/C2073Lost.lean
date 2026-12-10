import SofaProof.Obtuse.PatternI.C2073Layer

/-!
# Lemma 20.7.3: old points that fall into a new wedge

This is the paragraph "Old points near the floor" of the proof of Lemma 20.7.3:
"Consider the change near time zero. For `x ≤ T_{L,1} + η` and `y ≥ ε`, the projection of any
displacement from `(x, y)` to the new rectangle on `u_β(t)` is at most `(1 + ε − y) cos t ≤ 1`.
Thus no old point there loses its `β`-alternative."

Let `z ∈ S_K` with `z₂ ≥ ε` lie in a wedge `W_{K ∪ D_ε}(t)`. Since `z ∉ W_K(t)`, one of the two
supports changed at `t`. If the `β`-support changed (`t` is `O_η(ε)`), then (`lost_cases`):

* `z₁ > T_{L,1} + η`, by the displayed projection bound;
* `z₂ = O_η(ε)`, since the new inner `β`-wall is within `O_η(ε)` of the floor ("The changed
  corners therefore have height `O_η(ε)`");
* `A_{(z₁, 0)}(0) = z₁ s − (a(0) − 1) = O_η(ε)`, since the `α`-wall is unchanged at `t` and `z`
  lies beyond it.

If the `α`-support changed, the reflected statements hold.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace L2073

open C2071 (inner_u_al_coord inner_u_be_coord)

variable {θ η ε : ℝ} {K : Set ℝ²}

/-- `t ≤ 2 sin t` on `[0, π/2]`. -/
theorem le_two_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : t ≤ 2 * sin t := by
  have hsin := mul_le_sin h0 h1
  have hπ4 := pi_le_four
  have hs0 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have : t * 2 ≤ π * sin t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at hsin; linarith
  nlinarith

/-- The bound on `K` gives `|z₁| + |z₂| ≤ R + 1` on `K`. -/
theorem abs_add_abs_le (hK : IsCapI θ K) {R : ℝ} (hR : ∀ k ∈ K, |k 0| ≤ R) :
    ∀ k ∈ K, |k 0| + |k 1| ≤ R + 1 := by
  intro k hk
  have h1 := hK.subset hk
  have : |k 1| ≤ 1 := abs_le.2 ⟨by linarith [h1.1], h1.2⟩
  linarith [hR k hk]

/-- A lost point at the left end, where the `β`-support changed. -/
theorem lost_left (h0 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K)
    {R : ℝ} (hR : ∀ k ∈ K, |k 0| ≤ R) (hR0 : 0 ≤ R) (hη : 0 < η) (hε : 0 < ε)
    (hεc : ε ≤ η * -cos θ) {z : ℝ²} (hzK : z ∈ K) (hz1 : ε ≤ z 1) {t : ℝ} (ht : t ∈ Icc 0 θ)
    (hA : ⟪z, u (al θ t)⟫ < supportFn (raised K η ε) (al θ t) - 1)
    (hB : ⟪z, u (be t)⟫ < supportFn (raised K η ε) (be t) - 1)
    (hBK : supportFn K (be t) - 1 ≤ ⟪z, u (be t)⟫) :
    topL K + η < z 0 ∧ z 1 * η < (2 * R + η) * ε ∧
      η * (z 0 * sin θ - (supportFn K (al θ 0) - 1)) < (6 * R + 4 + η) * ε := by
  have hc1 := neg_one_le_cos θ
  obtain ⟨hTL, hTR⟩ := abs_top_le hK hR
  have hzP := hK.subset hzK
  have hz0 := hR z hzK
  have hM := abs_add_abs_le hK hR
  have hzM := hM z hzK
  have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
  have hsT : 0 ≤ sin (θ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have hYb := supp_be_raised (η := η) hK hε.le hst
  have hYa := supp_al_raised (η := η) hK hε.le hsT
  -- the `β`-support changed at `t`
  have hβ : supportFn K (be t) < -((topL K + η) * sin t) + cos t + ε * max (cos t) 0 := by
    by_contra h
    push Not at h
    rw [max_eq_left h] at hYb
    linarith
  obtain ⟨hct, hηt⟩ := change_be hK hst hη hβ
  rw [max_eq_left hct.le] at hYb
  -- the `α`-support did not change at `t`
  have hα : (topR K - η) * sin (θ - t) + cos (θ - t) + ε * max (cos (θ - t)) 0 ≤
      supportFn K (al θ t) := by
    by_contra h
    push Not at h
    exact not_both_change h0 hθπ ht hη hεc ⟨hct, hηt⟩ (change_al hK hsT hη h)
  rw [max_eq_left hα] at hYa
  have hAK : ⟪z, u (al θ t)⟫ < supportFn K (al θ t) - 1 := by linarith
  have hct1 := cos_le_one t
  have htπ : t ≤ π / 2 := by
    by_contra h
    push Not at h
    have := cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith [ht.2])
    linarith
  rw [inner_u_be_coord] at hB hBK
  have hεC : 0 ≤ ε * cos t := mul_nonneg hε.le hct.le
  -- the height
  have hh : z 1 * η < (2 * R + η) * ε := by
    have hb := supp_be_le hK hR hst hct.le
    have e3 : -((topL K + η) * sin t) ≤ R * sin t := by
      have : -R ≤ topL K + η := by linarith [(abs_le.1 hTL).1]
      have := mul_le_mul_of_nonneg_right this hst
      linarith
    have hmax : max (supportFn K (be t)) (-((topL K + η) * sin t) + cos t + ε * cos t) ≤
        R * sin t + cos t + ε * cos t := max_le (by linarith) (by linarith)
    have e1 : -(R * sin t) ≤ -(z 0 * sin t) := by
      have : z 0 ≤ R := (le_abs_self _).trans hz0
      have := mul_le_mul_of_nonneg_right this hst
      linarith
    have key : z 1 * cos t < 2 * R * sin t + ε * cos t := by linarith
    have f1 := mul_lt_mul_of_pos_left key hη
    have f2 := mul_le_mul_of_nonneg_left hηt.le hR0
    have : (z 1 * η) * cos t < ((2 * R + η) * ε) * cos t := by linarith
    exact lt_of_mul_lt_mul_right this hct.le
  refine ⟨?_, hh, ?_⟩
  · -- `z₁ > T_{L,1} + η`
    by_contra h
    push Not at h
    have e1 : -((topL K + η) * sin t) ≤ -(z 0 * sin t) := by
      have := mul_le_mul_of_nonneg_right h hst
      linarith
    have e2 : (1 + ε - z 1) * cos t ≤ 1 := by
      have : (1 + ε - z 1) * cos t ≤ cos t :=
        mul_le_of_le_one_left hct.le (by linarith)
      linarith
    have : max (supportFn K (be t)) (-((topL K + η) * sin t) + cos t + ε * cos t) ≤
        -(z 0 * sin t) + z 1 * cos t + 1 := max_le (by linarith) (by linarith)
    linarith
  · -- `A_{(z₁,0)}(0) = O_η(ε)`
    have h1 := inner_u_le z (al θ 0) (al θ t)
    rw [abs_sub_comm, abs_al_sub, abs_of_nonneg ht.1, inner_u_al_coord θ 0 z, sub_zero] at h1
    have h2 := supportFn_le_add hK.isCompact hK.nonempty hM (al θ t) (al θ 0)
    rw [abs_al_sub, abs_of_nonneg ht.1] at h2
    have h3 : (|z 0| + |z 1|) * t ≤ (R + 1) * t := mul_le_mul_of_nonneg_right hzM ht.1
    have h4 : -z 1 ≤ z 1 * cos θ := by
      have := mul_nonneg hzP.1 (show 0 ≤ cos θ + 1 by linarith)
      linarith
    have h5 := le_two_sin ht.1 htπ
    have h6 : η * t ≤ 2 * ε := by
      have : ε * cos t ≤ ε := mul_le_of_le_one_right hε.le hct1
      have := mul_le_mul_of_nonneg_left h5 hη.le
      linarith
    have h7 : z 0 * sin θ - (supportFn K (al θ 0) - 1) < 2 * (R + 1) * t + z 1 := by linarith
    have f1 := mul_lt_mul_of_pos_left h7 hη
    have f2 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * (R + 1) by positivity)
    linarith

/-- A lost point at the right end, where the `α`-support changed (the reflection of
`lost_left`). -/
theorem lost_right (hθπ : θ < π) (hK : IsCapI θ K)
    {R : ℝ} (hR : ∀ k ∈ K, |k 0| ≤ R) (hR0 : 0 ≤ R) (hη : 0 < η) (hε : 0 < ε)
    {z : ℝ²} (hzK : z ∈ K) (hz1 : ε ≤ z 1) {t : ℝ} (ht : t ∈ Icc 0 θ)
    (hA : ⟪z, u (al θ t)⟫ < supportFn (raised K η ε) (al θ t) - 1)
    (hBK : ⟪z, u (be t)⟫ < supportFn K (be t) - 1)
    (hAK : supportFn K (al θ t) - 1 ≤ ⟪z, u (al θ t)⟫) :
    z 0 < topR K - η ∧ z 1 * η < (2 * R + η) * ε ∧
      η * (-(z 0 * sin θ) - (supportFn K (be θ) - 1)) < (6 * R + 4 + η) * ε := by
  have hc1 := neg_one_le_cos θ
  obtain ⟨hTL, hTR⟩ := abs_top_le hK hR
  have hzP := hK.subset hzK
  have hz0 := hR z hzK
  have hM := abs_add_abs_le hK hR
  have hzM := hM z hzK
  have hsT : 0 ≤ sin (θ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1, hθπ])
  have hYa := supp_al_raised (η := η) hK hε.le hsT
  -- the `α`-support changed at `t`
  have hα : supportFn K (al θ t) <
      (topR K - η) * sin (θ - t) + cos (θ - t) + ε * max (cos (θ - t)) 0 := by
    by_contra h
    push Not at h
    rw [max_eq_left h] at hYa
    linarith
  obtain ⟨hcT, hηT⟩ := change_al hK hsT hη hα
  rw [max_eq_left hcT.le] at hYa
  have hcT1 := cos_le_one (θ - t)
  have hTπ : θ - t ≤ π / 2 := by
    by_contra h
    push Not at h
    have := cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith [ht.1, hθπ])
    linarith
  rw [inner_u_al_coord] at hA hAK
  have hεC : 0 ≤ ε * cos (θ - t) := mul_nonneg hε.le hcT.le
  -- the height
  have hh : z 1 * η < (2 * R + η) * ε := by
    have ha := supp_al_le hK hR hsT hcT.le
    have e3 : (topR K - η) * sin (θ - t) ≤ R * sin (θ - t) := by
      have : topR K - η ≤ R := by linarith [(abs_le.1 hTR).2]
      exact mul_le_mul_of_nonneg_right this hsT
    have hmax : max (supportFn K (al θ t))
        ((topR K - η) * sin (θ - t) + cos (θ - t) + ε * cos (θ - t)) ≤
        R * sin (θ - t) + cos (θ - t) + ε * cos (θ - t) := max_le (by linarith) (by linarith)
    have e1 : -(R * sin (θ - t)) ≤ z 0 * sin (θ - t) := by
      have : -R ≤ z 0 := by linarith [neg_abs_le (z 0)]
      have := mul_le_mul_of_nonneg_right this hsT
      linarith
    have key : z 1 * cos (θ - t) < 2 * R * sin (θ - t) + ε * cos (θ - t) := by linarith
    have f1 := mul_lt_mul_of_pos_left key hη
    have f2 := mul_le_mul_of_nonneg_left hηT.le hR0
    have : (z 1 * η) * cos (θ - t) < ((2 * R + η) * ε) * cos (θ - t) := by linarith
    exact lt_of_mul_lt_mul_right this hcT.le
  refine ⟨?_, hh, ?_⟩
  · -- `z₁ < T_{R,1} − η`
    by_contra h
    push Not at h
    have e1 : (topR K - η) * sin (θ - t) ≤ z 0 * sin (θ - t) :=
      mul_le_mul_of_nonneg_right h hsT
    have e2 : (1 + ε - z 1) * cos (θ - t) ≤ 1 := by
      have : (1 + ε - z 1) * cos (θ - t) ≤ cos (θ - t) :=
        mul_le_of_le_one_left hcT.le (by linarith)
      linarith
    have : max (supportFn K (al θ t))
        ((topR K - η) * sin (θ - t) + cos (θ - t) + ε * cos (θ - t)) ≤
        z 0 * sin (θ - t) + z 1 * cos (θ - t) + 1 := max_le (by linarith) (by linarith)
    linarith
  · -- `B_{(z₁,0)}(θ) = O_η(ε)`
    have hT0 : 0 ≤ θ - t := by linarith [ht.2]
    have h1 := inner_u_le z (be θ) (be t)
    rw [abs_sub_comm, abs_be_sub, abs_of_nonneg hT0, inner_u_be_coord θ z] at h1
    have h2 := supportFn_le_add hK.isCompact hK.nonempty hM (be t) (be θ)
    rw [abs_be_sub, abs_of_nonneg hT0] at h2
    have h3 : (|z 0| + |z 1|) * (θ - t) ≤ (R + 1) * (θ - t) :=
      mul_le_mul_of_nonneg_right hzM hT0
    have h4 : -z 1 ≤ z 1 * cos θ := by
      have := mul_nonneg hzP.1 (show 0 ≤ cos θ + 1 by linarith)
      linarith
    have h5 := le_two_sin hT0 hTπ
    have h6 : η * (θ - t) ≤ 2 * ε := by
      have : ε * cos (θ - t) ≤ ε := mul_le_of_le_one_right hε.le hcT1
      have := mul_le_mul_of_nonneg_left h5 hη.le
      linarith
    have h7 : -(z 0 * sin θ) - (supportFn K (be θ) - 1) < 2 * (R + 1) * (θ - t) + z 1 := by
      linarith
    have f1 := mul_lt_mul_of_pos_left h7 hη
    have f2 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * (R + 1) by positivity)
    linarith

/-- **Old points near the floor.** A point `z ∈ S_K` with `z₂ ≥ ε` that lies in a wedge of
`K ∪ D_ε` is either a lost point at the left end or one at the right end. -/
theorem lost_cases (h0 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K)
    {R : ℝ} (hR : ∀ k ∈ K, |k 0| ≤ R) (hR0 : 0 ≤ R) (hη : 0 < η) (hε : 0 < ε)
    (hεc : ε ≤ η * -cos θ) {z : ℝ²} (hz : z ∈ K \ nicheI θ K) (hz1 : ε ≤ z 1)
    (hzN : z ∈ nicheI θ (raised K η ε)) :
    (topL K + η < z 0 ∧ z 1 * η < (2 * R + η) * ε ∧
        η * (z 0 * sin θ - (supportFn K (al θ 0) - 1)) < (6 * R + 4 + η) * ε) ∨
      (z 0 < topR K - η ∧ z 1 * η < (2 * R + η) * ε ∧
        η * (-(z 0 * sin θ) - (supportFn K (be θ) - 1)) < (6 * R + 4 + η) * ε) := by
  obtain ⟨t, ht, hA, hB⟩ := mem_iUnion₂.1 hzN
  change ⟪z, u (al θ t)⟫ < supportFn (raised K η ε) (al θ t) - 1 at hA
  change ⟪z, u (be t)⟫ < supportFn (raised K η ε) (be t) - 1 at hB
  by_cases hBK : supportFn K (be t) - 1 ≤ ⟪z, u (be t)⟫
  · exact Or.inl (lost_left h0 hθπ hK hR hR0 hη hε hεc hz.1 hz1 ht hA hB hBK)
  · push Not at hBK
    refine Or.inr (lost_right hθπ hK hR hR0 hη hε hz.1 hz1 ht hA hBK ?_)
    by_contra h
    push Not at h
    exact hz.2 (mem_iUnion₂.2 ⟨t, ht, h, hBK⟩)

end L2073

end AngledSofa.Obtuse.PatternI.C2076
