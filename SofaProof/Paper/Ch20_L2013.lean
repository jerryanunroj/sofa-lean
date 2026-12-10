import SofaProof.Obtuse.PatternI.C2071

/-!
# Lemma 20.1.3 (Corner heights for interval projections), as printed

Let `Θ ⊂ [0, θ]`, let `S ∈ S(Θ)` be nonempty with `h = max_S z₂` and an interval as its
projection. If `t ∈ Θ ∩ [θ − π/2, π/2]` and `q` is the corner of `W_S(t)`, i.e.
`q · u_α = a_S(t) − 1`, `q · u_β = b_S(t) − 1`, then `q₂ ≤ h`.

Here `a_S(t) = sup_S z · u_α(t)` and `b_S(t) = sup_S z · u_β(t)` are `supportFn S (al θ t)` and
`supportFn S (be t)`, and "an interval as its projection" is `OrdConnected (projX S)`. The
angle range is that of Chapter 20, `π/2 < θ < π` (the chapter uses `θ ≤ θc`).

The instance used in Section 20.7 is `C2071.cornerH_le_one_mid`; the proof below is the same
argument for a general `S ∈ S(Θ)`.

## Main results

* `AngledSofa.Obtuse.PatternI.Ch20L2013.lem2013`: **Lemma 20.1.3**.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch20L2013

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

/-- A nonempty compact set attains its support value. -/
theorem exists_attain {S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty) (ψ : ℝ) :
    ∃ z ∈ S, ⟪z, u ψ⟫ = supportFn S ψ := by
  have := (hS.image (continuous_proj ψ)).sSup_mem (hne.image _)
  obtain ⟨z, hz, e⟩ := this
  exact ⟨z, hz, e⟩

/-- **Lemma 20.1.3 (Corner heights for interval projections).** Let `π/2 < θ < π`,
`Θ ⊂ [0, θ]`, and let `S ∈ S(Θ)` be nonempty with `h = max_S z₂` and an interval as its
projection. If `t ∈ Θ ∩ [θ − π/2, π/2]` and `q · u_α(t) = a_S(t) − 1`,
`q · u_β(t) = b_S(t) − 1`, then `q₂ ≤ h`. -/
theorem lem2013 {θ : ℝ} (hθ : π / 2 < θ) (hθπ : θ < π) {Θ : Set ℝ} (_hΘ : Θ ⊆ Icc 0 θ)
    {S : Set ℝ²} (hS : S ∈ relaxed θ Θ) (hne : S.Nonempty) {h : ℝ}
    (hh : IsGreatest ((fun z : ℝ² => z 1) '' S) h) (hproj : (projX S).OrdConnected)
    {t : ℝ} (htΘ : t ∈ Θ) (ht1 : θ - π / 2 ≤ t) (ht2 : t ≤ π / 2) {q : ℝ²}
    (hqa : ⟪q, u (al θ t)⟫ = supportFn S (al θ t) - 1)
    (hqb : ⟪q, u (be t)⟫ = supportFn S (be t) - 1) : q 1 ≤ h := by
  obtain ⟨hcpt, -, hL⟩ := hS
  obtain ⟨y, hy⟩ := hL t htΘ
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsT : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ht2⟩
  have hcT : 0 ≤ cos (θ - t) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hsplit : sin θ = sin t * cos (θ - t) + cos t * sin (θ - t) := by
    conv_lhs => rw [show θ = t + (θ - t) by ring]
    rw [sin_add]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  -- `S` avoids the open wedge at `q`
  have hbα : BddAbove (proj (al θ t) '' S) := (hcpt.image (continuous_proj _)).bddAbove
  have hbβ : BddAbove (proj (be t) '' S) := (hcpt.image (continuous_proj _)).bddAbove
  have haY : supportFn S (al θ t) ≤ ⟪y, u (al θ t)⟫ := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have := (mem_hallAt_iff_sub.1 (hy hz)).1
    rw [inner_sub_left] at this
    simp only [proj]; linarith
  have hbY : supportFn S (be t) ≤ ⟪y, u (be t)⟫ := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have := (mem_hallAt_iff_sub.1 (hy hz)).2.1
    rw [inner_sub_left] at this
    simp only [proj]; linarith
  have hout : ∀ z ∈ S, ⟪q, u (al θ t)⟫ ≤ ⟪z, u (al θ t)⟫ ∨ ⟪q, u (be t)⟫ ≤ ⟪z, u (be t)⟫ := by
    intro z hz
    have h3 := (mem_hallAt_iff_sub.1 (hy hz)).2.2
    rw [inner_sub_left, inner_sub_left] at h3
    rcases h3 with h3 | h3
    · left; linarith
    · right; linarith
  by_contra hcon
  push Not at hcon
  set ε := q 1 - h with hε
  have hε0 : 0 < ε := by linarith
  have hz2 : ∀ z ∈ S, z 1 ≤ h := fun z hz => hh.2 ⟨z, hz, rfl⟩
  -- the two sides
  have sideA : ∀ z ∈ S, ⟪q, u (al θ t)⟫ ≤ ⟪z, u (al θ t)⟫ →
      ε * cos (θ - t) ≤ (z 0 - q 0) * sin (θ - t) := by
    intro z hz hq
    rw [C2071.inner_u_al_coord, C2071.inner_u_al_coord] at hq
    have h1 : z 1 - q 1 ≤ -ε := by linarith [hz2 z hz]
    have h2 := mul_le_mul_of_nonneg_right h1 hcT
    nlinarith
  have sideB : ∀ z ∈ S, ⟪q, u (be t)⟫ ≤ ⟪z, u (be t)⟫ →
      (z 0 - q 0) * sin t ≤ -(ε * cos t) := by
    intro z hz hq
    rw [C2071.inner_u_be_coord, C2071.inner_u_be_coord] at hq
    have h1 : z 1 - q 1 ≤ -ε := by linarith [hz2 z hz]
    have h2 := mul_le_mul_of_nonneg_right h1 hct
    nlinarith
  -- an abscissa strictly between the two sides
  set m := ε * (sin t * cos (θ - t) - cos t * sin (θ - t)) / (2 * sin t * sin (θ - t))
    with hm
  have hm1 : m * sin (θ - t) < ε * cos (θ - t) := by
    have e : m * sin (θ - t) - ε * cos (θ - t) = -(ε * sin θ) / (2 * sin t) := by
      rw [hm, hsplit]; field_simp; ring
    have : -(ε * sin θ) / (2 * sin t) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by linarith)
    linarith
  have hm2 : -(ε * cos t) < m * sin t := by
    have e : m * sin t + ε * cos t = ε * sin θ / (2 * sin (θ - t)) := by
      rw [hm, hsplit]; field_simp; ring
    have : 0 < ε * sin θ / (2 * sin (θ - t)) := by positivity
    linarith
  -- the contact points with the two outer walls
  obtain ⟨zα, hzα, hzαe⟩ := exists_attain hcpt hne (al θ t)
  obtain ⟨zβ, hzβ, hzβe⟩ := exists_attain hcpt hne (be t)
  have hα := sideA zα hzα (by rw [hzαe, hqa]; linarith)
  have hβ := sideB zβ hzβ (by rw [hzβe, hqb]; linarith)
  have hαm : m < zα 0 - q 0 := lt_of_mul_lt_mul_right (hm1.trans_le hα) hsT.le
  have hβm : zβ 0 - q 0 < m := lt_of_mul_lt_mul_right (hβ.trans_lt hm2) hst.le
  have hmid : q 0 + m ∈ projX S :=
    hproj.out ⟨zβ, hzβ, rfl⟩ ⟨zα, hzα, rfl⟩ ⟨by simp only; linarith, by simp only; linarith⟩
  obtain ⟨z, hz, hz0⟩ := hmid
  have hzm : z 0 - q 0 = m := by simp only at hz0; linarith
  rcases hout z hz with h' | h'
  · have := sideA z hz h'
    rw [hzm] at this
    linarith
  · have := sideB z hz h'
    rw [hzm] at this
    linarith

end AngledSofa.Obtuse.PatternI.Ch20L2013
