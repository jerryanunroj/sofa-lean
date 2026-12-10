import SofaProof.Obtuse.PartialII.PosU

/-!
# Chapter 18: tools for Theorem 18.3.4

* `condC_at`: **Lemma 18.3.3(a)**, the single-time form of Lemma 17.3.2(b): if
  `0 < t < γ`, `|q₂(t)| < 1/2` and `K ∖ W(t, q(t))` meets both lines `z₂ = ±1/2`, then
  `q(t) ∈ K`.
* `wall1_test_pt`, `lem1734c_top_pt`, `lem1734d_C_pt`: the inner-wall versions of
  Lemma 17.3.4(c), (d), in which the later corner `q(t₂)` is replaced by any point `P` on the
  inner wall 1 at time `t₂`, `e₁(t₂) · P = a(t₂) − 1`. With `t₂ = ϰ` and `P` on `Π⁻` they give
  **Lemma 18.3.3(b)**.
* `mem_nicheK_of_lt`, `mem_nicheK_of_inner_lt`: the open rays to the left of the extended corner
  path lie in the `ϰ`-niche.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

variable {θ κ : ℝ}

/-- **Lemma 18.3.3(a)** (the single-time assertion of Lemma 17.3.2(b)): let `0 < t < γ` and
`|q₂(t)| < 1/2`, and suppose that `K ∖ W(t, q(t))` contains a point of each of the lines
`z₂ = ±1/2`. Then `q(t) ∈ K`. -/
theorem condC_at (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsCapII θ K) {t : ℝ}
    (ht' : t ∈ Ioo 0 (π - θ)) (hq : |qII K θ t 1| < 1 / 2) {zp zm : ℝ²}
    (hzp : zp ∈ K \ WII θ t (qII K θ t)) (ezp : zp 1 = 1 / 2)
    (hzm : zm ∈ K \ WII θ t (qII K θ t)) (ezm : zm 1 = -(1 / 2)) : qII K θ t ∈ K := by
  have hA : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hs := hA.sin_pos
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  set q := qII K θ t with hqdef
  obtain ⟨hql, hqr⟩ := abs_lt.1 hq
  have s1 : 0 < sin (θ + t) :=
    sin_pos_of_pos_of_lt_pi (by linarith [ht'.1]) (by linarith [ht'.2])
  have s2 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht'.1 (by linarith [ht'.2])
  by_contra hqK
  -- every point of `K` at the height of `q` lies in the wedge
  have hline : ∀ z ∈ K, z 1 = q 1 → ⟪z - q, e1 θ t⟫ < 0 ∧ ⟪z - q, e2 t⟫ < 0 := by
    intro z hz hz1
    have hlt : z 0 < q 0 := by
      by_contra hge
      rw [not_lt] at hge
      apply hqK
      have := hK.sub_mem hθ0 hz (sub_nonneg.2 hge)
      convert this using 1
      ext i; fin_cases i
      · simp
      · simp [hz1]
    rw [inner_e1, inner_e2]
    simp only [PiLp.sub_apply, hz1, sub_self, zero_mul, sub_zero]
    exact ⟨mul_neg_of_neg_of_pos (by linarith) s1, mul_neg_of_neg_of_pos (by linarith) s2⟩
  -- the two given points avoid the wedge at time `t`
  have hout : ∀ z ∈ K \ WII θ t q, 0 ≤ ⟪z - q, e1 θ t⟫ ∨ 0 ≤ ⟪z - q, e2 t⟫ := by
    rintro z ⟨hz, hzN⟩
    by_contra hcon
    simp only [not_or, not_le] at hcon
    exact hzN hcon
  -- the two pieces `K₁, K₂` of `K ∖ W` are disjoint
  have hseg : ∀ e : ℝ², (∀ z ∈ K, z 1 = q 1 → ⟪z - q, e⟫ < 0) → ∀ u ∈ K, ∀ w ∈ K,
      0 ≤ ⟪u - q, e⟫ → 0 ≤ ⟪w - q, e⟫ → u 1 < q 1 → q 1 < w 1 → False := by
    intro e he u hu w hw hu' hw' h₁ h₂
    obtain ⟨m, hm, hm1, hm'⟩ := exists_mem_line hK.convex hu hw hu' hw' h₁ h₂
    exact absurd (he m hm hm1) (not_lt.2 hm')
  have he1 : ∀ z ∈ K, z 1 = q 1 → ⟪z - q, e1 θ t⟫ < 0 := fun z hz h => (hline z hz h).1
  have he2 : ∀ z ∈ K, z 1 = q 1 → ⟪z - q, e2 t⟫ < 0 := fun z hz h => (hline z hz h).2
  have hp1 : q 1 < zp 1 := by rw [ezp]; exact hqr
  have hm1 : zm 1 < q 1 := by rw [ezm]; linarith
  have hdisj : ∀ w ∈ K, 0 ≤ ⟪w - q, e1 θ t⟫ → 0 ≤ ⟪w - q, e2 t⟫ → False := by
    intro w hw h₁ h₂
    rcases lt_trichotomy (w 1) (q 1) with hlt | heq | hgt
    · rcases hout zp hzp with h | h
      · exact hseg _ he1 w hw zp hzp.1 h₁ h hlt hp1
      · exact hseg _ he2 w hw zp hzp.1 h₂ h hlt hp1
    · exact absurd (he1 w hw heq) (not_lt.2 h₁)
    · rcases hout zm hzm with h | h
      · exact hseg _ he1 zm hzm.1 w hw h h₁ hm1 hgt
      · exact hseg _ he2 zm hzm.1 w hw h h₂ hm1 hgt
  -- approximate contacts with the two walls
  have hc := (one_add_cos_pos hθ0 h1).ne'
  have hq1 := inner_qII_e1 hs.ne' hc K t
  have hq2 := inner_qII_e2 hs.ne' hc K t
  rw [← hqdef] at hq1 hq2
  set ρ := sin t + sin (θ + t) with hρ
  have hsθ : sin θ = sin (θ + t) * cos t - cos (θ + t) * sin t := by
    rw [← sin_sub, add_sub_cancel_right]
  have hcos1 : -1 < cos (θ + t) := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [ht'.1]) le_rfl
      (show θ + t < π by linarith [ht'.2])
    rwa [cos_pi] at this
  have hcos2 : cos t < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [ht'.2]) ht'.1
    rwa [cos_zero] at this
  have hρθ : sin θ < ρ := by
    rw [hsθ, hρ]
    nlinarith [mul_pos s2 (show 0 < 1 + cos (θ + t) by linarith),
      mul_pos s1 (show 0 < 1 - cos t by linarith)]
  have hρ0 : 0 < ρ := hs.trans hρθ
  set ε := 1 - sin θ / ρ with hε
  have hε0 : 0 < ε := by
    rw [hε, sub_pos, div_lt_one hρ0]; exact hρθ
  have hε1 : ε < 1 := by
    rw [hε, sub_lt_self_iff]; exact div_pos hs hρ0
  have hερ : (1 - ε) * ρ = sin θ := by rw [hε]; field_simp; ring
  obtain ⟨_, ⟨A, hA', rfl⟩, hAgt⟩ := exists_lt_of_lt_csSup (hK.nonempty.image _)
    (show dataA K θ t - ε < dataA K θ t by linarith)
  obtain ⟨_, ⟨C, hC', rfl⟩, hCgt⟩ := exists_lt_of_lt_csSup (hK.nonempty.image _)
    (show dataB K t - ε < dataB K t by linarith)
  have hA1 : 1 - ε < ⟪A - q, e1 θ t⟫ := by rw [inner_sub_left]; simp only at hAgt; linarith
  have hC2 : 1 - ε < ⟪C - q, e2 t⟫ := by rw [inner_sub_left]; simp only at hCgt; linarith
  have hA2 : ⟪A - q, e2 t⟫ < 0 := by
    by_contra h; exact hdisj A hA' (by linarith) (not_lt.1 h)
  have hC1 : ⟪C - q, e1 θ t⟫ < 0 := by
    by_contra h; exact hdisj C hC' (not_lt.1 h) (by linarith)
  -- the contacts are more than one apart vertically
  have hX1 : 1 - ε < ⟪A - C, e1 θ t⟫ := by
    have : A - C = (A - q) - (C - q) := by abel
    rw [this, inner_sub_left]; linarith
  have hX2 : ⟪A - C, e2 t⟫ < -(1 - ε) := by
    have : A - C = (A - q) - (C - q) := by abel
    rw [this, inner_sub_left]; linarith
  have k1 := mul_lt_mul_of_pos_left hX1 s2
  have k2 := mul_lt_mul_of_pos_left hX2 s1
  have hid : sin t * ⟪A - C, e1 θ t⟫ - sin (θ + t) * ⟪A - C, e2 t⟫ = (A - C) 1 * sin θ := by
    rw [inner_e1, inner_e2, hsθ]; ring
  have hd : (A - C) 1 ≤ 1 := by
    have := (hK.subset hA').2
    have := (hK.subset hC').1
    simp only [PiLp.sub_apply]; linarith
  have : sin θ < (A - C) 1 * sin θ := by
    have := hερ
    rw [hρ] at this
    nlinarith
  nlinarith

namespace Crossings

section Two

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
include h0 h1 hK hFH

omit hFH in
/-- `wall1_test` with the later corner replaced by a point `P` of the inner wall 1 at `t₂`. -/
theorem wall1_test_pt {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    {P : ℝ²} (hP : P 0 * sin (θ + t₂) - P 1 * cos (θ + t₂) = dataA K θ t₂ - 1)
    (hq : qII K θ t₁ 1 = P 1) {A : ℝ²} (hA : A ∈ K) (hAe : ⟪A, e1 θ t₂⟫ = dataA K θ t₂) :
    sin (θ + t₁) - sin (θ + t₂) + (P 0 - qII K θ t₁ 0) * sin (θ + t₁) * sin (θ + t₂) ≤
      (A 1 - P 1) * sin (t₂ - t₁) := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have k1 := le_dataA (hK.bdd ht₁).1 hA
  rw [inner_e1, sub_eq_iff_eq_add.1 (q_rel1 hs hc K t₁).symm] at k1
  rw [inner_e1, sub_eq_iff_eq_add.1 hP.symm] at hAe
  have k1' := mul_le_mul_of_nonneg_left k1 (sinS_nonneg h0 h1 ht₂)
  have hσ : sin (t₂ - t₁) = sin (θ + t₂) * cos (θ + t₁) - cos (θ + t₂) * sin (θ + t₁) := by
    rw [← sin_sub]; congr 1; ring
  have k2 : sin (θ + t₁) * (A 0 * sin (θ + t₂) - A 1 * cos (θ + t₂)) =
      sin (θ + t₁) * (P 0 * sin (θ + t₂) - P 1 * cos (θ + t₂) + 1) := by
    rw [hAe]
  rw [hq] at k1'
  rw [hσ]
  nlinarith [k1', k2]

/-- **Lemma 18.3.3(b)**, first case (the inner-wall version of Lemma 17.3.4(c)): a point `P`
of the inner wall 1 at a later time `t₂`, at the height `h = q₂(t₁) ≥ 1/2`, has
`P₁ ≤ q₁(t₁)`. -/
theorem lem1734c_top_pt {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) {P : ℝ²}
    (hP : P 0 * sin (θ + t₂) - P 1 * cos (θ + t₂) = dataA K θ t₂ - 1)
    (hq : qII K θ t₁ 1 = P 1) (hh : 1 / 2 ≤ P 1) : P 0 ≤ qII K θ t₁ 0 := by
  by_contra hX
  rw [not_le] at hX
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ ht₂
  have key := wall1_test_pt h0 h1 hK ht₁ ht₂ hP hq hA hAe
  have hA1 : A 1 ≤ 1 / 2 := (hK.subset hA).2
  have hσ := sin_sub_pos h0 h1 ht₁ ht₂ h12
  have hS := sinS_lt h0 h1 ht₁ ht₂ h12
  have hX' : 0 ≤ (P 0 - qII K θ t₁ 0) * sin (θ + t₁) * sin (θ + t₂) :=
    mul_nonneg (mul_nonneg (by linarith) (sinS_nonneg h0 h1 ht₁)) (sinS_nonneg h0 h1 ht₂)
  have : (A 1 - P 1) * sin (t₂ - t₁) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le
  linarith

/-- **Lemma 18.3.3(b)**, second case (the inner-wall version of Lemma 17.3.4(d)): if `K` has a
point on wall 2 at time `t₁` with offset `β ≥ 0`, then a point `P` of the inner wall 1 at a
later time `t₂`, at the height `q₂(t₁)`, has `P₁ ≤ q₁(t₁)`. -/
theorem lem1734d_C_pt {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) {P : ℝ²}
    (hP : P 0 * sin (θ + t₂) - P 1 * cos (θ + t₂) = dataA K θ t₂ - 1)
    (hq : qII K θ t₁ 1 = P 1) {C : ℝ²} (hC : C ∈ K)
    (hCe : ⟪C, e2 t₁⟫ = dataB K t₁)
    (hβ : (C 0 - qII K θ t₁ 0) * cos t₁ + (C 1 - qII K θ t₁ 1) * sin t₁ ≤ 0) :
    P 0 ≤ qII K θ t₁ 0 := by
  by_contra hX
  rw [not_le] at hX
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ ht₂
  have m1 := wall1_test_pt h0 h1 hK ht₁ ht₂ hP hq hA hAe
  have hA1 : A 1 ≤ 1 / 2 := (hK.subset hA).2
  have hC1 : -(1 / 2) ≤ C 1 := (hK.subset hC).1
  have hCe' := hCe
  rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K t₁).symm] at hCe'
  have hE : C 1 - qII K θ t₁ 1 = sin t₁ * ((C 0 - qII K θ t₁ 0) * cos t₁ +
      (C 1 - qII K θ t₁ 1) * sin t₁) - cos t₁ := by
    have := sin_sq_add_cos_sq t₁
    linear_combination (-(C 1 - qII K θ t₁ 1)) * this - cos t₁ * hCe'
  have hE' : C 1 - qII K θ t₁ 1 ≤ -cos t₁ := by
    rw [hE]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sins_nonneg h0 h1 ht₁) hβ]
  have hAh : A 1 - P 1 ≤ 1 - cos t₁ := by rw [← hq]; linarith
  have hσ := sin_sub_pos h0 h1 ht₁ ht₂ h12
  have m2 := mul_le_mul_of_nonneg_right hAh hσ.le
  have hS2 : sin (θ + t₂) = sin (θ + t₁) * cos (t₂ - t₁) + cos (θ + t₁) * sin (t₂ - t₁) := by
    rw [← sin_add]; congr 1; ring
  have m3 : 0 ≤ sin (θ + t₁) * (1 - cos (t₂ - t₁)) :=
    mul_nonneg (sinS_nonneg h0 h1 ht₁) (by linarith [cos_le_one (t₂ - t₁)])
  have m4 := mul_pos (sub_pos.2 (one_lt_cos_sub h0 h1 ht₁)) hσ
  have hX' : 0 ≤ (P 0 - qII K θ t₁ 0) * sin (θ + t₁) * sin (θ + t₂) :=
    mul_nonneg (mul_nonneg (by linarith) (sinS_nonneg h0 h1 ht₁)) (sinS_nonneg h0 h1 ht₂)
  nlinarith

end Two

end Crossings

/-! ## The `ϰ`-niche -/

/-- The open ray to the left of a corner position `q(t)`, `0 < t < ϰ`, lies in the niche. -/
theorem mem_nicheK_of_lt (h0 : π / 2 < θ) (h1 : θ < π) (hκ1 : κ ≤ π - θ) {K : Set ℝ²}
    {t : ℝ} (ht : t ∈ Ioo 0 κ) {z : ℝ²} (hz : z ∈ Hc) (hz1 : z 1 = qII K θ t 1)
    (hlt : z 0 < qII K θ t 0) : z ∈ nicheK K θ κ := by
  have ht' : t ∈ Ioo 0 (π - θ) := ⟨ht.1, ht.2.trans_le hκ1⟩
  refine ⟨hz, Or.inl (mem_iUnion₂.2 ⟨t, ht, ?_, ?_⟩)⟩
  · rw [inner_e1]
    simp only [PiLp.sub_apply, hz1, sub_self, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos (by linarith) (Crossings.sinS_pos h0 h1 ht')
  · rw [inner_e2]
    simp only [PiLp.sub_apply, hz1, sub_self, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos (by linarith) (Crossings.sins_pos h0 h1 ht')

/-- The open half-plane below `Π⁻` lies in the niche. -/
theorem mem_nicheK_of_inner_lt {K : Set ℝ²} {z : ℝ²} (hz : z ∈ Hc)
    (hlt : ⟪z, e1 θ κ⟫ < dataA K θ κ - 1) : z ∈ nicheK K θ κ :=
  ⟨hz, Or.inr hlt⟩

theorem measurableSet_sdiff_nicheK {K : Set ℝ²} (hK : IsClosed K) :
    MeasurableSet (K \ nicheK K θ κ) := by
  have hH : IsClosed Hc := by
    have : Hc = {z : ℝ² | -(1 / 2) ≤ z 1} ∩ {z : ℝ² | z 1 ≤ 1 / 2} := rfl
    rw [this]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hlo : IsOpen {z : ℝ² | ⟪z, e1 θ κ⟫ < dataA K θ κ - 1} :=
    isOpen_lt (by fun_prop) continuous_const
  exact hK.measurableSet.diff (hH.measurableSet.inter
    ((isOpen_biUnion fun t _ => Crossings.isOpen_WII θ t _).union hlo).measurableSet)

end AngledSofa.Obtuse
