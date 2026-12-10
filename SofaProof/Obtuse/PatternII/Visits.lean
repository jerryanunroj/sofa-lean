import SofaProof.Obtuse.PatternII.FullHeight

/-!
# Pattern II: visits of the inner corner (Section 17.3)

* `IsCapII.sub_mem`: **Lemma 17.1.3(c)**, caps are closed under left shifts.
* `inner_qII_e1`, `inner_qII_e2`: `e₁ · q = a − 1`, `e₂ · q = b − 1`.
* `lem1732b`: **Lemma 17.3.2(b)** for `ξ = 0` (`Lem1732b`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ}

theorem inner_e1 (θ t : ℝ) (z : ℝ²) : ⟪z, e1 θ t⟫ = z 0 * sin (θ + t) - z 1 * cos (θ + t) := by
  rw [inner_eq, e1_zero, e1_one]; ring

theorem inner_e2 (t : ℝ) (z : ℝ²) : ⟪z, e2 t⟫ = z 0 * sin t - z 1 * cos t := by
  rw [inner_eq, e2_zero, e2_one]; ring

/-- **Lemma 17.1.3(c)**: if `z ∈ K` and `r ≥ 0` then `z − (r, 0) ∈ K`. -/
theorem IsCapII.sub_mem {K : Set ℝ²} (hK : IsCapII θ K) (h0 : 0 ≤ θ) {z : ℝ²}
    (hz : z ∈ K) {r : ℝ} (hr : 0 ≤ r) : z - !₂[r, 0] ∈ K := by
  have hz' : z ∈ capII θ K := hK.eq_capII ▸ hz
  rw [hK.eq_capII]
  refine ⟨?_, mem_iInter₂.2 fun t ht => ?_⟩
  · have := hz'.1
    simp only [Hc, mem_ofPred_eq] at this ⊢
    simpa using this
  · obtain ⟨k1, k2⟩ := capII_subset_halfplanes ht hz'
    have s1 : 0 ≤ sin (θ + t) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    have s2 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
    show ⟪z - !₂[r, 0], e1 θ t⟫ ≤ dataA K θ t ∧ ⟪z - !₂[r, 0], e2 t⟫ ≤ dataB K t
    rw [inner_e1] at k1 ⊢
    rw [inner_e2] at k2 ⊢
    simp only [PiLp.sub_apply]
    have e0 : (![r, 0] : Fin 2 → ℝ) 0 = r := rfl
    have e1' : (![r, 0] : Fin 2 → ℝ) 1 = 0 := rfl
    rw [e0, e1']
    constructor <;> nlinarith

/-- `e₁ · q = a − 1`. -/
theorem inner_qII_e1 (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    ⟪qII K θ t, e1 θ t⟫ = dataA K θ t - 1 := by
  have := inner_sub_qII_e1 hs hc K t 0
  rw [zero_sub, inner_neg_left, inner_zero_left] at this
  linarith

/-- `e₂ · q = b − 1`. -/
theorem inner_qII_e2 (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    ⟪qII K θ t, e2 t⟫ = dataB K t - 1 := by
  have := inner_sub_qII_e2 hs hc K t 0
  rw [zero_sub, inner_neg_left, inner_zero_left] at this
  linarith

/-- A convex set that contains points on both sides of the line `z₂ = h` and in a closed
half-plane meets that line inside the half-plane (proof of Lemma 17.3.2(b)). -/
theorem exists_mem_line {K : Set ℝ²} (hK : Convex ℝ K) {e q u w : ℝ²} (hu : u ∈ K)
    (hw : w ∈ K) (hu' : 0 ≤ ⟪u - q, e⟫) (hw' : 0 ≤ ⟪w - q, e⟫) (h₁ : u 1 < q 1)
    (h₂ : q 1 < w 1) : ∃ m ∈ K, m 1 = q 1 ∧ 0 ≤ ⟪m - q, e⟫ := by
  set l := (q 1 - u 1) / (w 1 - u 1)
  have hd : 0 < w 1 - u 1 := by linarith
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hl1 : l ≤ 1 := (div_le_one hd).2 (by linarith)
  refine ⟨(1 - l) • u + l • w, hK hu hw (by linarith) hl0 (by ring), ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [l]
    field_simp
    ring
  · have : (1 - l) • u + l • w - q = (1 - l) • (u - q) + l • (w - q) := by
      rw [smul_sub, smul_sub, sub_smul, one_smul, sub_smul]; abel_nf; module
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have := mul_nonneg (sub_nonneg.2 hl1) hu'
    have := mul_nonneg hl0 hw'
    linarith

/-- **Lemma 17.3.2(b)** for `ξ = 0`: a cap of full height whose surviving set
`K ∖ N(K)` meets both lines `z₂ = ±1/2` satisfies (C). -/
theorem lem1732b : Lem1732b := by
  intro θ h0 h1 K hK hFH ⟨zp, hzp, ezp⟩ ⟨zm, hzm, ezm⟩ t ht hq
  have hA : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hs := hA.sin_pos
  have hc := (one_add_cos_pos (by linarith [pi_pos]) h1).ne'
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  set q := qII K θ t with hqdef
  have hq1 := inner_qII_e1 hs.ne' hc K t
  have hq2 := inner_qII_e2 hs.ne' hc K t
  rw [← hqdef] at hq1 hq2
  obtain ⟨hql, hqr⟩ := abs_lt.1 hq
  have hbd := hK.bdd ht
  -- the endpoint times are excluded since there `|q₂| = 1/2`
  have ht' : t ∈ Ioo 0 (π - θ) := by
    refine ⟨lt_of_le_of_ne ht.1 fun he => ?_, lt_of_le_of_ne ht.2 fun he => ?_⟩
    · subst he
      have hb : dataB K 0 ≤ 1 / 2 := csSup_le (hK.nonempty.image _) (by
        rintro _ ⟨z, hz, rfl⟩
        have := (hK.subset hz).1
        simp only [inner_e2, sin_zero, cos_zero]; linarith)
      rw [inner_e2, sin_zero, cos_zero] at hq2
      linarith
    · subst he
      have ha : dataA K θ (π - θ) ≤ 1 / 2 := csSup_le (hK.nonempty.image _) (by
        rintro _ ⟨z, hz, rfl⟩
        have := (hK.subset hz).2
        simp only [inner_e1, show θ + (π - θ) = π by ring, sin_pi, cos_pi]; linarith)
      rw [inner_e1, show θ + (π - θ) = π by ring, sin_pi, cos_pi] at hq1
      linarith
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
  have hout : ∀ z ∈ K \ nicheII K θ, 0 ≤ ⟪z - q, e1 θ t⟫ ∨ 0 ≤ ⟪z - q, e2 t⟫ := by
    rintro z ⟨hz, hzN⟩
    by_contra hcon
    simp only [not_or, not_le] at hcon
    exact hzN ⟨hK.subset hz, mem_iUnion₂.2 ⟨t, ht', hcon⟩⟩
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

end AngledSofa.Obtuse
