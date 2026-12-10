import SofaProof.Obtuse.PatternII.Main
import SofaProof.Obtuse.PatternII.Crossings

/-!
# Pattern II: hallways of width `1 + ξ` (Section 17.3)

For a cap `K` and `ξ ≥ 0` (Section 17.3): the inner corner `q^ξ = y − (1 + ξ) w` of the hallway
of width `1 + ξ` whose outer walls are the support lines of `K`, the niche
`N_ξ(K) = H ∩ ⋃_{0<t<γ} W(t, q^ξ(t))`, the area `A_ξ(K) = |K ∖ N_ξ(K)|`, and condition
`(C_ξ)`.

## Main results

* `condCXi_at`, `condCXi_of`: **Lemma 17.3.2(b)** for general `ξ ≥ 0`.
* `subset_LXi_qXi`: the inner corner built from the data of `S` excludes `S` from its wedge
  (Lemma 17.1.3(a) for width `1 + ξ`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ}

/-- The inner corner `q^ξ = y − (1 + ξ) w` (Section 17.3). -/
def qXi (K : Set ℝ²) (θ ξ t : ℝ) : ℝ² := yII K θ t - (1 + ξ) • wII θ t

/-- The hallway `L_ξ(t, q)` of width `1 + ξ` with inner corner `q`. -/
def LXi (θ t ξ : ℝ) (q : ℝ²) : Set ℝ² :=
  {z | ⟪z - q, e1 θ t⟫ ≤ 1 + ξ ∧ ⟪z - q, e2 t⟫ ≤ 1 + ξ} \ WII θ t q

/-- The niche `N_ξ(K) = H ∩ ⋃_{0<t<γ} W(t, q^ξ(t))` (Section 17.3). -/
def nicheXi (K : Set ℝ²) (θ ξ : ℝ) : Set ℝ² :=
  Hc ∩ ⋃ t ∈ Ioo 0 (π - θ), WII θ t (qXi K θ ξ t)

/-- `A_ξ(K) = |K ∖ N_ξ(K)|` (Section 17.3). -/
def areaXi (K : Set ℝ²) (θ ξ : ℝ) : ℝ≥0∞ := volume (K \ nicheXi K θ ξ)

/-- **Condition `(C_ξ)`** (Section 17.3): `q^ξ(t) ∈ K` whenever `|q^ξ₂(t)| < 1/2`. -/
def CondCXi (K : Set ℝ²) (θ ξ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 (π - θ), |qXi K θ ξ t 1| < 1 / 2 → qXi K θ ξ t ∈ K

theorem qXi_zero (K : Set ℝ²) (θ t : ℝ) : qXi K θ 0 t = qII K θ t := by
  simp [qXi, qII]

theorem inner_qXi_e1 (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (ξ t : ℝ) :
    ⟪qXi K θ ξ t, e1 θ t⟫ = dataA K θ t - (1 + ξ) := by
  rw [qXi, inner_sub_left, real_inner_smul_left, inner_yII_e1 hs, inner_wII_e1 hc]; ring

theorem inner_qXi_e2 (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (ξ t : ℝ) :
    ⟪qXi K θ ξ t, e2 t⟫ = dataB K t - (1 + ξ) := by
  rw [qXi, inner_sub_left, real_inner_smul_left, inner_yII_e2 hs, inner_wII_e2 hc]; ring

theorem nicheXi_congr {K K' : Set ℝ²} {ξ : ℝ}
    (hA : ∀ t ∈ Icc 0 (π - θ), dataA K θ t = dataA K' θ t)
    (hB : ∀ t ∈ Icc 0 (π - θ), dataB K t = dataB K' t) : nicheXi K θ ξ = nicheXi K' θ ξ := by
  unfold nicheXi
  congr 1
  refine iUnion₂_congr fun t ht => ?_
  have ht' : t ∈ Icc 0 (π - θ) := Ioo_subset_Icc_self ht
  rw [qXi, qXi, yII, yII, hA t ht', hB t ht']

/-- Lemma 17.1.3(a) for the hallway of width `1 + ξ`: a set in `L_ξ(t, q)` avoids the wedge at
the inner corner `q^ξ(t)` built from its own data. -/
theorem subset_LXi_qXi (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) {S : Set ℝ²} {t ξ : ℝ} {q : ℝ²}
    (hq : S ⊆ LXi θ t ξ q) {z : ℝ²} (hz : z ∈ S) : z ∉ WII θ t (qXi S θ ξ t) := by
  have hb1 : BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) := ⟨⟪q, e1 θ t⟫ + (1 + ξ), by
    rintro _ ⟨z', hz', rfl⟩
    have := (hq hz').1.1; simp only [inner_sub_left] at this; simp only; linarith⟩
  have hb2 : BddAbove ((fun z => ⟪z, e2 t⟫) '' S) := ⟨⟪q, e2 t⟫ + (1 + ξ), by
    rintro _ ⟨z', hz', rfl⟩
    have := (hq hz').1.2; simp only [inner_sub_left] at this; simp only; linarith⟩
  have hA := le_dataA hb1 hz
  have hB := le_dataB hb2 hz
  have hA' : dataA S θ t ≤ ⟪q, e1 θ t⟫ + (1 + ξ) := csSup_le ⟨_, z, hz, rfl⟩ (by
      rintro _ ⟨z', hz', rfl⟩
      have := (hq hz').1.1; simp only [inner_sub_left] at this; linarith)
  have hB' : dataB S t ≤ ⟪q, e2 t⟫ + (1 + ξ) := csSup_le ⟨_, z, hz, rfl⟩ (by
      rintro _ ⟨z', hz', rfl⟩
      have := (hq hz').1.2; simp only [inner_sub_left] at this; linarith)
  have hW := (hq hz).2
  rintro ⟨h1, h2⟩
  apply hW
  rw [inner_sub_left, inner_qXi_e1 hs hc] at h1
  rw [inner_sub_left, inner_qXi_e2 hs hc] at h2
  constructor
  · rw [inner_sub_left]; linarith
  · rw [inner_sub_left]; linarith

/-- **Lemma 17.3.2(b)**, single time, for width `1 + ξ`, `ξ ≥ 0`: let `0 < t < γ` and
`|q^ξ₂(t)| < 1/2`, and suppose that `K ∖ W(t, q^ξ(t))` contains a point of each of the lines
`z₂ = ±1/2`. Then `q^ξ(t) ∈ K`. -/
theorem condCXi_at (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsCapII θ K) {ξ : ℝ}
    (hξ : 0 ≤ ξ) {t : ℝ} (ht' : t ∈ Ioo 0 (π - θ)) (hq : |qXi K θ ξ t 1| < 1 / 2) {zp zm : ℝ²}
    (hzp : zp ∈ K \ WII θ t (qXi K θ ξ t)) (ezp : zp 1 = 1 / 2)
    (hzm : zm ∈ K \ WII θ t (qXi K θ ξ t)) (ezm : zm 1 = -(1 / 2)) : qXi K θ ξ t ∈ K := by
  have hA : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hs := hA.sin_pos
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  set q := qXi K θ ξ t with hqdef
  obtain ⟨hql, hqr⟩ := abs_lt.1 hq
  have s1 : 0 < sin (θ + t) :=
    sin_pos_of_pos_of_lt_pi (by linarith [ht'.1]) (by linarith [ht'.2])
  have s2 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht'.1 (by linarith [ht'.2])
  by_contra hqK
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
  have hout : ∀ z ∈ K \ WII θ t q, 0 ≤ ⟪z - q, e1 θ t⟫ ∨ 0 ≤ ⟪z - q, e2 t⟫ := by
    rintro z ⟨hz, hzN⟩
    by_contra hcon
    simp only [not_or, not_le] at hcon
    exact hzN hcon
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
  have hc := (one_add_cos_pos hθ0 h1).ne'
  have hq1 := inner_qXi_e1 hs.ne' hc K ξ t
  have hq2 := inner_qXi_e2 hs.ne' hc K ξ t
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

/-- **Lemma 17.3.2(b)** for `ξ ≥ 0`: a cap of full height whose surviving set `K ∖ N_ξ(K)` meets
both lines `z₂ = ±1/2` satisfies `(C_ξ)`. -/
theorem condCXi_of (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsCapII θ K) {ξ : ℝ}
    (hξ : 0 ≤ ξ) {zp zm : ℝ²} (hzp : zp ∈ K \ nicheXi K θ ξ) (ezp : zp 1 = 1 / 2)
    (hzm : zm ∈ K \ nicheXi K θ ξ) (ezm : zm 1 = -(1 / 2)) : CondCXi K θ ξ := by
  intro t ht hq
  have hs := (Crossings.sinθ_pos h0 h1).ne'
  have hc := (one_add_cos_pos (by linarith [pi_pos]) h1).ne'
  obtain ⟨hql, hqr⟩ := abs_lt.1 hq
  have hq1 := inner_qXi_e1 hs hc K ξ t
  have hq2 := inner_qXi_e2 hs hc K ξ t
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
  have hout : ∀ z ∈ K \ nicheXi K θ ξ, z ∈ K \ WII θ t (qXi K θ ξ t) := fun z hz =>
    ⟨hz.1, fun hW => hz.2 ⟨hK.subset hz.1, mem_iUnion₂.2 ⟨t, ht', hW⟩⟩⟩
  exact condCXi_at h0 h1 hK hξ ht' hq (hout zp hzp) ezp (hout zm hzm) ezm

end AngledSofa.Obtuse
