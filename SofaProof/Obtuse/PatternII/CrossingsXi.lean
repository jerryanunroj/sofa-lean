import SofaProof.Obtuse.PatternII.LossRescale

/-!
# Pattern II: crossings for the hallway of width `1 + ξ` (Sections 17.3 and 17.4)

Throughout, `π/2 < θ < π`, `γ = π − θ`, `ξ ≥ 0`, `W = 1 + ξ`, `K` is a cap of full height and
`Q = q^ξ = q − ξ w` is the inner corner of the hallway of width `W` (`qXi K θ ξ t`). The
identities `e₁ · Q = a − W`, `e₂ · Q = b − W` replace `e₁ · q = a − 1`, `e₂ · q = b − 1`, and
the proofs of `Crossings` go through with the constant `1` replaced by `W` where it comes from the
width of the hallway.

## Main results

* `qXi_one_zero`, `qXi_one_gamma`: `Q₂(0) = 1/2 + ξ`, `Q₂(γ) = −1/2 − ξ`.
* `lipI_qXi`: the coordinates of `Q` are Lipschitz on `[0, γ]`.
* `mem_nicheXi_of_lt`: **Lemma 17.3.2(a)** for general `ξ`.
* `lem1734c_top`, `lem1734c_bot`, `lem1734d_C`, `lem1734d_A`: **Lemma 17.3.4(c), (d)** for
  general `ξ ≥ 0`.
* `up_crossing`: at an up-crossing one of the two contacts has nonnegative offset (proof of
  Theorem 17.4.2).
* `band_top`, `band_bot`: **Lemma 17.3.5** (the corner path stays left of the inner walls at the
  ends): if `Q₂(t) ≥ 1/2` then `Q₁(t) ≤ Q₁(0) + (1/2 + ξ − Q₂(t)) cot γ`, and if
  `Q₂(t) ≤ −1/2` then `Q₁(t) ≤ Q₁(γ) + (Q₂(t) + 1/2 + ξ) cot γ`. Here `cot γ = −c/s`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace CrossingsXi

open Crossings Concavity

variable {θ : ℝ}

/-! ## Coordinates -/

theorem qXi_apply (K : Set ℝ²) (θ ξ t : ℝ) (i : Fin 2) :
    qXi K θ ξ t i = qII K θ t i - ξ * wII θ t i := by
  simp only [qXi, qII, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `e₁ · Q = a − W` in coordinates. -/
theorem q_rel1 (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (ξ t : ℝ) :
    qXi K θ ξ t 0 * sin (θ + t) - qXi K θ ξ t 1 * cos (θ + t) = dataA K θ t - (1 + ξ) := by
  rw [← inner_e1, inner_qXi_e1 hs hc]

/-- `e₂ · Q = b − W` in coordinates. -/
theorem q_rel2 (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (ξ t : ℝ) :
    qXi K θ ξ t 0 * sin t - qXi K θ ξ t 1 * cos t = dataB K t - (1 + ξ) := by
  rw [← inner_e2, inner_qXi_e2 hs hc]

theorem lipI_w (θ : ℝ) (i : Fin 2) : LipI (π - θ) fun t => wII θ t i := by
  refine LipI.of_contDiff ?_
  fin_cases i
  · simp only [Fin.zero_eta]; simp_rw [LossRescale.wII_zero']; fun_prop
  · simp only [Fin.mk_one]; simp_rw [LossRescale.wII_one']; fun_prop

theorem wII_one_zero (h1 : θ < π) (h0 : 0 ≤ θ) : wII θ 0 1 = -1 := by
  have hc := (one_add_cos_pos h0 h1).ne'
  rw [LossRescale.wII_one', add_zero, cos_zero]
  field_simp
  ring

theorem wII_one_gamma (h1 : θ < π) (h0 : 0 ≤ θ) : wII θ (π - θ) 1 = 1 := by
  have hc := (one_add_cos_pos h0 h1).ne'
  rw [LossRescale.wII_one', show θ + (π - θ) = π by ring, cos_pi, cos_pi_sub]
  field_simp
  ring

theorem wII_zero_zero (θ : ℝ) : wII θ 0 0 = sin θ / (1 + cos θ) := by
  rw [LossRescale.wII_zero', add_zero, sin_zero, add_zero]

theorem wII_zero_gamma (θ : ℝ) : wII θ (π - θ) 0 = sin θ / (1 + cos θ) := by
  rw [LossRescale.wII_zero', show θ + (π - θ) = π by ring, sin_pi, sin_pi_sub, zero_add]

section Data

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
include h0 h1 hK hFH

theorem lipI_qXi (ξ : ℝ) (i : Fin 2) : LipI (π - θ) fun t => qXi K θ ξ t i := by
  simp_rw [qXi_apply]
  exact (LossRescale.lipI_q h0 h1 hK hFH i).sub ((lipI_w θ i).const_mul ξ)

/-- `Q₂(0) = 1/2 + ξ`. -/
theorem qXi_one_zero (ξ : ℝ) : qXi K θ ξ 0 1 = 1 / 2 + ξ := by
  rw [qXi_apply, q1_zero h0 h1 hK hFH, wII_one_zero h1 (by linarith [pi_pos])]
  ring

/-- `Q₂(γ) = −1/2 − ξ`. -/
theorem qXi_one_gamma (ξ : ℝ) : qXi K θ ξ (π - θ) 1 = -(1 / 2) - ξ := by
  rw [qXi_apply, q1_gamma h0 h1 hK hFH, wII_one_gamma h1 (by linarith [pi_pos])]
  ring

end Data

/-! ## Lemma 17.3.2(a) -/

/-- **Lemma 17.3.2(a)**: a point of `H` at the height of `Q(t)`, `0 < t < γ`, and to its left
lies in the niche `N_ξ(K)`. -/
theorem mem_nicheXi_of_lt (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} {ξ t : ℝ}
    (ht : t ∈ Ioo 0 (π - θ)) {z : ℝ²} (hz : z ∈ Hc) (hz1 : z 1 = qXi K θ ξ t 1)
    (hlt : z 0 < qXi K θ ξ t 0) : z ∈ nicheXi K θ ξ := by
  refine ⟨hz, mem_iUnion₂.2 ⟨t, ht, ?_, ?_⟩⟩
  · rw [inner_e1]
    simp only [PiLp.sub_apply, hz1, sub_self, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos (by linarith) (sinS_pos h0 h1 ht)
  · rw [inner_e2]
    simp only [PiLp.sub_apply, hz1, sub_self, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos (by linarith) (sins_pos h0 h1 ht)

/-! ## Lemma 17.3.4 -/

section Two

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
  {ξ : ℝ} (hξ : 0 ≤ ξ)
include h0 h1 hK hFH hξ

/-- The comparison of Lemma 17.3.4(a) for width `W`: a contact `A` with wall 1 at `t₂`, tested
against wall 1 at `t₁`. -/
theorem wall1_test {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (hq : qXi K θ ξ t₁ 1 = qXi K θ ξ t₂ 1) {A : ℝ²} (hA : A ∈ K)
    (hAe : ⟪A, e1 θ t₂⟫ = dataA K θ t₂) :
    (1 + ξ) * (sin (θ + t₁) - sin (θ + t₂)) +
        (qXi K θ ξ t₂ 0 - qXi K θ ξ t₁ 0) * sin (θ + t₁) * sin (θ + t₂) ≤
      (A 1 - qXi K θ ξ t₂ 1) * sin (t₂ - t₁) := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have k1 := le_dataA (hK.bdd ht₁).1 hA
  rw [inner_e1, sub_eq_iff_eq_add.1 (q_rel1 hs hc K ξ t₁).symm] at k1
  rw [inner_e1, sub_eq_iff_eq_add.1 (q_rel1 hs hc K ξ t₂).symm] at hAe
  have k1' := mul_le_mul_of_nonneg_left k1 (sinS_nonneg h0 h1 ht₂)
  have hσ : sin (t₂ - t₁) = sin (θ + t₂) * cos (θ + t₁) - cos (θ + t₂) * sin (θ + t₁) := by
    rw [← sin_sub]; congr 1; ring
  have k2 : sin (θ + t₁) * (A 0 * sin (θ + t₂) - A 1 * cos (θ + t₂)) =
      sin (θ + t₁) * (qXi K θ ξ t₂ 0 * sin (θ + t₂) - qXi K θ ξ t₂ 1 * cos (θ + t₂) +
        (1 + ξ)) := by
    rw [hAe]
  rw [hq] at k1'
  rw [hσ]
  linarith [k1', k2]

/-- The comparison of Lemma 17.3.4(b) for width `W`: a contact `C` with wall 2 at `t₁`, tested
against wall 2 at `t₂`. -/
theorem wall2_test {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (hq : qXi K θ ξ t₁ 1 = qXi K θ ξ t₂ 1) {C : ℝ²} (hC : C ∈ K)
    (hCe : ⟪C, e2 t₁⟫ = dataB K t₁) :
    (C 1 - qXi K θ ξ t₁ 1) * sin (t₂ - t₁) +
        (qXi K θ ξ t₁ 0 - qXi K θ ξ t₂ 0) * sin t₁ * sin t₂ ≤
      (1 + ξ) * (sin t₁ - sin t₂) := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have k1 := le_dataB (hK.bdd ht₂).2 hC
  rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K ξ t₂).symm] at k1
  rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K ξ t₁).symm] at hCe
  have k1' := mul_le_mul_of_nonneg_left k1 (sins_nonneg h0 h1 ht₁)
  have hσ : sin (t₂ - t₁) = sin t₂ * cos t₁ - cos t₂ * sin t₁ := sin_sub _ _
  have k2 : sin t₂ * (C 0 * sin t₁ - C 1 * cos t₁) =
      sin t₂ * (qXi K θ ξ t₁ 0 * sin t₁ - qXi K θ ξ t₁ 1 * cos t₁ + (1 + ξ)) := by
    rw [hCe]
  rw [← hq] at k1'
  rw [hσ]
  linarith [k1', k2]

/-- **Lemma 17.3.4(c)**, first part: two visits at a height `h ≥ 1/2` have `x₂ ≤ x₁`. -/
theorem lem1734c_top {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) (hq : qXi K θ ξ t₁ 1 = qXi K θ ξ t₂ 1) (hh : 1 / 2 ≤ qXi K θ ξ t₂ 1) :
    qXi K θ ξ t₂ 0 ≤ qXi K θ ξ t₁ 0 := by
  by_contra hX
  rw [not_le] at hX
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ ht₂
  have key := wall1_test h0 h1 hK hFH hξ ht₁ ht₂ hq hA hAe
  have hA1 : A 1 ≤ 1 / 2 := (hK.subset hA).2
  have hσ := sin_sub_pos h0 h1 ht₁ ht₂ h12
  have hS := sinS_lt h0 h1 ht₁ ht₂ h12
  have hW := mul_pos (by linarith : (0 : ℝ) < 1 + ξ) (sub_pos.2 hS)
  have hX' : 0 ≤ (qXi K θ ξ t₂ 0 - qXi K θ ξ t₁ 0) * sin (θ + t₁) * sin (θ + t₂) :=
    mul_nonneg (mul_nonneg (by linarith) (sinS_nonneg h0 h1 ht₁)) (sinS_nonneg h0 h1 ht₂)
  have : (A 1 - qXi K θ ξ t₂ 1) * sin (t₂ - t₁) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le
  linarith

/-- **Lemma 17.3.4(c)**, second part: two visits at a height `h ≤ −1/2` have `x₁ ≤ x₂`. -/
theorem lem1734c_bot {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) (hq : qXi K θ ξ t₁ 1 = qXi K θ ξ t₂ 1) (hh : qXi K θ ξ t₁ 1 ≤ -(1 / 2)) :
    qXi K θ ξ t₁ 0 ≤ qXi K θ ξ t₂ 0 := by
  by_contra hX
  rw [not_le] at hX
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨C, hC, -, hCe⟩ := exists_contactC h0 h1 hK hFH x₀ hx₀ ht₁
  have key := wall2_test h0 h1 hK hFH hξ ht₁ ht₂ hq hC hCe
  have hC1 : -(1 / 2) ≤ C 1 := (hK.subset hC).1
  have hσ := sin_sub_pos h0 h1 ht₁ ht₂ h12
  have hs := sins_lt h0 h1 ht₁ ht₂ h12
  have hW := mul_pos (by linarith : (0 : ℝ) < 1 + ξ) (sub_pos.2 hs)
  have hX' : 0 ≤ (qXi K θ ξ t₁ 0 - qXi K θ ξ t₂ 0) * sin t₁ * sin t₂ :=
    mul_nonneg (mul_nonneg (by linarith) (sins_nonneg h0 h1 ht₁)) (sins_nonneg h0 h1 ht₂)
  have : 0 ≤ (C 1 - qXi K θ ξ t₁ 1) * sin (t₂ - t₁) := mul_nonneg (by linarith) hσ.le
  linarith

/-- **Lemma 17.3.4(d)**, first part: if `K` has a contact with wall 2 at time `t₁` with offset
`β ≥ 0` (that is, `v₂(t₁) · (C − Q(t₁)) ≤ 0`), then a later visit to the same height satisfies
`x₂ ≤ x₁`. -/
theorem lem1734d_C {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) (hq : qXi K θ ξ t₁ 1 = qXi K θ ξ t₂ 1) {C : ℝ²} (hC : C ∈ K)
    (hCe : ⟪C, e2 t₁⟫ = dataB K t₁)
    (hβ : (C 0 - qXi K θ ξ t₁ 0) * cos t₁ + (C 1 - qXi K θ ξ t₁ 1) * sin t₁ ≤ 0) :
    qXi K θ ξ t₂ 0 ≤ qXi K θ ξ t₁ 0 := by
  by_contra hX
  rw [not_le] at hX
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ ht₂
  have m1 := wall1_test h0 h1 hK hFH hξ ht₁ ht₂ hq hA hAe
  have hA1 : A 1 ≤ 1 / 2 := (hK.subset hA).2
  have hC1 : -(1 / 2) ≤ C 1 := (hK.subset hC).1
  have hCe' := hCe
  rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K ξ t₁).symm] at hCe'
  have hE : C 1 - qXi K θ ξ t₁ 1 = sin t₁ * ((C 0 - qXi K θ ξ t₁ 0) * cos t₁ +
      (C 1 - qXi K θ ξ t₁ 1) * sin t₁) - (1 + ξ) * cos t₁ := by
    have := sin_sq_add_cos_sq t₁
    linear_combination (-(C 1 - qXi K θ ξ t₁ 1)) * this - cos t₁ * hCe'
  have hE' : C 1 - qXi K θ ξ t₁ 1 ≤ -((1 + ξ) * cos t₁) := by
    rw [hE]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sins_nonneg h0 h1 ht₁) hβ]
  have hAh : A 1 - qXi K θ ξ t₂ 1 ≤ 1 - (1 + ξ) * cos t₁ := by rw [← hq]; linarith
  have hσ := sin_sub_pos h0 h1 ht₁ ht₂ h12
  have m2 := mul_le_mul_of_nonneg_right hAh hσ.le
  have hS2 : sin (θ + t₂) = sin (θ + t₁) * cos (t₂ - t₁) + cos (θ + t₁) * sin (t₂ - t₁) := by
    rw [← sin_add]; congr 1; ring
  have m3 : 0 ≤ sin (θ + t₁) * (1 - cos (t₂ - t₁)) :=
    mul_nonneg (sinS_nonneg h0 h1 ht₁) (by linarith [cos_le_one (t₂ - t₁)])
  have m3' := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ξ) m3
  have hoc := one_lt_cos_sub h0 h1 ht₁
  have m4 := mul_pos (sub_pos.2 hoc) hσ
  have m5 := mul_nonneg hξ (mul_nonneg (by linarith : (0 : ℝ) ≤ cos t₁ - cos (θ + t₁)) hσ.le)
  have hX' : 0 ≤ (qXi K θ ξ t₂ 0 - qXi K θ ξ t₁ 0) * sin (θ + t₁) * sin (θ + t₂) :=
    mul_nonneg (mul_nonneg (by linarith) (sinS_nonneg h0 h1 ht₁)) (sinS_nonneg h0 h1 ht₂)
  have e : (1 + ξ) * sin (θ + t₂) =
      (1 + ξ) * (sin (θ + t₁) * cos (t₂ - t₁) + cos (θ + t₁) * sin (t₂ - t₁)) := by rw [hS2]
  linarith

/-- **Lemma 17.3.4(d)**, second part: if `K` has a contact with wall 1 at time `t₂` with offset
`α ≥ 0` (that is, `v₁(t₂) · (A − Q(t₂)) ≥ 0`), then an earlier visit to the same height
satisfies `x₁ ≤ x₂`. -/
theorem lem1734d_A {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) (hq : qXi K θ ξ t₁ 1 = qXi K θ ξ t₂ 1) {A : ℝ²} (hA : A ∈ K)
    (hAe : ⟪A, e1 θ t₂⟫ = dataA K θ t₂)
    (hα : 0 ≤ (A 0 - qXi K θ ξ t₂ 0) * cos (θ + t₂) + (A 1 - qXi K θ ξ t₂ 1) * sin (θ + t₂)) :
    qXi K θ ξ t₁ 0 ≤ qXi K θ ξ t₂ 0 := by
  by_contra hX
  rw [not_le] at hX
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨C, hC, -, hCe⟩ := exists_contactC h0 h1 hK hFH x₀ hx₀ ht₁
  have m1 := wall2_test h0 h1 hK hFH hξ ht₁ ht₂ hq hC hCe
  have hA1 : A 1 ≤ 1 / 2 := (hK.subset hA).2
  have hC1 : -(1 / 2) ≤ C 1 := (hK.subset hC).1
  have hAe' := hAe
  rw [inner_e1, sub_eq_iff_eq_add.1 (q_rel1 hs hc K ξ t₂).symm] at hAe'
  have hD : A 1 - qXi K θ ξ t₂ 1 = sin (θ + t₂) * ((A 0 - qXi K θ ξ t₂ 0) * cos (θ + t₂) +
      (A 1 - qXi K θ ξ t₂ 1) * sin (θ + t₂)) - (1 + ξ) * cos (θ + t₂) := by
    have := sin_sq_add_cos_sq (θ + t₂)
    linear_combination (-(A 1 - qXi K θ ξ t₂ 1)) * this - cos (θ + t₂) * hAe'
  have hD' : -((1 + ξ) * cos (θ + t₂)) ≤ A 1 - qXi K θ ξ t₂ 1 := by
    rw [hD]; nlinarith [mul_nonneg (sinS_nonneg h0 h1 ht₂) hα]
  have hCh : -((1 + ξ) * cos (θ + t₂)) - 1 ≤ C 1 - qXi K θ ξ t₁ 1 := by rw [hq]; linarith
  have hσ := sin_sub_pos h0 h1 ht₁ ht₂ h12
  have m2 := mul_le_mul_of_nonneg_right hCh hσ.le
  have hs1 : sin t₁ = sin t₂ * cos (t₂ - t₁) - cos t₂ * sin (t₂ - t₁) := by
    rw [← sin_sub]; congr 1; ring
  have m3 : 0 ≤ sin t₂ * (1 - cos (t₂ - t₁)) :=
    mul_nonneg (sins_nonneg h0 h1 ht₂) (by linarith [cos_le_one (t₂ - t₁)])
  have m3' := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ξ) m3
  have hoc := one_lt_cos_sub h0 h1 ht₂
  have m4 := mul_pos (sub_pos.2 hoc) hσ
  have m5 := mul_nonneg hξ (mul_nonneg (by linarith : (0 : ℝ) ≤ cos t₂ - cos (θ + t₂)) hσ.le)
  have hX' : 0 ≤ (qXi K θ ξ t₁ 0 - qXi K θ ξ t₂ 0) * sin t₁ * sin t₂ :=
    mul_nonneg (mul_nonneg (by linarith) (sins_nonneg h0 h1 ht₁)) (sins_nonneg h0 h1 ht₂)
  have e : (1 + ξ) * sin t₁ =
      (1 + ξ) * (sin t₂ * cos (t₂ - t₁) - cos t₂ * sin (t₂ - t₁)) := by rw [hs1]
  linarith

/-- At an up-crossing one of the two contacts has nonnegative offset (proof of
Theorem 17.4.2, from (17.8)). -/
theorem up_crossing {t : ℝ} (ht : t ∈ Ioo 0 (π - θ)) {d0 d1 : ℝ}
    (hd0 : HasDerivAt (fun t => qXi K θ ξ t 0) d0 t)
    (hd1 : HasDerivAt (fun t => qXi K θ ξ t 1) d1 t) (hpos : 0 < d1) :
    (∃ A ∈ K, ⟪A, e1 θ t⟫ = dataA K θ t ∧
      0 ≤ (A 0 - qXi K θ ξ t 0) * cos (θ + t) + (A 1 - qXi K θ ξ t 1) * sin (θ + t)) ∨
    (∃ C ∈ K, ⟪C, e2 t⟫ = dataB K t ∧
      (C 0 - qXi K θ ξ t 0) * cos t + (C 1 - qXi K θ ξ t 1) * sin t ≤ 0) := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have htI : t ∈ Icc 0 (π - θ) := Ioo_subset_Icc_self ht
  have hnhds : Icc 0 (π - θ) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ htI
  obtain ⟨C, hC, -, hCe⟩ := exists_contactC h0 h1 hK hFH x₀ hx₀ htI
  set φ : ℝ → ℝ := fun t' => qXi K θ ξ t' 0 * sin (θ + t') - qXi K θ ξ t' 1 * cos (θ + t') -
    (A 0 * sin (θ + t') - A 1 * cos (θ + t'))
  have hφmin : IsLocalMin φ t := by
    filter_upwards [hnhds] with t' ht'
    simp only [φ]
    rw [q_rel1 hs hc, q_rel1 hs hc]
    have h1' := le_dataA (hK.bdd ht').1 hA
    rw [inner_e1] at h1' hAe
    linarith
  have hS : HasDerivAt (fun t' => sin (θ + t')) (cos (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).sin
  have hC' : HasDerivAt (fun t' => cos (θ + t')) (-sin (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).cos
  have hφd : HasDerivAt φ (d0 * sin (θ + t) + qXi K θ ξ t 0 * cos (θ + t) -
      (d1 * cos (θ + t) + qXi K θ ξ t 1 * -sin (θ + t)) -
      (A 0 * cos (θ + t) - A 1 * -sin (θ + t))) t :=
    ((hd0.mul hS).sub (hd1.mul hC')).sub ((hS.const_mul (A 0)).sub (hC'.const_mul (A 1)))
  have eφ := hφmin.hasDerivAt_eq_zero hφd
  set ψ : ℝ → ℝ := fun t' => qXi K θ ξ t' 0 * sin t' - qXi K θ ξ t' 1 * cos t' -
    (C 0 * sin t' - C 1 * cos t')
  have hψmin : IsLocalMin ψ t := by
    filter_upwards [hnhds] with t' ht'
    simp only [ψ]
    rw [q_rel2 hs hc, q_rel2 hs hc]
    have h1' := le_dataB (hK.bdd ht').2 hC
    rw [inner_e2] at h1' hCe
    linarith
  have hψd : HasDerivAt ψ (d0 * sin t + qXi K θ ξ t 0 * cos t -
      (d1 * cos t + qXi K θ ξ t 1 * -sin t) - (C 0 * cos t - C 1 * -sin t)) t :=
    ((hd0.mul (hasDerivAt_sin t)).sub (hd1.mul (hasDerivAt_cos t))).sub
      (((hasDerivAt_sin t).const_mul (C 0)).sub ((hasDerivAt_cos t).const_mul (C 1)))
  have eψ := hψmin.hasDerivAt_eq_zero hψd
  have hθ : sin θ = sin (θ + t) * cos t - cos (θ + t) * sin t := by
    rw [← sin_sub]; congr 1; ring
  have hsθ := sinθ_pos h0 h1
  have hs1 := sins_pos h0 h1 ht
  have hS1 := sinS_pos h0 h1 ht
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_le] at hcon
  have hα := hcon.1 A hA hAe
  have hβ := hcon.2 C hC hCe
  have key : d1 * sin θ = sin t * ((A 0 - qXi K θ ξ t 0) * cos (θ + t) +
      (A 1 - qXi K θ ξ t 1) * sin (θ + t)) - sin (θ + t) * ((C 0 - qXi K θ ξ t 0) * cos t +
      (C 1 - qXi K θ ξ t 1) * sin t) := by
    rw [hθ]; linear_combination sin t * eφ - sin (θ + t) * eψ
  nlinarith [mul_pos hpos hsθ, mul_neg_of_pos_of_neg hs1 hα, mul_pos hS1 hβ]

/-! ## Lemma 17.3.5 -/

/-- **Lemma 17.3.5**, top: if `Q₂(t) ≥ 1/2`, then `Q(t)` lies weakly left of the inner wall 1 at
time `0`: `Q₁(t) ≤ Q₁(0) + (1/2 + ξ − Q₂(t)) cot γ`, `cot γ = −c/s`. -/
theorem band_top {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hh : 1 / 2 ≤ qXi K θ ξ t 1) :
    qXi K θ ξ t 0 ≤ qXi K θ ξ 0 0 + (1 / 2 + ξ - qXi K θ ξ t 1) * (-cos θ / sin θ) := by
  have hsθ := sinθ_pos h0 h1
  have hs := hsθ.ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have hγ : 0 ≤ π - θ := by linarith
  have ht0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, hγ⟩
  have htγ : t < π - θ := by
    refine lt_of_le_of_ne ht.2 fun he => ?_
    rw [he, qXi_one_gamma h0 h1 hK hFH] at hh
    linarith
  have hS : 0 < sin (θ + t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith)
  have hSle : sin (θ + t) ≤ sin θ := by
    rcases eq_or_lt_of_le ht.1 with he | hlt
    · rw [← he, add_zero]
    · have := sinS_lt h0 h1 ht0 ht hlt; rw [add_zero] at this; exact this.le
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ ht
  have hA1 : A 1 ≤ 1 / 2 := (hK.subset hA).2
  have k1 := le_dataA (hK.bdd ht0).1 hA
  rw [inner_e1, sub_eq_iff_eq_add.1 (q_rel1 hs hc K ξ 0).symm, qXi_one_zero h0 h1 hK hFH,
    add_zero] at k1
  rw [inner_e1, sub_eq_iff_eq_add.1 (q_rel1 hs hc K ξ t).symm] at hAe
  have k1' := mul_le_mul_of_nonneg_left k1 hS.le
  have k2 : sin θ * (A 0 * sin (θ + t) - A 1 * cos (θ + t)) =
      sin θ * (qXi K θ ξ t 0 * sin (θ + t) - qXi K θ ξ t 1 * cos (θ + t) + (1 + ξ)) := by
    rw [hAe]
  have hid : sin θ * cos (θ + t) - cos θ * sin (θ + t) = -sin t := by
    rw [← sin_sub, show θ - (θ + t) = -t by ring, sin_neg]
  have hst : 0 ≤ sin t := sins_nonneg h0 h1 ht
  have m1 := mul_nonpos_of_nonpos_of_nonneg (by linarith : A 1 - qXi K θ ξ t 1 ≤ 0) hst
  have m2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 + ξ)
    (by linarith : sin (θ + t) - sin θ ≤ 0)
  have key : (qXi K θ ξ t 0 - qXi K θ ξ 0 0) * sin θ * sin (θ + t) ≤
      (1 / 2 + ξ - qXi K θ ξ t 1) * (-cos θ) * sin (θ + t) := by
    have e1 : qXi K θ ξ t 1 * (sin θ * cos (θ + t) - cos θ * sin (θ + t)) =
        -(qXi K θ ξ t 1 * sin t) := by rw [hid]; ring
    have e2 : A 1 * (sin θ * cos (θ + t) - cos θ * sin (θ + t)) = -(A 1 * sin t) := by
      rw [hid]; ring
    linarith
  have key' : (qXi K θ ξ t 0 - qXi K θ ξ 0 0) * sin θ ≤ (1 / 2 + ξ - qXi K θ ξ t 1) * (-cos θ) :=
    le_of_mul_le_mul_right key hS
  rw [show qXi K θ ξ 0 0 + (1 / 2 + ξ - qXi K θ ξ t 1) * (-cos θ / sin θ) =
    qXi K θ ξ 0 0 + (1 / 2 + ξ - qXi K θ ξ t 1) * (-cos θ) / sin θ by ring,
    ← sub_le_iff_le_add', le_div_iff₀ hsθ]
  exact key'

/-- **Lemma 17.3.5**, bottom: if `Q₂(t) ≤ −1/2`, then `Q(t)` lies weakly left of the inner
wall 2 at time `γ`: `Q₁(t) ≤ Q₁(γ) + (Q₂(t) + 1/2 + ξ) cot γ`, `cot γ = −c/s`. -/
theorem band_bot {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hh : qXi K θ ξ t 1 ≤ -(1 / 2)) :
    qXi K θ ξ t 0 ≤ qXi K θ ξ (π - θ) 0 + (qXi K θ ξ t 1 + 1 / 2 + ξ) * (-cos θ / sin θ) := by
  have hsθ := sinθ_pos h0 h1
  have hs := hsθ.ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have hγ : 0 ≤ π - θ := by linarith
  have htγ : (π - θ) ∈ Icc 0 (π - θ) := ⟨hγ, le_rfl⟩
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun he => ?_
    rw [← he, qXi_one_zero h0 h1 hK hFH] at hh
    linarith
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [ht.2])
  have hsle : sin t ≤ sin θ := by
    rcases eq_or_lt_of_le ht.2 with he | hlt
    · rw [he, sin_pi_sub]
    · have := sins_lt h0 h1 ht htγ hlt; rw [sin_pi_sub] at this; exact this.le
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨C, hC, -, hCe⟩ := exists_contactC h0 h1 hK hFH x₀ hx₀ ht
  have hC1 : -(1 / 2) ≤ C 1 := (hK.subset hC).1
  have k1 := le_dataB (hK.bdd htγ).2 hC
  rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K ξ (π - θ)).symm,
    qXi_one_gamma h0 h1 hK hFH, sin_pi_sub, cos_pi_sub] at k1
  rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K ξ t).symm] at hCe
  have k1' := mul_le_mul_of_nonneg_left k1 hst.le
  have k2 : sin θ * (C 0 * sin t - C 1 * cos t) =
      sin θ * (qXi K θ ξ t 0 * sin t - qXi K θ ξ t 1 * cos t + (1 + ξ)) := by
    rw [hCe]
  have hid : sin θ * cos t + cos θ * sin t = sin (θ + t) := by rw [sin_add]
  have hS := sinS_nonneg h0 h1 ht
  have m1 := mul_nonpos_of_nonpos_of_nonneg (by linarith : qXi K θ ξ t 1 - C 1 ≤ 0) hS
  have m2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 + ξ)
    (by linarith : sin t - sin θ ≤ 0)
  have key : (qXi K θ ξ t 0 - qXi K θ ξ (π - θ) 0) * sin θ * sin t ≤
      (qXi K θ ξ t 1 + 1 / 2 + ξ) * (-cos θ) * sin t := by
    have e1 : qXi K θ ξ t 1 * (sin θ * cos t + cos θ * sin t) = qXi K θ ξ t 1 * sin (θ + t) := by
      rw [hid]
    have e2 : C 1 * (sin θ * cos t + cos θ * sin t) = C 1 * sin (θ + t) := by rw [hid]
    linarith
  have key' : (qXi K θ ξ t 0 - qXi K θ ξ (π - θ) 0) * sin θ ≤
      (qXi K θ ξ t 1 + 1 / 2 + ξ) * (-cos θ) :=
    le_of_mul_le_mul_right key hst
  rw [show qXi K θ ξ (π - θ) 0 + (qXi K θ ξ t 1 + 1 / 2 + ξ) * (-cos θ / sin θ) =
    qXi K θ ξ (π - θ) 0 + (qXi K θ ξ t 1 + 1 / 2 + ξ) * (-cos θ) / sin θ by ring,
    ← sub_le_iff_le_add', le_div_iff₀ hsθ]
  exact key'

end Two

end CrossingsXi

end AngledSofa.Obtuse
