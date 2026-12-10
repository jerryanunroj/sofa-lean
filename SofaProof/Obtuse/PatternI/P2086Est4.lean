import SofaProof.Obtuse.PatternI.P2086Est3
import SofaProof.Obtuse.PatternI.P2086Cmp2

/-!
# Section 20.8: Lemma 20.8.4, the linear comparison and the conclusion

* `ratio_step`: Lemma 20.8.3(b) on `[sY + δ, θ − sY − δ]`;
* `left_half`: `G⁻ < 1/2` on the left half;
* `lem2084A : Lem2084A`, **Lemma 20.8.4** (separation of the negative parts).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

lemma sA_eq {θ : ℝ} : sin θ * Asep θ = sin θ * Yent θ + sin θ * Hc θ := by rw [Yent]; ring

namespace ArmSys

variable {θ : ℝ} {F G ra rb q : ℝ → ℝ} (S : ArmSys θ F G ra rb q)
include S

/-- `sA < θ/2`. -/
lemma sA_lt : sin θ * Asep θ < θ / 2 := by
  rw [Asep, mul_max_of_nonneg _ _ S.s_pos.le]
  exact max_lt (S.num.sH_lt_half S.θ_gt) (S.num.scb_lt_half S.θ_gt rfl)

/-- **The linear comparison** (proof of Lemma 20.8.4, using Lemma 20.8.3(b)) on
`[sY + δ, θ − sY − δ]`. -/
theorem ratio_step {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : sin θ * Asep θ + δ ≤ θ / 2) :
    (∀ t ∈ Icc (sin θ * Asep θ + δ) (θ - sin θ * Asep θ - δ), 0 ≤ F t ∧ 0 ≤ G t) ∧
    (∀ t ∈ Icc (sin θ * Yent θ + δ) (θ / 2), -G t < 1 / 2) := by
  have N := S.num
  set s := sin θ with hs
  set h := -cos θ with hh
  set H := Hc θ with hHd
  set Y := Yent θ with hY
  have hsA := sA_eq (θ := θ)
  rw [← hs, ← hY, ← hHd] at hsA
  set p := s * Y + δ with hp
  set r := θ - s * Y - δ with hr
  have hsp := S.s_pos
  have hH := S.Hc_gt
  have hY0 : 0 ≤ Y := Yent_nonneg
  have hsY0 : 0 ≤ s * Y := mul_nonneg hsp.le hY0
  have hsH : 0 < s * H := mul_pos hsp (by linarith)
  have hpr : p ≤ r := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hrθ : r ≤ θ := by linarith
  have hsub : uIcc p r ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hpr, uIcc_of_le S.θ_pos.le]; exact Icc_subset_Icc hp0 hrθ
  set U : ℝ → ℝ := fun t => max (-F t) 0 with hU
  set V : ℝ → ℝ := fun t => max (-G t) 0 with hV
  have hU0 : ∀ t ∈ Icc p r, 0 ≤ U t ∧ U t < H := fun t ht =>
    ⟨le_max_right _ _, max_lt (S.negF_lt_H_all t ⟨by linarith [ht.1], ht.2.trans hrθ⟩)
      (by linarith)⟩
  have hV0 : ∀ t ∈ Icc p r, 0 ≤ V t ∧ V t < H := fun t ht =>
    ⟨le_max_right _ _, max_lt (S.negG_lt_H_all t ⟨hp0.trans ht.1, by linarith [ht.2]⟩)
      (by linarith)⟩
  set a := max (U p) (V r) with ha
  have ha0 : 0 ≤ a := (hU0 p ⟨le_rfl, hpr⟩).1.trans (le_max_left _ _)
  have haH : a < H := max_lt (hU0 p ⟨le_rfl, hpr⟩).2 (hV0 r ⟨hpr, le_rfl⟩).2
  have hsa : s * a ≤ s * H := mul_le_mul_of_nonneg_left haH.le hsp.le
  have hHH : 1 + h * H = 2 * H := N.one_add_hH
  have hdiffF := S.acF.ae_differentiableAt
  have hdiffG := S.acG.ae_differentiableAt
  have key := linear_compare (U := U) (V := V) (a := a) hpr hsp N.h_pos.le hHH
    (ac_posPart (S.acF.fun_neg.mono hsub)) (ac_posPart (S.acG.fun_neg.mono hsub)) hU0 hV0 ha0
    haH (le_max_left _ _) (le_max_right _ _) (by linarith) (by
      filter_upwards [S.kinF_neg, hdiffF] with t h1 hd ht hpos
      have htI : t ∈ Ioo 0 θ := ⟨hp0.trans_lt ht.1, ht.2.trans_le hrθ⟩
      have hdF := (hd (by rw [uIcc_of_le S.θ_pos.le]; exact Ioo_subset_Icc_self htI)).hasDerivAt
      have hFt : 0 < -F t := by
        by_contra hc; push Not at hc
        have : U t = 0 := max_eq_right hc
        linarith
      have e1 : deriv U t = -deriv F t := (hasDerivAt_posPart_of_pos hdF.neg hFt).deriv
      have e2 : U t = -F t := max_eq_left hFt.le
      have hVt : max (-G t) 0 = V t := rfl
      rw [e1, e2]
      have := h1 htI (by linarith)
      linarith) (by
      filter_upwards [S.kinG_neg, hdiffG] with t h1 hd ht hpos
      have htI : t ∈ Ioo 0 θ := ⟨hp0.trans_lt ht.1, ht.2.trans_le hrθ⟩
      have hdG := (hd (by rw [uIcc_of_le S.θ_pos.le]; exact Ioo_subset_Icc_self htI)).hasDerivAt
      have hGt : 0 < -G t := by
        by_contra hc; push Not at hc
        have : V t = 0 := max_eq_right hc
        linarith
      have e1 : deriv V t = -deriv G t := (hasDerivAt_posPart_of_pos hdG.neg hGt).deriv
      have e2 : V t = -G t := max_eq_left hGt.le
      have hUt : max (-F t) 0 = U t := rfl
      rw [e1, e2]
      have := h1 htI (by linarith)
      linarith)
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have htI : t ∈ Icc p r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨k1, k2⟩ := key t htI
    rw [rampL_eq_zero hsp (by linarith [ht.1]), rampR_eq_zero hsp (by linarith [ht.2])] at k1 k2
    have hu : -F t ≤ U t := le_max_left _ _
    have hv : -G t ≤ V t := le_max_left _ _
    constructor <;> linarith
  · have htI : t ∈ Icc p r := ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨-, k2⟩ := key t htI
    rw [rampR_eq_zero hsp (by linarith [ht.2])] at k2
    have hv : -G t ≤ V t := le_max_left _ _
    have hl := rampL_le hsp ha0 ht.1 (a := a)
    have hl0 := rampL_nonneg a p s t
    have hh1 := N.h_lt
    have hH1 : H < 0.79 := N.H_lt
    have : h / 2 * rampL a p s t ≤ h / 2 * a :=
      mul_le_mul_of_nonneg_left hl (by linarith [N.h_pos])
    nlinarith [N.h_pos]

/-- **Lemma 20.8.4**, the left half: `G⁻ < 1/2` on `[0, θ/2]`. -/
theorem left_half : ∀ t ∈ Icc 0 (θ / 2), max (-G t) 0 < 1 / 2 := by
  have N := S.num
  have hsp := S.s_pos
  have hYH := S.Yent_lt
  have hA := S.sA_lt
  have hsA := sA_eq (θ := θ)
  set δ := min (sin θ * (Hc θ - Yent θ)) (θ / 2 - sin θ * Asep θ) / 2 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < min (sin θ * (Hc θ - Yent θ)) (θ / 2 - sin θ * Asep θ) :=
      lt_min (mul_pos hsp (by linarith)) (by linarith)
    rw [hδ]; linarith
  have hδ1 : δ < sin θ * (Hc θ - Yent θ) := by
    have := min_le_left (sin θ * (Hc θ - Yent θ)) (θ / 2 - sin θ * Asep θ)
    rw [hδ]; linarith
  have hδ2 : δ ≤ θ / 2 - sin θ * Asep θ := by
    have := min_le_right (sin θ * (Hc θ - Yent θ)) (θ / 2 - sin θ * Asep θ)
    have h0 : 0 ≤ θ / 2 - sin θ * Asep θ := by linarith
    rw [hδ]; linarith
  intro t ht
  refine max_lt ?_ (by norm_num)
  by_cases hc : t ≤ sin θ * Yent θ + δ
  · -- below the height line
    have htH : t < sin θ * Hc θ := by nlinarith
    have h1 := S.negG_le_left ht
    have h2 := N.height_line ht.1 htH.le
    have h3 : t / (sin θ * (1 / (2 - -cos θ))) < 1 := by
      rw [div_lt_one (by have := S.Hc_gt; rw [Hc] at this; positivity)]
      exact htH
    have hs1 := N.s_gt
    refine h1.trans_lt (max_lt (by linarith) ?_)
    have : tan (t / 2) / sin θ = (2 * tan (t / 2) / sin θ) / 2 := by ring
    rw [this]; linarith
  · push Not at hc
    exact (S.ratio_step hδ0 (by linarith)).2 t ⟨hc.le, ht.2⟩

/-- The arms are nonnegative on `(sA, θ − sA)`. -/
lemma nonneg_open : ∀ t ∈ Ioo (sin θ * Asep θ) (θ - sin θ * Asep θ), 0 ≤ F t ∧ 0 ≤ G t := by
  intro t ht
  set δ := min (t - sin θ * Asep θ) (θ - sin θ * Asep θ - t) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have h1 := min_le_left (t - sin θ * Asep θ) (θ - sin θ * Asep θ - t)
  have h2 := min_le_right (t - sin θ * Asep θ) (θ - sin θ * Asep θ - t)
  exact (S.ratio_step hδ0 (by linarith)).1 t ⟨by linarith, by linarith⟩

/-- The arms are nonnegative on `[sA, θ − sA]`. -/
lemma nonneg_closed : ∀ t ∈ Icc (sin θ * Asep θ) (θ - sin θ * Asep θ), 0 ≤ F t ∧ 0 ≤ G t := by
  have hA := S.sA_lt
  have hA0 : 0 ≤ sin θ * Asep θ :=
    mul_nonneg S.s_pos.le ((le_max_left _ _).trans' (by have := S.Hc_gt; linarith))
  have hK : Icc (sin θ * Asep θ) (θ - sin θ * Asep θ) ⊆ Icc 0 θ :=
    Icc_subset_Icc hA0 (by linarith)
  have hne : sin θ * Asep θ ≠ θ - sin θ * Asep θ := by intro h; linarith
  have hcl : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 θ) →
      (∀ t ∈ Ioo (sin θ * Asep θ) (θ - sin θ * Asep θ), 0 ≤ f t) →
      ∀ t ∈ Icc (sin θ * Asep θ) (θ - sin θ * Asep θ), 0 ≤ f t := by
    intro f hf hpos
    have hC : IsClosed (Icc (sin θ * Asep θ) (θ - sin θ * Asep θ) ∩ f ⁻¹' Ici 0) :=
      (hf.mono hK).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hsub : Ioo (sin θ * Asep θ) (θ - sin θ * Asep θ) ⊆
        Icc (sin θ * Asep θ) (θ - sin θ * Asep θ) ∩ f ⁻¹' Ici 0 :=
      fun t ht => ⟨Ioo_subset_Icc_self ht, hpos t ht⟩
    have := closure_minimal hsub hC
    rw [closure_Ioo hne] at this
    exact fun t ht => (this ht).2
  intro t ht
  exact ⟨hcl F S.Fc (fun t ht => (S.nonneg_open t ht).1) t ht,
    hcl G S.Gc (fun t ht => (S.nonneg_open t ht).2) t ht⟩

end ArmSys

/-- **Lemma 20.8.4** (Separation of the negative parts). -/
theorem lem2084A : Lem2084A := by
  intro θ F G ra rb q S
  refine ⟨S.left_half, fun t ht => ?_, S.nonneg_closed, S.sA_lt⟩
  have := S.refl.left_half (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [sub_sub_cancel] using this

end AngledSofa.Obtuse.PatternI.P2086
