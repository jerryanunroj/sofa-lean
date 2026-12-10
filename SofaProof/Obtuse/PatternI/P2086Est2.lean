import SofaProof.Obtuse.PatternI.P2086Est1

/-!
# Section 20.8: Lemma 20.8.4, the first passage

With `t₀ = min {θ/2, 2α}`, `α = arctan (sH)`, `Y = A − H`:

* `negG_lt_H`, `negG_le_H`: `G⁻ < H` on `[0, t₀)` and `G⁻ ≤ H` on `[0, t₀]`, by (20.17);
* `negF_lt_H`: `F⁻ < H` on `(sY, t₀]`, by forward integration relative to the constant
  solution `H`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

lemma tzero_le {θ : ℝ} : tzero θ ≤ θ / 2 := min_le_left _ _

lemma Yent_nonneg {θ : ℝ} : 0 ≤ Yent θ := by
  rw [Yent, Asep]; exact sub_nonneg.2 (le_max_left _ _)

namespace ArmSys

variable {θ : ℝ} {F G ra rb q : ℝ → ℝ} (S : ArmSys θ F G ra rb q)
include S

lemma Hc_gt : 1 / 2 < Hc θ := S.num.H_gt


lemma sH_lt_tzero : sin θ * Hc θ < tzero θ :=
  lt_min (S.num.sH_lt_half S.θ_gt) S.num.sH_lt_two_alpha


lemma Yent_lt : Yent θ < Hc θ := by
  have h1 := S.num.cb_lt
  have h2 := S.Hc_gt
  rw [Yent, Asep]
  have : max (Hc θ) (cbar θ) < 2 * Hc θ := max_lt (by linarith) h1
  linarith

lemma sY_lt_tzero : sin θ * Yent θ < tzero θ :=
  (mul_lt_mul_of_pos_left S.Yent_lt S.s_pos).trans S.sH_lt_tzero

lemma negG_le_aux {t : ℝ} (ht : t ∈ Icc 0 (θ / 2)) (hα : t / 2 ≤ arctan (sin θ * Hc θ)) :
    -G t ≤ Hc θ := by
  have N := S.num
  have h1 := S.negG_le_left ht
  have hH := S.Hc_gt
  have hs1 := N.s_gt
  refine h1.trans (max_le (by linarith) ?_)
  have htan : tan (t / 2) ≤ sin θ * Hc θ := by
    rcases eq_or_lt_of_le hα with he | hlt
    · rw [he, tan_arctan]
    · have := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [ht.1, pi_pos])
        (arctan_lt_pi_div_two _) hlt
      rw [tan_arctan] at this; exact this.le
  rw [div_le_iff₀ S.s_pos]; linarith

lemma negG_lt_aux {t : ℝ} (ht : t ∈ Icc 0 (θ / 2)) (hα : t / 2 < arctan (sin θ * Hc θ)) :
    -G t < Hc θ := by
  have N := S.num
  have h1 := S.negG_le_left ht
  have hH := S.Hc_gt
  have hs1 := N.s_gt
  refine h1.trans_lt (max_lt (by linarith) ?_)
  have htan : tan (t / 2) < sin θ * Hc θ := by
    have := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [ht.1, pi_pos])
      (arctan_lt_pi_div_two _) hα
    rwa [tan_arctan] at this
  rw [div_lt_iff₀ S.s_pos]; linarith

/-- `G⁻ ≤ H` on `[0, t₀]`. -/
theorem negG_le_H : ∀ t ∈ Icc 0 (tzero θ), -G t ≤ Hc θ := fun t ht =>
  S.negG_le_aux ⟨ht.1, ht.2.trans tzero_le⟩ (by
    have := ht.2.trans (min_le_right _ _); linarith)

/-- `G⁻ < H` on `[0, t₀)`. -/
theorem negG_lt_H : ∀ t ∈ Ico 0 (tzero θ), -G t < Hc θ := fun t ht =>
  S.negG_lt_aux ⟨ht.1, ht.2.le.trans tzero_le⟩ (by
    have := ht.2.trans_le (min_le_right _ _); linarith)

/-- **Passage through the middle**, first step: `F⁻ < H` on `(sY, t₀]`. -/
theorem negF_lt_H : ∀ t ∈ Ioc (sin θ * Yent θ) (tzero θ), -F t < Hc θ := by
  have N := S.num
  set s := sin θ with hs
  set h := -cos θ with hh
  set H := Hc θ with hHd
  set k := h / s with hk
  have hH := S.Hc_gt
  have hsp := S.s_pos
  set a := s * Yent θ with ha
  set b := tzero θ with hb
  have hab : a ≤ b := S.sY_lt_tzero.le
  have ha0 : 0 ≤ a := mul_nonneg hsp.le Yent_nonneg
  have hbθ : b < θ := tzero_le.trans_lt (by linarith [S.θ_pos])
  have hsub : uIcc a b ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hab, uIcc_of_le S.θ_pos.le]; exact Icc_subset_Icc ha0 hbθ.le
  have hac : AbsolutelyContinuousOnInterval (fun t => exp (k * t) * (-F t - H)) a b :=
    (ac_exp_mul (S.acF.fun_neg.fun_sub (ac_of_contDiff contDiff_const)) k).mono hsub
  have hcu : ContinuousOn (fun t => -F t) (Icc a b) :=
    S.Fc.neg.mono (by rw [uIcc_of_le hab, uIcc_of_le S.θ_pos.le] at hsub; exact hsub)
  have key := barrier_strict (u := fun t => -F t) hab hac hcu (by
      have := S.entry; have := exp_pos (k * a)
      exact mul_nonpos_of_nonneg_of_nonpos this.le (by linarith))
    (fun t _ hFt => by
      have := exp_pos (k * t)
      exact mul_neg_of_pos_of_neg this (by linarith)) (by
      filter_upwards [S.kinF_neg, S.acF.ae_differentiableAt] with t h1 hd ht hFt
      have htI : t ∈ Ioo 0 θ := ⟨ha0.trans_lt ht.1, ht.2.trans hbθ⟩
      have hdF := (hd (by rw [uIcc_of_le S.θ_pos.le]; exact Ioo_subset_Icc_self htI)).hasDerivAt
      have hD : HasDerivAt (fun t => exp (k * t) * (-F t - H)) _ t :=
        hasDerivAt_exp_mul (hdF.neg.sub (hasDerivAt_const t H)) k
      rw [hD.deriv]
      have k1 := h1 htI (by linarith)
      have hV : max (-G t) 0 < H := max_lt (S.negG_lt_H t ⟨htI.1.le, ht.2⟩) (by linarith)
      have hHH := N.one_add_hH
      have hsk : s * (k * (-F t - H) + (-deriv F t - 0)) =
          h * (-F t - H) - s * deriv F t := by
        have hs0 : s ≠ 0 := hsp.ne'
        rw [hk]; field_simp; ring
      have : s * (k * (-F t - H) + (-deriv F t - 0)) < 0 := by
        rw [hsk]
        have : 1 + h * H = 2 * H := hHH
        nlinarith
      have : k * (-F t - H) + (-deriv F t - 0) < 0 := by
        by_contra hc; push Not at hc; nlinarith
      exact mul_neg_of_pos_of_neg (exp_pos _) this)
  intro t ht
  have := key t ht
  have := exp_pos (k * t)
  by_contra hc; push Not at hc
  nlinarith

end ArmSys

end AngledSofa.Obtuse.PatternI.P2086
