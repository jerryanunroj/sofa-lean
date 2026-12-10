import SofaProof.Obtuse.PatternI.P2086Est2

/-!
# Section 20.8: Lemma 20.8.4, the middle interval

* `middle`: on `[t₀, θ − t₀]` both negative parts stay below `H` (Lemma 20.8.3(a), since the
  middle interval is too short for a quarter turn);
* `negF_lt_H_all`, `negG_lt_H_all`: `F⁻ < H` on `(sY, θ]` and `G⁻ < H` on `[0, θ − sY)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace ArmSys

variable {θ : ℝ} {F G ra rb q : ℝ → ℝ} (S : ArmSys θ F G ra rb q)
include S

/-- The mirror of `negF_lt_H`: `G⁻(θ − t) < H` for `t ∈ (sY, t₀]`. -/
lemma negG_refl_lt_H : ∀ t ∈ Ioc (sin θ * Yent θ) (tzero θ), -G (θ - t) < Hc θ :=
  S.refl.negF_lt_H

/-- The mirror of `negG_lt_H`: `F⁻(θ − t) < H` for `t ∈ [0, t₀)`. -/
lemma negF_refl_lt_H : ∀ t ∈ Ico 0 (tzero θ), -F (θ - t) < Hc θ :=
  S.refl.negG_lt_H

/-- **The middle interval** (proof of Lemma 20.8.4): if `t₀ < θ − t₀`, both negative parts stay
below `H` on `[t₀, θ − t₀]`. -/
theorem middle (hlt : tzero θ < θ - tzero θ) :
    ∀ t ∈ Icc (tzero θ) (θ - tzero θ), -F t < Hc θ ∧ -G t < Hc θ := by
  have N := S.num
  set s := sin θ with hs
  set h := -cos θ with hh
  set H := Hc θ with hHd
  set p := tzero θ with hp
  set r := θ - tzero θ with hr
  have hH := S.Hc_gt
  have hsp := S.s_pos
  have hh0 := N.h_pos
  have hpr : p ≤ r := hlt.le
  have hp0 : 0 ≤ p := le_of_lt ((mul_nonneg hsp.le Yent_nonneg).trans_lt S.sY_lt_tzero)
  have hrθ : r ≤ θ := by linarith
  have hsub : uIcc p r ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hpr, uIcc_of_le S.θ_pos.le]; exact Icc_subset_Icc hp0 hrθ
  -- the length is below a quarter turn
  have hp2 : p = 2 * arctan (s * H) := by
    rcases min_choice (θ / 2) (2 * arctan (s * H)) with h1 | h1
    · exfalso; have : p = θ / 2 := h1; linarith
    · exact h1
  have hlen : r - p < s * π / 4 := by
    have := N.middle_short S.θ_gt S.θ_lt rfl rfl
    have e : s * (1 / (2 - h)) = s * H := rfl
    rw [e, ← hp2] at this
    have hr' : r = θ - p := rfl
    linarith
  -- the incoming values
  have hFp : -F p < H := S.negF_lt_H p ⟨S.sY_lt_tzero, le_rfl⟩
  have hGr : -G r < H := S.negG_refl_lt_H p ⟨S.sY_lt_tzero, le_rfl⟩
  set C := (max (max (-F p) (-G r)) 0 + H) / 2 with hC
  have hC0 : 0 < C := by have := le_max_right (max (-F p) (-G r)) 0; rw [hC]; linarith
  have hCH : C < H := by
    rw [hC]; have : max (max (-F p) (-G r)) 0 < H := max_lt (max_lt hFp hGr) (by linarith)
    linarith
  have hFC : -F p < C := by
    rw [hC]; have := le_max_left (max (-F p) (-G r)) 0
    have := le_max_left (-F p) (-G r); linarith
  have hGC : -G r < C := by
    rw [hC]; have := le_max_left (max (-F p) (-G r)) 0
    have := le_max_right (-F p) (-G r); linarith
  have hHmul : (2 - h) * H = 1 := by
    have h1 : 1 / (2 - h) * (2 - h) = 1 := N.H_mul
    rw [mul_comm]; exact h1
  have h2C : (2 - h) * C < 1 := by
    have : (2 - h) * C < (2 - h) * H := mul_lt_mul_of_pos_left hCH N.two_sub_pos
    linarith
  set A : ℝ → ℝ := fun t => max (-F t - C) 0 with hA
  set B : ℝ → ℝ := fun t => max (-G t - C) 0 with hB
  have hFac : AbsolutelyContinuousOnInterval (fun t => -F t - C) p r :=
    (S.acF.fun_neg.fun_sub (ac_of_contDiff contDiff_const)).mono hsub
  have hGac : AbsolutelyContinuousOnInterval (fun t => -G t - C) p r :=
    (S.acG.fun_neg.fun_sub (ac_of_contDiff contDiff_const)).mono hsub
  have hdiffF := S.acF.ae_differentiableAt
  have hdiffG := S.acG.ae_differentiableAt
  have key := quarter_turn (A := A) (B := B) hpr hsp hh0.le (ac_posPart hFac)
    (ac_posPart hGac) (fun t _ => le_max_right _ _) (fun t _ => le_max_right _ _)
    (max_eq_right (by linarith)) (max_eq_right (by linarith)) (by
      filter_upwards [S.kinF_neg, hdiffF] with t h1 hd ht
      have htI : t ∈ Ioo 0 θ := ⟨hp0.trans_lt ht.1, ht.2.trans_le hrθ⟩
      have hdF := (hd (by rw [uIcc_of_le S.θ_pos.le]; exact Ioo_subset_Icc_self htI)).hasDerivAt
      have hf : HasDerivAt (fun t => -F t - C) (-deriv F t - 0) t :=
        hdF.neg.sub (hasDerivAt_const t C)
      have hB0 : 0 ≤ B t := le_max_right _ _
      have hVB : max (-G t) 0 ≤ B t + C := max_le (by have := le_max_left (-G t - C) 0; linarith)
        (by linarith)
      rcases lt_trichotomy (-F t - C) 0 with hneg | hzero | hpos
      · have e1 : deriv A t = 0 := (hasDerivAt_posPart_of_neg hf.continuousAt hneg).deriv
        have e2 : A t = 0 := max_eq_right hneg.le
        rw [e1, e2]; linarith
      · have h0 : A t = 0 := max_eq_right hzero.le
        have : deriv A t = 0 := deriv_eq_zero_of_nonneg_of_eq_zero (A := A) ht
          (fun x _ => le_max_right (-F x - C) 0) h0
        rw [this, h0]; linarith
      · have e1 : deriv A t = -deriv F t - 0 := (hasDerivAt_posPart_of_pos hf hpos).deriv
        have e2 : A t = -F t - C := max_eq_left hpos.le
        rw [e1, e2]
        have k := h1 htI (by linarith)
        nlinarith) (by
      filter_upwards [S.kinG_neg, hdiffG] with t h1 hd ht
      have htI : t ∈ Ioo 0 θ := ⟨hp0.trans_lt ht.1, ht.2.trans_le hrθ⟩
      have hdG := (hd (by rw [uIcc_of_le S.θ_pos.le]; exact Ioo_subset_Icc_self htI)).hasDerivAt
      have hf : HasDerivAt (fun t => -G t - C) (-deriv G t - 0) t :=
        hdG.neg.sub (hasDerivAt_const t C)
      have hA0 : 0 ≤ A t := le_max_right _ _
      have hUA : max (-F t) 0 ≤ A t + C := max_le (by have := le_max_left (-F t - C) 0; linarith)
        (by linarith)
      rcases lt_trichotomy (-G t - C) 0 with hneg | hzero | hpos
      · have e1 : deriv B t = 0 := (hasDerivAt_posPart_of_neg hf.continuousAt hneg).deriv
        have e2 : B t = 0 := max_eq_right hneg.le
        rw [e1, e2]; linarith
      · have h0 : B t = 0 := max_eq_right hzero.le
        have : deriv B t = 0 := deriv_eq_zero_of_nonneg_of_eq_zero (A := B) ht
          (fun x _ => le_max_right (-G x - C) 0) h0
        rw [this, h0]; linarith
      · have e1 : deriv B t = -deriv G t - 0 := (hasDerivAt_posPart_of_pos hf hpos).deriv
        have e2 : B t = -G t - C := max_eq_left hpos.le
        rw [e1, e2]
        have k := h1 htI (by linarith)
        nlinarith) hlen
  intro t ht
  obtain ⟨hAt, hBt⟩ := key t ht
  have h1 : -F t - C ≤ 0 := by rw [← hAt]; exact le_max_left _ _
  have h2 : -G t - C ≤ 0 := by rw [← hBt]; exact le_max_left _ _
  exact ⟨by linarith, by linarith⟩

/-- `F⁻ < H` on `(sY, θ]`. -/
theorem negF_lt_H_all : ∀ t ∈ Ioc (sin θ * Yent θ) θ, -F t < Hc θ := by
  intro t ht
  by_cases h1 : t ≤ tzero θ
  · exact S.negF_lt_H t ⟨ht.1, h1⟩
  by_cases h2 : θ - t < tzero θ
  · have := S.negF_refl_lt_H (θ - t) ⟨by linarith [ht.2], h2⟩
    rwa [sub_sub_cancel] at this
  push Not at h1 h2
  exact (S.middle (by linarith) t ⟨h1.le, by linarith⟩).1

/-- `G⁻ < H` on `[0, θ − sY)`. -/
theorem negG_lt_H_all : ∀ t ∈ Ico 0 (θ - sin θ * Yent θ), -G t < Hc θ := by
  intro t ht
  by_cases h1 : t < tzero θ
  · exact S.negG_lt_H t ⟨ht.1, h1⟩
  by_cases h2 : θ - t ≤ tzero θ
  · have := S.negG_refl_lt_H (θ - t) ⟨by linarith [ht.2], h2⟩
    rwa [sub_sub_cancel] at this
  push Not at h1 h2
  exact (S.middle (by linarith) t ⟨h1, by linarith⟩).2

end ArmSys

end AngledSofa.Obtuse.PatternI.P2086
