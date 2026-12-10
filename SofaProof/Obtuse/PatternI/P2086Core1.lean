import SofaProof.Obtuse.PatternI.P2086Est4

/-!
# Section 20.8: Proposition 20.8.5 (the core between the two zeros)

* `left_zero`: on the left half, `F` increases strictly to its first zero `φ_F < θ/2`, with
  `sF' > |c||F|` before it, and both arms are nonnegative on `[φ_F, θ/2]`;
* `prop2085A : Prop2085A`, **Proposition 20.8.5**: the same on the right by reflection, then the
  coupled inequalities (19.12) on `[φ_F, χ_G]` and strict positivity by forward and backward
  integration with forcing at least `1/2`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace ArmSys

variable {θ : ℝ} {F G ra rb q : ℝ → ℝ} (S : ArmSys θ F G ra rb q)
include S

lemma hasDerivF : ∀ᵐ t, t ∈ Ioo 0 θ → HasDerivAt F (deriv F t) t := by
  filter_upwards [S.acF.ae_differentiableAt] with t hd ht
  exact (hd (by rw [uIcc_of_le S.θ_pos.le]; exact Ioo_subset_Icc_self ht)).hasDerivAt

lemma hasDerivG : ∀ᵐ t, t ∈ Ioo 0 θ → HasDerivAt G (deriv G t) t := by
  filter_upwards [S.acG.ae_differentiableAt] with t hd ht
  exact (hd (by rw [uIcc_of_le S.θ_pos.le]; exact Ioo_subset_Icc_self ht)).hasDerivAt

lemma F0_neg : F 0 < 0 := by
  rw [S.F0]; exact div_neg_of_neg_of_pos S.c_neg (pow_pos S.s_pos 2)

/-- **The left half** (proof of Proposition 20.8.5). -/
theorem left_zero : ∃ φ : ℝ, 0 < φ ∧ φ < θ / 2 ∧ StrictMonoOn F (Icc 0 φ) ∧
    (∀ t ∈ Ico 0 φ, F t < 0) ∧ F φ = 0 ∧
    (∀ᵐ t, t ∈ Ioo 0 φ → -cos θ * |F t| < sin θ * deriv F t) ∧
    (∀ t ∈ Icc φ (θ / 2), 0 ≤ F t ∧ 0 ≤ G t) := by
  obtain ⟨hV, -, hnn, hA⟩ := lem2084A θ F G ra rb q S
  have hsp := S.s_pos
  have hθ := S.θ_pos
  have hh0 : 0 < -cos θ := by linarith [S.c_neg]
  have hA0 : 0 ≤ sin θ * Asep θ :=
    mul_nonneg hsp.le ((le_max_left _ _).trans' (by have := S.Hc_gt; linarith))
  have hFA : 0 ≤ F (sin θ * Asep θ) := (hnn _ ⟨le_rfl, by linarith⟩).1
  have hcF : ContinuousOn (fun t => -F t) (Icc 0 (sin θ * Asep θ)) :=
    (S.Fc.mono (Icc_subset_Icc le_rfl (by linarith))).neg
  obtain ⟨φ, hφI, hφ0, hφneg⟩ := exists_first_nonpos hA0 hcF (by linarith)
  have hF0 := S.F0_neg
  have hφpos : 0 < φ := by
    rcases eq_or_lt_of_le hφI.1 with h | h
    · rw [← h] at hφ0; linarith
    · exact h
  have hφθ : φ < θ / 2 := lt_of_le_of_lt hφI.2 hA
  have hneg : ∀ t ∈ Ico 0 φ, F t < 0 := fun t ht => by have := hφneg t ht; linarith
  have hFφ : F φ = 0 := by
    have hle : F φ ≤ 0 := by
      have hK : Icc 0 φ ⊆ Icc 0 θ := Icc_subset_Icc le_rfl (by linarith)
      have hC : IsClosed (Icc 0 φ ∩ F ⁻¹' Iic 0) :=
        (S.Fc.mono hK).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hsub : Ico 0 φ ⊆ Icc 0 φ ∩ F ⁻¹' Iic 0 :=
        fun t ht => ⟨Ico_subset_Icc_self ht, (hneg t ht).le⟩
      have := closure_minimal hsub hC
      rw [closure_Ico hφpos.ne] at this
      exact (this ⟨hφpos.le, le_rfl⟩).2
    linarith
  have hkin : ∀ᵐ t, t ∈ Ioo 0 (θ / 2) → F t < 0 → -cos θ * |F t| < sin θ * deriv F t := by
    filter_upwards [S.kinF_neg] with t h1 ht hFt
    have htI : t ∈ Ioo 0 θ := ⟨ht.1, by linarith [ht.2]⟩
    have hv := hV t ⟨ht.1.le, ht.2.le⟩
    have := h1 htI hFt
    rw [abs_of_neg hFt]; linarith
  have hpos_d : ∀ᵐ t, t ∈ Ioo 0 (θ / 2) → F t < 0 → 0 < deriv F t := by
    filter_upwards [hkin] with t h1 ht hFt
    have := h1 ht hFt
    have h2 : 0 ≤ -cos θ * |F t| := mul_nonneg hh0.le (abs_nonneg _)
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hsp.le
    linarith
  have hsubφ : uIcc φ (θ / 2) ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hφθ.le, uIcc_of_le hθ.le]; exact Icc_subset_Icc hφpos.le (by linarith)
  have hFnn : ∀ t ∈ Icc φ (θ / 2), 0 ≤ F t := by
    have := barrier_weak (φ := fun t => -F t) hφθ.le (S.acF.fun_neg.mono hsubφ)
      (by simp [hFφ]) (by
        filter_upwards [hpos_d, S.hasDerivF] with t h1 h2 ht hFt
        have htI : t ∈ Ioo 0 (θ / 2) := ⟨hφpos.trans ht.1, ht.2⟩
        have htI' : t ∈ Ioo 0 θ := ⟨htI.1, by linarith [htI.2]⟩
        have e : deriv (fun t => -F t) t = -deriv F t := (h2 htI').neg.deriv
        rw [e]; linarith [h1 htI (by linarith)])
    intro t ht
    have h3 : -F t ≤ 0 := this t ht
    linarith
  have hGnn : ∀ t ∈ Icc φ (θ / 2), 0 ≤ G t := by
    intro t0 ht0
    by_contra hc; push Not at hc
    have hGh : 0 ≤ G (θ / 2) := (hnn (θ / 2) ⟨by linarith, by linarith⟩).2
    have hcG : ContinuousOn (fun t => -G t) (Icc t0 (θ / 2)) :=
      (S.Gc.mono (Icc_subset_Icc (hφpos.le.trans ht0.1) (by linarith))).neg
    obtain ⟨c, hcI, hc0, hcneg⟩ := exists_first_nonpos ht0.2 hcG (by linarith)
    have hct : t0 < c := by
      rcases eq_or_lt_of_le hcI.1 with h | h
      · rw [← h] at hc0; linarith
      · exact h
    have hsub' : uIcc t0 c ⊆ uIcc 0 θ := by
      rw [uIcc_of_le hct.le, uIcc_of_le hθ.le]
      exact Icc_subset_Icc (hφpos.le.trans ht0.1) (by linarith [hcI.2])
    have := ac_lt_of_deriv_neg (S.acG.mono hsub') hct (by
      filter_upwards [S.kinG_neg] with t h1 ht
      have htI' : t ∈ Ioo 0 θ :=
        ⟨by linarith [hφpos, ht0.1, ht.1], by linarith [ht.2, hcI.2]⟩
      have hGt : G t < 0 := by have := hcneg t ⟨ht.1.le, ht.2⟩; linarith
      have hFt : 0 ≤ F t := hFnn t ⟨by linarith [ht0.1, ht.1], by linarith [ht.2, hcI.2]⟩
      have k := h1 htI' hGt
      rw [max_eq_right (by linarith : -F t ≤ 0)] at k
      by_contra hc'; push Not at hc'
      have := mul_le_mul_of_nonneg_left hc' hsp.le
      nlinarith [mul_pos hh0 (neg_pos.2 hGt)])
    linarith
  refine ⟨φ, hφpos, hφθ, ?_, hneg, hFφ, ?_, fun t ht => ⟨hFnn t ht, hGnn t ht⟩⟩
  · intro x hx y hy hxy
    have hsub : uIcc x y ⊆ uIcc 0 θ := by
      rw [uIcc_of_le hxy.le, uIcc_of_le hθ.le]
      exact Icc_subset_Icc hx.1 (by linarith [hy.2])
    exact ac_lt_of_deriv_pos (S.acF.mono hsub) hxy (by
      filter_upwards [hpos_d] with t h1 ht
      exact h1 ⟨by linarith [hx.1, ht.1], by linarith [ht.2, hy.2]⟩
        (hneg t ⟨by linarith [hx.1, ht.1], by linarith [ht.2, hy.2]⟩))
  · filter_upwards [hkin] with t h1 ht
    exact h1 ⟨ht.1, by linarith [ht.2]⟩ (hneg t ⟨ht.1.le, ht.2⟩)

end ArmSys

/-- **Proposition 20.8.5** (the core between the two zeros). -/
theorem prop2085A : Prop2085A := by
  intro θ F G ra rb q S _
  obtain ⟨φ, hφ0, hφθ, hmono, hneg, hFφ, hkin, hnnL⟩ := S.left_zero
  obtain ⟨φ', hφ0', hφθ', hmono', hneg', hGφ', -, hnnR⟩ := S.refl.left_zero
  have hsp := S.s_pos
  have hθ := S.θ_pos
  set χ := θ - φ' with hχ
  have hGχ : G χ = 0 := hGφ'
  have hnn : ∀ t ∈ Icc φ χ, 0 ≤ F t ∧ 0 ≤ G t := by
    intro t ht
    by_cases h : t ≤ θ / 2
    · exact hnnL t ⟨ht.1, h⟩
    · have := hnnR (θ - t) ⟨by linarith [ht.2], by linarith⟩
      simp only [sub_sub_cancel] at this
      exact ⟨this.2, this.1⟩
  have hcF : ∀ᵐ t, t ∈ Ioo φ χ →
      (1 + min 1 (G t)) / 2 ≤ sin θ * deriv F t + -cos θ * F t := by
    filter_upwards [S.s_derivF, S.lawA] with t h1 h2 ht
    have htI : t ∈ Ioo 0 θ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hF, hG⟩ := hnn t ⟨ht.1.le, ht.2.le⟩
    have e := h1 htI
    obtain ⟨-, hp, hz⟩ := h2 (Ioo_subset_Icc_self htI)
    have hra : ra t ≤ lawPlus (G t) := by
      rcases eq_or_lt_of_le hF with h0 | h0
      · have := (hz h0.symm).2; linarith
      · exact hp h0
    rw [lawPlus, max_eq_left hG] at hra
    rw [e]
    rcases le_total (G t) 1 with hg | hg
    · rw [min_eq_right hg]
      rw [max_eq_right (by linarith : G t ≤ (1 + G t) / 2)] at hra; linarith
    · rw [min_eq_left hg]
      rw [max_eq_left (by linarith : (1 + G t) / 2 ≤ G t)] at hra; linarith
  have hcG : ∀ᵐ t, t ∈ Ioo φ χ →
      (1 + min 1 (F t)) / 2 ≤ -(sin θ * deriv G t) + -cos θ * G t := by
    filter_upwards [S.s_derivG, S.lawB] with t h1 h2 ht
    have htI : t ∈ Ioo 0 θ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hF, hG⟩ := hnn t ⟨ht.1.le, ht.2.le⟩
    have e := h1 htI
    obtain ⟨-, hp, hz⟩ := h2 (Ioo_subset_Icc_self htI)
    have hrb : rb t ≤ lawPlus (F t) := by
      rcases eq_or_lt_of_le hG with h0 | h0
      · have := (hz h0.symm).2; linarith
      · exact hp h0
    rw [lawPlus, max_eq_left hF] at hrb
    rw [e]
    rcases le_total (F t) 1 with hg | hg
    · rw [min_eq_right hg]
      rw [max_eq_right (by linarith : F t ≤ (1 + F t) / 2)] at hrb; linarith
    · rw [min_eq_left hg]
      rw [max_eq_left (by linarith : (1 + F t) / 2 ≤ F t)] at hrb; linarith
  set k := -cos θ / sin θ with hk
  have hs0 : sin θ ≠ 0 := hsp.ne'
  have hFpos : ∀ t ∈ Ioc φ χ, 0 < F t := by
    intro t ht
    have hsub : uIcc φ t ⊆ uIcc 0 θ := by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hθ.le]
      exact Icc_subset_Icc hφ0.le (by linarith [ht.2])
    have := ac_lt_of_deriv_pos (ac_exp_mul (S.acF.mono hsub) k) ht.1 (by
      filter_upwards [hcF, S.hasDerivF] with x h1 h2 hx
      have hxI : x ∈ Ioo φ χ := ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
      have hxI' : x ∈ Ioo 0 θ := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
      have hD : HasDerivAt (fun t => exp (k * t) * F t) _ x := hasDerivAt_exp_mul (h2 hxI') k
      rw [hD.deriv]
      have hG := (hnn x ⟨hxI.1.le, hxI.2.le⟩).2
      have hm : 0 ≤ min 1 (G x) := le_min zero_le_one hG
      have := h1 hxI
      have e : k * F x + deriv F x = (sin θ * deriv F x + -cos θ * F x) / sin θ := by
        rw [hk]; field_simp; ring
      apply mul_pos (exp_pos _)
      rw [e]; apply div_pos _ hsp; linarith)
    simp only [hFφ, mul_zero] at this
    exact pos_of_mul_pos_right this (exp_pos _).le
  have hGpos : ∀ t ∈ Ico φ χ, 0 < G t := by
    intro t ht
    have hsub : uIcc t χ ⊆ uIcc 0 θ := by
      rw [uIcc_of_le ht.2.le, uIcc_of_le hθ.le]
      exact Icc_subset_Icc (hφ0.le.trans ht.1) (by linarith)
    have := ac_lt_of_deriv_neg (ac_exp_mul (S.acG.mono hsub) (-k)) ht.2 (by
      filter_upwards [hcG, S.hasDerivG] with x h1 h2 hx
      have hxI : x ∈ Ioo φ χ := ⟨lt_of_le_of_lt ht.1 hx.1, hx.2⟩
      have hxI' : x ∈ Ioo 0 θ := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
      have hD : HasDerivAt (fun t => exp (-k * t) * G t) _ x :=
        hasDerivAt_exp_mul (h2 hxI') (-k)
      rw [hD.deriv]
      have hF := (hnn x ⟨hxI.1.le, hxI.2.le⟩).1
      have hm : 0 ≤ min 1 (F x) := le_min zero_le_one hF
      have := h1 hxI
      have e : -k * G x + deriv G x =
          -((-(sin θ * deriv G x) + -cos θ * G x) / sin θ) := by
        rw [hk]; field_simp; ring
      apply mul_neg_of_pos_of_neg (exp_pos _)
      rw [e]; apply neg_neg_of_pos; apply div_pos _ hsp; linarith)
    simp only [hGχ, mul_zero] at this
    exact pos_of_mul_pos_right this (exp_pos _).le
  refine ⟨φ, χ, hφ0, hφθ, by linarith, by linarith, hmono, hneg, hFφ, ?_, ?_, hGχ, hkin,
    hFpos, hGpos, hcF, hcG⟩
  · intro x hx y hy hxy
    have := hmono' (a := θ - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (b := θ - x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
    simp only [sub_sub_cancel] at this
    exact this
  · intro t ht
    have := hneg' (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [sub_sub_cancel] at this
    exact this

end AngledSofa.Obtuse.PatternI.P2086
