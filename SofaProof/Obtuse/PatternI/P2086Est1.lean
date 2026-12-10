import SofaProof.Obtuse.PatternI.P2086Num2
import SofaProof.Obtuse.PatternI.P2086Cmp
import SofaProof.Obtuse.PatternI.P2086Props

/-!
# Section 20.8: Lemma 20.8.4, the entry and the first passage

For an `ArmSys`, with `s = sin θ`, `h = −cos θ`, `H = Hc θ = 1/(2 − h)`, `c̄ = cbar θ = h/s²`,
`A = max {H, c̄}`, `α = arctan (sH)` and `t₀ = min {θ/2, 2α}` (the paper's `y₀ = t₀/s`):

* `kinF_neg`, `kinG_neg`: where `F < 0` (resp. `G < 0`), the kinematics and the refined law
  give `sF' ≥ 1 + hF⁻ − 2G⁻` (resp. `−sG' ≥ 1 + hG⁻ − 2F⁻`);
* `kinF_lower`: on `[0, sH]` where `F < 0`, `sF' ≥ 1 + hF⁻ − max {1 − s, t/(sH)}` by (20.17)
  and (20.18);
* `entry`: `F⁻(sY) ≤ H` with `Y = A − H` ("Entry below the equilibrium");
* `negG_lt_H`: `G⁻ < H` on `[0, t₀)`;
* `negF_lt_H`: `F⁻ < H` on `(sY, t₀]` ("Passage through the middle", first step).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

/-- `Y = A − H` with `A = max {H, c̄}`. -/
def Yent (θ : ℝ) : ℝ := Asep θ - Hc θ

/-- `t₀ = min {θ/2, 2α}`, `α = arctan (sH)`. -/
def tzero (θ : ℝ) : ℝ := min (θ / 2) (2 * arctan (sin θ * Hc θ))

namespace ArmSys

variable {θ : ℝ} {F G ra rb q : ℝ → ℝ} (S : ArmSys θ F G ra rb q)
include S

lemma num : NumHyp (-cos θ) (sin θ) where
  h_pos := by linarith [S.c_neg]
  s_pos := S.s_pos
  sh := by rw [neg_sq]; exact sin_sq_add_cos_sq θ
  hp := by
    have h1 := S.h_lt
    have h2 : 0 < 1 + -cos θ := by linarith [S.c_neg]
    have h3 : 1 + -cos θ < √3 := by linarith
    have : (1 + -cos θ) ^ 2 < √3 ^ 2 := by gcongr
    rwa [sq_sqrt (by norm_num)] at this

/-- The kinematics: `s F' = 1 + G + cF − ρ_α` a.e. -/
lemma s_derivF : ∀ᵐ t, t ∈ Ioo 0 θ → sin θ * deriv F t = 1 + G t + cos θ * F t - ra t := by
  filter_upwards [S.derivF] with t ht htI
  rw [ht htI, gF]; field_simp [S.s_pos.ne']

lemma s_derivG : ∀ᵐ t, t ∈ Ioo 0 θ → sin θ * deriv G t = -1 - F t - cos θ * G t + rb t := by
  filter_upwards [S.derivG] with t ht htI
  rw [ht htI, gG]; field_simp [S.s_pos.ne']

/-- Where `F < 0`: `sF' ≥ 1 + hF⁻ − 2G⁻`. -/
lemma kinF_neg : ∀ᵐ t, t ∈ Ioo 0 θ → F t < 0 →
    1 + -cos θ * (-F t) - 2 * max (-G t) 0 ≤ sin θ * deriv F t := by
  filter_upwards [S.s_derivF, S.lawA] with t h1 h2 ht hF
  rw [h1 ht]
  have := (h2 (Ioo_subset_Icc_self ht)).1 hF
  have := le_max_left (-G t) 0
  nlinarith

/-- Where `G < 0`: `−sG' ≥ 1 + hG⁻ − 2F⁻`. -/
lemma kinG_neg : ∀ᵐ t, t ∈ Ioo 0 θ → G t < 0 →
    1 + -cos θ * (-G t) - 2 * max (-F t) 0 ≤ -(sin θ * deriv G t) := by
  filter_upwards [S.s_derivG, S.lawB] with t h1 h2 ht hG
  rw [h1 ht]
  have := (h2 (Ioo_subset_Icc_self ht)).1 hG
  have := le_max_left (-F t) 0
  nlinarith

/-- On `[0, sH]` where `F < 0`: `sF' ≥ 1 + hF⁻ − max {1 − s, t/(sH)}`. -/
lemma kinF_lower : ∀ᵐ t, t ∈ Ioo 0 θ → t ≤ sin θ * Hc θ → F t < 0 →
    1 + -cos θ * (-F t) - max (1 - sin θ) (t / (sin θ * Hc θ)) ≤ sin θ * deriv F t := by
  have N := S.num
  filter_upwards [S.s_derivF, S.negG_add_ra_le_left] with t h1 h2 ht htH hF
  have hhalf : t ≤ θ / 2 := htH.trans (N.sH_lt_half S.θ_gt).le
  have hC := h2 ⟨ht.1, hhalf⟩ hF
  have hl := N.height_line ht.1.le htH
  rw [h1 ht]
  have : max (1 - sin θ) (2 * tan (t / 2) / sin θ) ≤ max (1 - sin θ) (t / (sin θ * Hc θ)) :=
    max_le_max le_rfl hl
  have := le_max_left (-G t) 0
  nlinarith

lemma F0' : -F 0 = cbar θ := by rw [S.F0, cbar]; ring

/-- **Entry below the equilibrium** (proof of Lemma 20.8.4): `F⁻(sY) ≤ H`. -/
theorem entry : -F (sin θ * Yent θ) ≤ Hc θ := by
  have N := S.num
  set s := sin θ with hs
  set h := -cos θ with hh
  set H := Hc θ with hHd
  have hHgt : 1 / 2 < H := N.H_gt
  have hsp := N.s_pos
  rcases le_or_gt (cbar θ) H with hcb | hcb
  · have : Yent θ = 0 := by rw [Yent, Asep, max_eq_left hcb]; ring
    rw [this, mul_zero, S.F0']; exact hcb
  set Y := cbar θ - H with hY
  have hYe : Yent θ = Y := by rw [Yent, Asep, max_eq_right hcb.le]
  rw [hYe]
  have hY0 : 0 < Y := by linarith
  have hYH : Y < H := N.Y_lt_H
  set T := s * Y with hT
  have hT0 : 0 < T := by positivity
  have hTH : T < s * H := mul_lt_mul_of_pos_left hYH hsp
  have hsHθ : s * H < θ / 2 := N.sH_lt_half S.θ_gt
  have hTθ : T < θ := by linarith [S.θ_pos]
  have hacT : AbsolutelyContinuousOnInterval F 0 T :=
    S.acF.mono (by rw [uIcc_of_le hT0.le, uIcc_of_le S.θ_pos.le]
                   exact Icc_subset_Icc le_rfl hTθ.le)
  by_cases hex : ∃ t ∈ Icc 0 T, -F t ≤ H
  · obtain ⟨t1, ht1, hFt1⟩ := hex
    have hac : AbsolutelyContinuousOnInterval (fun t => -F t - H) t1 T :=
      (S.acF.fun_neg.fun_sub (ac_of_contDiff contDiff_const)).mono (by
        rw [uIcc_of_le ht1.2, uIcc_of_le S.θ_pos.le]
        exact Icc_subset_Icc ht1.1 hTθ.le)
    have := barrier_weak ht1.2 hac (by linarith) (by
      filter_upwards [S.kinF_lower, S.acF.ae_differentiableAt] with t h1 hd ht hpos
      have htI : t ∈ Ioo 0 θ := ⟨ht1.1.trans_lt ht.1, ht.2.trans hTθ⟩
      have hdF := hd (by rw [uIcc_of_le S.θ_pos.le]; exact Ioo_subset_Icc_self htI)
      have hF : F t < 0 := by linarith
      have k := h1 htI (by linarith [ht.2]) hF
      have hm : max (1 - s) (t / (s * H)) ≤ 1 := by
        refine max_le (by linarith) ?_
        rw [div_le_one (by positivity)]; linarith [ht.2]
      have hD : HasDerivAt (fun t => -F t - H) (-deriv F t - 0) t :=
        hdF.hasDerivAt.neg.sub (hasDerivAt_const t H)
      rw [hD.deriv]
      have : 0 < s * deriv F t := by nlinarith [N.h_pos]
      have : 0 < deriv F t := by
        by_contra hc; push Not at hc; nlinarith
      linarith) T ⟨ht1.2, le_rfl⟩
    linarith
  push Not at hex
  set a := 1 - s with ha
  have hap : 0 < a := by have := N.s_lt_one; linarith
  have haH : a < h * H := N.one_sub_s_lt_hH
  have hcb' : -F 0 = H + Y := by rw [S.F0']; ring
  -- the derivative bound on `[0, T]`
  have hkin : ∀ᵐ t, t ∈ Ioo 0 T →
      1 + h * H - max a (t / (s * H)) ≤ s * deriv F t := by
    filter_upwards [S.kinF_lower] with t h1 ht
    have htI : t ∈ Ioo 0 θ := ⟨ht.1, ht.2.trans hTθ⟩
    have hFt := hex t (Ioo_subset_Icc_self ht)
    have k := h1 htI (by linarith [ht.2]) (by linarith)
    have : h * H ≤ h * (-F t) := mul_le_mul_of_nonneg_left hFt.le N.h_pos.le
    linarith
  rcases le_or_gt T (a * (s * H)) with hTa | hTa
  · -- the whole interval is below the corner of `C`
    have key := ac_sub_le_sub (g := fun t => (1 + h * H - a) * t / s) hacT
      (ac_of_contDiff (by fun_prop)) hT0.le (by
        filter_upwards [hkin] with t h1 ht
        have hd : HasDerivAt (fun t => (1 + h * H - a) * t / s) ((1 + h * H - a) * 1 / s) t :=
          ((hasDerivAt_id t).const_mul _).div_const _
        rw [hd.deriv]
        have hm : max a (t / (s * H)) = a := by
          refine max_eq_left ?_
          rw [div_le_iff₀ (by positivity)]; linarith [ht.2]
        have := h1 ht
        rw [hm] at this
        rw [mul_one, div_le_iff₀ hsp]; linarith)
    have e : (1 + h * H - a) * T / s = (1 + h * H - a) * Y := by rw [hT]; field_simp
    rw [e, mul_zero, zero_div] at key
    nlinarith
  · set t1 := a * (s * H) with ht1
    have ht10 : 0 < t1 := by positivity
    have hac1 : AbsolutelyContinuousOnInterval F 0 t1 :=
      hacT.mono (by rw [uIcc_of_le ht10.le, uIcc_of_le hT0.le]
                    exact Icc_subset_Icc le_rfl hTa.le)
    have hac2 : AbsolutelyContinuousOnInterval F t1 T :=
      hacT.mono (by rw [uIcc_of_le hTa.le, uIcc_of_le hT0.le]
                    exact Icc_subset_Icc ht10.le le_rfl)
    have key1 := ac_sub_le_sub (g := fun t => (1 + h * H - a) * t / s) hac1
      (ac_of_contDiff (by fun_prop)) ht10.le (by
        filter_upwards [hkin] with t h1 ht
        have hd : HasDerivAt (fun t => (1 + h * H - a) * t / s) ((1 + h * H - a) * 1 / s) t :=
          ((hasDerivAt_id t).const_mul _).div_const _
        rw [hd.deriv]
        have hm : max a (t / (s * H)) = a := by
          refine max_eq_left ?_
          rw [div_le_iff₀ (by positivity)]; linarith [ht.2]
        have := h1 ⟨ht.1, ht.2.trans hTa⟩
        rw [hm] at this
        rw [mul_one, div_le_iff₀ hsp]; linarith)
    have key2 := ac_sub_le_sub (g := fun t => ((1 + h * H) * t - t ^ 2 / (2 * (s * H))) / s)
      hac2 (ac_of_contDiff (by fun_prop)) hTa.le (by
        filter_upwards [hkin] with t h1 ht
        have hd : HasDerivAt (fun t => ((1 + h * H) * t - t ^ 2 / (2 * (s * H))) / s)
            (((1 + h * H) * 1 - (2 * t * 1) / (2 * (s * H))) / s) t := by
          have := (((hasDerivAt_id t).const_mul (1 + h * H)).sub
            ((hasDerivAt_pow 2 t).div_const (2 * (s * H)))).div_const s
          simpa using this
        rw [hd.deriv]
        have hm : max a (t / (s * H)) = t / (s * H) := by
          refine max_eq_right ?_
          rw [le_div_iff₀ (by positivity)]; linarith [ht.1]
        have := h1 ⟨ht10.trans ht.1, ht.2⟩
        rw [hm] at this
        have e : ((1 + h * H) * 1 - (2 * t * 1) / (2 * (s * H))) / s =
            (1 + h * H - t / (s * H)) / s := by field_simp
        rw [e, div_le_iff₀ hsp]; linarith)
    -- assemble, in the units `y = t/s`
    have e1 : (1 + h * H - a) * t1 / s - (1 + h * H - a) * 0 / s = (1 + h * H - a) * (a * H) := by
      rw [ht1, mul_zero, zero_div, sub_zero]; field_simp
    have e2 : ((1 + h * H) * T - T ^ 2 / (2 * (s * H))) / s -
        ((1 + h * H) * t1 - t1 ^ 2 / (2 * (s * H))) / s =
        (1 + h * H) * (Y - a * H) - (Y ^ 2 - (a * H) ^ 2) / (2 * H) := by
      rw [hT, ht1]; field_simp; ring
    rw [e1] at key1
    rw [e2] at key2
    have haY : a * H < Y := by
      have : t1 < T := hTa
      rw [ht1, hT] at this
      by_contra hc; push Not at hc
      nlinarith [mul_le_mul_of_nonneg_left hc hsp.le]
    have hq : a ^ 2 * H / 2 + Y ^ 2 / (2 * H) ≤ h * H * Y :=
      N.entry_quad (Y := Y) (by rw [hY]; rfl) haY.le hYH.le
    have e3 : (a * H) ^ 2 / (2 * H) = a ^ 2 * H / 2 := by field_simp
    have e4 : (Y ^ 2 - (a * H) ^ 2) / (2 * H) = Y ^ 2 / (2 * H) - (a * H) ^ 2 / (2 * H) := by ring
    rw [e4, e3] at key2
    nlinarith [key1, key2, hq, hcb']

end ArmSys

end AngledSofa.Obtuse.PatternI.P2086
