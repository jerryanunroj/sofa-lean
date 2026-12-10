import SofaProof.Paper.Ch16L1622Sol

/-!
# Lemma 16.2.1 at a general cut: the sign argument

Lemma 16.2.1 (Variation with the angle) is printed for all prescribed lengths
`0 < L ≤ H_max`, `0 ≤ d ≤ L`: at fixed `(L, d)`, `ṗ < 0`, `v̇ < 0`, `V̇ > 0`. Its proof writes the
variation `y = Ẏ` of the reflected arm as a solution of `y' = k y + f_∗` with the forcing
`f_∗ = R − (r²/2) e^{-kx} ṗ 1_{x<d}` (with `R ≥ Y − a` before the cut by (16.13), and `R = Y − a`
after it), with vanishing sine moment and cosine moment `ṗ`. The cosine moment then gives
`−ṗ D_∗ = ∫ K^k R`, so `ṗ < 0` and `f_∗ ≥ R > 0`, and the strict increase of `J_f` gives
`v̇ < 0 < V̇`.

The repository's `FiveSofa.L1621.lem1621_core` is this argument for `d = L` only (the forcing
`e^{-kx} ṗ` on the whole interval). This file proves it for every cut `0 ≤ d ≤ L`, with the
variation split at the cut into `y₁` on `[0, d]` and `y₂` on `[d, L]`, continuous at `d`.

Restriction: the variation is given as data (the hypotheses `hy₁`, `hy₂`, `hj`, `hsine`,
`hcos`); this file does not construct the `θ`-derivative of the moment solution at fixed `(L, d)`.

## Main result

* `L1621Cut.lem1621_cut_core`: `ṗ < 0`, `y(0) < 0` and `y(L) > 0`.
-/

noncomputable section

namespace AngledSofa.Paper.L1621Cut

open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.FiveSofa.Moments AngledSofa.Paper.L1622

theorem Kk_nonneg' {κ L x : ℝ} (hL : 0 < L) (hLπ : L < π) (hx : x ∈ Icc 0 L) :
    0 ≤ Kk κ L x := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h, Kk_zero]
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · rw [h', Kk_self κ (Sk_pos κ hL hLπ.le).ne']
  exact (Kk_pos κ hL hLπ ⟨h, h'⟩).le

/-- Splitting an integral of the glued function at the cut. -/
theorem pw_split' {d L : ℝ} (hd0 : 0 ≤ d) (hdL : d ≤ L) {y₁ y₂ w : ℝ → ℝ}
    (h₁ : Continuous y₁) (h₂ : Continuous y₂) (hw : Continuous w) (hj : y₁ d = y₂ d) :
    ∫ x in (0 : ℝ)..L, pw d y₁ y₂ x * w x =
      (∫ x in (0 : ℝ)..d, y₁ x * w x) + ∫ x in d..L, y₂ x * w x := by
  have := pw_split hd0 hdL (h₁.add continuous_const) (h₂.add continuous_const) hw
    (Y₁ := fun x => y₁ x + 1) (Y₂ := fun x => y₂ x + 1) (by simp [hj])
  have e : ∀ x, pw d (fun x => y₁ x + 1) (fun x => y₂ x + 1) x - 1 = pw d y₁ y₂ x := by
    intro x; unfold pw; split_ifs <;> ring
  simp only [e, add_sub_cancel_right] at this
  exact this

theorem continuous_pw' {d : ℝ} {y₁ y₂ : ℝ → ℝ} (h₁ : Continuous y₁) (h₂ : Continuous y₂)
    (hj : y₁ d = y₂ d) : Continuous (pw d y₁ y₂) :=
  Continuous.if_le h₁ h₂ continuous_id continuous_const fun x hx => by
    have hx' : x = d := hx
    rw [hx', hj]

/-- **Lemma 16.2.1 at a general cut, the sign argument.** Let `κ ≥ 0`, `s > 0`, `0 < L < π`,
`0 ≤ d ≤ L` and `1 − cos L < 2 s²`. Let `y₁' = κ y₁ + (R₁ − e^{-κx} ṗ/2)/s²` and
`y₂' = κ y₂ + R₂/s²`, with `y₁(d) = y₂(d)`, `R₁ > 0` on `[0, d]`, `R₂ > 0` on `[d, L]`, vanishing
sine moment and cosine moment `ṗ` of the glued variation. Then `ṗ < 0`, `y(0) = y₁(0) < 0` and
`y(L) = y₂(L) > 0`. -/
theorem lem1621_cut_core {κ s L d dp : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hL : 0 < L) (hLπ : L < π)
    (hd0 : 0 ≤ d) (hdL : d ≤ L) (hD : 1 - cos L < 2 * s ^ 2) {y₁ y₂ R₁ R₂ : ℝ → ℝ}
    (hR₁c : Continuous R₁) (hR₂c : Continuous R₂)
    (hy₁ : ∀ x, HasDerivAt y₁ (κ * y₁ x + (R₁ x - exp (-κ * x) * dp / 2) / s ^ 2) x)
    (hy₂ : ∀ x, HasDerivAt y₂ (κ * y₂ x + R₂ x / s ^ 2) x) (hj : y₁ d = y₂ d)
    (hR₁ : ∀ x ∈ Icc 0 d, 0 < R₁ x) (hR₂ : ∀ x ∈ Icc d L, 0 < R₂ x)
    (hsine : (∫ x in (0 : ℝ)..d, y₁ x * sin x) + ∫ x in d..L, y₂ x * sin x = 0)
    (hcos : (∫ x in (0 : ℝ)..d, y₁ x * cos x) + ∫ x in d..L, y₂ x * cos x = dp) :
    dp < 0 ∧ y₁ 0 < 0 ∧ 0 < y₂ L := by
  have hS := Sk_pos κ hL hLπ.le
  have hs2 : 0 < s ^ 2 := by positivity
  have hKc := contKk κ L
  have hy₁c : Continuous y₁ := continuous_iff_continuousAt.mpr fun x => (hy₁ x).continuousAt
  have hy₂c : Continuous y₂ := continuous_iff_continuousAt.mpr fun x => (hy₂ x).continuousAt
  have hF₁ : Continuous fun x => (R₁ x - exp (-κ * x) * dp / 2) / s ^ 2 := by fun_prop
  have hF₂ : Continuous fun x => R₂ x / s ^ 2 := by fun_prop
  -- the cosine-moment response
  have iK := pw_identity (L := L) (d := d) (α := 1) (β := κ - sin L * exp (κ * L) / Sk κ L)
    (hasDerivAt_Kk κ L) (fun x => by ring) hy₁ hy₂ hF₁ hF₂ hj
  rw [Kk_self κ hS.ne', Kk_zero, hsine, hcos] at iK
  have e1 : ∫ x in (0 : ℝ)..d, Kk κ L x * ((R₁ x - exp (-κ * x) * dp / 2) / s ^ 2) =
      (∫ x in (0 : ℝ)..d, Kk κ L x * R₁ x) / s ^ 2 -
        dp / (2 * s ^ 2) * ∫ x in (0 : ℝ)..d, Kk κ L x * exp (-κ * x) := by
    rw [← integral_div, ← integral_const_mul,
      ← integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine integral_congr fun x _ => ?_
    field_simp
  have e2 : ∫ x in d..L, Kk κ L x * (R₂ x / s ^ 2) = (∫ x in d..L, Kk κ L x * R₂ x) / s ^ 2 := by
    rw [← integral_div]
    refine integral_congr fun x _ => ?_
    ring
  rw [e1, e2] at iK
  set I₁ := ∫ x in (0 : ℝ)..d, Kk κ L x * R₁ x with hI₁
  set I₂ := ∫ x in d..L, Kk κ L x * R₂ x with hI₂
  set I₃ := ∫ x in (0 : ℝ)..d, Kk κ L x * exp (-κ * x) with hI₃
  have hI₁0 : 0 ≤ I₁ := integral_nonneg hd0 fun x hx =>
    mul_nonneg (Kk_nonneg' hL hLπ ⟨hx.1, hx.2.trans hdL⟩) (hR₁ x hx).le
  have hI₂0 : 0 ≤ I₂ := integral_nonneg hdL fun x hx =>
    mul_nonneg (Kk_nonneg' hL hLπ ⟨hd0.trans hx.1, hx.2⟩) (hR₂ x hx).le
  have hI12 : 0 < I₁ + I₂ := by
    rcases eq_or_lt_of_le hd0 with h | h
    · have : 0 < I₂ := by
        rw [hI₂, ← h]
        exact intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
          (fun x hx => mul_pos (Kk_pos κ hL hLπ hx) (hR₂ x ⟨by rw [← h]; exact hx.1.le, hx.2.le⟩))
          hL
      linarith
    · have : 0 < I₁ :=
        intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
          (fun x hx => mul_pos (Kk_pos κ hL hLπ ⟨hx.1, hx.2.trans_le hdL⟩)
            (hR₁ x ⟨hx.1.le, hx.2.le⟩)) h
      linarith
  have hI₃0 : 0 ≤ I₃ := integral_nonneg hd0 fun x hx =>
    mul_nonneg (Kk_nonneg' hL hLπ ⟨hx.1, hx.2.trans hdL⟩) (exp_pos _).le
  have hI₃1 : I₃ ≤ 1 - cos L := by
    have h1 : I₃ ≤ ∫ x in (0 : ℝ)..d, sin x :=
      integral_mono_on hd0 (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => by
          have hx' : x ∈ Icc 0 L := ⟨hx.1, hx.2.trans hdL⟩
          have hK0 := Kk_nonneg' (κ := κ) hL hLπ hx'
          have hKs := Kk_le_sin κ hL hLπ.le hx'.1 hx'.2
          have he : exp (-κ * x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hx.1])
          have he0 := exp_pos (-κ * x)
          nlinarith
    rw [integral_sin, cos_zero] at h1
    have : cos L ≤ cos d :=
      cos_le_cos_of_nonneg_of_le_pi hd0 hLπ.le hdL
    linarith
  have hdp : dp < 0 := by
    have iK' : dp + (I₁ / s ^ 2 - dp / (2 * s ^ 2) * I₃ + I₂ / s ^ 2) = 0 := by
      simp only [mul_zero, zero_mul, one_mul, sub_self, add_zero] at iK
      linarith
    have e3 : -dp * (2 * s ^ 2 - I₃) = 2 * (I₁ + I₂) := by
      field_simp at iK'
      linear_combination -iK'
    have hpos : 0 < 2 * s ^ 2 - I₃ := by linarith
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg (by linarith : -dp ≤ 0) hpos.le
    linarith
  refine ⟨hdp, ?_⟩
  -- the strict increase of `z = e^{-κx} y` on both pieces
  have hF₁pos : ∀ x ∈ Icc 0 d, 0 < (R₁ x - exp (-κ * x) * dp / 2) / s ^ 2 := fun x hx => by
    have := hR₁ x hx
    have : 0 < -(exp (-κ * x) * dp) := by
      have := mul_neg_of_pos_of_neg (exp_pos (-κ * x)) hdp; linarith
    apply div_pos _ hs2
    linarith
  have hF₂pos : ∀ x ∈ Icc d L, 0 < R₂ x / s ^ 2 := fun x hx => div_pos (hR₂ x hx) hs2
  have h1 : ∀ x, HasDerivAt (fun t => exp (-κ * t)) (exp (-κ * x) * (-κ)) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (-κ)).exp
  have hz₁ : StrictMonoOn (fun x => exp (-κ * x) * y₁ x) (Icc 0 d) := by
    have hd : ∀ x, HasDerivAt (fun x => exp (-κ * x) * y₁ x)
        (exp (-κ * x) * ((R₁ x - exp (-κ * x) * dp / 2) / s ^ 2)) x := fun x => by
      refine ((h1 x).mul (hy₁ x)).congr_deriv ?_; ring
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 d)
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt))
      fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_pos (exp_pos _) (hF₁pos x ⟨hx.1.le, hx.2.le⟩)
  have hz₂ : StrictMonoOn (fun x => exp (-κ * x) * y₂ x) (Icc d L) := by
    have hd : ∀ x, HasDerivAt (fun x => exp (-κ * x) * y₂ x)
        (exp (-κ * x) * (R₂ x / s ^ 2)) x := fun x => by
      refine ((h1 x).mul (hy₂ x)).congr_deriv ?_; ring
    refine strictMonoOn_of_deriv_pos (convex_Icc d L)
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt))
      fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_pos (exp_pos _) (hF₂pos x ⟨hx.1.le, hx.2.le⟩)
  set y := pw d y₁ y₂ with hy
  have hyc : Continuous y := continuous_pw' hy₁c hy₂c hj
  have hy_le : ∀ x, x ≤ d → y x = y₁ x := fun x hx => by simp [hy, pw, hx]
  have hy_ge : ∀ x, d ≤ x → y x = y₂ x := fun x hx => by
    rcases eq_or_lt_of_le hx with e | e
    · rw [← e]; simp [hy, pw, hj]
    · simp [hy, pw, not_le.mpr e]
  have hz : StrictMonoOn (fun x => exp (-κ * x) * y x) (Icc 0 L) := by
    have hA : StrictMonoOn (fun x => exp (-κ * x) * y x) (Icc 0 d) := fun x hx x' hx' hxx => by
      simp only [hy_le x hx.2, hy_le x' hx'.2]; exact hz₁ hx hx' hxx
    have hB : StrictMonoOn (fun x => exp (-κ * x) * y x) (Icc d L) := fun x hx x' hx' hxx => by
      simp only [hy_ge x hx.1, hy_ge x' hx'.1]; exact hz₂ hx hx' hxx
    have := hA.union hB (isGreatest_Icc hd0) (isLeast_Icc hdL)
    rwa [Icc_union_Icc_eq_Icc hd0 hdL] at this
  have hsine' : ∫ x in (0 : ℝ)..L, y x * sin x = 0 := by
    rw [hy, pw_split' hd0 hdL hy₁c hy₂c continuous_sin hj, hsine]
  have hy_eq : ∀ x, y x = exp (κ * x) * (exp (-κ * x) * y x) := fun x => by
    rw [← mul_assoc, ← exp_add, show κ * x + -κ * x = 0 by ring, exp_zero, one_mul]
  constructor
  · by_contra h
    push Not at h
    have hpos : 0 < ∫ x in (0 : ℝ)..L, y x * sin x := by
      refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun x hx => ?_) hL
      have := hz ⟨le_rfl, hL.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
      simp only [mul_zero, exp_zero, one_mul, hy_le 0 hd0] at this
      rw [hy_eq]
      exact mul_pos (mul_pos (exp_pos _) (by linarith))
        (sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans hLπ))
    linarith
  · by_contra h
    push Not at h
    have hneg : 0 < ∫ x in (0 : ℝ)..L, -(y x * sin x) := by
      refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun x hx => ?_) hL
      have := hz ⟨hx.1.le, hx.2.le⟩ ⟨hL.le, le_rfl⟩ hx.2
      have hzL : exp (-κ * L) * y L ≤ 0 := by
        rw [hy_ge L hdL]; exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h
      have hs' := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans hLπ)
      have : y x < 0 := by
        rw [hy_eq]; exact mul_neg_of_pos_of_neg (exp_pos _) (by linarith)
      nlinarith
    rw [integral_neg] at hneg
    linarith

end AngledSofa.Paper.L1621Cut
