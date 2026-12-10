import SofaProof.Obtuse.PatternI.P2086Defs

/-!
# Section 20.8: the height control of Lemma 20.8.4

For an `ArmSys` (see `P2086Defs`), with `s = sin θ`, `h = |cos θ|` and `H = 1/(2 − h)`:

* `basic`: `0 < s`, `0 < h < 0.7321`, `s² + h² = 1`, `0.68 < s`;
* `negG_le_left`: on the left half, `G⁻ ≤ max {1 − s, tan(t/2)/s}` (first line of (20.17));
* `negG_add_ra_le_left`: a.e. on the left half where `F < 0`,
  `G⁻ + ρ_α ≤ C(t) = max {1 − s, 2 tan(t/2)/s}` (second line of (20.17));
* `tan_half_le_height_line`: (20.18), `2 tan(t/2)/s ≤ t/(sH)` for `0 ≤ t ≤ sH`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

lemma sqrt3_lt : √3 < 1.7321 := by
  rw [show (1.7321 : ℝ) = √(1.7321 ^ 2) from (sqrt_sq (by norm_num)).symm]
  exact sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt3_gt : 1.732 < √3 := by
  rw [show (1.732 : ℝ) = √(1.732 ^ 2) from (sqrt_sq (by norm_num)).symm]
  exact sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `tan (x/2) = (1 − cos x)/sin x`, in the form `sin x * tan (x/2) = 1 − cos x`. -/
lemma sin_mul_tan_half (x : ℝ) (hc : cos (x / 2) ≠ 0) : sin x * tan (x / 2) = 1 - cos x := by
  have h1 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    have := sin_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at this; exact this
  have h2 : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    have := cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at this
    nlinarith [sin_sq_add_cos_sq (x / 2)]
  rw [tan_eq_sin_div_cos, h1, h2]
  field_simp
  ring

namespace ArmSys

variable {θ : ℝ} {F G ra rb q : ℝ → ℝ} (S : ArmSys θ F G ra rb q)
include S

/-- The basic numerical facts: `0 < s`, `0 < h < 0.7321`, `s² + h² = 1`, `0.68 < s`. -/
lemma basic : 0 < sin θ ∧ 0 < -cos θ ∧ -cos θ < 0.7321 ∧ sin θ ^ 2 + (-cos θ) ^ 2 = 1 ∧
    0.68 < sin θ := by
  have hs := S.s_pos
  have hc := S.c_neg
  have hh : -cos θ < 0.7321 := by linarith [S.h_lt, sqrt3_lt]
  have h1 : sin θ ^ 2 + (-cos θ) ^ 2 = 1 := by rw [neg_sq]; exact sin_sq_add_cos_sq θ
  refine ⟨hs, by linarith, hh, h1, ?_⟩
  nlinarith

/-- `0 < 1 − s`. -/
lemma one_sub_s_pos : 0 < 1 - sin θ := by
  obtain ⟨hs, hh, -, h1, -⟩ := S.basic
  nlinarith

/-- The corner integral is at most `1 − cos t`. -/
lemma integral_le_one_sub_cos {t : ℝ} (ht : t ∈ Icc 0 θ) :
    ∫ r in (0:ℝ)..t, sin r * (1 - rb r) ≤ 1 - cos t := by
  have hsub : uIcc 0 t ⊆ uIcc 0 θ := by
    rw [uIcc_of_le ht.1, uIcc_of_le S.θ_pos.le]; exact Icc_subset_Icc le_rfl ht.2
  have hrb : IntervalIntegrable rb volume 0 t := S.rbI.mono_set hsub
  have hi : IntervalIntegrable (fun r => sin r * (1 - rb r)) volume 0 t := by
    have : IntervalIntegrable (fun r => sin r * rb r) volume 0 t :=
      hrb.continuousOn_mul continuous_sin.continuousOn
    exact ((continuous_sin.intervalIntegrable 0 t).sub this).congr (fun r _ => by ring)
  have := intervalIntegral.integral_mono_on (μ := volume) (f := fun r => sin r * (1 - rb r))
    (g := fun r => sin r) ht.1 hi (continuous_sin.intervalIntegrable 0 t) (fun r hr => by
      have : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2, ht.2, S.θ_lt, pi_pos])
      have := S.rb_nn r
      nlinarith)
  rw [integral_sin, cos_zero] at this
  exact this

/-- **First line of (20.17)**, for `t ∈ (0, θ/2]`: `−G ≤ max {1 − s, tan(t/2)/s}`. -/
lemma negG_le_left_pos {t : ℝ} (ht : t ∈ Ioc 0 (θ / 2)) :
    -G t ≤ max (1 - sin θ) (tan (t / 2) / sin θ) := by
  obtain ⟨hs, -, -, -, -⟩ := S.basic
  have htI : t ∈ Icc 0 θ := ⟨ht.1.le, by linarith [ht.2, S.θ_pos]⟩
  by_cases hq : q t < 0
  · exact le_max_of_le_left (S.startL t ⟨ht.1.le, ht.2⟩ hq).le
  · push Not at hq
    refine le_max_of_le_right ?_
    have h1 := S.qL t htI
    have h2 := S.integral_le_one_sub_cos htI
    have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, S.θ_lt, pi_pos])
    have hc2 : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos],
      by linarith [ht.2, S.θ_lt, pi_pos]⟩
    have h3 := sin_mul_tan_half t hc2.ne'
    rw [le_div_iff₀ hs]
    have : -G t * sin θ * sin t ≤ tan (t / 2) * sin t := by nlinarith
    nlinarith

/-- `tan (t/2) ≥ 0` on `[0, θ/2]`. -/
lemma tan_half_nonneg {t : ℝ} (ht : t ∈ Icc 0 (θ / 2)) : 0 ≤ tan (t / 2) :=
  tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [ht.1]) (by linarith [ht.2, S.θ_lt, pi_pos])

/-- `tan (t/2)` is continuous on `[0, θ/2]`. -/
lemma continuousOn_tan_half : ContinuousOn (fun t => tan (t / 2)) (Icc 0 (θ / 2)) := by
  refine continuousOn_tan.comp (by fun_prop) (fun t ht => ?_)
  have : cos (t / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos],
      by linarith [ht.2, S.θ_lt, pi_pos]⟩).ne'
  exact this

/-- **First line of (20.17)** on `[0, θ/2]` (at `0` by continuity). -/
lemma negG_le_left {t : ℝ} (ht : t ∈ Icc 0 (θ / 2)) :
    -G t ≤ max (1 - sin θ) (tan (t / 2) / sin θ) := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    -- continuity at `0`
    have hk : ContinuousOn (fun t => -G t - max (1 - sin θ) (tan (t / 2) / sin θ))
        (Icc 0 (θ / 2)) := by
      refine ((S.Gc.mono (Icc_subset_Icc le_rfl (by linarith [S.θ_pos]))).neg).sub
        (ContinuousOn.sup continuousOn_const (S.continuousOn_tan_half.div_const _))
    have hθ2 : (0:ℝ) < θ / 2 := by linarith [S.θ_pos]
    have hlim := (hk 0 ⟨le_rfl, hθ2.le⟩).mono Ioc_subset_Icc_self
    have hne : (𝓝[Ioc 0 (θ / 2)] (0:ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hθ2.ne]
      exact ⟨le_rfl, hθ2.le⟩
    have : -G 0 - max (1 - sin θ) (tan (0 / 2) / sin θ) ≤ 0 :=
      le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx => by
        linarith [S.negG_le_left_pos hx])
    linarith
  · exact S.negG_le_left_pos ⟨h0, ht.2⟩

/-- `G⁻ ≤ max {1 − s, tan(t/2)/s}` on the left half. -/
lemma Gneg_le_left {t : ℝ} (ht : t ∈ Icc 0 (θ / 2)) :
    max (-G t) 0 ≤ max (1 - sin θ) (tan (t / 2) / sin θ) :=
  max_le (S.negG_le_left ht) (le_max_of_le_left S.one_sub_s_pos.le)

/-- **Second line of (20.17)**: a.e. on the left half where `F < 0`,
`G⁻ + ρ_α ≤ max {1 − s, 2 tan(t/2)/s}`. -/
lemma negG_add_ra_le_left : ∀ᵐ t, t ∈ Ioc 0 (θ / 2) → F t < 0 →
    max (-G t) 0 + ra t ≤ max (1 - sin θ) (2 * tan (t / 2) / sin θ) := by
  obtain ⟨hs, -, -, -, -⟩ := S.basic
  filter_upwards [S.lawA, S.eq206] with t hlaw h206 ht hF
  have htI : t ∈ Icc 0 θ := ⟨ht.1.le, by linarith [ht.2, S.θ_pos]⟩
  have ht' : t ∈ Icc 0 (θ / 2) := ⟨ht.1.le, ht.2⟩
  have htan := S.tan_half_nonneg ht'
  by_cases hq : q t < 0
  · rw [(h206 htI hq).1, add_zero]
    have := S.startL t ht' hq
    exact le_max_of_le_left (max_le this.le S.one_sub_s_pos.le)
  · push Not at hq
    have hra := (hlaw htI).1 hF
    have hV' : max (-G t) 0 ≤ tan (t / 2) / sin θ := by
      have h1 := S.qL t htI
      have h2 := S.integral_le_one_sub_cos htI
      have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, S.θ_lt, pi_pos])
      have hc2 : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos],
        by linarith [ht.2, S.θ_lt, pi_pos]⟩
      have h3 := sin_mul_tan_half t hc2.ne'
      refine max_le ?_ (div_nonneg htan hs.le)
      rw [le_div_iff₀ hs]
      have : -G t * sin θ * sin t ≤ tan (t / 2) * sin t := by nlinarith
      nlinarith
    refine le_max_of_le_right ?_
    have : 2 * tan (t / 2) / sin θ = tan (t / 2) / sin θ + tan (t / 2) / sin θ := by ring
    rw [this]
    exact add_le_add hV' (hra.trans hV')

end ArmSys

end AngledSofa.Obtuse.PatternI.P2086
