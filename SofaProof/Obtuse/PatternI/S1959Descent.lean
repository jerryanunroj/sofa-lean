import SofaProof.Obtuse.PatternI.S1959Defs

/-!
# The descent time (Lemma 19.5.2)

The comparison behind **Lemma 19.5.2**: a positive height `w` that starts at most at `u/s²`
and descends at speed at least `(1 + uw)/s` (in integrated form) stays positive for less than
`t* = −(2s/u) log s`. The comparison solution is `z(t) = (u/s² + 1/u) e^{−ut/s} − 1/u`, which
vanishes at `t*`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set MeasureTheory

/-- The comparison solution `z(t) = (w₀ + 1/u) e^{−(u/s) t} − 1/u`. -/
def descZ (s u w0 t : ℝ) : ℝ := (w0 + 1 / u) * Real.exp (-(u / s) * t) - 1 / u

theorem hasDerivAt_descZ (s u w0 t : ℝ) (hu : u ≠ 0) :
    HasDerivAt (descZ s u w0) (-(1 + u * descZ s u w0 t) / s) t := by
  have h := ((hasDerivAt_id t).const_mul (-(u / s))).exp.const_mul (w0 + 1 / u) |>.sub_const
    (1 / u)
  unfold descZ
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  field_simp
  ring

theorem descZ_sub (s u w0 a b : ℝ) (hu : u ≠ 0) :
    descZ s u w0 b - descZ s u w0 a = ∫ x in a..b, (-(1 + u * descZ s u w0 x) / s) := by
  have hc : Continuous (descZ s u w0) := by unfold descZ; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_descZ s u w0 x hu)]
  exact ((continuous_const.add (continuous_const.mul hc)).neg.div_const s).intervalIntegrable a b

/-- `z(t*) = 0` for `w₀ = u/s²`, when `s² + u² = 1`. -/
theorem descZ_tStar {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hsu : s ^ 2 + u ^ 2 = 1) :
    descZ s u (u / s ^ 2) (-(2 * s / u) * Real.log s) = 0 := by
  unfold descZ
  have he : -(u / s) * (-(2 * s / u) * Real.log s) = Real.log (s ^ 2) := by
    rw [Real.log_pow]; field_simp; push_cast; ring
  rw [he, Real.exp_log (by positivity)]
  have : u / s ^ 2 + 1 / u = 1 / (u * s ^ 2) := by
    field_simp; linarith
  rw [this]
  field_simp
  ring

/-- **The descent comparison** of Lemma 19.5.2. Let `w` be continuous on `[0, T]` with
`w(0) ≤ u/s²`, positive on `[0, T]`, and with
`w(t₁) − w(t₀) ≤ −∫_{t₀}^{t₁} (1 + uw)/s` for `0 ≤ t₀ ≤ t₁ ≤ T`. Then `T < t*`. -/
theorem lt_tStar_of_descent {w : ℝ → ℝ} {s u T : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hsu : s ^ 2 + u ^ 2 = 1) (hw : ContinuousOn w (Icc 0 T))
    (hw0 : w 0 ≤ u / s ^ 2)
    (hineq : ∀ t0 t1, 0 ≤ t0 → t0 ≤ t1 → t1 ≤ T →
      w t1 - w t0 ≤ -∫ x in t0..t1, (1 + u * w x) / s)
    (hpos : ∀ t ∈ Icc 0 T, 0 < w t) : T < -(2 * s / u) * Real.log s := by
  set z := descZ s u (u / s ^ 2) with hz
  have hzc : Continuous z := by rw [hz]; unfold descZ; fun_prop
  set D : ℝ → ℝ := fun t => w t - z t with hD
  have hDc : ContinuousOn D (Icc 0 T) := hw.sub hzc.continuousOn
  have hD0 : D 0 ≤ 0 := by
    simp only [hD, hz, descZ, mul_zero, Real.exp_zero, mul_one]; linarith
  -- `D ≤ 0` on `[0, T]`
  have hDle : ∀ t ∈ Icc 0 T, D t ≤ 0 := by
    intro t1 ht1
    by_contra hpos1
    push Not at hpos1
    set S := {t | t ∈ Icc 0 t1 ∧ D t ≤ 0} with hS
    have hSc : IsClosed S := by
      have : S = Icc 0 t1 ∩ (Icc 0 t1 ∩ D ⁻¹' Iic 0) := by ext; simp [hS]
      rw [this]
      exact isClosed_Icc.inter ((hDc.mono (Icc_subset_Icc_right ht1.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic)
    have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht1.1⟩, hD0⟩
    have hSb : BddAbove S := ⟨t1, fun x hx => hx.1.2⟩
    have ht0 : sSup S ∈ S := hSc.csSup_mem hSne hSb
    set t0 := sSup S
    have ht01 : t0 < t1 := by
      rcases lt_or_eq_of_le ht0.1.2 with h | h
      · exact h
      · exact absurd (h ▸ ht0.2) (not_le.2 hpos1)
    have hDpos : ∀ x ∈ Ioc t0 t1, 0 < D x := by
      intro x hx
      by_contra h
      push Not at h
      have : x ≤ t0 := le_csSup hSb ⟨⟨by linarith [ht0.1.1, hx.1], hx.2⟩, h⟩
      linarith [hx.1]
    have hsub : Icc t0 t1 ⊆ Icc 0 T := Icc_subset_Icc ht0.1.1 ht1.2
    have hwi : IntervalIntegrable w volume t0 t1 :=
      (hw.mono hsub).intervalIntegrable_of_Icc ht01.le
    have hzi : IntervalIntegrable z volume t0 t1 := hzc.intervalIntegrable _ _
    have h1 := hineq t0 t1 ht0.1.1 ht01.le ht1.2
    have h2 := descZ_sub s u (u / s ^ 2) t0 t1 hu.ne'
    have hint : 0 < ∫ x in t0..t1, D x :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hwi.sub hzi)
        (fun x hx => hDpos x ⟨hx.1, hx.2.le⟩) ht01
    have hlin : (∫ x in t0..t1, (1 + u * w x) / s) - ∫ x in t0..t1, (1 + u * z x) / s =
        u / s * ∫ x in t0..t1, D x := by
      rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul]
      · congr 1; ext x; simp only [hD]; field_simp; ring
      · exact ((intervalIntegrable_const.add (hwi.const_mul u)).div_const s)
      · exact ((intervalIntegrable_const.add (hzi.const_mul u)).div_const s)
    have h2' : z t1 - z t0 = -∫ x in t0..t1, (1 + u * z x) / s := by
      rw [h2, ← intervalIntegral.integral_neg]; congr 1; ext x; ring
    have hDt : D t1 - D t0 ≤ -(u / s * ∫ x in t0..t1, D x) := by
      simp only [hD]; linarith
    have : 0 < u / s * ∫ x in t0..t1, D x := mul_pos (div_pos hu hs) hint
    linarith [ht0.2]
  by_contra hge
  push Not at hge
  have htS : 0 ≤ -(2 * s / u) * Real.log s := by
    have : Real.log s ≤ 0 := Real.log_nonpos hs.le (by nlinarith)
    have : 0 ≤ 2 * s / u := by positivity
    nlinarith
  have hmem : -(2 * s / u) * Real.log s ∈ Icc 0 T := ⟨htS, hge⟩
  have h1 := hDle _ hmem
  have h2 := hpos _ hmem
  simp only [hD, hz, descZ_tStar hs hu hsu] at h1
  linarith

end AngledSofa.Obtuse.PatternI
