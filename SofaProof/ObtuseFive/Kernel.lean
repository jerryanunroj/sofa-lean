import SofaProof.ObtuseFive.Centered
import SofaStatement.Tests

/-!
# The cosine response kernel (Section 16.1, "The two endpoint responses")

For an increasing weight `e > 0` on `[φ, b]`, `0 < b - φ < π`, let `c` be the constant for which
`g = cos (t - φ) - c sin (t - φ)` has vanishing `e`-moment.  The primitive
`K(t) = ∫_φ^t e g` is the response of the centered cosine moment to an impulse at `t` (the kernel
`K^k` of Section 16.1).  We prove `0 ≤ K(t) ≤ e(t) tan ((b - φ) / 2)`, the analog of the bound
`0 < K^k ≤ K_L` (`kernel_bound`).
-/

open Real Set intervalIntegral MeasureTheory

namespace AngledSofa.ObtuseFive

/-- An interval integral of a nonpositive function is nonpositive. -/
theorem integral_nonpos_of {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ u ∈ Icc a b, f u ≤ 0) :
    ∫ u in a..b, f u ≤ 0 := by
  have := intervalIntegral.integral_nonneg (μ := volume) hab fun u hu => neg_nonneg.mpr (hf u hu)
  rw [intervalIntegral.integral_neg] at this
  linarith

theorem kernel_bound {e : ℝ → ℝ} {φ b : ℝ} (hφb : φ < b) (hbπ : b - φ < π)
    (he : ∀ t, 0 < e t) (hec : Continuous e) (hmono : MonotoneOn e (Icc φ b)) :
    ∃ c : ℝ, (∫ t in φ..b, e t * (cos (t - φ) - c * sin (t - φ))) = 0 ∧
      ∀ t ∈ Icc φ b, |∫ x in φ..t, e x * (cos (x - φ) - c * sin (x - φ))| ≤
        e t * ((1 - cos (b - φ)) / sin (b - φ)) := by
  set σ := ∫ t in φ..b, e t * sin (t - φ) with hσ
  have hσpos : 0 < σ := integral_pos_of_pos_Ioo (by fun_prop) hφb fun t ht =>
    mul_pos (he t) (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
  set c := (∫ t in φ..b, e t * cos (t - φ)) / σ with hc
  set g : ℝ → ℝ := fun t => cos (t - φ) - c * sin (t - φ) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hint0 : (∫ t in φ..b, e t * g t) = 0 := by
    have e1 : (fun t => e t * g t) = fun t => e t * cos (t - φ) - c * (e t * sin (t - φ)) := by
      funext t; simp only [hg]; ring
    rw [e1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      hc, div_mul_cancel₀ _ hσpos.ne', sub_self]
  refine ⟨c, hint0, ?_⟩
  -- the zero `x*` of `g`
  have hgφ : g φ = 1 := by simp [hg]
  obtain ⟨t₁, ht₁, hgt₁⟩ : ∃ t₁ ∈ Icc φ b, g t₁ ≤ 0 := by
    by_contra hn
    push Not at hn
    have : 0 < ∫ t in φ..b, e t * g t := integral_pos_of_pos_Ioo (by fun_prop) hφb
      fun t ht => mul_pos (he t) (hn t (Ioo_subset_Icc_self ht))
    linarith
  obtain ⟨x₀, hx₀, hgx₀⟩ := intermediate_value_Icc' ht₁.1 hgc.continuousOn ⟨hgt₁, by rw [hgφ]; norm_num⟩
  have hx₀φ : φ < x₀ := lt_of_le_of_ne hx₀.1 (fun h => by rw [← h, hgφ] at hgx₀; norm_num at hgx₀)
  have hx₀b : x₀ ≤ b := hx₀.2.trans ht₁.2
  set p := x₀ - φ with hp
  have hsp : 0 < sin p := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hgform : ∀ t, g t = sin (x₀ - t) / sin p := by
    intro t
    have h0 : cos p = c * sin p := by
      have : g x₀ = 0 := hgx₀; simp only [hg] at this; rw [hp]; linarith
    rw [eq_div_iff hsp.ne']
    have : sin (x₀ - t) = sin p * cos (t - φ) - cos p * sin (t - φ) := by
      rw [← sin_sub, hp]; congr 1; ring
    rw [this, h0]; simp only [hg]; ring
  have hgpos : ∀ t, φ ≤ t → t ≤ x₀ → 0 ≤ g t := fun t h1 h2 => by
    rw [hgform]; exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      hsp.le
  have hgneg : ∀ t, x₀ ≤ t → t ≤ b → g t ≤ 0 := fun t h1 h2 => by
    rw [hgform]
    exact div_nonpos_of_nonpos_of_nonneg
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)) hsp.le
  -- `∫_φ^{x₀} g = tan (p / 2)`
  have hT : ∫ t in φ..x₀, g t = (1 - cos p) / sin p := by
    have e1 : ∫ t in φ..x₀, g t = ∫ t in φ..x₀, sin (x₀ - t) / sin p :=
      intervalIntegral.integral_congr fun t _ => hgform t
    rw [e1, intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
      (fun x => sin x) x₀, integral_sin, sub_self, cos_zero, hp]
  have hTle : (1 - cos p) / sin p ≤ (1 - cos (b - φ)) / sin (b - φ) := by
    rw [← tan_half_eq hsp.ne', ← tan_half_eq (sin_pos_of_pos_of_lt_pi (by linarith) hbπ).ne']
    exact strictMonoOn_tan.monotoneOn ⟨by linarith [pi_pos], by linarith⟩
      ⟨by linarith [pi_pos], by linarith⟩ (by linarith)
  have hTpos : 0 ≤ (1 - cos p) / sin p := div_nonneg (by linarith [cos_le_one p]) hsp.le
  have hegc : Continuous fun t => e t * g t := by fun_prop
  -- the bound
  have hKle : ∀ t ∈ Icc φ x₀, 0 ≤ ∫ x in φ..t, e x * g x ∧
      ∫ x in φ..t, e x * g x ≤ e t * ((1 - cos p) / sin p) := by
    intro t ht
    constructor
    · exact intervalIntegral.integral_nonneg ht.1 fun x hx =>
        mul_nonneg (he x).le (hgpos x hx.1 (hx.2.trans ht.2))
    · calc ∫ x in φ..t, e x * g x ≤ ∫ x in φ..t, e t * g x := by
            refine intervalIntegral.integral_mono_on ht.1 (hegc.intervalIntegrable _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
            exact mul_le_mul_of_nonneg_right (hmono ⟨hx.1, by linarith [hx.2, ht.2, hx₀b]⟩
              ⟨ht.1, by linarith [ht.2, hx₀b]⟩ hx.2) (hgpos x hx.1 (hx.2.trans ht.2))
        _ = e t * ∫ x in φ..t, g x := intervalIntegral.integral_const_mul _ _
        _ ≤ e t * ∫ x in φ..x₀, g x := by
            refine mul_le_mul_of_nonneg_left ?_ (he t).le
            rw [← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable φ t)
              (hgc.intervalIntegrable t x₀)]
            have : 0 ≤ ∫ x in t..x₀, g x :=
              intervalIntegral.integral_nonneg ht.2 fun x hx => hgpos x (ht.1.trans hx.1) hx.2
            linarith
        _ = e t * ((1 - cos p) / sin p) := by rw [hT]
  intro t ht
  have hfin : 0 ≤ ∫ x in φ..t, e x * g x ∧ ∫ x in φ..t, e x * g x ≤ e t * ((1 - cos p) / sin p) := by
    rcases le_total t x₀ with h | h
    · exact hKle t ⟨ht.1, h⟩
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hegc.intervalIntegrable (μ := volume) φ t)
        (hegc.intervalIntegrable (μ := volume) t b)
      rw [hint0] at hsplit
      have hneg : ∫ x in t..b, e x * g x ≤ 0 :=
        integral_nonpos_of ht.2 fun x hx =>
          mul_nonpos_of_nonneg_of_nonpos (he x).le (hgneg x (h.trans hx.1) hx.2)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hegc.intervalIntegrable (μ := volume) φ x₀) (hegc.intervalIntegrable (μ := volume) x₀ t)
      have hneg2 : ∫ x in x₀..t, e x * g x ≤ 0 :=
        integral_nonpos_of h fun x hx =>
          mul_nonpos_of_nonneg_of_nonpos (he x).le (hgneg x hx.1 (hx.2.trans ht.2))
      obtain ⟨-, hx₀le⟩ := hKle x₀ ⟨hx₀φ.le, le_rfl⟩
      have hmono' : e x₀ ≤ e t := hmono ⟨hx₀φ.le, hx₀b⟩ ht h
      refine ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_right hmono' hTpos
      linarith
  rw [abs_of_nonneg hfin.1]
  exact hfin.2.trans (mul_le_mul_of_nonneg_left hTle (he t).le)

end AngledSofa.ObtuseFive
