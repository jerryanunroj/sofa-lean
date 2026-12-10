import Mathlib

/-!
# Centered moments of monotone profiles (Section 16.1)

Let `e > 0` be a continuous weight on `[φ, b]` with `0 < b - φ < π`, and let `m` be continuous
with vanishing sine moment `∫_φ^b m e sin (t - φ) = 0`.

* `centered_zero`: `m` vanishes somewhere on `[φ, b]`.
* `centered_cos_pos`: if `m` decreases strictly, its cosine moment is positive.  This is the
  comparison used in the proof of Lemma 16.1.2 ("Second, prescribe any `u ≥ 0` and choose `v`
  by the sine moment alone ... subtract the value of `q / sin x` at the sign change"): with `x₀`
  the sign change, `cos (t - φ) - cot (x₀ - φ) sin (t - φ) = sin (x₀ - t) / sin (x₀ - φ)` has the
  sign of `m`.
* `centered_cos_le`: if `m` is `K`-Lipschitz and `e ≤ E`, the cosine moment is at most
  `E K (b - φ)² / 2`.
-/

open Real Set intervalIntegral MeasureTheory

namespace AngledSofa.ObtuseFive

variable {e m : ℝ → ℝ} {φ b : ℝ}

theorem integral_pos_of_pos_Ioo {g : ℝ → ℝ} (hg : Continuous g) (hφb : φ < b)
    (h : ∀ t ∈ Ioo φ b, 0 < g t) : 0 < ∫ t in φ..b, g t :=
  intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _) h hφb

theorem centered_zero (hφb : φ < b) (hbπ : b - φ < π) (he : ∀ t, 0 < e t)
    (hec : Continuous e) (hm : Continuous m)
    (h0 : ∫ t in φ..b, m t * (e t * sin (t - φ)) = 0) : ∃ x₀ ∈ Icc φ b, m x₀ = 0 := by
  by_contra hne
  push Not at hne
  have hsin : ∀ t ∈ Ioo φ b, 0 < sin (t - φ) := fun t ht =>
    sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hcont : Continuous fun t => m t * (e t * sin (t - φ)) := by fun_prop
  rcases lt_or_gt_of_ne (hne φ (left_mem_Icc.mpr hφb.le)) with hneg | hpos
  · have hall : ∀ t ∈ Icc φ b, m t < 0 := by
      intro t ht
      by_contra hn
      push Not at hn
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc ht.1 (hm.continuousOn) ⟨hneg.le, hn⟩
      exact hne x ⟨hx.1, hx.2.trans ht.2⟩ hx0
    have : 0 < ∫ t in φ..b, -(m t * (e t * sin (t - φ))) :=
      integral_pos_of_pos_Ioo (by fun_prop) hφb fun t ht => by
        have := mul_pos (he t) (hsin t ht)
        have := hall t (Ioo_subset_Icc_self ht)
        nlinarith
    rw [intervalIntegral.integral_neg, h0] at this
    linarith
  · have hall : ∀ t ∈ Icc φ b, 0 < m t := by
      intro t ht
      by_contra hn
      push Not at hn
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' ht.1 (hm.continuousOn) ⟨hn, hpos.le⟩
      exact hne x ⟨hx.1, hx.2.trans ht.2⟩ hx0
    have : 0 < ∫ t in φ..b, m t * (e t * sin (t - φ)) :=
      integral_pos_of_pos_Ioo hcont hφb fun t ht =>
        mul_pos (hall t (Ioo_subset_Icc_self ht)) (mul_pos (he t) (hsin t ht))
    linarith

/-- A strictly decreasing profile with vanishing sine moment changes sign at an interior
point. -/
theorem centered_sign (hφb : φ < b) (hbπ : b - φ < π) (he : ∀ t, 0 < e t)
    (hec : Continuous e) (hm : Continuous m) (hanti : StrictAntiOn m (Icc φ b))
    (h0 : ∫ t in φ..b, m t * (e t * sin (t - φ)) = 0) :
    ∃ x₀ ∈ Ioo φ b, (∀ t ∈ Ico φ x₀, 0 < m t) ∧ ∀ t ∈ Ioc x₀ b, m t < 0 := by
  obtain ⟨x₀, hx₀, hm0⟩ := centered_zero hφb hbπ he hec hm h0
  have hsin : ∀ t ∈ Ioo φ b, 0 < sin (t - φ) := fun t ht =>
    sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hlt : ∀ t ∈ Icc φ b, t < x₀ → 0 < m t := fun t ht h => by
    have := hanti ht hx₀ h; linarith
  have hgt : ∀ t ∈ Icc φ b, x₀ < t → m t < 0 := fun t ht h => by
    have := hanti hx₀ ht h; linarith
  have hcont : Continuous fun t => m t * (e t * sin (t - φ)) := by fun_prop
  have hx1 : φ < x₀ := by
    rcases eq_or_lt_of_le hx₀.1 with h | h
    · exfalso
      have : 0 < ∫ t in φ..b, -(m t * (e t * sin (t - φ))) :=
        integral_pos_of_pos_Ioo (by fun_prop) hφb fun t ht => by
          have := mul_pos (he t) (hsin t ht)
          have := hgt t (Ioo_subset_Icc_self ht) (by rw [← h]; exact ht.1)
          nlinarith
      rw [intervalIntegral.integral_neg, h0] at this
      linarith
    · exact h
  have hx2 : x₀ < b := by
    rcases eq_or_lt_of_le hx₀.2 with h | h
    · exfalso
      have : 0 < ∫ t in φ..b, m t * (e t * sin (t - φ)) :=
        integral_pos_of_pos_Ioo hcont hφb fun t ht =>
          mul_pos (hlt t (Ioo_subset_Icc_self ht) (by rw [h]; exact ht.2))
            (mul_pos (he t) (hsin t ht))
      linarith
    · exact h
  refine ⟨x₀, ⟨hx1, hx2⟩, fun t ht => hlt t ⟨ht.1, by linarith [ht.2]⟩ ht.2,
    fun t ht => hgt t ⟨by linarith [ht.1], ht.2⟩ ht.1⟩

/-- **Positivity of the centered cosine moment.** -/
theorem centered_cos_pos (hφb : φ < b) (hbπ : b - φ < π) (he : ∀ t, 0 < e t)
    (hec : Continuous e) (hm : Continuous m) (hanti : StrictAntiOn m (Icc φ b))
    (h0 : ∫ t in φ..b, m t * (e t * sin (t - φ)) = 0) :
    0 < ∫ t in φ..b, m t * (e t * cos (t - φ)) := by
  obtain ⟨x₀, hx₀, hpos, hneg⟩ := centered_sign hφb hbπ he hec hm hanti h0
  have hsx : 0 < sin (x₀ - φ) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hx₀.1]) (by linarith [hx₀.2])
  -- `sin (x₀ - φ) cos (t - φ) = sin (x₀ - t) + cos (x₀ - φ) sin (t - φ)`
  have hid : ∀ t, sin (x₀ - φ) * (m t * (e t * cos (t - φ))) =
      m t * e t * sin (x₀ - t) + cos (x₀ - φ) * (m t * (e t * sin (t - φ))) := by
    intro t
    have : sin (x₀ - t) = sin (x₀ - φ) * cos (t - φ) - cos (x₀ - φ) * sin (t - φ) := by
      rw [← sin_sub]; ring_nf
    rw [this]; ring
  have hint : sin (x₀ - φ) * ∫ t in φ..b, m t * (e t * cos (t - φ)) =
      (∫ t in φ..b, m t * e t * sin (x₀ - t)) +
        cos (x₀ - φ) * ∫ t in φ..b, m t * (e t * sin (t - φ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun t _ => hid t
  rw [h0, mul_zero, add_zero] at hint
  have hg : Continuous fun t => m t * e t * sin (x₀ - t) := by fun_prop
  have h1 : 0 < ∫ t in φ..x₀, m t * e t * sin (x₀ - t) :=
    integral_pos_of_pos_Ioo hg hx₀.1 fun t ht =>
      mul_pos (mul_pos (hpos t ⟨ht.1.le, ht.2⟩) (he t))
        (sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, hx₀.2]))
  have h2 : 0 ≤ ∫ t in x₀..b, m t * e t * sin (x₀ - t) := by
    refine intervalIntegral.integral_nonneg hx₀.2.le fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, sub_self, sin_zero, mul_zero]
    · have hs : sin (x₀ - t) < 0 :=
        sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.2, hx₀.1])
      have := hneg t ⟨h, ht.2⟩
      have := he t
      have : m t * e t < 0 := mul_neg_of_neg_of_pos (hneg t ⟨h, ht.2⟩) (he t)
      nlinarith
  have hsplit : (∫ t in φ..b, m t * e t * sin (x₀ - t)) =
      (∫ t in φ..x₀, m t * e t * sin (x₀ - t)) + ∫ t in x₀..b, m t * e t * sin (x₀ - t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)).symm
  have : 0 < sin (x₀ - φ) * ∫ t in φ..b, m t * (e t * cos (t - φ)) := by linarith
  exact (mul_pos_iff_of_pos_left hsx).mp this

theorem integral_abs_sub {φ b x₀ : ℝ} (h1 : φ ≤ x₀) (h2 : x₀ ≤ b) :
    ∫ t in φ..b, |t - x₀| = ((x₀ - φ) ^ 2 + (b - x₀) ^ 2) / 2 := by
  have hc : Continuous fun t : ℝ => |t - x₀| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable φ x₀)
    (hc.intervalIntegrable x₀ b)]
  have e1 : ∫ t in φ..x₀, |t - x₀| = ∫ t in φ..x₀, (x₀ - t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h1] at ht
    rw [abs_of_nonpos (by linarith [ht.2])]; ring
  have e2 : ∫ t in x₀..b, |t - x₀| = ∫ t in x₀..b, (t - x₀) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h2] at ht
    rw [abs_of_nonneg (by linarith [ht.1])]
  rw [e1, e2, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
    intervalIntegral.integral_sub intervalIntegrable_id intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- **The centered cosine moment of a Lipschitz profile is small.** -/
theorem centered_cos_le {E K : ℝ} (hφb : φ < b) (hbπ : b - φ < π) (he : ∀ t, 0 < e t)
    (hec : Continuous e) (hm : Continuous m) (hE : ∀ t ∈ Icc φ b, e t ≤ E)
    (hK : ∀ t ∈ Icc φ b, ∀ t' ∈ Icc φ b, |m t - m t'| ≤ K * |t - t'|)
    (h0 : ∫ t in φ..b, m t * (e t * sin (t - φ)) = 0) :
    |∫ t in φ..b, m t * (e t * cos (t - φ))| ≤ E * K * (b - φ) ^ 2 / 2 := by
  obtain ⟨x₀, hx₀, hm0⟩ := centered_zero hφb hbπ he hec hm h0
  have hK0 : 0 ≤ K := by
    have := hK φ (left_mem_Icc.mpr hφb.le) b (right_mem_Icc.mpr hφb.le)
    have hpos : 0 < |φ - b| := abs_pos.mpr (by linarith)
    by_contra hn
    push Not at hn
    nlinarith [abs_nonneg (m φ - m b)]
  have hE0 : 0 ≤ E := (he φ).le.trans (hE φ (left_mem_Icc.mpr hφb.le))
  calc |∫ t in φ..b, m t * (e t * cos (t - φ))|
      ≤ ∫ t in φ..b, |m t * (e t * cos (t - φ))| :=
        intervalIntegral.abs_integral_le_integral_abs hφb.le
    _ ≤ ∫ t in φ..b, E * K * |t - x₀| := by
        refine intervalIntegral.integral_mono_on hφb.le
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
        have h1 : |m t| ≤ K * |t - x₀| := by
          have := hK t ht x₀ hx₀; rwa [hm0, sub_zero] at this
        have h2 : |e t * cos (t - φ)| ≤ E := by
          rw [abs_mul, abs_of_pos (he t)]
          calc e t * |cos (t - φ)| ≤ e t * 1 :=
                mul_le_mul_of_nonneg_left (abs_cos_le_one _) (he t).le
            _ ≤ E := by rw [mul_one]; exact hE t ht
        rw [abs_mul]
        calc |m t| * |e t * cos (t - φ)| ≤ (K * |t - x₀|) * E :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = E * K * |t - x₀| := by ring
    _ = E * K * (((x₀ - φ) ^ 2 + (b - x₀) ^ 2) / 2) := by
        rw [intervalIntegral.integral_const_mul, integral_abs_sub hx₀.1 hx₀.2]
    _ ≤ E * K * (b - φ) ^ 2 / 2 := by
        have : (x₀ - φ) ^ 2 + (b - x₀) ^ 2 ≤ (b - φ) ^ 2 := by
          nlinarith [hx₀.1, hx₀.2]
        have hEK : 0 ≤ E * K := mul_nonneg hE0 hK0
        nlinarith

end AngledSofa.ObtuseFive
