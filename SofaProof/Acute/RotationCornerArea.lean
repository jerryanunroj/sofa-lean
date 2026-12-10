import SofaProof.Acute.RotationBounds
import SofaProof.Acute.RotationCornerReal

/-!
# The area bound of the corner lemma (Theorem 11.2.3, Step 1)

`volume_le_areaA`: a measurable set in the rhombus `P_ε` that lies left of the vertical line
`x = X` and right of its mirror image `R{x = X}` has area at most
`A_ε(d) = 2d + tan(ε/2) − d² tan ε`, `d = X − tan(ε/2)`. This is the area of the hexagon
`R_{ε,d}` of the paper, computed here by horizontal slices.
-/

noncomputable section

open Real Set MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ENNReal

namespace AngledSofa.Acute

/-- `∫_p^q (α + β y) dy = α (q − p) + β (q² − p²)/2`. -/
lemma integral_affine (α β p q : ℝ) :
    ∫ y in p..q, (α + β * y) = α * (q - p) + β * (q ^ 2 - p ^ 2) / 2 := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegrable_id.const_mul β), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- **Theorem 11.2.3, Step 1** (the area of `R_{ε,d}`). -/
theorem volume_le_areaA {ε X : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) (hX0 : tan (ε / 2) ≤ X)
    (hX1 : X * sin ε ≤ 1) {A : Set ℝ²} (hA : MeasurableSet A)
    (hAs : ∀ p ∈ A, 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 0 * sin ε + p 1 * cos ε ∧
      p 0 * sin ε + p 1 * cos ε ≤ 1 ∧ p 0 ≤ X ∧ -(p 0 * cos ε) + p 1 * sin ε ≤ X) :
    volume A ≤ ENNReal.ofReal
      (2 * (X - tan (ε / 2)) + tan (ε / 2) - (X - tan (ε / 2)) ^ 2 * tan ε) := by
  have hpi := pi_gt_three
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hc : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hsc := sin_sq_add_cos_sq ε
  have hτs := tan_half_mul_sin (φ := ε) (by linarith) (by linarith)
  have hτ0 : 0 < tan (ε / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  set s := sin ε
  set c := cos ε
  set τ := tan (ε / 2)
  set hi : ℝ → ℝ := fun y => min X ((1 - y * c) / s) with hhi
  set lo : ℝ → ℝ := fun y => max (-(y * c / s)) ((y * s - X) / c) with hlo
  have hhic : Continuous hi := continuous_const.min ((continuous_const.sub
    (continuous_id.mul continuous_const)).div_const _)
  have hloc : Continuous lo := (((continuous_id.mul continuous_const).div_const _).neg).max
    (((continuous_id.mul continuous_const).sub continuous_const).div_const _)
  have hX0' : 0 ≤ X := le_trans hτ0.le hX0
  -- `lo ≤ hi` on `[0, 1]`
  have hnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ hi y - lo y := by
    intro y hy
    simp only [hhi, hlo, sub_nonneg]
    refine max_le (le_min ?_ ?_) (le_min ?_ ?_)
    · have : 0 ≤ y * c / s := by have := hy.1; positivity
      linarith
    · have e : (1 - y * c) / s + y * c / s = 1 / s := by rw [← add_div, sub_add_cancel]
      have : 0 < 1 / s := by positivity
      linarith
    · rw [div_le_iff₀ hc]
      have : y * s ≤ τ * (1 + c) := by
        rw [tan_half_mul_one_add_cos hs.ne']; nlinarith [hy.2]
      nlinarith
    · rw [div_le_div_iff₀ hc hs]
      nlinarith [hy.1, hy.2]
  -- slices
  have hslice : ∀ y ∈ Icc (0 : ℝ) 1, {x : ℝ | !₂[x, y] ∈ A} ⊆ Icc (lo y) (hi y) := by
    intro y _ x hx
    obtain ⟨-, -, h3, h4, h5, h6⟩ := hAs _ hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3 h4 h5 h6
    refine ⟨max_le ?_ ?_, le_min h5 ?_⟩
    · rw [neg_le, le_div_iff₀ hs]; linarith
    · rw [div_le_iff₀ hc]; linarith
    · rw [le_div_iff₀ hs]; linarith
  have hint : ∫ y in (0 : ℝ)..1, (hi y - lo y) =
      2 * (X - τ) + τ - (X - τ) ^ 2 * tan ε := by
    set y1 := (1 - X * s) / c with hy1
    set y2 := X * s with hy2
    have hy10 : 0 ≤ y1 := div_nonneg (by linarith) hc.le
    have hy11 : y1 ≤ 1 := by rw [div_le_one hc]; nlinarith
    have hy20 : 0 ≤ y2 := by positivity
    have hy21 : y2 ≤ 1 := hX1
    rw [intervalIntegral.integral_sub (hhic.intervalIntegrable _ _) (hloc.intervalIntegrable _ _),
      ← integral_add_adjacent_intervals (hhic.intervalIntegrable 0 y1)
        (hhic.intervalIntegrable y1 1),
      ← integral_add_adjacent_intervals (hloc.intervalIntegrable 0 y2)
        (hloc.intervalIntegrable y2 1)]
    have e1 : ∫ y in (0 : ℝ)..y1, hi y = ∫ y in (0 : ℝ)..y1, (X + 0 * y) := by
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le hy10] at hy
      simp only [hhi, zero_mul, add_zero]
      refine min_eq_left ?_
      rw [le_div_iff₀ hs]
      have : y * c ≤ 1 - X * s := by
        have := hy.2; rw [hy1, le_div_iff₀ hc] at this; linarith
      linarith
    have e2 : ∫ y in y1..1, hi y = ∫ y in y1..1, (1 / s + (-(c / s)) * y) := by
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le hy11] at hy
      simp only [hhi]
      rw [min_eq_right]
      · field_simp; ring
      · rw [div_le_iff₀ hs]
        have : 1 - X * s ≤ y * c := by
          have := hy.1; rw [hy1, div_le_iff₀ hc] at this; linarith
        linarith
    have e3 : ∫ y in (0 : ℝ)..y2, lo y = ∫ y in (0 : ℝ)..y2, (0 + (-(c / s)) * y) := by
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le hy20] at hy
      simp only [hlo]
      rw [max_eq_left]
      · ring
      · have e : (y * s - X) / c + y * c / s = (y * (s ^ 2 + c ^ 2) - X * s) / (c * s) := by
          field_simp; ring
        rw [hsc, mul_one] at e
        have : (y - X * s) / (c * s) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) (by positivity)
        linarith
    have e4 : ∫ y in y2..1, lo y = ∫ y in y2..1, (-(X / c) + (s / c) * y) := by
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le hy21] at hy
      simp only [hlo]
      rw [max_eq_right]
      · field_simp; ring
      · have e : (y * s - X) / c + y * c / s = (y * (s ^ 2 + c ^ 2) - X * s) / (c * s) := by
          field_simp; ring
        rw [hsc, mul_one] at e
        have : 0 ≤ (y - X * s) / (c * s) :=
          div_nonneg (by linarith [hy.1]) (by positivity)
        linarith
    rw [e1, e2, e3, e4, integral_affine, integral_affine, integral_affine, integral_affine]
    have hτ' : τ = (1 - c) / s := by rw [eq_div_iff hs.ne']; exact hτs
    have key : X * (y1 - 0) + 0 * (y1 ^ 2 - 0 ^ 2) / 2 +
        (1 / s * (1 - y1) + -(c / s) * (1 ^ 2 - y1 ^ 2) / 2) -
        (0 * (y2 - 0) + -(c / s) * (y2 ^ 2 - 0 ^ 2) / 2 +
          (-(X / c) * (1 - y2) + s / c * (1 ^ 2 - y2 ^ 2) / 2)) -
        (2 * (X - τ) + τ - (X - τ) ^ 2 * tan ε) =
        (X * s - 1) * (X * s + 1) * (s ^ 2 + c ^ 2 - 1) / (2 * c * s) := by
      have htε : tan ε = s / c := tan_eq_sin_div_cos ε
      rw [hτ', htε, hy1, hy2]
      field_simp
      ring
    rw [hsc, sub_self, mul_zero, zero_div] at key
    linarith
  rw [volume_eq_lintegral_horizR hA]
  calc ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ A}
      ≤ ∫⁻ y, (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (hi y - lo y)) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Icc (0 : ℝ) 1
        · rw [indicator_of_mem hy, ← Real.volume_Icc]
          exact measure_mono (hslice y hy)
        · rw [indicator_of_notMem hy]
          have : {x : ℝ | !₂[x, y] ∈ A} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hx
            obtain ⟨h1, h2, -⟩ := hAs _ hx
            simp only [Matrix.cons_val_one] at h1 h2
            exact hy ⟨h1, h2⟩
          rw [this, measure_empty]
    _ = ENNReal.ofReal (∫ y in Icc (0 : ℝ) 1, (hi y - lo y)) := by
        rw [lintegral_indicator measurableSet_Icc, ofReal_integral_eq_lintegral_ofReal]
        · exact (hhic.sub hloc).integrableOn_Icc
        · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn)
    _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hint]

end AngledSofa.Acute
