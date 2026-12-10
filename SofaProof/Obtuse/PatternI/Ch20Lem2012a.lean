import SofaProof.Obtuse.PatternI.Thm2094

/-!
# Lemma 20.1.2(a): the span bound `dθ`

For `S ∈ S_I` whose projection to the first axis is an interval `[a, b]`, we have
`b − a ≤ dθ = 2 cot(θ/4)` (`lem2012a : Lem2012a`).

Following the printed proof, at the midpoint `t = θ/2` of the turn `S` lies in a hallway with
normals `u_α = (sin(θ/2), cos(θ/2))` and `u_β = (−sin(θ/2), cos(θ/2))`. Every point of `S` lies
in one of the two arms, and within `P` (`0 ≤ z₂ ≤ 1`) each arm projects into an interval of
length `(1 + cos(θ/2))/sin(θ/2) = cot(θ/4)`. The interval `[a, b]` is covered by these two
intervals, so its length is at most `2 cot(θ/4)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-- `cot(θ/4) = (1 + cos(θ/2))/sin(θ/2)`. -/
theorem cot_quarter_eq (θ : ℝ) (hs : sin (θ / 4) ≠ 0) (hc : cos (θ / 4) ≠ 0) :
    cot (θ / 4) = (1 + cos (θ / 2)) / sin (θ / 2) := by
  have h2 : θ / 2 = 2 * (θ / 4) := by ring
  rw [h2, cos_two_mul, sin_two_mul, cot_eq_cos_div_sin]
  field_simp
  ring

/-- `dθ = 2 (1 + cos(θ/2))/sin(θ/2)` for `0 < θ < π`. -/
theorem dθ_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    dθ θ = 2 * ((1 + cos (θ / 2)) / sin (θ / 2)) := by
  have hs : 0 < sin (θ / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (θ / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [dθ, cot_quarter_eq θ hs.ne' hc.ne']

/-- Within `P`, every point of a hallway at the midpoint `t = θ/2` has its abscissa in one of
two intervals of length `(1 + cos(θ/2))/sin(θ/2)` (the two arms). -/
theorem mem_arm_intervals {θ : ℝ} (hσ : 0 < sin (θ / 2)) (hκ : 0 < cos (θ / 2)) {y z : ℝ²}
    (hz : z ∈ hallAt θ (θ / 2) y) (hP : z ∈ Hstrip) :
    let A := ⟪y, u (al θ (θ / 2))⟫
    let B := ⟪y, u (be (θ / 2))⟫
    z 0 ∈ Icc ((A - 1 - cos (θ / 2)) / sin (θ / 2)) (A / sin (θ / 2)) ∪
      Icc (-B / sin (θ / 2)) ((cos (θ / 2) + 1 - B) / sin (θ / 2)) := by
  intro A B
  have hα : ⟪z, u (al θ (θ / 2))⟫ = z 0 * sin (θ / 2) + z 1 * cos (θ / 2) := by
    rw [u_al_eq_nv, inner_nv, show θ - θ / 2 = θ / 2 by ring]
  have hβ : ⟪z, u (be (θ / 2))⟫ = -(z 0 * sin (θ / 2)) + z 1 * cos (θ / 2) := by
    rw [u_be_eq_nv, inner_nv, sin_neg, cos_neg]; ring
  obtain ⟨⟨hzA, hzB⟩, hW⟩ := hz
  simp only [hpLe, hpLt, mem_ofPred_eq, mem_inter_iff, not_and_or, not_lt] at hzA hzB hW
  rw [hα] at hzA hW
  rw [hβ] at hzB hW
  obtain ⟨hz1, hz2⟩ := hP
  have hk1 : 0 ≤ z 1 * cos (θ / 2) := mul_nonneg hz1 hκ.le
  have hk2 : z 1 * cos (θ / 2) ≤ cos (θ / 2) := by nlinarith
  rcases hW with h | h
  · left
    constructor
    · rw [div_le_iff₀ hσ]; linarith
    · rw [le_div_iff₀ hσ]; linarith
  · right
    constructor
    · rw [div_le_iff₀ hσ]; linarith
    · rw [le_div_iff₀ hσ]; linarith

/-- **Lemma 20.1.2(a)** (for `Θ = [0, θ]`): if `S ∈ S_I` projects onto an interval `[a, b]`,
then `b − a ≤ dθ = 2 cot(θ/4)`. -/
theorem lem2012a : Lem2012a := by
  intro θ hθ1 hθ2 S hS a b hab
  have h0 : 0 < θ := by linarith [pi_pos]
  have hσ : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hκ : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hL : 0 ≤ (1 + cos (θ / 2)) / sin (θ / 2) := by positivity
  rw [dθ_eq h0 hθ2]
  rcases lt_or_ge b a with hba | hab'
  · linarith
  obtain ⟨y, hy⟩ := hS.2.2 (θ / 2) ⟨by linarith, by linarith⟩
  set A := ⟪y, u (al θ (θ / 2))⟫
  set B := ⟪y, u (be (θ / 2))⟫
  set I₁ := Icc ((A - 1 - cos (θ / 2)) / sin (θ / 2)) (A / sin (θ / 2))
  set I₂ := Icc (-B / sin (θ / 2)) ((cos (θ / 2) + 1 - B) / sin (θ / 2))
  have hsub : Icc a b ⊆ I₁ ∪ I₂ := by
    rw [← hab]
    rintro _ ⟨z, hzS, rfl⟩
    exact mem_arm_intervals hσ hκ (hy hzS) (hS.2.1 hzS)
  have hI₁ : volume I₁ = ENNReal.ofReal ((1 + cos (θ / 2)) / sin (θ / 2)) := by
    rw [Real.volume_Icc]; congr 1; field_simp; ring
  have hI₂ : volume I₂ = ENNReal.ofReal ((1 + cos (θ / 2)) / sin (θ / 2)) := by
    rw [Real.volume_Icc]; congr 1; field_simp; ring
  have hvol : ENNReal.ofReal (b - a) ≤
      ENNReal.ofReal (2 * ((1 + cos (θ / 2)) / sin (θ / 2))) := by
    calc ENNReal.ofReal (b - a) = volume (Icc a b) := (Real.volume_Icc).symm
      _ ≤ volume (I₁ ∪ I₂) := measure_mono hsub
      _ ≤ volume I₁ + volume I₂ := measure_union_le _ _
      _ = ENNReal.ofReal (2 * ((1 + cos (θ / 2)) / sin (θ / 2))) := by
        rw [hI₁, hI₂, ← ENNReal.ofReal_add hL hL]; ring_nf
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hvol

end AngledSofa.Obtuse.PatternI
