import SofaProof.Theta3.Gap
import SofaProof.ThreePhase.G3Mono

/-!
# The bound `T(θc) > 5/3`

The bound `5/3 < T(θc)` is used in the proof of Lemma 19.7.5 (the region outside `Ω`).
We prove it by comparing at `β = arccos (-3/4)`, which lies in the three-phase range with
`θc < β` (`Theta3.θc_lt_β'`):

* `Pm_β_05_pos`: the matching residual is positive at `t = 0.5`, by the bound
  `S₁(h) ≤ h C₀(h)` (`κ₃²(β) = 5/7 ≥ 0`). Hence `t₁(β) > 0.5` (`t₁_β_gt`).
* `G3_β_gt`: `G₃(β) > 5/3`. By `Theta3.G3_β_eq`,
  `G₃(β) = 3β/2 − 5t₁/2 + √7/2 + (17 − 32 cos t₁)/(12 sin t₁)`. The numerator `Fβ'` of
  `G₃(β) − 5/3` increases on `[0, 0.54]` and is positive at `0.5`
  (numerically `G₃(β) = 1.8597…`).
* `five_thirds_lt_Tarea_θc`: since `G₃` is strictly decreasing on the three-phase range
  (Theorem 13.6.1(e), `ThreePhaseMatch.g3StrictAnti`) and `G₃(θc) = T(θc)`,
  `T(θc) = G₃(θc) > G₃(β) > 5/3`.
-/

noncomputable section

namespace AngledSofa

open Real Set

namespace Obtuse.PatternI

open ThreePhaseMatch Theta3

lemma sin_05_le : sin 0.5 ≤ (0.47949 : ℝ) := by
  have h := sin_upper (x := (0.5 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h ⊢; linarith

lemma sin_05_ge : (0.47885 : ℝ) ≤ sin 0.5 := by
  have h := sin_lower (x := (0.5 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h ⊢; linarith

lemma cos_05_ge : (0.87757 : ℝ) ≤ cos 0.5 := by
  rw [cos_eq_sin_half]
  have h := sin_upper (x := (0.5 : ℝ) / 2) (by norm_num) (by norm_num)
  have h0 : 0 ≤ sin ((0.5 : ℝ) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])
  norm_num at h h0 ⊢
  nlinarith

lemma cos_05_le : cos 0.5 ≤ (0.87826 : ℝ) := by
  have h := cos_bound (x := (0.5 : ℝ)) (by norm_num [abs_of_pos])
  norm_num [abs_of_pos] at h
  linarith [(abs_le.1 h).2]

/-- The matching residual at `β` is positive at `t = 0.5`. -/
lemma Pm_β_05_pos : 0 < Pm β 0.5 := by
  obtain ⟨hθ1, hθ2⟩ := β_obtuse
  have hb1 := β_le
  have hb2 := β_ge
  have hpi := pi_lt_d4
  set h := β / 2 - 0.5 with hh
  have hh0 : 0.7 ≤ h := by rw [hh]; linarith
  have hh1 : h ≤ 0.7109 := by rw [hh]; linarith
  have hK : (0 : ℝ) ≤ kappa3Sq β := by rw [kappa3Sq_β]; norm_num
  have hC : 0 < C₀ β h := C₀_pos_of_nonneg hK
  have hS := S₁_le_mul_C₀ hK (h := h) (by linarith)
  obtain ⟨r1, r2⟩ := sqrt7_bounds
  have c1 := cos_05_ge
  have c2 := cos_05_le
  have s1 := sin_05_ge
  have s2 := sin_05_le
  unfold Pm Dm
  rw [bb_β, dd_β, sin_β, ← hh]
  set a := 5 / 4 * cos 0.5 - 1 / 2 - sqrt 7 / 4 * sin 0.5 with ha
  have hsv1 : 0.3167 ≤ sqrt 7 / 4 * sin 0.5 := by nlinarith
  have hsv2 : sqrt 7 / 4 * sin 0.5 ≤ 0.31716 := by nlinarith
  have ha1 : 0.27979 ≤ a := by rw [ha]; linarith
  have ha2 : a ≤ 0.2812 := by rw [ha]; linarith
  have hq0 : 0 ≤ sqrt 7 / 4 * sin 0.5 - a / 4 := by linarith
  have hq1 : sqrt 7 / 4 * sin 0.5 - a / 4 ≤ 0.24722 := by linarith
  -- `Pm = a s C₀ − (s sin t − a/4) S₁ ≥ C₀ (a s − (s sin t − a/4) h)`
  have k1 : (sqrt 7 / 4 * sin 0.5 - a / 4) * S₁ β h ≤
      (sqrt 7 / 4 * sin 0.5 - a / 4) * (h * C₀ β h) := mul_le_mul_of_nonneg_left hS hq0
  have k2 : (sqrt 7 / 4 * sin 0.5 - a / 4) * h ≤ 0.24722 * 0.7109 :=
    mul_le_mul hq1 hh1 (by linarith) (by norm_num)
  have k3 : 0.27979 * 0.66142 ≤ a * (sqrt 7 / 4) :=
    mul_le_mul ha1 (by linarith) (by norm_num) (by linarith)
  have k4 : 0 < (a * (sqrt 7 / 4) - (sqrt 7 / 4 * sin 0.5 - a / 4) * h) * C₀ β h :=
    mul_pos (by nlinarith) hC
  nlinarith

/-- The matching root at `β` exceeds `0.5`. -/
lemma t₁_β_gt : 0.5 < threePhaseAngle β := by
  obtain ⟨hθ1, hθ2⟩ := β_obtuse
  have hspec := threePhaseAngle_spec hθ1 hθ2
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 hspec
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := Pm_neg_of_root_lt hθ1 hθ2 hspec (by linarith [β_ge]) hlt
    linarith [Pm_β_05_pos]
  · rw [heq] at hz; linarith [Pm_β_05_pos]

/-- The numerator of `G₃(β) − 5/3` as a function of the switching angle. -/
def Fβ' (t : ℝ) : ℝ :=
  17 - 32 * cos t + 12 * sin t * (3 * β / 2 + sqrt 7 / 2 - 5 / 3 - 5 * t / 2)

lemma hasDerivAt_Fβ' (t : ℝ) : HasDerivAt Fβ'
    (2 * sin t + 12 * cos t * (3 * β / 2 + sqrt 7 / 2 - 5 / 3 - 5 * t / 2)) t := by
  have h1 := ((hasDerivAt_cos t).const_mul 32).const_sub 17
  have h2 := ((hasDerivAt_sin t).const_mul 12).mul
    (((hasDerivAt_id' t).const_mul (5 / 2)).const_sub (3 * β / 2 + sqrt 7 / 2 - 5 / 3))
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    |>.congr_deriv ?_
  · simp only [Fβ', Pi.add_apply, Pi.mul_apply]; ring
  · ring

lemma Fβ'_monotoneOn : MonotoneOn Fβ' (Icc 0 0.54) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x _ => (hasDerivAt_Fβ' x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_Fβ' x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Fβ' x).deriv]
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_gt_three])
    have hc := cos_nonneg_of_mem_Icc (x := x)
      ⟨by linarith [hx.1, pi_gt_three], by linarith [hx.2, pi_gt_three]⟩
    have := β_ge
    have := sqrt7_bounds.1
    have hQ : 0 ≤ 3 * β / 2 + sqrt 7 / 2 - 5 / 3 - 5 * x / 2 := by linarith [hx.2]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hc) hQ
    linarith

lemma Fβ'_05_pos : 0 < Fβ' 0.5 := by
  unfold Fβ'
  have := β_ge
  have r1 := sqrt7_bounds.1
  have c2 := cos_05_le
  have s1 := sin_05_ge
  have hQ : 2.006 ≤ 3 * β / 2 + sqrt 7 / 2 - 5 / 3 - 5 * 0.5 / 2 := by linarith
  have : 0.47885 * 2.006 ≤ sin 0.5 * (3 * β / 2 + sqrt 7 / 2 - 5 / 3 - 5 * 0.5 / 2) :=
    mul_le_mul s1 hQ (by norm_num) (by linarith [sin_05_le])
  nlinarith

/-- `G₃(β) > 5/3`. -/
theorem G3_β_gt : 5 / 3 < G3 β := by
  obtain ⟨hθ1, hθ2⟩ := β_obtuse
  have ht := t₁_β_lt
  have ht' := t₁_β_gt
  have hF := Fβ'_05_pos.trans_le
    (Fβ'_monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, ht.le⟩ ht'.le)
  have hst : 0 < sin (threePhaseAngle β) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
  rw [G3_β_eq]
  unfold Fβ' at hF
  have : 5 / 3 - (3 * β / 2 - 5 * threePhaseAngle β / 2 + sqrt 7 / 2) <
      (17 - 32 * cos (threePhaseAngle β)) / (12 * sin (threePhaseAngle β)) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- **`T(θc) > 5/3`** (used in Lemma 19.7.5). From `G₃(θc) = T(θc)`, `θc < β`, the strict
decrease of `G₃` on the three-phase range (Theorem 13.6.1(e)) and `G₃(β) > 5/3`. -/
theorem five_thirds_lt_Tarea_θc : 5 / 3 < Tarea θc := by
  have hG := g3StrictAnti
  have hlt := θc_lt_β' hG
  have h := hG (θc_mem hG) β_mem hlt
  rw [← G3_θc hG]
  exact G3_β_gt.trans h

end Obtuse.PatternI

end AngledSofa
