import SofaProof.Theta3.Basic

/-!
# The sign of `λs² − 1` at the two ends (Theorem 13.6.1(c))

* `m₃_pos`: `λs² − 1 > 0` for `arccos (-1/3) ≤ θ ≤ β = arccos (-3/4)`. The matched speed
  exceeds `3/2` there (`Uspeed_gt`): at the trial speed `u = 3/2` the span
  `h = θ/2 − t` is at least `1/2` (it is checked at `β` and transported to smaller angles
  because `θ ↦ F_{3/2}(θ, θ/2 − 1/2)` increases), and the meeting function satisfies
  `S₁/C₀ ≥ 3h/(3 + κ₃²h²) > s/(2 − d)`, so the arms have not met at the midpoint. Then
  `(λs²)² = U²s⁴ + (c² − c)s² > (9/4)s⁴ + (c² − c)s² ≥ 1`.
  The paper's route (Lemmas 15.2.2 and 15.2.3, and the value at `θ₊ = arccos (1 − √3)`) uses
  the trial speed `√3`; the weaker speed `3/2` suffices up to `β > θ₊`.
* `m₃_neg_right`: `λs² − 1 < 0` at the right end `arccos (-4/5)` of `I₃`. At the trial speed
  `u = 19/10` the span is below `0.7158` and `S₁ ≤ h C₀` (`κ₃² > 0`), so the arms meet before
  the midpoint and `U < 19/10`; then `(λs²)² < (19/10)²(3/5)⁴ + (36/25)(9/25) < 1`. This
  replaces the bound `U < U_* = 2√(1 − d²)` of (15.21).
-/

noncomputable section

namespace AngledSofa

open Real Set

namespace Theta3

open ThreePhaseMatch

/-! ## Elementary numerical facts -/

lemma cos_half_ge : (0.875 : ℝ) ≤ cos (1 / 2) := by
  have := one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ)); norm_num at this ⊢; linarith

lemma sin_half_le : sin (1 / 2) ≤ (0.4795 : ℝ) := by
  have h := sin_bound (x := (1 / 2 : ℝ)) (by norm_num [abs_of_pos])
  rw [abs_le] at h
  norm_num [abs_of_pos] at h ⊢
  linarith [h.2]

lemma cos_054_ge : (0.8542 : ℝ) ≤ cos 0.54 := by
  have := one_sub_sq_div_two_le_cos (x := (0.54 : ℝ)); norm_num at this ⊢; linarith

lemma sin_054_le : sin 0.54 ≤ (0.51422 : ℝ) := by
  have h := sin_bound (x := (0.54 : ℝ)) (by norm_num [abs_of_pos])
  rw [abs_le] at h
  norm_num [abs_of_pos] at h ⊢
  linarith [h.2]

lemma arccos_four_fifths_ge : (0.63 : ℝ) ≤ arccos (4 / 5) := by
  have h1 : (4 / 5 : ℝ) ≤ cos 0.63 := by
    have := one_sub_sq_div_two_le_cos (x := (0.63 : ℝ)); norm_num at this ⊢; linarith
  have h2 := arccos_le_arccos (show cos 0.63 ≤ cos 0.63 from le_rfl)
  calc (0.63 : ℝ) = arccos (cos 0.63) := (arccos_cos (by norm_num) (by linarith [pi_gt_three])).symm
    _ ≤ arccos (4 / 5) := arccos_le_arccos h1

/-- `β = arccos (-3/4)`, the right end of the interval where we prove `λs² > 1`. -/
def β : ℝ := arccos (-(3 / 4))

lemma cos_β : cos β = -(3 / 4) := cos_arccos (by norm_num) (by norm_num)

lemma sin_β : sin β = sqrt 7 / 4 := by
  rw [β, sin_arccos, show (1 : ℝ) - (-(3 / 4)) ^ 2 = (sqrt 7 / 4) ^ 2 by
    rw [div_pow, sq_sqrt (by norm_num)]; norm_num]
  exact sqrt_sq (by positivity)

lemma β_lt_pi : β < π := arccos_lt_pi.2 (by norm_num)

lemma pi_div_two_lt_β : π / 2 < β := by
  rw [β]; by_contra h
  have := arccos_le_pi_div_two.1 (not_lt.1 h); linarith

lemma cos_half_β : cos (β / 2) = sqrt 2 / 4 := by
  rw [cos_half (by linarith [pi_div_two_lt_β, pi_pos]) β_lt_pi.le, cos_β,
    show (1 + -(3 / 4) : ℝ) / 2 = (sqrt 2 / 4) ^ 2 by
      rw [div_pow, sq_sqrt (by norm_num)]; norm_num]
  exact sqrt_sq (by positivity)

lemma sin_half_β : sin (β / 2) = sqrt 2 * sqrt 7 / 4 := by
  rw [sin_half_eq_sqrt (by linarith [pi_div_two_lt_β, pi_pos]) (by linarith [β_lt_pi, pi_pos]),
    cos_β, show (1 - -(3 / 4) : ℝ) / 2 = (sqrt 2 * sqrt 7 / 4) ^ 2 by
      rw [div_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]; norm_num]
  exact sqrt_sq (by positivity)

/-- The trial switch at speed `3/2` and angle `β` lies before `β/2 − 1/2`. -/
lemma Fu_β_nonpos : Fu (3 / 2) β (β / 2 - 1 / 2) ≤ 0 := by
  have hC := cos_half_ge
  have hS := sin_half_le
  have hS0 : 0 ≤ sin (1 / 2 : ℝ) := sin_nonneg_of_nonneg_of_le_pi (by norm_num)
    (by linarith [pi_gt_three])
  have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h7 : sqrt 7 ^ 2 = 7 := sq_sqrt (by norm_num)
  have h2p : 0 < sqrt 2 := by positivity
  have h7p : 0 < sqrt 7 := by positivity
  have h2l : (1.414 : ℝ) < sqrt 2 := by nlinarith
  have h14 : sqrt 2 * sqrt 7 < 3.742 := by nlinarith [mul_pos h2p h7p]
  have e : Fu (3 / 2) β (β / 2 - 1 / 2) =
      -(11 / 32) * sqrt 2 * cos (1 / 2) + (13 / 32) * (sqrt 2 * sqrt 7) * sin (1 / 2) - 1 / 2 := by
    unfold Fu bb
    rw [cos_sub, sin_sub, cos_half_β, sin_half_β, cos_β, sin_β]
    linear_combination (-(3 / 32) * sqrt 2 * cos (1 / 2)) * h7
  rw [e]
  have hA : 1.414 * 0.875 ≤ sqrt 2 * cos (1 / 2) := by nlinarith
  have hB : sqrt 2 * sqrt 7 * sin (1 / 2) ≤ 3.742 * 0.4795 := by
    nlinarith [mul_pos h2p h7p]
  nlinarith

/-! ## `λs² > 1` on `[arccos (-1/3), β]` -/

/-- The chord lower bound `s ≥ 0.66 + 0.675 (c + 3/4)` on `-3/4 ≤ c ≤ -1/3`. -/
lemma chord_le_sin {c s : ℝ} (hc1 : -(3 / 4) ≤ c) (hc2 : c ≤ -(1 / 3)) (hs : 0 ≤ s)
    (hsc : s ^ 2 = 1 - c ^ 2) : 0.66 + 0.675 * (c + 0.75) ≤ s := by
  by_contra hlt
  push Not at hlt
  have h0 : 0 ≤ 0.66 + 0.675 * (c + 0.75) := by linarith
  have : s ^ 2 < (0.66 + 0.675 * (c + 0.75)) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hc2)]

lemma poly_pos {c h : ℝ} (hc1 : -(3 / 4) ≤ c) (hc2 : c ≤ -(1 / 3)) (hh0 : 1 / 2 ≤ h)
    (hh1 : h ≤ 1.6) :
    3 * (1 - c ^ 2) + (c ^ 2 - 1 / 4) * h ^ 2 <
      3 * (2 - (-c - 1 / 2)) * h * (0.66 + 0.675 * (c + 0.75)) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hc2),
    mul_nonneg (sub_nonneg.2 hh0) (sub_nonneg.2 hh1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hc2)) (sub_nonneg.2 hh0),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hh0) (sub_nonneg.2 hh1)) (sub_nonneg.2 hc1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hh0) (sub_nonneg.2 hh1)) (sub_nonneg.2 hc2),
    mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hh0), mul_nonneg (sub_nonneg.2 hc2) (sub_nonneg.2 hh0),
    mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hh1), mul_nonneg (sub_nonneg.2 hc2) (sub_nonneg.2 hh1)]

section Left

variable {θ : ℝ} (hθa : arccos (-(1 / 3)) ≤ θ) (hθb : θ ≤ β)
include hθa hθb

lemma left_obtuse : π / 2 < θ ∧ θ < π :=
  ⟨lt_of_lt_of_le arccos_third_bounds.1 hθa, lt_of_le_of_lt hθb β_lt_pi⟩

lemma left_cos : -(3 / 4) ≤ cos θ ∧ cos θ ≤ -(1 / 3) := by
  have h1 := left_obtuse hθa hθb
  constructor
  · rw [← cos_β]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) β_lt_pi.le hθb
  · rw [← cos_arccos_third]
    exact cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) h1.2.le hθa

end Left

lemma hasDerivAt_Fu_shift (θ : ℝ) :
    HasDerivAt (fun x => Fu (3 / 2) x (x / 2 - 1 / 2))
      (sin θ / 4 * cos (θ / 2 - 1 / 2) - (1 / 4 + cos θ) * sin (θ / 2 - 1 / 2)) θ := by
  have hl : HasDerivAt (fun x : ℝ => x / 2 - 1 / 2) (1 / 2) θ :=
    ((hasDerivAt_id θ).div_const 2).sub_const _
  have h1 : HasDerivAt (fun x => bb x) (sin θ) θ := by
    unfold bb; exact ((hasDerivAt_cos θ).const_sub (1 / 2)).congr_deriv (by ring)
  have h2 := h1.mul ((hasDerivAt_cos (θ / 2 - 1 / 2)).comp θ hl)
  have h3 := ((hasDerivAt_sin θ).const_mul (3 / 2)).mul ((hasDerivAt_sin (θ / 2 - 1 / 2)).comp θ hl)
  have := (h2.sub h3).sub_const (1 / 2)
  unfold Fu
  refine this.congr_deriv ?_
  unfold bb
  simp only [Function.comp]
  ring

/-- `θ ↦ F_{3/2}(θ, θ/2 − 1/2)` increases on `[arccos (-1/3), β]`. -/
lemma Fu_shift_monotoneOn :
    MonotoneOn (fun x => Fu (3 / 2) x (x / 2 - 1 / 2)) (Icc (arccos (-(1 / 3))) β) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x _ => (hasDerivAt_Fu_shift x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_Fu_shift x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨h1, h2⟩ := left_obtuse hx.1.le hx.2.le
    have hc := (left_cos hx.1.le hx.2.le).2
    rw [(hasDerivAt_Fu_shift x).deriv]
    have hs := sin_pos' h1 h2
    have hy0 : 0 < x / 2 - 1 / 2 := by linarith [pi_gt_three]
    have hy1 : x / 2 - 1 / 2 < π / 2 := by linarith
    have := sin_pos_of_pos_of_lt_pi hy0 (by linarith)
    have := cos_pos_of_mem_Ioo ⟨by linarith, hy1⟩
    have : 0 ≤ sin x / 4 * cos (x / 2 - 1 / 2) := by positivity
    have : 0 ≤ -(1 / 4 + cos x) * sin (x / 2 - 1 / 2) := by
      apply mul_nonneg (by linarith) (by positivity)
    linarith

/-- The matched speed exceeds `3/2` on `[arccos (-1/3), β]`. -/
theorem Fu_three_halves_pos {θ : ℝ} (hθa : arccos (-(1 / 3)) ≤ θ) (hθb : θ ≤ β) :
    0 < Fu (3 / 2) θ (threePhaseAngle θ) := by
  obtain ⟨h1, h2⟩ := left_obtuse hθa hθb
  obtain ⟨hc1, hc2⟩ := left_cos hθa hθb
  have hs := sin_pos' h1 h2
  have hb := bb_pos h1 h2
  obtain ⟨t, ht, hF⟩ := exists_Fu_root h1 h2 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  -- the span is at least `1/2`
  have hG : Fu (3 / 2) θ (θ / 2 - 1 / 2) ≤ 0 :=
    (Fu_shift_monotoneOn ⟨hθa, hθb⟩ ⟨hθa.trans hθb, le_rfl⟩ hθb).trans Fu_β_nonpos
  have hx0 : 0 ≤ θ / 2 - 1 / 2 := by linarith [pi_gt_three]
  have hth : t ≤ θ / 2 - 1 / 2 := by
    by_contra hlt
    push Not at hlt
    have := Fu_strictAntiOn (u := 3 / 2) hs hb (by norm_num) ⟨hx0, by linarith⟩
      ⟨ht.1.le, by linarith [ht.2]⟩ hlt
    linarith
  set h := θ / 2 - t with hh
  have hh0 : 1 / 2 ≤ h := by linarith
  have hhπ : h < π / 2 := by linarith [ht.1]
  refine Fu_root_pos h1 h2 (by norm_num) ht hF ?_
  rw [← hh]
  have hC := C₀_pos_of_lt h1 h2 (by linarith) hhπ
  have hP := S₁_ge_pade (h := h) h1 h2 (by linarith) (by linarith [pi_pos])
  have hK := kappa3Sq_mul θ hs.ne'
  have hsc := sin_sq_add_cos_sq θ
  have hK1 := neg_one_lt_kappa3Sq θ hs.ne'
  have hpi := pi_lt_d2
  have hden : 0 < 3 + kappa3Sq θ * h ^ 2 := by nlinarith
  -- the polynomial inequality `s (3 + κ₃² h²) < 3 (2 − d) h`
  have hpoly : sin θ * (3 + kappa3Sq θ * h ^ 2) < 3 * (2 - dd θ) * h := by
    have e : sin θ * (sin θ * (3 + kappa3Sq θ * h ^ 2)) =
        3 * sin θ ^ 2 + (cos θ ^ 2 - 1 / 4) * h ^ 2 := by linear_combination h ^ 2 * hK
    have key : 3 * sin θ ^ 2 + (cos θ ^ 2 - 1 / 4) * h ^ 2 < sin θ * (3 * (2 - dd θ) * h) := by
      unfold dd
      have hh1 : h ≤ 1.6 := by linarith
      have hL := chord_le_sin hc1 hc2 hs.le (by linarith)
      have hg := poly_pos hc1 hc2 hh0 hh1
      have : 3 * (2 - (-cos θ - 1 / 2)) * h * (0.66 + 0.675 * (cos θ + 0.75)) ≤
          3 * (2 - (-cos θ - 1 / 2)) * h * sin θ :=
        mul_le_mul_of_nonneg_left hL (by nlinarith)
      nlinarith
    rw [← e] at key
    exact lt_of_mul_lt_mul_left key hs.le
  unfold Dm
  have h2d : 0 < 2 - dd θ := by unfold dd; linarith
  -- `s C₀ < (2 − d) S₁`
  have : sin θ * C₀ θ h < (2 - dd θ) * S₁ θ h := by
    have h3 : sin θ * (3 + kappa3Sq θ * h ^ 2) * C₀ θ h < 3 * (2 - dd θ) * h * C₀ θ h :=
      mul_lt_mul_of_pos_right hpoly hC
    have h4 : 3 * (2 - dd θ) * h * C₀ θ h ≤ (2 - dd θ) * ((3 + kappa3Sq θ * h ^ 2) * S₁ θ h) := by
      have := mul_le_mul_of_nonneg_left hP h2d.le
      linarith
    have h5 : (3 + kappa3Sq θ * h ^ 2) * (sin θ * C₀ θ h) <
        (3 + kappa3Sq θ * h ^ 2) * ((2 - dd θ) * S₁ θ h) := by linarith
    exact lt_of_mul_lt_mul_left h5 hden.le
  linarith

/-- **Theorem 13.6.1(c)**, left part: `λs² − 1 > 0` on `[arccos (-1/3), arccos (-3/4)]`. -/
theorem m₃_pos {θ : ℝ} (hθa : arccos (-(1 / 3)) ≤ θ) (hθb : θ ≤ β) : 0 < m₃ θ := by
  obtain ⟨h1, h2⟩ := left_obtuse hθa hθb
  obtain ⟨hc1, hc2⟩ := left_cos hθa hθb
  refine m₃_pos_of h1 h2 (by norm_num) (Fu_three_halves_pos hθa hθb) ?_
  have hsc : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  rw [show sin θ ^ 4 = (sin θ ^ 2) ^ 2 by ring, hsc]
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hc2), sub_nonneg.2 hc1,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hc2)) (sub_nonneg.2 hc1)]

/-! ## `λs² < 1` at `arccos (-4/5)` -/

/-- The right end of `I₃`. -/
def θR : ℝ := arccos (-(4 / 5))

lemma cos_θR : cos θR = -(4 / 5) := cos_arccos (by norm_num) (by norm_num)

lemma sin_θR : sin θR = 3 / 5 := by
  rw [θR, sin_arccos, show (1 : ℝ) - (-(4 / 5)) ^ 2 = (3 / 5) ^ 2 by norm_num]
  exact sqrt_sq (by norm_num)

lemma θR_obtuse : π / 2 < θR ∧ θR < π := by
  refine ⟨?_, arccos_lt_pi.2 (by norm_num)⟩
  rw [θR]; by_contra h
  have := arccos_le_pi_div_two.1 (not_lt.1 h); linarith

lemma θR_le : θR ≤ π - 0.63 := by
  rw [θR, arccos_neg]; linarith [arccos_four_fifths_ge]

lemma kappa3Sq_θR : kappa3Sq θR = 39 / 36 := by
  unfold kappa3Sq; rw [cos_θR, sin_θR]; norm_num

/-- The matched speed is below `19/10` at `arccos (-4/5)`. -/
theorem Fu_θR_neg : Fu (19 / 10) θR (threePhaseAngle θR) < 0 := by
  obtain ⟨h1, h2⟩ := θR_obtuse
  have hs := sin_pos' h1 h2
  have hb := bb_pos h1 h2
  obtain ⟨t, ht, hF⟩ := exists_Fu_root h1 h2 (show (1 : ℝ) ≤ 19 / 10 by norm_num)
  have h054 : 0 < Fu (19 / 10) θR 0.54 := by
    unfold Fu bb
    rw [cos_θR, sin_θR]
    nlinarith [cos_054_ge, sin_054_le]
  have ht054 : 0.54 < t := by
    by_contra hle
    push Not at hle
    have := (Fu_strictAntiOn (u := 19 / 10) hs hb (by norm_num)).antitoneOn ⟨ht.1.le, by linarith [pi_gt_three]⟩
      ⟨by norm_num, by linarith [pi_gt_three]⟩ hle
    linarith
  have hpi := pi_lt_d4
  have hR := θR_le
  set h := θR / 2 - t with hh
  have hh0 : 0 ≤ h := by linarith [ht.2]
  have hh1 : h < 0.7158 := by linarith
  refine Fu_root_neg h1 h2 (by norm_num) ht hF ?_
  rw [← hh]
  have hK : 0 ≤ kappa3Sq θR := by rw [kappa3Sq_θR]; norm_num
  have hC := C₀_pos_of_nonneg (h := h) hK
  have hS := S₁_le_mul_C₀ hK hh0
  have hS0 := S₁_nonneg hs.ne' hh0 (by linarith [pi_gt_three])
  unfold Dm dd
  rw [sin_θR, cos_θR]
  nlinarith

/-- **Theorem 13.6.1(c)**, right end: `λs² − 1 < 0` at `arccos (-4/5)`. -/
theorem m₃_neg_right : m₃ θR < 0 := by
  obtain ⟨h1, h2⟩ := θR_obtuse
  refine m₃_neg_of h1 h2 Fu_θR_neg ?_
  rw [sin_θR, cos_θR]; norm_num

end Theta3

end AngledSofa
