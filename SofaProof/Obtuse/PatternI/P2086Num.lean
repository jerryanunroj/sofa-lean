import Mathlib

/-!
# Section 20.8: the numerical facts of Lemma 20.8.4 and Proposition 20.8.6

All statements are about `h = |cos θ|` and `s = sin θ`, under `0 < h`, `0 < s`, `s² + h² = 1`
and `(1 + h)² < 3` (that is, `h < h₊ = √3 − 1`, from (15.27)). Put `H = 1/(2 − h)` and
`c̄ = h/s²`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set

/-- The numerical hypotheses of Section 20.8. -/
structure NumHyp (h s : ℝ) : Prop where
  h_pos : 0 < h
  s_pos : 0 < s
  sh : s ^ 2 + h ^ 2 = 1
  hp : (1 + h) ^ 2 < 3

namespace NumHyp

variable {h s : ℝ} (N : NumHyp h s)
include N

lemma h_lt : h < 0.7321 := by nlinarith [N.hp, N.h_pos]

lemma s_gt : 0.68 < s := by nlinarith [N.h_lt, N.sh, N.s_pos, N.h_pos]

lemma s_lt_one : s < 1 := by nlinarith [N.sh, N.h_pos, N.s_pos]

lemma two_sub_pos : 0 < 2 - h := by linarith [N.h_lt]

/-- `H(2 − h) = 1`. -/
lemma H_mul : 1 / (2 - h) * (2 - h) = 1 := by field_simp [N.two_sub_pos.ne']

lemma H_gt : 1 / 2 < 1 / (2 - h) := by
  rw [div_lt_div_iff₀ (by norm_num) N.two_sub_pos]; linarith [N.h_pos]

lemma H_lt : 1 / (2 - h) < 0.79 := by
  rw [div_lt_iff₀ N.two_sub_pos]; nlinarith [N.h_lt]

/-- `1 + hH = 2H`. -/
lemma one_add_hH : 1 + h * (1 / (2 - h)) = 2 * (1 / (2 - h)) := by
  field_simp [N.two_sub_pos.ne']; ring

/-- `c̄ < 2H`: the condition `h < h₊`. -/
lemma cb_lt : h / s ^ 2 < 2 * (1 / (2 - h)) := by
  have hs2 : 0 < s ^ 2 := pow_pos N.s_pos 2
  rw [div_lt_iff₀ hs2, show 2 * (1 / (2 - h)) * s ^ 2 = 2 * s ^ 2 / (2 - h) by ring,
    lt_div_iff₀ N.two_sub_pos]
  nlinarith [N.hp, N.sh]

/-- `1 − s ≤ h`. -/
lemma one_sub_s_le : 1 - s ≤ h := by nlinarith [N.sh, N.s_pos, N.h_pos, N.s_lt_one]

/-- `1 − s < hH`. -/
lemma one_sub_s_lt_hH : 1 - s < h * (1 / (2 - h)) := by
  have h1 := N.one_add_hH
  have hH := N.H_gt
  have hs := N.s_gt
  -- `hH = 2H − 1 > 0` and `1 − s < 1/3`; `2H − 1 ≥ h/2`
  have : h / 2 ≤ h * (1 / (2 - h)) := by nlinarith [N.h_pos]
  nlinarith [N.one_sub_s_le, N.sh, N.h_pos]

/-- The key identity of the entry estimate: `s²(c̄ − H)/(2H) = h − 1/2`. -/
lemma entry_identity : s ^ 2 * (h / s ^ 2 - 1 / (2 - h)) / (2 * (1 / (2 - h))) = h - 1 / 2 := by
  have hs2 : s ^ 2 ≠ 0 := (pow_pos N.s_pos 2).ne'
  have e : s ^ 2 * (h / s ^ 2 - 1 / (2 - h)) = h - s ^ 2 / (2 - h) := by
    rw [mul_sub, mul_div_cancel₀ _ hs2]; ring
  rw [e, show s ^ 2 = 1 - h ^ 2 by linarith [N.sh]]
  field_simp [N.two_sub_pos.ne']
  ring

/-- `h(1 − H) < s − 1/2`. -/
lemma h_one_sub_H : h * (1 - 1 / (2 - h)) < s - 1 / 2 := by
  have h2 := N.two_sub_pos
  have e : h * (1 - 1 / (2 - h)) = h * (1 - h) / (2 - h) := by field_simp; ring
  rw [e, div_lt_iff₀ h2]
  -- `h(1−h) = h s²/(1+h)` and `4hs ≤ 2 < (1+h)(2−h)`
  have hsq : 2 * h * s ≤ 1 := by nlinarith [sq_nonneg (h - s), N.sh]
  have hs := N.s_gt
  have hh := N.h_pos
  have hl := N.h_lt
  nlinarith [mul_pos hh N.s_pos, sq_nonneg (h - s), N.sh]

/-- **The entry estimate** (proof of Lemma 20.8.4): with `Y = c̄ − H`, `a = 1 − s`, if
`aH ≤ Y ≤ H` then `a²H/2 + Y²/(2H) ≤ hHY`. -/
lemma entry_quad {Y : ℝ} (hY : Y = h / s ^ 2 - 1 / (2 - h))
    (h1 : (1 - s) * (1 / (2 - h)) ≤ Y) (h2 : Y ≤ 1 / (2 - h)) :
    (1 - s) ^ 2 * (1 / (2 - h)) / 2 + Y ^ 2 / (2 * (1 / (2 - h))) ≤
      h * (1 / (2 - h)) * Y := by
  set H := 1 / (2 - h) with hHd
  have hH : 0 < H := by have := N.H_gt; linarith
  have hY0 : 0 ≤ Y := le_trans (by have := N.s_lt_one; positivity) h1
  -- step 1: `a²H/2 + Y²/(2H) ≤ aY + s²Y²/(2H)`
  have hstep : (Y - (1 - s) * H) ^ 2 ≤ s ^ 2 * Y ^ 2 := by
    have : Y - (1 - s) * H ≤ s * Y := by nlinarith [N.s_lt_one]
    have h0 : 0 ≤ Y - (1 - s) * H := by linarith
    nlinarith
  have hA : (1 - s) ^ 2 * H / 2 + Y ^ 2 / (2 * H) ≤ (1 - s) * Y + s ^ 2 * Y ^ 2 / (2 * H) := by
    rw [div_add_div _ _ (by norm_num) (by positivity), div_le_iff₀ (by positivity)]
    have : (1 - s) * Y + s ^ 2 * Y ^ 2 / (2 * H) = ((1 - s) * Y * (2 * H) + s ^ 2 * Y ^ 2) /
      (2 * H) := by field_simp
    rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [hstep, hH]
  -- step 2: `s²Y/(2H) = h − 1/2`
  have hB : s ^ 2 * Y ^ 2 / (2 * H) = (h - 1 / 2) * Y := by
    have := N.entry_identity
    rw [← hHd, ← hY] at this
    rw [← this]; ring
  -- step 3: `a + h − 1/2 < hH`
  have hC : (1 - s) + (h - 1 / 2) ≤ h * H := by
    have := N.h_one_sub_H; rw [← hHd] at this; nlinarith
  calc _ ≤ (1 - s) * Y + s ^ 2 * Y ^ 2 / (2 * H) := hA
    _ = ((1 - s) + (h - 1 / 2)) * Y := by rw [hB]; ring
    _ ≤ h * H * Y := mul_le_mul_of_nonneg_right hC hY0

/-- `c̄ − H < H`. -/
lemma Y_lt_H : h / s ^ 2 - 1 / (2 - h) < 1 / (2 - h) := by linarith [N.cb_lt]

/-- `cos (sH/2) > H`. -/
lemma cos_gt_H : 1 / (2 - h) < cos (s * (1 / (2 - h)) / 2) := by
  set H := 1 / (2 - h) with hHd
  have hH := N.H_gt
  have hHl := N.H_lt
  have hs := N.s_gt
  have hs1 := N.s_lt_one
  have hx0 : 0 ≤ s * H / 2 := by positivity
  have hx1 : s * H / 2 < 1 / 2 := by nlinarith
  have hsin : sin (s * H / 2) ≤ s * H / 2 := sin_le hx0
  have hsin0 : 0 ≤ sin (s * H / 2) := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [pi_gt_three])
  have hcos0 : 0 < cos (s * H / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],
    by linarith [pi_gt_three]⟩
  have hsq := sin_sq_add_cos_sq (s * H / 2)
  -- `sin² ≤ s²H²/4 < 1 − H²`
  have h1 : (s * H / 2) ^ 2 < 1 - H ^ 2 := by
    have e : 1 - H = (1 - h) * H := by rw [hHd]; field_simp [N.two_sub_pos.ne']; ring
    have e2 : s ^ 2 = (1 - h) * (1 + h) := by nlinarith [N.sh]
    have hh := N.h_lt
    have hh0 := N.h_pos
    have hp : 0 < (1 - h) * H := by have : 0 < 1 - h := by linarith
                                    positivity
    have k1 : (s * H / 2) ^ 2 = (1 - h) * H * ((1 + h) * H / 4) := by
      rw [div_pow, mul_pow, e2]; ring
    have k2 : 1 - H ^ 2 = (1 - h) * H * (1 + H) := by
      rw [← e]; ring
    rw [k1, k2]
    exact mul_lt_mul_of_pos_left (by nlinarith) hp
  nlinarith [sq_nonneg (sin (s * H / 2)), mul_self_le_mul_self hsin0 hsin]

/-- **(20.18)**, the height line: for `0 ≤ t ≤ sH`, `2 tan(t/2)/s ≤ t/(sH)`. -/
lemma height_line {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ s * (1 / (2 - h))) :
    2 * tan (t / 2) / s ≤ t / (s * (1 / (2 - h))) := by
  set H := 1 / (2 - h) with hHd
  have hH := N.H_gt
  have hHl := N.H_lt
  have hs1 := N.s_lt_one
  have hsp := N.s_pos
  have hcH := N.cos_gt_H
  rw [← hHd] at hcH
  have hx0 : 0 ≤ t / 2 := by linarith
  have hx1 : t / 2 ≤ s * H / 2 := by linarith
  have hsHp : s * H / 2 < 1 / 2 := by nlinarith
  have hcos : cos (s * H / 2) ≤ cos (t / 2) := cos_le_cos_of_nonneg_of_le_pi hx0
    (by linarith [pi_gt_three]) hx1
  have hcpos : 0 < cos (t / 2) := by linarith
  have htan : tan (t / 2) ≤ (t / 2) / H := by
    rw [tan_eq_sin_div_cos, div_le_div_iff₀ hcpos (by linarith)]
    have := sin_le hx0
    have hs0 : 0 ≤ sin (t / 2) := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [pi_gt_three])
    nlinarith
  rw [div_le_div_iff₀ hsp (by positivity)]
  have : 2 * tan (t / 2) * H ≤ t := by
    have := mul_le_mul_of_nonneg_right htan (by linarith : (0:ℝ) ≤ H)
    rw [div_mul_cancel₀ _ (by linarith)] at this; linarith
  nlinarith

end NumHyp

end AngledSofa.Obtuse.PatternI.P2086
