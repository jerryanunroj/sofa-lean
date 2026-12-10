import SofaProof.Obtuse.PatternI.P2086Num
import SofaProof.Obtuse.PatternI.P2086Height

/-!
# Section 20.8: the trigonometric facts of Lemma 20.8.4

With `s = sin θ`, `h = −cos θ`, `H = 1/(2 − h)`, `c̄ = h/s²` and `α = arctan (sH)`:

* `h_le_delta`: `h ≤ θ − π/2`;
* `sH_lt_half`, `scb_lt_half`: `sH < θ/2` and `s c̄ < θ/2` (so `sA < θ/2`);
* `sH_lt_two_alpha`: `sH < 2α`;
* `middle_short`: `θ/2 − 2α < sπ/8`, so the middle interval is too short for a quarter turn.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set

namespace NumHyp

variable {h s θ : ℝ} (N : NumHyp h s)
include N

omit N in
lemma h_le_delta (hθ : π / 2 < θ) (hh : h = -cos θ) : h ≤ θ - π / 2 := by
  rw [hh, ← sin_sub_pi_div_two]; exact sin_le (by linarith)

lemma sH_sq_le : (s * (1 / (2 - h))) ^ 2 ≤ 1 / 3 := by
  have h2 := N.two_sub_pos
  rw [mul_one_div, div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [N.sh, sq_nonneg (2 * h - 1)]

lemma sH_lt_06 : s * (1 / (2 - h)) < 0.6 := by
  have := N.sH_sq_le
  have h0 : 0 < s * (1 / (2 - h)) := by have := N.two_sub_pos; have := N.s_pos; positivity
  nlinarith

lemma sH_lt_half (hθ : π / 2 < θ) : s * (1 / (2 - h)) < θ / 2 := by
  have := N.sH_lt_06; have := pi_gt_three; linarith

lemma scb_lt_half (hθ : π / 2 < θ) (hh : h = -cos θ) : s * (h / s ^ 2) < θ / 2 := by
  have hd := h_le_delta hθ hh
  have hs := N.s_gt
  have e : s * (h / s ^ 2) = h / s := by
    have := N.s_pos; field_simp
  rw [e, div_lt_iff₀ N.s_pos]
  have hl := N.h_lt
  have hp := pi_gt_d2
  have hh0 := N.h_pos
  -- `h/s < 3h/2 < π/4 + h/2 ≤ θ/2`
  nlinarith

lemma sH_lt_two_alpha : s * (1 / (2 - h)) < 2 * arctan (s * (1 / (2 - h))) := by
  set H := 1 / (2 - h) with hHd
  have hH := N.H_gt
  have hsp := N.s_pos
  have hl := N.height_line (t := s * H) (by positivity) le_rfl
  rw [← hHd] at hl
  have hsH : 0 < s * H := by positivity
  rw [div_self hsH.ne', div_le_one hsp] at hl
  -- `tan (sH/2) ≤ s/2 < sH`
  have htan : tan (s * H / 2) < s * H := by nlinarith
  have hx : s * H / 2 < π / 2 := by have := N.sH_lt_06; linarith [pi_gt_three]
  have := arctan_lt_arctan_iff.2 htan
  rw [arctan_tan (by linarith [pi_pos]) hx] at this
  linarith

/-- `tan (θ/2) = (1 + h)/s`, i.e. `θ/2 = arctan ((1 + h)/s)`. -/
lemma half_eq_arctan (hθ : π / 2 < θ) (hθπ : θ < π) (hh : h = -cos θ) (hs : s = sin θ) :
    θ / 2 = arctan ((1 + h) / s) := by
  have hc : cos (θ / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
  have := sin_mul_tan_half θ hc
  have e : tan (θ / 2) = (1 + h) / s := by
    rw [hh, hs, eq_div_iff (by rw [← hs]; exact N.s_pos.ne')]; linarith
  rw [← e, arctan_tan (by linarith [pi_pos]) (by linarith)]

/-- The middle interval of Lemma 20.8.4 is too short for a quarter turn:
`θ/2 − 2α < sπ/8`. -/
lemma middle_short (hθ : π / 2 < θ) (hθπ : θ < π) (hh : h = -cos θ) (hs : s = sin θ) :
    θ / 2 - 2 * arctan (s * (1 / (2 - h))) < s * π / 8 := by
  have h2 := N.two_sub_pos
  have hsp := N.s_pos
  have hl := N.h_lt
  have hh0 := N.h_pos
  set D := 3 - 4 * h + 2 * h ^ 2 with hD
  have hDp : 0 < D := by nlinarith
  have h1h : 0 < 1 - h := by linarith
  have hsH1 : s * (1 / (2 - h)) < 1 := by have := N.sH_lt_06; linarith
  have hsH0 : 0 < s * (1 / (2 - h)) := by positivity
  rw [N.half_eq_arctan hθ hθπ hh hs, two_mul_arctan (by linarith) hsH1]
  set T1 := (1 + h) / s with hT1
  set T2 := 2 * (s * (1 / (2 - h))) / (1 - (s * (1 / (2 - h))) ^ 2) with hT2
  have eT1 : T1 = s / (1 - h) := by
    rw [hT1, div_eq_div_iff hsp.ne' h1h.ne']; nlinarith [N.sh]
  have eT2 : T2 = 2 * s * (2 - h) / D := by
    rw [hT2, div_eq_div_iff (by nlinarith) hDp.ne']
    field_simp
    nlinarith [N.sh]
  have hT1p : 0 < T1 := by rw [eT1]; positivity
  have hT2p : 0 < T2 := by rw [eT2]; positivity
  rw [sub_eq_add_neg, ← arctan_neg, arctan_add (by nlinarith)]
  have eQ : (T1 + -T2) / (1 - T1 * -T2) = s * (2 * h - 1) / ((1 - h) * (7 - 2 * h)) := by
    rw [eT1, eT2, div_eq_div_iff (by
      have : 0 < s / (1 - h) * (2 * s * (2 - h) / D) := by positivity
      nlinarith) (by nlinarith)]
    field_simp
    nlinarith [N.sh]
  rw [eQ]
  have hpi := pi_gt_d2
  rcases le_or_gt (2 * h - 1) 0 with hneg | hpos
  · have : s * (2 * h - 1) / ((1 - h) * (7 - 2 * h)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hsp.le hneg)
        (by nlinarith)
    have := arctan_le_arctan_iff.2 this
    rw [arctan_zero] at this
    nlinarith
  · set Q := s * (2 * h - 1) / ((1 - h) * (7 - 2 * h)) with hQ
    have hQ0 : 0 ≤ Q := div_nonneg (mul_nonneg hsp.le hpos.le) (by nlinarith)
    have hle : arctan Q ≤ Q := by
      have h1 := le_tan (arctan_nonneg.2 hQ0) (arctan_lt_pi_div_two Q)
      rwa [tan_arctan] at h1
    have : Q < s * π / 8 := by
      rw [hQ, div_lt_iff₀ (by nlinarith)]
      -- `2h − 1 < s²` and `(1 + h)/(7 − 2h) < π/8`
      have k1 : 2 * h - 1 < (1 - h) * (1 + h) := by nlinarith [N.hp]
      have k2 : s * (2 * h - 1) < s * ((1 - h) * (1 + h)) := mul_lt_mul_of_pos_left k1 hsp
      have k3 : (1 + h) < π / 8 * (7 - 2 * h) := by nlinarith
      nlinarith [mul_pos hsp h1h]
    linarith

end NumHyp

end AngledSofa.Obtuse.PatternI.P2086
