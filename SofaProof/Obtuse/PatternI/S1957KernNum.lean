import SofaProof.Obtuse.PatternI.S1957KernCalc
import SofaProof.Obtuse.PatternI.S1957Arms
import SofaProof.Obtuse.PatternI.Ch20ThetaPlus

/-!
# Lemma 19.5.8: the constants at the reference angle

The proof of **Lemma 19.5.8** compares all intervals with a quarter turn at an upper bound for
the angle. The paper uses `θ₊`. We use `θp = arccos(−460/629)`, with `θc < θp ≤ θ₊`
(`θc_lt_θp`), whose cosine `−460/629` and sine `429/629` are rational. Write
`λ_p = 460/429`, `P = λ_p π/2 = 230π/429`, `R = 1/5` (the paper's `R` is smaller; any `R` with
`e^{−P} ≤ R` works) and `D = 11/20` (a lower bound for the comparison arm `Z` at a quarter
turn, slightly below the paper's `D`).

* `lam_lt`: `λ < λ_p` for `π/2 < θ ≤ θc`.
* `exp_negP_le`, `exp_negP_le_R`, `chord_R`: `e^{−P} ≤ 0.19105 ≤ R` and
  `e^{−P(1−R)} ≤ sin(πR/2)`.
* `zarm_quarter_ge`: `Z(π/2) ≥ D` for `π/2 < θ ≤ θc` ("its chord … gives a uniform lower
  bound for the arm"; here through the monotonicity of `Z(π/2)` in `θ`).
* `final_num`: `(2 − D)(2/π + R²/2) < 2 I(P)` with `I(P) = (1 − e^{−P})/P`, which is the
  final comparison of the proof of Lemma 19.5.8.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.S1957

open Real Set
open AngledSofa.Obtuse.PatternI.P2086 (Zarm)

/-- `P = λ_p π/2` with `λ_p = 460/429`. -/
def Pref : ℝ := 230 / 429 * π

lemma Pref_bounds : 1.6843 ≤ Pref ∧ Pref ≤ 1.68431 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  unfold Pref
  constructor <;> nlinarith

lemma exp_negP_le : exp (-Pref) ≤ 0.19105 := by
  have hP := Pref_bounds.1
  have h1 : exp 1.6843 ≤ exp Pref := exp_le_exp.2 hP
  have h2 := exp_ge_quartic (show (0 : ℝ) ≤ 1.6843 by norm_num)
  have h3 : (5.2344 : ℝ) ≤ exp Pref := by nlinarith
  rw [exp_neg]
  rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
  linarith

lemma exp_negP_le_R : exp (-Pref) ≤ 1 / 5 := by linarith [exp_negP_le]

lemma sin_pi_tenth_ge : (0.3089 : ℝ) ≤ sin (π / 2 * (1 / 5)) := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have hx : 0 < π / 2 * (1 / 5) := by positivity
  have := sin_gt_sub_cube hx
  have hx1 : (0.3141592 : ℝ) ≤ π / 2 * (1 / 5) := by nlinarith
  have hx2 : π / 2 * (1 / 5) ≤ 0.3141593 := by nlinarith
  nlinarith [mul_pos hx hx, mul_pos (mul_pos hx hx) hx]

lemma chord_R : exp (-(Pref * (1 - 1 / 5))) ≤ sin (π / 2 * (1 / 5)) := by
  have hP := Pref_bounds.1
  have h1 : exp 1.3474 ≤ exp (Pref * (1 - 1 / 5)) := exp_le_exp.2 (by nlinarith)
  have h2 := exp_ge_quartic (show (0 : ℝ) ≤ 1.3474 by norm_num)
  have h3 : (3.8 : ℝ) ≤ exp (Pref * (1 - 1 / 5)) := by nlinarith
  have h4 : exp (-(Pref * (1 - 1 / 5))) ≤ 0.2632 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  linarith [sin_pi_tenth_ge]

/-- The final numerical comparison of Lemma 19.5.8:
`(2 − D)(2/π + R²/2) < 2(1 − e^{−P})/P` with `D = 11/20`, `R = 1/5`. -/
lemma final_num :
    (2 - 11 / 20) * (2 / π + (1 / 5) ^ 2 / 2) < 2 * ((1 - exp (-Pref)) / Pref) := by
  have h1 := pi_gt_d6
  have hP := Pref_bounds
  have hE := exp_negP_le
  have hPpos : 0 < Pref := by linarith [hP.1]
  have hpi : 2 / π ≤ 2 / 3.141592 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1.le
  have hI : (1 - 0.19105) / 1.68431 ≤ (1 - exp (-Pref)) / Pref :=
    div_le_div₀ (by linarith) (by linarith) hPpos hP.2
  have : (2 - 11 / 20) * (2 / 3.141592 + (1 / 5 : ℝ) ^ 2 / 2) < 2 * ((1 - 0.19105) / 1.68431) := by
    norm_num
  nlinarith

/-! ## The angle -/

lemma cos_le_of_le_θp {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ ≤ θp) : -(460 / 629) ≤ cos θ := by
  rw [← cos_θp]
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) θp_lt_pi.le h2

lemma sin_ge_of_le_θp {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ ≤ θp) : 429 / 629 ≤ sin θ := by
  have hc := cos_le_of_le_θp h1 h2
  have hc0 : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith [θp_lt_pi, pi_pos])
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [θp_lt_pi])
  have := sin_sq_add_cos_sq θ
  nlinarith

/-- `λ = |c|/s ≤ λ_p = 460/429` up to `θp`. -/
lemma lam_le {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ ≤ θp) : -cos θ / sin θ ≤ 460 / 429 := by
  have hc := cos_le_of_le_θp h1 h2
  have hs := sin_ge_of_le_θp h1 h2
  have hs0 : 0 < sin θ := by linarith
  rw [div_le_iff₀ hs0]
  nlinarith

/-- `Z(π/2)` as a function of the angle. -/
def zq (θ : ℝ) : ℝ := Zarm (sin θ) (-cos θ) (π / 2)

/-- The cubic inequality behind the monotonicity of `Z(π/2)`: `1 + aL + aL³ ≤ e^{aL}` for
`a = π/2` and `0 ≤ L ≤ 460/429`. -/
lemma cubic_exp {L : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ 460 / 429) :
    1 + π / 2 * L + π / 2 * L ^ 3 ≤ exp (π / 2 * L) := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  set a := π / 2 with ha
  have ha1 : 1.5707 ≤ a := by rw [ha]; linarith
  have ha2 : a ≤ 1.5708 := by rw [ha]; linarith
  have hx : 0 ≤ a * L := by positivity
  have he := exp_ge_quartic hx
  have key : a * L ^ 3 ≤ (a * L) ^ 2 / 2 + (a * L) ^ 3 / 6 := by
    have : L ≤ a / 2 + a ^ 2 * L / 6 := by nlinarith
    have hL2 : 0 ≤ a * L ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hL2]
  nlinarith [pow_nonneg hx 4]

/-- `Z(π/2)` decreases in `θ` on `(π/2, θp]`. -/
lemma zq_anti : AntitoneOn zq (Ioc (π / 2) θp) := by
  refine anti_of_hasDeriv (convex_Ioc _ _) (f' := fun θ =>
      ((-(exp (-(-cos θ / sin θ) * (π / 2)) * (-(1 / sin θ ^ 2) * (π / 2)))) * (2 * -cos θ) -
        (1 - exp (-(-cos θ / sin θ) * (π / 2))) * (2 * sin θ)) / (2 * -cos θ) ^ 2)
    (fun θ hθ => ?_) (fun θ hθ => ?_)
  · have hs : sin θ ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) (hθ.2.trans_lt θp_lt_pi)).ne'
    have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [θp_lt_pi, hθ.2, pi_pos])
    have hL : HasDerivAt (fun θ => -cos θ / sin θ) (1 / sin θ ^ 2) θ := by
      refine ((hasDerivAt_cos θ).fun_neg.div (hasDerivAt_sin θ) hs).congr_deriv ?_
      rw [div_left_inj' (pow_ne_zero 2 hs)]
      linear_combination sin_sq_add_cos_sq θ
    have hE := ((hL.fun_neg.mul_const (π / 2)).exp)
    have hN := hE.const_sub 1
    have hD : HasDerivAt (fun θ => 2 * -cos θ) (2 * sin θ) θ := by
      simpa using ((hasDerivAt_cos θ).fun_neg.const_mul 2)
    exact hN.div hD (by linarith)
  · rw [interior_Ioc] at hθ
    have hs0 : 0 < sin θ :=
      sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) (hθ.2.trans θp_lt_pi)
    have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [θp_lt_pi, hθ.2, pi_pos])
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    set L := -cos θ / sin θ with hLdef
    set s := sin θ with hsdef
    have hL0 : 0 ≤ L := div_nonneg (by linarith) hs0.le
    have hLp := lam_le hθ.1 hθ.2.le
    have hcL : cos θ = -(L * s) := by rw [hLdef]; field_simp
    have hsL : s ^ 2 * (1 + L ^ 2) = 1 := by
      have := sin_sq_add_cos_sq θ
      rw [← hsdef, hcL] at this
      linarith
    set e := exp (-L * (π / 2)) with he
    have hkey : e * (1 + π / 2 * L + π / 2 * L ^ 3) ≤ 1 := by
      have h1 := cubic_exp hL0 hLp
      have h2 : e * exp (π / 2 * L) = 1 := by rw [he, ← exp_add]; ring_nf; simp
      have he0 : 0 < e := exp_pos _
      nlinarith
    rw [hcL]
    have he0 : 0 < e := exp_pos _
    have : (-(e * (-(1 / s ^ 2) * (π / 2)))) * (2 * -(-(L * s))) - (1 - e) * (2 * s) =
        2 * (e * (π / 2) * L - (1 - e) * s ^ 2) / s := by
      field_simp
    rw [this]
    apply div_nonpos_of_nonpos_of_nonneg _ hs0.le
    have h3 : (e * (π / 2) * L - (1 - e) * s ^ 2) * (1 + L ^ 2) =
        e * (1 + π / 2 * L + π / 2 * L ^ 3) - 1 := by
      linear_combination (-(1 - e)) * hsL
    have h4 : 0 < 1 + L ^ 2 := by positivity
    nlinarith

lemma zq_θp : zq θp = (1 - exp (-Pref)) / (2 * (460 / 629)) := by
  unfold zq Zarm Pref
  rw [cos_θp, sin_θp]
  congr 2
  · congr 2; ring
  · ring

/-- `Z(π/2) ≥ D = 11/20` for `π/2 < θ ≤ θc`. -/
lemma zarm_quarter_ge {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ ≤ θc) :
    11 / 20 ≤ Zarm (sin θ) (-cos θ) (π / 2) := by
  have hp := θc_lt_θp
  have hθp : π / 2 < θp := pi_div_two_lt_θp
  have := zq_anti ⟨h1, (h2.trans hp.le)⟩ ⟨hθp, le_rfl⟩ (h2.trans hp.le)
  have h3 : zq θp ≥ 11 / 20 := by
    rw [zq_θp]
    have := exp_negP_le
    rw [ge_iff_le, le_div_iff₀ (by norm_num)]
    linarith
  exact h3.trans this

end AngledSofa.Obtuse.PatternI.S1957
