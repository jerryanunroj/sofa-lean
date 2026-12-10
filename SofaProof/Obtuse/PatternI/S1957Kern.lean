import SofaProof.Obtuse.PatternI.S1957KernNum
import SofaProof.Obtuse.PatternI.S1957Two

/-!
# Lemma 19.5.8 (the kernel inequality)

This file proves `kernel1958 : ∀ θ, π/2 < θ → θ ≤ θc → Kernel1958 θ`, the kernel inequality of
**Lemma 19.5.8** that `prop1957_of` (`S1957Two.lean`) turns into **Proposition 19.5.7**.

Write `s = sin θ`, `u = −cos θ`, `λ = u/s`, `0 < h ≤ H` with the facts `HFacts1955 θ H` of
**Lemma 19.5.5**, and `k = h/H`. With `x = hy`, the left side is
`h sin h ∫₀¹ (B_h − E_h)⁺`, where `B_h(y) = sin(hy)/sin h` and `E_h(y) = e^{−λh(1−y)}`.

* `(B_h − E_h) ≤ k²(B_H − E_H)` (`scale_le`), and `B_H − E_H ≤ sin(πy/2) − e^{−P(1−y)}` with
  `P = 230π/429` (`ref_bound`): for `H = π/2` this is `λH ≤ P`; for `H > π/2` the tangent bound
  `B_H − sin(πy/2) ≤ (−H cot H)(1 − y)` and `−cot H = tan(H − π/2) ≤ λ/4` are absorbed by
  `e^{−λHz} − e^{−Pz} ≥ z(e^{−λH} − e^{−P})`.
* The chord bound `e^{−P(1−y)} − sin(πy/2) ≤ (R − y)⁺` with `R = 1/5` (`chord_ref`) makes
  `(B_H − E_H)⁺ ≤ M(y) = sin(πy/2) − e^{−P(1−y)} + (R − y)⁺`, and `∫₀¹ M = X =
  2/π − (1 − e^{−P})/P + R²/2`.
* On the right, `σ = kD/Z(h)` with `D = 11/20` (`zarm_quarter_ge`) gives `W(h) = kD ≤ 2/3`,
  so `min(1, Γ) ≥ W(h − x)/(1 − kD/2)` and the right side is at least
  `h sin h · kD · I(λh)/(2 − kD)` with `I(a) = (1 − e^{−a})/a`.
* `kX(2 − kD) ≤ X(2 − D) < D·I(P) ≤ D·I(λh)` (`final_num`).
-/

namespace AngledSofa.Obtuse.PatternI.S1957

open Real Set MeasureTheory
open AngledSofa.Obtuse.PatternI.P2086 (Zarm)

/-! ## Three integrals over `[0, 1]` -/

lemma int_sin_ref : ∫ y in (0 : ℝ)..1, sin (π / 2 * y) = 2 / π := by
  have hp : π / 2 ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun y => sin y) hp, integral_sin]
  simp only [mul_zero, mul_one, cos_zero, cos_pi_div_two, sub_zero, smul_eq_mul]
  field_simp

lemma int_exp_ref {P : ℝ} (hP : 0 < P) :
    ∫ y in (0 : ℝ)..1, exp (-(P * (1 - y))) = (1 - exp (-P)) / P := by
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => exp (-(P * (1 - y))) / P) (exp (-(P * (1 - y)))) y := by
    intro y _
    have h1 : HasDerivAt (fun y => -(P * (1 - y))) P y := by
      simpa using ((hasDerivAt_id y).const_sub 1 |>.const_mul P).fun_neg
    refine (h1.exp.div_const P).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y => exp (-(P * (1 - y)))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, neg_zero, exp_zero, sub_zero, mul_one]
  ring

lemma int_ramp {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) :
    ∫ y in (0 : ℝ)..1, max (R - y) 0 = R ^ 2 / 2 := by
  have hc : Continuous fun y : ℝ => max (R - y) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := R) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ y in (0 : ℝ)..R, max (R - y) 0 = ∫ y in (0 : ℝ)..R, (R - y) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [uIcc_of_le h0] at hy
    exact max_eq_left (by linarith [hy.2])
  have e2 : ∫ y in R..1, max (R - y) 0 = ∫ y in R..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [uIcc_of_le h1] at hy
    exact max_eq_right (by linarith [hy.1])
  rw [e1, e2]
  have := intervalIntegral.integral_comp_sub_left (fun y : ℝ => y) (a := 0) (b := R) R
  simp only [sub_self, sub_zero] at this
  rw [this, integral_id, intervalIntegral.integral_zero]
  ring

/-! ## The pointwise bound -/

/-- `e^{−pz} − e^{−Pz} ≥ z(e^{−p} − e^{−P})` for `0 ≤ z ≤ 1` and `0 ≤ p < P`. -/
lemma exp_gap {p P z : ℝ} (hp : 0 ≤ p) (hpP : p < P) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    z * (exp (-p) - exp (-P)) ≤ exp (-(p * z)) - exp (-(P * z)) := by
  set a := P - p with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hc := exp_chord (x := z * a) (y := a) (by positivity) (by nlinarith)
  have hc' : z * (1 - exp (-a)) ≤ 1 - exp (-(z * a)) := by
    have : a * (z * (1 - exp (-a))) ≤ a * (1 - exp (-(z * a))) := by linarith
    exact le_of_mul_le_mul_left this ha0
  have e1 : exp (-P) = exp (-p) * exp (-a) := by rw [← exp_add]; congr 1; rw [ha]; ring
  have e2 : exp (-(P * z)) = exp (-(p * z)) * exp (-(z * a)) := by
    rw [← exp_add]; congr 1; rw [ha]; ring
  have hpz : exp (-p) ≤ exp (-(p * z)) := exp_le_exp.2 (by nlinarith)
  have h1 : 0 ≤ 1 - exp (-a) := by
    have : exp (-a) ≤ 1 := exp_le_one_iff.2 (by linarith)
    linarith
  rw [e1, e2]
  have : z * (exp (-p) - exp (-p) * exp (-a)) = exp (-p) * (z * (1 - exp (-a))) := by ring
  rw [this]
  have h2 : exp (-p) * (z * (1 - exp (-a))) ≤ exp (-(p * z)) * (z * (1 - exp (-a))) :=
    mul_le_mul_of_nonneg_right hpz (by positivity)
  have h3 : exp (-(p * z)) * (z * (1 - exp (-a))) ≤ exp (-(p * z)) * (1 - exp (-(z * a))) :=
    mul_le_mul_of_nonneg_left hc' (exp_pos _).le
  nlinarith

/-- `B_H − E_H ≤ sin(πy/2) − e^{−P(1−y)}` for a core length `H` with the facts of
**Lemma 19.5.5**. -/
lemma ref_bound {l H y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hl : 0 < l) (hH0 : π / 2 ≤ H)
    (hHe : H - π / 2 ≤ l ^ 2 / 4) (hlP : l * H ≤ Pref) (hgt : π / 2 < H → l * H < 2 / 3) :
    Bf H y - Ef l H y ≤ sin (π / 2 * y) - exp (-(Pref * (1 - y))) := by
  have hz0 : 0 ≤ 1 - y := by linarith [hy.2]
  rcases eq_or_lt_of_le hH0 with hH | hH
  · subst hH
    have hB : Bf (π / 2) y = sin (π / 2 * y) := by simp [Bf]
    have hE : exp (-(Pref * (1 - y))) ≤ Ef l (π / 2) y :=
      exp_le_exp.2 (by nlinarith)
    rw [hB]; linarith
  · have hp := hgt hH
    have hpi := pi_gt_d6
    have hl2 : l < 1 / 2 := by nlinarith
    set ε := H - π / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hε1 : ε ≤ l ^ 2 / 4 := hHe
    have hHπ : H < π := by nlinarith
    have hT := tangent_B hy hH0 hHπ
    have hHe' : H = ε + π / 2 := by rw [hε]; ring
    have hcos : cos H = -sin ε := by rw [hHe', cos_add_pi_div_two]
    have hsin : sin H = cos ε := by rw [hHe', sin_add_pi_div_two]
    have hce : 1 / 2 ≤ cos ε := by
      have := one_sub_sq_div_two_le_cos (x := ε)
      nlinarith
    have hse : sin ε ≤ ε := sin_le hε0.le
    have hse0 : 0 ≤ sin ε := sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith)
    have hHp : 0 < H := by linarith [pi_pos]
    -- `−H cot H ≤ λH/4`
    have hcot : -(H * cos H / sin H) ≤ l * H / 4 := by
      rw [hcos, hsin]
      have hc0 : 0 < cos ε := by linarith
      have : -(H * -sin ε / cos ε) = H * sin ε / cos ε := by ring
      rw [this, div_le_iff₀ hc0]
      have h1 : sin ε ≤ 2 * ε * cos ε := by nlinarith
      have h2 : 2 * ε ≤ l / 4 := by nlinarith
      have h3 : sin ε ≤ l / 4 * cos ε := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hHp.le]
    -- `e^{−λH} ≥ 1/2` and `e^{−P} ≤ 1/5`
    have hp0 : 0 ≤ l * H := by positivity
    have hE1 : 1 / 2 ≤ exp (-(l * H)) := by
      have := exp_tangent hp0
      by_contra hlt
      rw [not_le] at hlt
      have : (2 + l * H) * exp (-(l * H)) < (2 + l * H) * (1 / 2) :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      linarith
    have hE2 := exp_negP_le_R
    have hPb := Pref_bounds
    have hgap := exp_gap (P := Pref) hp0 (by linarith [hPb.1]) hz0 (by linarith [hy.1])
    have hEf : Ef l H y = exp (-(l * H * (1 - y))) := rfl
    rw [hEf]
    have h3 : -(H * cos H / sin H) * (1 - y) ≤ l * H / 4 * (1 - y) :=
      mul_le_mul_of_nonneg_right hcot hz0
    nlinarith

/-- The reference majorant `M(y) = sin(πy/2) − e^{−P(1−y)} + (R − y)⁺`, `R = 1/5`. -/
noncomputable def Mref (y : ℝ) : ℝ := sin (π / 2 * y) - exp (-(Pref * (1 - y))) + max (1 / 5 - y) 0

lemma Mref_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ Mref y := by
  have := chord_ref (P := Pref) (R := 1 / 5) (by norm_num) (by norm_num) exp_negP_le_R chord_R hy
  unfold Mref; linarith

lemma continuous_Mref : Continuous Mref := by unfold Mref; fun_prop

lemma int_Mref :
    ∫ y in (0 : ℝ)..1, Mref y = 2 / π - (1 - exp (-Pref)) / Pref + (1 / 5) ^ 2 / 2 := by
  have hP : 0 < Pref := by linarith [Pref_bounds.1]
  have c1 : Continuous fun y : ℝ => sin (π / 2 * y) := by fun_prop
  have c2 : Continuous fun y : ℝ => exp (-(Pref * (1 - y))) := by fun_prop
  have c3 : Continuous fun y : ℝ => max (1 / 5 - y) 0 := by fun_prop
  have c12 : Continuous fun y : ℝ => sin (π / 2 * y) - exp (-(Pref * (1 - y))) := by fun_prop
  unfold Mref
  rw [intervalIntegral.integral_add (c12.intervalIntegrable _ _)
      (c3.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    int_sin_ref, int_exp_ref hP, int_ramp (by norm_num) (by norm_num)]

/-- The pointwise bound of Lemma 19.5.8: `(B_h − E_h)⁺ ≤ k² M`. -/
lemma pos_part_le {l h H y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hl : 0 < l) (h0 : 0 < h)
    (hhH : h ≤ H) (hH0 : π / 2 ≤ H) (hHe : H - π / 2 ≤ l ^ 2 / 4) (hlP : l * H ≤ Pref)
    (hgt : π / 2 < H → l * H < 2 / 3) :
    max (Bf h y - Ef l h y) 0 ≤ (h / H) ^ 2 * Mref y := by
  have hpi := pi_gt_d6
  have hl2 : l * H ≤ 2 := by linarith [Pref_bounds.2]
  have hHπ : H < π := by
    rcases eq_or_lt_of_le hH0 with hH | hH
    · rw [← hH]; linarith [pi_pos]
    · have := hgt hH
      have hl2 : l < 1 / 2 := by nlinarith
      nlinarith
  have h1 := scale_le hy hl.le h0 hhH hHπ hl2
  have h2 := ref_bound hy hl hH0 hHe hlP hgt
  have h3 := chord_ref (P := Pref) (R := 1 / 5) (by norm_num) (by norm_num) exp_negP_le_R
    chord_R hy
  have hk : 0 ≤ (h / H) ^ 2 := sq_nonneg _
  have hM : Bf H y - Ef l H y ≤ Mref y := by
    unfold Mref; linarith [le_max_right (1 / 5 - y) 0]
  have hM0 := Mref_nonneg hy
  refine max_le (h1.trans (mul_le_mul_of_nonneg_left hM hk)) (mul_nonneg hk hM0)

/-! ## The right side -/

/-- `I(a) = (1 − e^{−a})/a` decreases. -/
lemma I_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (1 - exp (-b)) / b ≤ (1 - exp (-a)) / a := by
  have := exp_chord ha.le hab
  rw [div_le_div_iff₀ (ha.trans_le hab) ha]
  linarith

/-- `∫₀ʰ e^{−λ(h−x)}(1 − e^{−λ(h−x)}) dx = (1 − e^{−λh})²/(2λ)`. -/
lemma int_kernel_right {l h : ℝ} (hl : 0 < l) :
    ∫ x in (0 : ℝ)..h, exp (-l * (h - x)) * (1 - exp (-l * (h - x))) =
      (1 - exp (-(l * h))) ^ 2 / (2 * l) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) h, HasDerivAt
      (fun x => exp (-l * (h - x)) / l - exp (-l * (h - x)) ^ 2 / (2 * l))
      (exp (-l * (h - x)) * (1 - exp (-l * (h - x)))) x := by
    intro x _
    have h1 : HasDerivAt (fun x => -l * (h - x)) l x := by
      simpa using ((hasDerivAt_id x).const_sub h).const_mul (-l)
    have h2 := h1.exp
    refine ((h2.div_const l).sub ((h2.pow 2).div_const (2 * l))).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x =>
      exp (-l * (h - x)) * (1 - exp (-l * (h - x)))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, exp_zero, sub_zero, neg_mul]
  field_simp
  ring

/-- The final comparison of Lemma 19.5.8: `k X (2 − kD) ≤ X (2 − D) < D·I(P)`. -/
lemma kern_final {S k h X A l IP : ℝ} (hS : 0 < S) (hk0 : 0 < k) (hk1 : k ≤ 1) (hh : 0 < h)
    (hX0 : 0 ≤ X) (hIP : h * IP ≤ A / l) (hfin : (2 - 11 / 20) * X < 11 / 20 * IP) :
    S * k ^ 2 * (h * X) < S * (k * (11 / 20)) * (A / l) / (2 - k * (11 / 20)) := by
  rw [lt_div_iff₀ (by linarith)]
  have t0 := mul_nonneg (sub_nonneg.2 hk1) (show 0 ≤ 2 - 11 / 20 * (1 + k) by linarith)
  have t1 : k * (2 - k * (11 / 20)) ≤ 2 - 11 / 20 := by linarith
  have t2 : k * X * (2 - k * (11 / 20)) ≤ (2 - 11 / 20) * X := by
    have := mul_le_mul_of_nonneg_right t1 hX0
    linarith
  have t3 : k * X * (2 - k * (11 / 20)) < 11 / 20 * IP := by linarith
  have pos : 0 < S * k * h := by positivity
  calc S * k ^ 2 * (h * X) * (2 - k * (11 / 20))
      = (S * k * h) * (k * X * (2 - k * (11 / 20))) := by ring
    _ < (S * k * h) * (11 / 20 * IP) := mul_lt_mul_of_pos_left t3 pos
    _ = S * k * (11 / 20) * (h * IP) := by ring
    _ ≤ S * k * (11 / 20) * (A / l) := mul_le_mul_of_nonneg_left hIP (by positivity)
    _ = S * (k * (11 / 20)) * (A / l) := by ring

/-! ## Lemma 19.5.8 -/

/-- **Lemma 19.5.8** (comparison of the wall and arm integrals), for `π/2 < θ ≤ θc`. -/
theorem kernel1958 : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → Kernel1958 θ := by
  intro θ h1 h2 H h hH h0 hhH Γ hΓc hΓ
  have hθp : θ < θp := h2.trans_lt θc_lt_θp
  have hθπ : θ < π := hθp.trans θp_lt_pi
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith [pi_pos])
  have hu : 0 < -cos θ := by linarith
  have hpi := pi_gt_d6
  have hPb := Pref_bounds
  set l := lam θ with hldef
  have hlam : -cos θ / sin θ = l := by rw [hldef]; rfl
  have hl0 : 0 < l := by rw [← hlam]; exact div_pos hu hs
  have hlp : l ≤ 460 / 429 := by rw [← hlam]; exact lam_le h1 hθp.le
  obtain ⟨hH0, hHe, hlH, hgt⟩ := hH
  rw [abs_of_neg hc, hlam] at hHe hlH hgt
  have hHe' : H - π / 2 ≤ l ^ 2 / 4 := by
    have := min_le_left (l ^ 2) (θ - π / 2); linarith
  have hlP : l * H ≤ Pref := by
    rcases eq_or_lt_of_le hH0 with hHq | hHq
    · rw [← hHq]; unfold Pref; nlinarith [pi_pos]
    · linarith [hgt hHq, hPb.1]
  have hHπ : H < π := by nlinarith
  have hH0' : 0 < H := by linarith [pi_pos]
  have hhπ : h < π := hhH.trans_lt hHπ
  have hsh : 0 < sin h := sin_pos_of_pos_of_lt_pi h0 hhπ
  set k := h / H with hk
  have hk0 : 0 < k := div_pos h0 hH0'
  have hk1 : k ≤ 1 := (div_le_one hH0').2 hhH
  set X := 2 / π - (1 - exp (-Pref)) / Pref + (1 / 5) ^ 2 / 2 with hX
  have hX0 : 0 ≤ X := by
    rw [hX, ← int_Mref]
    exact intervalIntegral.integral_nonneg zero_le_one (fun y hy => Mref_nonneg hy)
  -- the left side
  have hLHS : ∫ x in (0 : ℝ)..h, max (sin x - sin h * exp (-l * (h - x))) 0 ≤
      sin h * k ^ 2 * (h * X) := by
    have hcM : Continuous fun x => sin h * k ^ 2 * Mref (x / h) :=
      continuous_const.mul (continuous_Mref.comp (continuous_id.div_const h))
    calc ∫ x in (0 : ℝ)..h, max (sin x - sin h * exp (-l * (h - x))) 0
        ≤ ∫ x in (0 : ℝ)..h, sin h * k ^ 2 * Mref (x / h) := by
          refine intervalIntegral.integral_mono_on h0.le
            ((by fun_prop : Continuous fun x =>
              max (sin x - sin h * exp (-l * (h - x))) 0).intervalIntegrable _ _)
            (hcM.intervalIntegrable _ _) (fun x hx => ?_)
          have hy : x / h ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hx.1 h0.le, (div_le_one h0).2 hx.2⟩
          have e1 : sin x - sin h * exp (-l * (h - x)) =
              sin h * (Bf h (x / h) - Ef l h (x / h)) := by
            unfold Bf Ef
            rw [show h * (x / h) = x by field_simp,
              show -(l * h * (1 - x / h)) = -l * (h - x) by field_simp]
            field_simp
          rw [e1, ← mul_zero (sin h), ← mul_max_of_nonneg _ _ hsh.le, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (pos_part_le hy hl0 h0 hhH hH0 hHe' hlP hgt) hsh.le
      _ = sin h * k ^ 2 * (h * X) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_div (fun y => Mref y) h0.ne', zero_div,
            div_self h0.ne', int_Mref, smul_eq_mul]
  -- the comparison arm
  have hZ : ∀ x, Zarm (sin θ) (-cos θ) x = (1 - exp (-(l * x))) / (2 * -cos θ) := by
    intro x; unfold Zarm; rw [hlam, neg_mul]
  set A := 1 - exp (-(l * h)) with hA
  have hA0 : 0 < A := by
    have : exp (-(l * h)) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by nlinarith)
    linarith
  have hZk : k * Zarm (sin θ) (-cos θ) H ≤ Zarm (sin θ) (-cos θ) h := by
    rw [hZ, hZ, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have hc := exp_chord (x := l * h) (y := l * H) (by positivity)
      (mul_le_mul_of_nonneg_left hhH hl0.le)
    rw [hk, div_mul_eq_mul_div, div_le_iff₀ hH0']
    have : l * (h * (1 - exp (-(l * H)))) ≤ l * ((1 - exp (-(l * h))) * H) := by linarith
    exact le_of_mul_le_mul_left this hl0
  have hZq := zarm_quarter_ge h1 h2
  have hZH := zarm_mono hs hu hH0 (s := sin θ) (u := -cos θ)
  have hkD : k * (11 / 20) ≤ Zarm (sin θ) (-cos θ) h := by
    have := mul_le_mul_of_nonneg_left (hZq.trans hZH) hk0.le
    linarith
  have hZh0 : 0 < Zarm (sin θ) (-cos θ) h := lt_of_lt_of_le (by positivity) hkD
  set σ := k * (11 / 20) / Zarm (sin θ) (-cos θ) h with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ ≤ 1 := (div_le_one hZh0).2 hkD
  have hWh : Wsig σ (sin θ) (-cos θ) h = k * (11 / 20) := by
    unfold Wsig; rw [hσ]; field_simp
  have hkD1 : k * (11 / 20) ≤ 11 / 20 := by nlinarith
  have hq := hΓ σ hσ0 hσ1 (by rw [hWh]; linarith)
  rw [hWh] at hq
  have hden : 0 < 1 - k * (11 / 20) / 2 := by linarith
  -- the right side
  set C := σ / (2 * -cos θ) / (1 - k * (11 / 20) / 2) with hC
  have hRHS : sin h * C * (A ^ 2 / (2 * l)) ≤
      ∫ x in (0 : ℝ)..h, sin h * exp (-l * (h - x)) * min 1 (Γ x) := by
    rw [← int_kernel_right hl0, ← intervalIntegral.integral_const_mul]
    have hcon : ContinuousOn (fun x => sin h * exp (-l * (h - x)) * min 1 (Γ x))
        (uIcc 0 h) := by
      rw [uIcc_of_le h0.le]
      exact ((by fun_prop : Continuous fun x => sin h * exp (-l * (h - x))).continuousOn).mul
        ((continuous_const.min continuous_id).comp_continuousOn hΓc)
    refine intervalIntegral.integral_mono_on h0.le
      ((by fun_prop : Continuous fun x => sin h * C *
        (exp (-l * (h - x)) * (1 - exp (-l * (h - x))))).intervalIntegrable _ _)
      hcon.intervalIntegrable (fun x hx => ?_)
    have hW := hq x hx
    have hWle : Wsig σ (sin θ) (-cos θ) (h - x) ≤ k * (11 / 20) :=
      hWh ▸ wsig_mono hσ0 hs hu (by linarith [hx.1])
    have hmin : Wsig σ (sin θ) (-cos θ) (h - x) / (1 - k * (11 / 20) / 2) ≤ min 1 (Γ x) := by
      refine le_min ?_ hW
      rw [div_le_one hden]; linarith
    have e : sin h * C * (exp (-l * (h - x)) * (1 - exp (-l * (h - x)))) =
        sin h * exp (-l * (h - x)) *
          (Wsig σ (sin θ) (-cos θ) (h - x) / (1 - k * (11 / 20) / 2)) := by
      rw [hC]; unfold Wsig; rw [hZ, ← neg_mul]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hmin (by positivity)
  -- the value of the right-side bound
  have hV : sin h * C * (A ^ 2 / (2 * l)) =
      sin h * (k * (11 / 20)) * (A / l) / (2 - k * (11 / 20)) := by
    have hZh : Zarm (sin θ) (-cos θ) h = A / (2 * -cos θ) := hZ h
    rw [hC, hσ, hZh]
    have : (2 : ℝ) - k * (11 / 20) ≠ 0 := by linarith
    have : (40 : ℝ) - k * 11 ≠ 0 := by linarith
    have hcne : cos θ ≠ 0 := hc.ne
    field_simp
  -- the final comparison
  have hIP : h * ((1 - exp (-Pref)) / Pref) ≤ A / l := by
    have hlh : l * h ≤ Pref := (mul_le_mul_of_nonneg_left hhH hl0.le).trans hlP
    have := I_anti (by positivity) hlh
    calc h * ((1 - exp (-Pref)) / Pref) ≤ h * (A / (l * h)) :=
          mul_le_mul_of_nonneg_left this h0.le
      _ = A / l := by field_simp
  have hfin : (2 - 11 / 20) * X < 11 / 20 * ((1 - exp (-Pref)) / Pref) := by
    have := final_num
    rw [hX]; linarith
  have hmid := kern_final hsh hk0 hk1 h0 hX0 hIP hfin
  calc _ ≤ sin h * k ^ 2 * (h * X) := hLHS
    _ < _ := hmid
    _ = sin h * C * (A ^ 2 / (2 * l)) := hV.symm
    _ ≤ _ := hRHS

end AngledSofa.Obtuse.PatternI.S1957
