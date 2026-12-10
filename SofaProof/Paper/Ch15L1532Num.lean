import SofaProof.Paper.Ch15L1532Area
import SofaProof.Obtuse.PatternI.Ch20ThetaPlusBounds

/-!
# Lemma 15.3.2, numerical part: the constants at the comparison angle `θ₊`

At `θ₊ = arccos(−h₊)`, `h₊ = √3 − 1`, we have `cos θ₊ = 1 − √3`, `s² = 2√3 − 3`,
`b = √3 − 1/2`, `d = √3 − 3/2`, `W(√3)² = 4 + √3` and `W(2)² = 5 + √3`, so
`m(√3) = 1/6 + (2/3)(5√3 − 6)` and `m(2) = 1/6 + (2/3)(7√3 − 9)`.

The paper bounds `A₀ + m D` through the arc and travel-time estimates of Section 15.1 and the
teardrop bounds (15.25)–(15.26). We prove the same inequalities by rigorous interval bounds on
the explicit constants instead:

* `J3_θplus_eq`: the hyperbolic time `J₃(√3)` in closed form, a logarithm of an element of
  `ℚ(√3, √(bd))`; `J3_θplus_bounds`: `0.95718 < J₃(√3) < 0.95803`, from `exp 1` and
  `1 + x ≤ eˣ ≤ 1/(1 − x)`.
* `phi0_bounds`: `0.5094 < φ(θ₊, √3) < 0.5096`, from the sign of the incoming equation
  `F_u` and Taylor bounds for `cos` and `sin`.
* `θplus_bounds`: `π − 0.7495 < θ₊ < π − 0.7494` with `π` to six decimals.
* `D_pos`: the missing time `D = −H₃(θ₊, √3)` is positive (`D ≈ 0.03416`).
* `floor_lt_lower`: `√(2√3) < A₀ + m(√3)D` (`1.86121… < 1.86526…`).
* `upper_lt`: `A₀ + m(2)D < 1.877` (`1.87583…`); `Tarea_θplus_gt`: `T(θ₊) > 1.877`
  (`1.88287…`), as in `Tarea_θp_gt` of `Ch20ThetaPlus.lean`.
* `H3_two_pos`, `Uspeed_θplus_bounds`: `√3 < U(θ₊) ≤ 2` (the paper uses `U < U_* < 2` of
  (15.21)); here `H₃(θ₊, 2) > 0` from `φ(θ₊, 2) > 1/4` and `J₃(2) ≥ J₃(√3) + 1/2`.
* `Tarea_three_pi_div_four_lt`: `T(3π/4) < √(2√3)`, from `T(arccos(−21/29)) < 1.859`
  (`Ch20ThetaPlusBounds.lean`) and the monotonicity of `T` (Lemma 14.3.2), in place of the
  paper's bound on `sin θ₊ T(θ₊)` with Lemma 14.3.3.
-/

noncomputable section
namespace AngledSofa.Paper.L1532
open Real Set ThreePhaseMatch Theta3 ObtuseFive

/-! ## The constants at `θ₊` -/

lemma r3_sq : √3 ^ 2 = 3 := sq_sqrt (by norm_num)

lemma r3_bounds : 1.7320508 < √3 ∧ √3 < 1.7320509 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

lemma cos_θplus : cos θplus = 1 - √3 := by
  obtain ⟨h1, h2⟩ := r3_bounds
  exact cos_arccos (by linarith) (by linarith)

lemma θplus_obtuse : π / 2 < θplus ∧ θplus < π := by
  obtain ⟨h1, h2⟩ := r3_bounds
  constructor
  · unfold θplus; by_contra h
    have := arccos_le_pi_div_two.1 (not_lt.1 h); linarith
  · exact arccos_lt_pi.2 (by linarith)

lemma sin_θplus_sq : sin θplus ^ 2 = 2 * √3 - 3 := by
  rw [sin_sq, cos_θplus]; nlinarith [r3_sq]

lemma sin_θplus_bounds : 0.681249 < sin θplus ∧ sin θplus < 0.681251 := by
  obtain ⟨h1, h2⟩ := r3_bounds
  have hs := sin_pos' θplus_obtuse.1 θplus_obtuse.2
  have h := sin_θplus_sq
  constructor <;> nlinarith

lemma bb_θplus : bb θplus = √3 - 1 / 2 := by unfold bb; rw [cos_θplus]; ring

lemma dd_θplus : dd θplus = √3 - 3 / 2 := by unfold dd; rw [cos_θplus]; ring

lemma θplus_eq : θplus = π - arccos (√3 - 1) := by
  rw [θplus, show (1 : ℝ) - √3 = -(√3 - 1) by ring, arccos_neg]

lemma arccos_h_bounds : 0.7494 ≤ arccos (√3 - 1) ∧ arccos (√3 - 1) ≤ 0.7495 := by
  obtain ⟨h1, h2⟩ := r3_bounds
  constructor
  · calc (0.7494 : ℝ) = arccos (cos 0.7494) :=
          (arccos_cos (by norm_num) (by linarith [pi_gt_three])).symm
      _ ≤ arccos (√3 - 1) := by
          apply arccos_le_arccos
          have := cos_ge_six (x := (0.7494 : ℝ)) (by norm_num)
          norm_num at this ⊢; linarith
  · calc arccos (√3 - 1) ≤ arccos (cos 0.7495) := by
          apply arccos_le_arccos
          have := Obtuse.PatternI.cos_le_eight (x := (0.7495 : ℝ)) (by norm_num)
          norm_num at this ⊢; linarith
      _ = 0.7495 := arccos_cos (by norm_num) (by linarith [pi_gt_three])

lemma θplus_bounds : 3.141592 - 0.7495 < θplus ∧ θplus < 3.141593 - 0.7494 := by
  rw [θplus_eq]
  obtain ⟨h1, h2⟩ := arccos_h_bounds
  constructor <;> linarith [pi_gt_d6, pi_lt_d6]

lemma Wsp_θplus_sq : Wsp θplus (√3) ^ 2 = 4 + √3 := by
  obtain ⟨h1, h2⟩ := r3_bounds
  rw [Wsp_sq θplus_obtuse.1 θplus_obtuse.2, cos_θplus, r3_sq]
  have : (1 + (1 - √3)) ≠ 0 := by linarith
  field_simp
  nlinarith [r3_sq]

lemma Wsp_θplus_bounds : 2.39416 < Wsp θplus (√3) ∧ Wsp θplus (√3) < 2.39418 := by
  obtain ⟨h1, h2⟩ := r3_bounds
  have hW := Wsp_pos θplus_obtuse.1 θplus_obtuse.2 (show (0 : ℝ) < √3 by positivity)
  have h := Wsp_θplus_sq
  constructor <;> nlinarith

lemma mslope_θplus_sqrt3 : mslope θplus (√3) = 1 / 6 + 2 / 3 * (5 * √3 - 6) := by
  unfold mslope
  rw [sin_θplus_sq, Wsp_θplus_sq]
  nlinarith [r3_sq]

lemma Wsp_θplus_two_sq : Wsp θplus 2 ^ 2 = 5 + √3 := by
  obtain ⟨h1, h2⟩ := r3_bounds
  rw [Wsp_sq θplus_obtuse.1 θplus_obtuse.2, cos_θplus]
  have : (1 + (1 - √3)) ≠ 0 := by linarith
  field_simp
  nlinarith [r3_sq]

lemma mslope_θplus_two : mslope θplus 2 = 1 / 6 + 2 / 3 * (7 * √3 - 9) := by
  unfold mslope
  rw [sin_θplus_sq, Wsp_θplus_two_sq]
  nlinarith [r3_sq]


/-! ## The hyperbolic time `J₃(√3)` at `θ₊` in closed form -/

/-- `√b` at `θ₊`. -/
def Bq : ℝ := √(√3 - 1 / 2)
/-- `√d` at `θ₊`. -/
def Dq : ℝ := √(√3 - 3 / 2)

lemma Bq_sq : Bq ^ 2 = √3 - 1 / 2 := sq_sqrt (by linarith [r3_bounds.1])
lemma Dq_sq : Dq ^ 2 = √3 - 3 / 2 := sq_sqrt (by linarith [r3_bounds.1])
lemma Bq_pos : 0 < Bq := sqrt_pos.2 (by linarith [r3_bounds.1])
lemma Dq_pos : 0 < Dq := sqrt_pos.2 (by linarith [r3_bounds.1])

lemma Dq_mul_lt_Bq {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ √3) : Dq * z < Bq := by
  have h1 := Bq_pos; have h2 := Dq_pos
  have hb := Bq_sq; have hd := Dq_sq
  obtain ⟨r1, r2⟩ := r3_bounds
  have : (Dq * z) ^ 2 < Bq ^ 2 := by
    have : z ^ 2 ≤ 3 := by nlinarith [r3_sq]
    rw [mul_pow, hd, hb]; nlinarith
  nlinarith [mul_nonneg h2.le hz0]

/-- The antiderivative of `1/Q` at `θ₊`: `(log(√b + √d z) − log(√b − √d z))/(2√b√d)`. -/
def FJ (z : ℝ) : ℝ := (log (Bq + Dq * z) - log (Bq - Dq * z)) / (2 * Bq * Dq)

lemma Q3_θplus (z : ℝ) : Q3 θplus z = Bq ^ 2 - Dq ^ 2 * z ^ 2 := by
  rw [Bq_sq, Dq_sq]; unfold Q3; rw [bb_θplus, dd_θplus]

lemma hasDerivAt_FJ {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ √3) :
    HasDerivAt FJ (1 / Q3 θplus z) z := by
  have h1 := Bq_pos; have h2 := Dq_pos
  have hm := Dq_mul_lt_Bq hz0 hz
  have hp : 0 < Bq + Dq * z := by positivity
  have hm' : 0 < Bq - Dq * z := by linarith
  have hA : HasDerivAt (fun x => Bq + Dq * x) Dq z := by
    simpa using ((hasDerivAt_id z).const_mul Dq).const_add Bq
  have hB : HasDerivAt (fun x => Bq - Dq * x) (-Dq) z := by
    simpa using ((hasDerivAt_id z).const_mul Dq).const_sub Bq
  have := ((hA.log hp.ne').sub (hB.log hm'.ne')).div_const (2 * Bq * Dq)
  refine this.congr_deriv ?_
  rw [Q3_θplus]
  have hQ : Bq ^ 2 - Dq ^ 2 * z ^ 2 = (Bq + Dq * z) * (Bq - Dq * z) := by ring
  rw [hQ]
  field_simp
  ring

/-- `P = b − √3 d` at `θ₊`. -/
def Pq : ℝ := 5 / 2 * √3 - 7 / 2

/-- **The hyperbolic time at the trial speed** `u₀ = √3`:
`J₃(√3) = log ((P + (√3 − 1)√(bd))/(P − (√3 − 1)√(bd)))/(2√(bd))`. -/
lemma J3_θplus_eq : J3 θplus (√3) =
    log ((Pq + (√3 - 1) * (Bq * Dq)) / (Pq - (√3 - 1) * (Bq * Dq))) / (2 * (Bq * Dq)) := by
  have h1 := Bq_pos; have h2 := Dq_pos
  obtain ⟨r1, r2⟩ := r3_bounds
  have hle : (1 : ℝ) ≤ √3 := by linarith
  have hQ : ∀ z ∈ Icc (1 : ℝ) (√3), 0 < Q3 θplus z := by
    intro z hz
    have hm := Dq_mul_lt_Bq (by linarith [hz.1]) hz.2
    have hp : 0 < Bq + Dq * z := by nlinarith [hz.1]
    rw [Q3_θplus, show Bq ^ 2 - Dq ^ 2 * z ^ 2 = (Bq + Dq * z) * (Bq - Dq * z) by ring]
    exact mul_pos hp (by linarith)
  have hint : J3 θplus (√3) = FJ (√3) - FJ 1 := by
    unfold J3
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [uIcc_of_le hle] at hx
      exact hasDerivAt_FJ (by linarith [hx.1]) hx.2
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hle]
      exact continuousOn_const.div (continuous_Q3 θplus).continuousOn fun z hz => (hQ z hz).ne'
  rw [hint]
  have m1 := Dq_mul_lt_Bq (show (0 : ℝ) ≤ √3 by positivity) le_rfl
  have m2 := Dq_mul_lt_Bq (show (0 : ℝ) ≤ 1 by norm_num) hle
  have a1 : 0 < Bq + Dq * √3 := by positivity
  have a2 : 0 < Bq - Dq * √3 := by linarith
  have a3 : 0 < Bq + Dq * 1 := by positivity
  have a4 : 0 < Bq - Dq * 1 := by linarith
  have e : (Pq + (√3 - 1) * (Bq * Dq)) / (Pq - (√3 - 1) * (Bq * Dq)) =
      ((Bq + Dq * √3) * (Bq - Dq * 1)) / ((Bq - Dq * √3) * (Bq + Dq * 1)) := by
    have n1 : (Bq + Dq * √3) * (Bq - Dq * 1) = Pq + (√3 - 1) * (Bq * Dq) := by
      unfold Pq; linear_combination Bq_sq - √3 * Dq_sq - r3_sq
    have n2 : (Bq - Dq * √3) * (Bq + Dq * 1) = Pq - (√3 - 1) * (Bq * Dq) := by
      unfold Pq; linear_combination Bq_sq - √3 * Dq_sq - r3_sq
    rw [n1, n2]
  rw [e, log_div (by positivity) (by positivity), log_mul a1.ne' a4.ne', log_mul a2.ne' a3.ne']
  unfold FJ
  field_simp
  ring


lemma q_sq : (Bq * Dq) ^ 2 = 15 / 4 - 2 * √3 := by
  rw [mul_pow, Bq_sq, Dq_sq]; nlinarith [r3_sq]

lemma q_bounds : 0.534694 < Bq * Dq ∧ Bq * Dq < 0.534695 := by
  obtain ⟨r1, r2⟩ := r3_bounds
  have h := q_sq
  have h0 : 0 < Bq * Dq := mul_pos Bq_pos Dq_pos
  constructor <;> nlinarith

lemma ratio_bounds :
    2.7840 < (Pq + (√3 - 1) * (Bq * Dq)) / (Pq - (√3 - 1) * (Bq * Dq)) ∧
      (Pq + (√3 - 1) * (Bq * Dq)) / (Pq - (√3 - 1) * (Bq * Dq)) < 2.78487 := by
  obtain ⟨r1, r2⟩ := r3_bounds
  obtain ⟨q1, q2⟩ := q_bounds
  have hR1 : (0.7320508 : ℝ) * 0.534694 < (√3 - 1) * (Bq * Dq) :=
    mul_lt_mul'' (by linarith) q1 (by norm_num) (by norm_num)
  have hR2 : (√3 - 1) * (Bq * Dq) < (0.7320509 : ℝ) * 0.534695 :=
    mul_lt_mul'' (by linarith) q2 (by linarith) (by linarith)
  have hP1 : 5 / 2 * 1.7320508 - 7 / 2 < Pq := by unfold Pq; linarith
  have hP2 : Pq < 5 / 2 * 1.7320509 - 7 / 2 := by unfold Pq; linarith
  have hden : 0 < Pq - (√3 - 1) * (Bq * Dq) := by norm_num at hR2 hP1 ⊢; linarith
  constructor
  · rw [lt_div_iff₀ hden]; norm_num at hR1 hR2 hP1 hP2 ⊢; linarith
  · rw [div_lt_iff₀ hden]; norm_num at hR1 hR2 hP1 hP2 ⊢; linarith

lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : exp x ≤ 1 / (1 - x) := by
  have h := add_one_le_exp (-x)
  rw [exp_neg] at h
  have hx0 : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hx0]
  have he := exp_pos x
  have : (1 - x) * exp x ≤ (exp x)⁻¹ * exp x := by
    apply mul_le_mul_of_nonneg_right (by linarith) he.le
  rw [inv_mul_cancel₀ he.ne'] at this
  linarith

lemma log_ratio_bounds :
    1.0236 < log ((Pq + (√3 - 1) * (Bq * Dq)) / (Pq - (√3 - 1) * (Bq * Dq))) ∧
      log ((Pq + (√3 - 1) * (Bq * Dq)) / (Pq - (√3 - 1) * (Bq * Dq))) < 1.0245 := by
  obtain ⟨h1, h2⟩ := ratio_bounds
  have hr : 0 < (Pq + (√3 - 1) * (Bq * Dq)) / (Pq - (√3 - 1) * (Bq * Dq)) := by linarith
  constructor
  · rw [lt_log_iff_exp_lt hr]
    have e : exp (1.0236 : ℝ) = exp 1 * exp 0.0236 := by rw [← exp_add]; norm_num
    have k := exp_le_inv_one_sub (x := (0.0236 : ℝ)) (by norm_num)
    have k1 := exp_one_lt_d9
    have : exp 1 * exp 0.0236 ≤ 2.7182818286 * (1 / (1 - 0.0236)) :=
      mul_le_mul k1.le k (exp_pos _).le (by norm_num)
    rw [e]; norm_num at this ⊢; linarith
  · rw [log_lt_iff_lt_exp hr]
    have e : exp (1.0245 : ℝ) = exp 1 * exp 0.0245 := by rw [← exp_add]; norm_num
    have k := add_one_le_exp (0.0245 : ℝ)
    have k1 := exp_one_gt_d9
    have : 2.7182818283 * (0.0245 + 1) ≤ exp 1 * exp 0.0245 :=
      mul_le_mul k1.le k (by norm_num) (exp_pos _).le
    rw [e]; norm_num at this ⊢; linarith

lemma J3_θplus_bounds : 0.95718 < J3 θplus (√3) ∧ J3 θplus (√3) < 0.95803 := by
  obtain ⟨l1, l2⟩ := log_ratio_bounds
  obtain ⟨q1, q2⟩ := q_bounds
  rw [J3_θplus_eq]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith


/-! ## The trial switch at `θ₊` -/

lemma Fu_θplus_pos : 0 < Fu (√3) θplus 0.5094 := by
  obtain ⟨r1, r2⟩ := r3_bounds
  obtain ⟨s1, s2⟩ := sin_θplus_bounds
  have c1 : 0.873037 ≤ cos (0.5094 : ℝ) := by
    have := cos_ge_six (x := (0.5094 : ℝ)) (by norm_num); norm_num at this ⊢; linarith
  have n1 : sin (0.5094 : ℝ) ≤ 0.4876553 := by
    have := sin_le_five (x := (0.5094 : ℝ)) (by norm_num); norm_num at this ⊢; linarith
  have n0 : 0 ≤ sin (0.5094 : ℝ) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])
  unfold Fu
  rw [bb_θplus]
  have k1 : (1.7320508 - 1 / 2) * 0.873037 ≤ (√3 - 1 / 2) * cos 0.5094 :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have k2 : √3 * sin θplus * sin 0.5094 ≤ 1.7320509 * 0.681251 * 0.4876553 :=
    mul_le_mul (mul_le_mul r2.le s2.le (by linarith) (by norm_num)) (by linarith) n0 (by norm_num)
  norm_num at k1 k2 ⊢
  linarith

lemma Fu_θplus_neg : Fu (√3) θplus 0.5096 < 0 := by
  obtain ⟨r1, r2⟩ := r3_bounds
  obtain ⟨s1, s2⟩ := sin_θplus_bounds
  have c1 : cos (0.5096 : ℝ) ≤ 0.872964 := by
    have := cos_le_four (x := (0.5096 : ℝ)) (by norm_num); norm_num at this ⊢; linarith
  have n1 : 0.4878281 ≤ sin (0.5096 : ℝ) := by
    have := sin_ge_seven (x := (0.5096 : ℝ)) (by norm_num); norm_num at this ⊢; linarith
  unfold Fu
  rw [bb_θplus]
  have hc0 : 0 ≤ cos (0.5096 : ℝ) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have k1 : (√3 - 1 / 2) * cos 0.5096 ≤ (1.7320509 - 1 / 2) * 0.872964 :=
    mul_le_mul (by linarith) (by linarith) hc0 (by norm_num)
  have k2 : 1.7320508 * 0.681249 * 0.4878281 ≤ √3 * sin θplus * sin 0.5096 :=
    mul_le_mul (mul_le_mul r1.le s1.le (by norm_num) (by linarith)) (by linarith) (by norm_num)
      (by positivity)
  norm_num at k1 k2 ⊢
  linarith

lemma phi0_bounds : 0.5094 < trialSwitch θplus (√3) ∧ trialSwitch θplus (√3) < 0.5096 := by
  obtain ⟨hθ1, hθ2⟩ := θplus_obtuse
  obtain ⟨r1, r2⟩ := r3_bounds
  have hs := sin_pos' hθ1 hθ2
  obtain ⟨ht, hF⟩ := trialSwitch_spec hθ1 hθ2 (u := √3) (by linarith)
  have hA := Fu_strictAntiOn (u := √3) hs (bb_pos hθ1 hθ2) (by positivity)
  have hm : trialSwitch θplus (√3) ∈ Icc 0 (π / 2) := ⟨ht.1.le, by linarith [ht.2]⟩
  constructor
  · by_contra h
    push Not at h
    have := hA.antitoneOn hm ⟨by norm_num, by linarith [pi_gt_three]⟩ h
    linarith [Fu_θplus_pos]
  · by_contra h
    push Not at h
    have := hA.antitoneOn ⟨by norm_num, by linarith [pi_gt_three]⟩ hm h
    linarith [Fu_θplus_neg]

/-! ## The area bounds `A₀ + m(u₀)D` and `A₀ + m(2)D` -/

lemma Q3_θplus_pos {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 2) : 0 < Q3 θplus z := by
  obtain ⟨r1, r2⟩ := r3_bounds
  unfold Q3; rw [bb_θplus, dd_θplus]
  have : z ^ 2 ≤ 4 := by nlinarith
  nlinarith

lemma A3_θplus_eq : A3 θplus (√3) = sin θplus * Wsp θplus (√3) / 3 + θplus / 4 +
    sin θplus / 2 * (((√3 - 1 / 2) * J3 θplus (√3) - (√3 - 1)) / (√3 - 3 / 2)) := by
  obtain ⟨r1, r2⟩ := r3_bounds
  unfold A3
  rw [integral_sq_div_Q3 (by linarith) (fun z hz => Q3_θplus_pos (by linarith [hz.1])
    (by linarith [hz.2])) (by rw [dd_θplus]; linarith), bb_θplus, dd_θplus]

lemma H3_θplus_eq : H3 θplus (√3) = trialSwitch θplus (√3) + sin θplus * J3 θplus (√3) - θplus / 2 :=
  rfl

/-- The missing time `D = −H₃(θ₊, u₀)` is positive. -/
lemma D_pos : 0 < -H3 θplus (√3) := by
  obtain ⟨p1, p2⟩ := phi0_bounds
  obtain ⟨j1, j2⟩ := J3_θplus_bounds
  obtain ⟨s1, s2⟩ := sin_θplus_bounds
  obtain ⟨t1, t2⟩ := θplus_bounds
  rw [H3_θplus_eq]
  have : sin θplus * J3 θplus (√3) ≤ 0.681251 * 0.95803 :=
    mul_le_mul s2.le j2.le (by linarith) (by norm_num)
  norm_num at this t1 ⊢
  linarith

/-- The algebraic form of `A₀ + m D` used for the numerical bounds. -/
lemma A0_add_eq (M : ℝ) : A3 θplus (√3) + M * -H3 θplus (√3) =
    sin θplus * Wsp θplus (√3) / 3 + θplus * (1 / 4 + M / 2) - M * trialSwitch θplus (√3) +
      sin θplus * J3 θplus (√3) * ((√3 - 1 / 2) / (2 * (√3 - 3 / 2)) - M) -
      sin θplus * ((√3 - 1) / (2 * (√3 - 3 / 2))) := by
  obtain ⟨r1, r2⟩ := r3_bounds
  have : √3 - 3 / 2 ≠ 0 := by linarith
  rw [A3_θplus_eq, H3_θplus_eq]
  field_simp
  ring

lemma b2d_bounds : 2.654699 ≤ (√3 - 1 / 2) / (2 * (√3 - 3 / 2)) ∧
    (√3 - 1 / 2) / (2 * (√3 - 3 / 2)) ≤ 2.654701 := by
  obtain ⟨r1, r2⟩ := r3_bounds
  constructor
  · rw [le_div_iff₀ (by linarith)]; norm_num at r1 r2 ⊢; linarith
  · rw [div_le_iff₀ (by linarith)]; norm_num at r1 r2 ⊢; linarith

lemma c4_bounds : 1.577349 ≤ (√3 - 1) / (2 * (√3 - 3 / 2)) ∧
    (√3 - 1) / (2 * (√3 - 3 / 2)) ≤ 1.577351 := by
  obtain ⟨r1, r2⟩ := r3_bounds
  constructor
  · rw [le_div_iff₀ (by linarith)]; norm_num at r1 r2 ⊢; linarith
  · rw [div_le_iff₀ (by linarith)]; norm_num at r1 r2 ⊢; linarith

/-- The floor bound lies below the lower area bound: `√(2√3) < A₀ + m(u₀)D`. -/
theorem floor_lt_lower : √(2 * √3) < A3 θplus (√3) + mslope θplus (√3) * -H3 θplus (√3) := by
  obtain ⟨r1, r2⟩ := r3_bounds
  obtain ⟨p1, p2⟩ := phi0_bounds
  obtain ⟨j1, j2⟩ := J3_θplus_bounds
  obtain ⟨s1, s2⟩ := sin_θplus_bounds
  obtain ⟨t1, t2⟩ := θplus_bounds
  obtain ⟨w1, w2⟩ := Wsp_θplus_bounds
  obtain ⟨b1, b2⟩ := b2d_bounds
  obtain ⟨c1, c2⟩ := c4_bounds
  rw [A0_add_eq, mslope_θplus_sqrt3]
  have hm1 : 1.940169 ≤ 1 / 6 + 2 / 3 * (5 * √3 - 6) := by norm_num at r1 ⊢; linarith
  have hm2 : 1 / 6 + 2 / 3 * (5 * √3 - 6) ≤ 1.94017 := by norm_num at r2 ⊢; linarith
  set m := 1 / 6 + 2 / 3 * (5 * √3 - 6) with hm
  have k1 : 0.681249 * 2.39416 ≤ sin θplus * Wsp θplus (√3) :=
    mul_le_mul s1.le w1.le (by norm_num) (by linarith)
  have k2 : (3.141592 - 0.7495) * (1 / 4 + 1.940169 / 2) ≤ θplus * (1 / 4 + m / 2) :=
    mul_le_mul t1.le (by linarith) (by norm_num) (by linarith)
  have k3 : m * trialSwitch θplus (√3) ≤ 1.94017 * 0.5096 :=
    mul_le_mul hm2 p2.le (by linarith) (by norm_num)
  have k4 : 0.681249 * 0.95718 * (2.654699 - 1.94017) ≤
      sin θplus * J3 θplus (√3) * ((√3 - 1 / 2) / (2 * (√3 - 3 / 2)) - m) :=
    mul_le_mul (mul_le_mul s1.le j1.le (by norm_num) (by linarith)) (by linarith) (by norm_num)
      (by positivity)
  have k5 : sin θplus * ((√3 - 1) / (2 * (√3 - 3 / 2))) ≤ 0.681251 * 1.577351 :=
    mul_le_mul s2.le c2 (by linarith) (by norm_num)
  have hf : √(2 * √3) < 1.86122 := by
    rw [sqrt_lt' (by norm_num)]; norm_num at r2 ⊢; linarith
  norm_num at k1 k2 k3 k4 k5 hf ⊢
  linarith

/-- The upper area bound: `A₀ + m(2)D < 1.877`. -/
theorem upper_lt : A3 θplus (√3) + mslope θplus 2 * -H3 θplus (√3) < 1.877 := by
  obtain ⟨r1, r2⟩ := r3_bounds
  obtain ⟨p1, p2⟩ := phi0_bounds
  obtain ⟨j1, j2⟩ := J3_θplus_bounds
  obtain ⟨s1, s2⟩ := sin_θplus_bounds
  obtain ⟨t1, t2⟩ := θplus_bounds
  obtain ⟨w1, w2⟩ := Wsp_θplus_bounds
  obtain ⟨b1, b2⟩ := b2d_bounds
  obtain ⟨c1, c2⟩ := c4_bounds
  rw [A0_add_eq, mslope_θplus_two]
  have hm1 : 2.24957 ≤ 1 / 6 + 2 / 3 * (7 * √3 - 9) := by norm_num at r1 ⊢; linarith
  have hm2 : 1 / 6 + 2 / 3 * (7 * √3 - 9) ≤ 2.249571 := by norm_num at r2 ⊢; linarith
  set m := 1 / 6 + 2 / 3 * (7 * √3 - 9) with hm
  have hW0 : 0 < Wsp θplus (√3) := by linarith
  have k1 : sin θplus * Wsp θplus (√3) ≤ 0.681251 * 2.39418 :=
    mul_le_mul s2.le w2.le hW0.le (by norm_num)
  have k2 : θplus * (1 / 4 + m / 2) ≤ (3.141593 - 0.7494) * (1 / 4 + 2.249571 / 2) :=
    mul_le_mul t2.le (by linarith) (by linarith) (by norm_num)
  have k3 : 2.24957 * 0.5094 ≤ m * trialSwitch θplus (√3) :=
    mul_le_mul hm1 p1.le (by norm_num) (by linarith)
  have k4 : sin θplus * J3 θplus (√3) * ((√3 - 1 / 2) / (2 * (√3 - 3 / 2)) - m) ≤
      0.681251 * 0.95803 * (2.654701 - 2.24957) :=
    mul_le_mul (mul_le_mul s2.le j2.le (by linarith) (by norm_num)) (by linarith)
      (by linarith) (by norm_num)
  have k5 : 0.681249 * 1.577349 ≤ sin θplus * ((√3 - 1) / (2 * (√3 - 3 / 2))) :=
    mul_le_mul s1.le c1 (by norm_num) (by linarith)
  norm_num at k1 k2 k3 k4 k5 ⊢
  linarith


/-! ## The trial speed `2` overshoots: `U(θ₊) ≤ 2` -/

lemma Fu_two_pos : 0 < Fu 2 θplus 0.25 := by
  obtain ⟨r1, r2⟩ := r3_bounds
  obtain ⟨s1, s2⟩ := sin_θplus_bounds
  have c1 : 0.96875 ≤ cos (0.25 : ℝ) := by
    have := one_sub_sq_div_two_le_cos (x := (0.25 : ℝ)); norm_num at this ⊢; linarith
  have n1 : sin (0.25 : ℝ) ≤ 0.25 := sin_le (by norm_num)
  have n0 : 0 ≤ sin (0.25 : ℝ) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])
  unfold Fu
  rw [bb_θplus]
  have k1 : (1.7320508 - 1 / 2) * 0.96875 ≤ (√3 - 1 / 2) * cos 0.25 :=
    mul_le_mul (by linarith) c1 (by norm_num) (by linarith)
  have k2 : 2 * sin θplus * sin 0.25 ≤ 2 * 0.681251 * 0.25 :=
    mul_le_mul (by linarith) n1 n0 (by norm_num)
  norm_num at k1 k2 ⊢
  linarith

lemma J3_two_ge : J3 θplus (√3) + 1 / 2 ≤ J3 θplus 2 := by
  obtain ⟨r1, r2⟩ := r3_bounds
  have hQ : ∀ z ∈ Icc (1 : ℝ) 2, 0 < Q3 θplus z := fun z hz =>
    Q3_θplus_pos (by linarith [hz.1]) hz.2
  have hc : ContinuousOn (fun z => 1 / Q3 θplus z) (Icc 1 2) :=
    continuousOn_const.div (continuous_Q3 θplus).continuousOn fun z hz => (hQ z hz).ne'
  have hi : ∀ a b, a ∈ Icc (1 : ℝ) 2 → b ∈ Icc (1 : ℝ) 2 →
      IntervalIntegrable (fun z => 1 / Q3 θplus z) MeasureTheory.volume a b := fun a b ha hb =>
    (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have m1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have m3 : √3 ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have m2 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  unfold J3
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ _ m1 m3) (hi _ _ m3 m2)]
  have hmono : ∫ z in (√3)..2, 1 / (4 - 2 * √3) ≤ ∫ z in (√3)..2, 1 / Q3 θplus z := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hi _ _ m3 m2)
    intro z hz
    have hQz := hQ z ⟨by linarith [hz.1], hz.2⟩
    apply one_div_le_one_div_of_le hQz
    unfold Q3; rw [bb_θplus, dd_θplus]
    have : 3 ≤ z ^ 2 := by nlinarith [hz.1, r3_sq]
    nlinarith
  have e : ∫ z in (√3)..2, 1 / (4 - 2 * √3) = (1 : ℝ) / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : (4 - 2 * √3) ≠ 0 := by linarith
    field_simp
    ring
  linarith

lemma H3_two_pos : 0 < H3 θplus 2 := by
  obtain ⟨hθ1, hθ2⟩ := θplus_obtuse
  have hs := sin_pos' hθ1 hθ2
  obtain ⟨ht, hF⟩ := trialSwitch_spec hθ1 hθ2 (u := 2) (by norm_num)
  have hA := Fu_strictAntiOn (u := 2) hs (bb_pos hθ1 hθ2) (by norm_num)
  have hφ : 0.25 < trialSwitch θplus 2 := by
    by_contra h
    push Not at h
    have := hA.antitoneOn ⟨ht.1.le, by linarith [ht.2]⟩ ⟨by norm_num, by linarith [pi_gt_three]⟩ h
    linarith [Fu_two_pos]
  have hJ := J3_two_ge
  obtain ⟨j1, j2⟩ := J3_θplus_bounds
  obtain ⟨s1, s2⟩ := sin_θplus_bounds
  obtain ⟨t1, t2⟩ := θplus_bounds
  have k : 0.681249 * (0.95718 + 1 / 2) ≤ sin θplus * J3 θplus 2 :=
    mul_le_mul s1.le (by linarith) (by norm_num) hs.le
  unfold H3
  norm_num at k t2 ⊢
  linarith

/-- The matched speed at `θ₊`: `√3 < U(θ₊) ≤ 2`. -/
lemma Uspeed_θplus_bounds : √3 < Uspeed θplus ∧ Uspeed θplus ≤ 2 := by
  obtain ⟨hθ1, hθ2⟩ := θplus_obtuse
  obtain ⟨r1, r2⟩ := r3_bounds
  constructor
  · exact (H3_neg_iff hθ1 hθ2 (by linarith) (Q3_θplus_pos (by positivity) (by linarith))).1
      (by linarith [D_pos])
  · by_contra h
    push Not at h
    have := (H3_neg_iff hθ1 hθ2 (by norm_num) (Q3_θplus_pos (by norm_num) le_rfl)).2 h
    linarith [H3_two_pos]

/-! ## The teardrop -/

lemma sigmaHat_θplus : Teardrop.sigmaHat θplus = √(2 * √3) := by
  unfold Teardrop.sigmaHat; rw [cos_θplus]; congr 1; nlinarith [r3_sq]

/-- `T(θ₊) > 1.877` (numerically `1.88287…`). -/
theorem Tarea_θplus_gt : 1.877 < Tarea θplus := by
  obtain ⟨hθ1, hθ2⟩ := θplus_obtuse
  obtain ⟨r1, r2⟩ := r3_bounds
  obtain ⟨s1, s2⟩ := sin_θplus_bounds
  have hA : Teardrop.Angle θplus := ⟨hθ1.le, hθ2⟩
  have hγ : 0.7494 ≤ π - θplus := by rw [θplus_eq]; linarith [arccos_h_bounds.1]
  have hσ : 1.86120 < Teardrop.sigmaHat θplus ∧ Teardrop.sigmaHat θplus < 1.86122 := by
    rw [sigmaHat_θplus]
    constructor
    · rw [lt_sqrt (by norm_num)]; norm_num at r1 ⊢; linarith
    · rw [sqrt_lt' (by norm_num)]; norm_num at r2 ⊢; linarith
  have hX : 1.0236 ≤ Teardrop.X θplus := by
    unfold Teardrop.X
    rw [le_div_iff₀ (by positivity)]
    have : 0.7494 * 1.86120 ≤ (π - θplus) * Teardrop.sigmaHat θplus :=
      mul_le_mul hγ hσ.1.le (by norm_num) (by linarith)
    nlinarith
  have hXu := hA.X_le_pi_div_two
  have hsX : 0.853983 ≤ sin (Teardrop.X θplus) := by
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hXu hX
    have h7 := sin_ge_seven (x := (1.0236 : ℝ)) (by norm_num)
    norm_num at h7
    linarith
  have hcX : cos (Teardrop.X θplus) ≤ 0.520296 := by
    have := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) hX
    have h8 := Obtuse.PatternI.cos_le_eight (x := (1.0236 : ℝ)) (by norm_num)
    norm_num at h8
    linarith
  have hcX0 := hA.cos_X_nonneg
  set A := Teardrop.sigmaHat θplus * cos (Teardrop.X θplus) with hAdef
  set B := sin (Teardrop.X θplus) with hBdef
  have hAu : A ≤ 1.86122 * 0.520296 := mul_le_mul hσ.2.le hcX hcX0 (by norm_num)
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) hcX0
  unfold Tarea
  rw [cos_θplus]
  have hc2 : (2 + (1 - √3)) = 3 - √3 := by ring
  have e1 : 0.59103 ≤ (π - θplus) / (2 + (1 - √3)) := by
    rw [hc2, le_div_iff₀ (by linarith)]; nlinarith
  have hS : 0 < sin θplus := by linarith
  have hD : 0 < 4 * sin θplus * (2 + (1 - √3)) * (A + (2 + (1 - √3)) * B) := by
    have : 0 < B := by linarith
    have : 0 < 2 + (1 - √3) := by linarith
    positivity
  -- the two brackets of `N − 1.28597 D`
  have b1 : -1.3189 ≤ (3 - √3) * (2 * √3 - 1 - 4 * 1.28597 * sin θplus) := by
    nlinarith [mul_le_mul_of_nonneg_left s2.le (show (0 : ℝ) ≤ 3 - √3 by linarith)]
  have b2 : 1.5431 ≤ 18 * √3 - 24 - 4 * 1.28597 * sin θplus * (12 - 6 * √3) := by
    nlinarith [mul_le_mul_of_nonneg_left s2.le (show (0 : ℝ) ≤ 12 - 6 * √3 by linarith)]
  have b1n : (3 - √3) * (2 * √3 - 1 - 4 * 1.28597 * sin θplus) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith); nlinarith
  have k1 : (1.86122 * 0.520296) * (3 - √3) * (2 * √3 - 1 - 4 * 1.28597 * sin θplus) ≤
      A * ((3 - √3) * (2 * √3 - 1 - 4 * 1.28597 * sin θplus)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonpos_right hAu b1n
  have k2 : (1.86122 * 0.520296) * (-1.3189) ≤
      (1.86122 * 0.520296) * ((3 - √3) * (2 * √3 - 1 - 4 * 1.28597 * sin θplus)) :=
    mul_le_mul_of_nonneg_left b1 (by norm_num)
  have k3 : 0.853983 * 1.5431 ≤ B * (18 * √3 - 24 - 4 * 1.28597 * sin θplus * (12 - 6 * √3)) :=
    mul_le_mul hsX b2 (by norm_num) (by linarith)
  have e2 : 1.28597 < ((2 + (1 - √3)) * (1 - 2 * (1 - √3)) * Teardrop.sigmaHat θplus *
        cos (Teardrop.X θplus) + (4 - 4 * (1 - √3) - (1 - √3) ^ 2 - 2 * (1 - √3) ^ 3) *
        sin (Teardrop.X θplus)) /
      (4 * sin θplus * (2 + (1 - √3)) * (A + (2 + (1 - √3)) * sin (Teardrop.X θplus))) := by
    rw [lt_div_iff₀ hD]
    have hN : (2 + (1 - √3)) * (1 - 2 * (1 - √3)) * Teardrop.sigmaHat θplus *
        cos (Teardrop.X θplus) + (4 - 4 * (1 - √3) - (1 - √3) ^ 2 - 2 * (1 - √3) ^ 3) *
        sin (Teardrop.X θplus) - 1.28597 *
          (4 * sin θplus * (2 + (1 - √3)) * (A + (2 + (1 - √3)) * sin (Teardrop.X θplus))) =
        A * ((3 - √3) * (2 * √3 - 1 - 4 * 1.28597 * sin θplus)) +
          B * (18 * √3 - 24 - 4 * 1.28597 * sin θplus * (12 - 6 * √3)) := by
      rw [hAdef, hBdef]; ring_nf; rw [show √3 ^ 3 = √3 ^ 2 * √3 by ring, r3_sq]; ring
    norm_num at k1 k2 k3 hN ⊢
    linarith
  linarith

/-- `T(3π/4) < √(2√3)`, from `T(arccos(−21/29)) < 1.859` and the monotonicity of `T`. -/
theorem Tarea_three_pi_div_four_lt : Tarea (3 * π / 4) < √(2 * √3) := by
  obtain ⟨r1, r2⟩ := r3_bounds
  have h1 := Obtuse.PatternI.three_pi_div_four_lt_θr
  have h2 := Obtuse.PatternI.Tarea_θr_lt
  have hr := Obtuse.PatternI.θr_obtuse
  have hm := Monotonicity.Tarea_strictMonoOn (a := 3 * π / 4) (b := Obtuse.PatternI.θr)
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨hr.1.le, hr.2⟩ h1
  have hf : 1.859 < √(2 * √3) := by
    rw [lt_sqrt (by norm_num)]; norm_num at r1 ⊢; linarith
  linarith

end AngledSofa.Paper.L1532
