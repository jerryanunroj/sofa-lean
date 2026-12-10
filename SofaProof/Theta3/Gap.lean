import SofaProof.Theta3.Main

/-!
# The comparison `G₃(β) < T(β)` at `β = arccos (-3/4)`

This discharges `GapNegAtβ` of `Main.lean`, so that `θc < β < θ₃` and `λs² − 1 > 0` on
`[θ₂, θc]` follow from Theorem 13.6.1(e) (`G3StrictAnti`) alone (`θc_lt_β'`,
`m₃_pos_on_θ₂_θc'`). The paper compares at `θ₊` instead (Lemma 15.3.2); `β > θ₊` is closer to
`θc` but the comparison there is elementary.

* `G3_eq_Rc`: for `κ₃² ≠ 0, -1` the middle-phase integral of `G₃` has the explicit
  antiderivative `Rc` in `t`, `C₀`, `S₁` (no closed forms of `C₀`, `S₁` are needed: only
  `C₀' = κ₃² S₁`, `S₁' = C₀` and `κ₃² C₂ = C₀ − 1`).
* `G3_β_eq`: at `β` the matching equation eliminates `C₀(h)`, `S₁(h)` and
  `G₃(β) = 3β/2 − 5t₁/2 + √7/2 + (17 − 32 cos t₁)/(12 sin t₁)`.
* `t₁_β_lt`: `t₁(β) < 0.54`, from the sign of the residual at `0.54` and the bound
  `S₁ ≥ 3hC₀/(3 + κ₃²h²)`.
* `G3_β_lt`: `G₃(β) < 1.92`, since the numerator `Fβ` increases on `[0, 0.54]`.
* `Tarea_β_gt`: `T(β) > 1.92` (numerically `G₃(β) = 1.8597…`, `T(β) = 1.9470…`).
* `gapNegAtβ : GapNegAtβ`.
-/

noncomputable section

namespace AngledSofa

open Real Set

namespace Theta3

open ThreePhaseMatch

/-! ## The middle-phase functions -/

lemma C₀_neg' (θ ξ : ℝ) : C₀ θ (-ξ) = C₀ θ ξ := by
  unfold C₀; split_ifs <;> simp [mul_neg, cosh_neg, cos_neg]

lemma S₁_neg' (θ ξ : ℝ) : S₁ θ (-ξ) = -S₁ θ ξ := by
  unfold S₁
  rw [show (∫ x in (0 : ℝ)..-ξ, C₀ θ x) = ∫ x in (0 : ℝ)..-ξ, C₀ θ (-x) by
    simp only [C₀_neg'], intervalIntegral.integral_comp_neg (fun x => C₀ θ x), neg_neg, neg_zero,
    intervalIntegral.integral_symm]

lemma hasDerivAt_C₂' (θ ξ : ℝ) : HasDerivAt (C₂ θ) (S₁ θ ξ) ξ :=
  ((continuous_S₁ θ).integral_hasStrictDerivAt 0 ξ).hasDerivAt

lemma kSq_mul_C₂ (θ ξ : ℝ) : kappa3Sq θ * C₂ θ ξ = C₀ θ ξ - 1 := by
  have hd : ∀ x, HasDerivAt (fun x => kappa3Sq θ * C₂ θ x - C₀ θ x + 1) 0 x := by
    intro x
    have := (((hasDerivAt_C₂' θ x).const_mul (kappa3Sq θ)).sub (hasDerivAt_C₀ θ x)).add_const 1
    exact this.congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) ξ 0
  have h0 : C₂ θ 0 = 0 := by simp [C₂]
  simp only [h0, C₀_zero, mul_zero] at hc
  linarith

/-- An antiderivative of `(A + B C₂(t - θ/2) + E S₁(t - θ/2)) (1 + cos t)`, for `κ₃² ≠ 0, -1`. -/
def Rc (θ A B E t : ℝ) : ℝ :=
  (A - B / kappa3Sq θ) * (t + sin t) +
    B / kappa3Sq θ * (S₁ θ (t - θ / 2) + (kappa3Sq θ * S₁ θ (t - θ / 2) * cos t +
      C₀ θ (t - θ / 2) * sin t) / (kappa3Sq θ + 1)) +
    E * (C₀ θ (t - θ / 2) / kappa3Sq θ + (C₀ θ (t - θ / 2) * cos t + S₁ θ (t - θ / 2) * sin t) /
      (kappa3Sq θ + 1))

lemma hasDerivAt_Rc {θ : ℝ} (hk : kappa3Sq θ ≠ 0) (hk1 : kappa3Sq θ + 1 ≠ 0) (A B E t : ℝ) :
    HasDerivAt (Rc θ A B E)
      ((A + B * C₂ θ (t - θ / 2) + E * S₁ θ (t - θ / 2)) * (1 + cos t)) t := by
  have hu : HasDerivAt (fun x => x - θ / 2) 1 t := (hasDerivAt_id' t).sub_const _
  have hS := (hasDerivAt_S₁ θ (t - θ / 2)).comp t hu
  have hC := (hasDerivAt_C₀ θ (t - θ / 2)).comp t hu
  have H1 := ((hasDerivAt_id' t).add (hasDerivAt_sin t)).const_mul (A - B / kappa3Sq θ)
  have H2 := (hS.add ((((hS.const_mul (kappa3Sq θ)).mul (hasDerivAt_cos t)).add
    (hC.mul (hasDerivAt_sin t))).div_const (kappa3Sq θ + 1))).const_mul (B / kappa3Sq θ)
  have H3 := ((hC.div_const (kappa3Sq θ)).add (((hC.mul (hasDerivAt_cos t)).add
    (hS.mul (hasDerivAt_sin t))).div_const (kappa3Sq θ + 1))).const_mul E
  refine ((H1.add H2).add H3).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · exact Filter.Eventually.of_forall fun x => by simp only [Rc, Function.comp]; rfl
  · have hC2 := kSq_mul_C₂ θ (t - θ / 2)
    simp only [Function.comp, mul_one]
    generalize C₀ θ (t - θ / 2) = C at hC2 ⊢
    generalize S₁ θ (t - θ / 2) = S
    generalize C₂ θ (t - θ / 2) = C2 at hC2 ⊢
    have : C2 = (C - 1) / kappa3Sq θ := by field_simp; linarith
    subst this
    field_simp
    ring

lemma continuous_C₂' (θ : ℝ) : Continuous (C₂ θ) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_C₂' θ x).continuousAt

/-- The three-phase area at the matching root through the antiderivative `Rc`. -/
lemma G3_eq_Rc {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hk : kappa3Sq θ ≠ 0)
    (hk1 : kappa3Sq θ + 1 ≠ 0) :
    G3 θ = (threePhaseAngle θ + sin (threePhaseAngle θ)) / 2 +
      (Rc θ ((1 + (pcoef θ - tan (θ / 2)) / sin θ) / 2) (Dcoef θ / (2 * sin θ))
          (Ecoef θ / (2 * sin θ)) (θ - threePhaseAngle θ) -
        Rc θ ((1 + (pcoef θ - tan (θ / 2)) / sin θ) / 2) (Dcoef θ / (2 * sin θ))
          (Ecoef θ / (2 * sin θ)) (threePhaseAngle θ)) := by
  rw [G3_eq hθ1 hθ2]
  congr 1
  have he : ∀ t, coreIntegrand θ (threePhaseAngle θ) t =
      ((1 + (pcoef θ - tan (θ / 2)) / sin θ) / 2 + Dcoef θ / (2 * sin θ) * C₂ θ (t - θ / 2) +
        Ecoef θ / (2 * sin θ) * S₁ θ (t - θ / 2)) * (1 + cos t) := by
    intro t; rw [coreIntegrand_eq]; ring
  simp only [he]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_Rc hk hk1 _ _ _ x) (Continuous.intervalIntegrable ?_ _ _)
  have := continuous_C₂' θ; have := continuous_S₁ θ
  fun_prop

/-! ## The constants at `β` -/

lemma sqrt7_sq : sqrt 7 ^ 2 = 7 := sq_sqrt (by norm_num)

lemma β_obtuse : π / 2 < β ∧ β < π := ⟨pi_div_two_lt_β, β_lt_pi⟩

lemma kappa3Sq_β : kappa3Sq β = 5 / 7 := by
  unfold kappa3Sq; rw [cos_β, sin_β, div_pow, sqrt7_sq]; norm_num

lemma K₀_β : K₀ β = -(15 / (2 * sqrt 7)) := by
  have h7 : 0 < sqrt 7 := by positivity
  unfold K₀; rw [cos_β, sin_β]
  field_simp
  rw [sqrt7_sq]; norm_num

lemma tan_half_β : tan (β / 2) = sqrt 7 := by
  rw [tan_eq_sin_div_cos, sin_half_β, cos_half_β]
  have : 0 < sqrt 2 := by positivity
  field_simp

lemma bb_β : bb β = 5 / 4 := by unfold bb; rw [cos_β]; norm_num

lemma dd_β : dd β = 1 / 4 := by unfold dd; rw [cos_β]; norm_num

/-- **The three-phase area at `β` in closed form.** With `t₁` the matching root,
`G₃(β) = 3β/2 − 5t₁/2 + √7/2 + (17 − 32 cos t₁)/(12 sin t₁)`; the hyperbolic functions
cancel by the matching equation. -/
theorem G3_β_eq : G3 β = 3 * β / 2 - 5 * threePhaseAngle β / 2 + sqrt 7 / 2 +
    (17 - 32 * cos (threePhaseAngle β)) / (12 * sin (threePhaseAngle β)) := by
  obtain ⟨hθ1, hθ2⟩ := β_obtuse
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have hk := kappa3Sq_β
  rw [G3_eq_Rc hθ1 hθ2 (by rw [hk]; norm_num) (by rw [hk]; norm_num)]
  set t := threePhaseAngle β with ht
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hg := gI_lam3 hst.ne' (sin_pos' hθ1 hθ2).ne' (one_add_cos_pos hθ1 hθ2).ne'
    (tan_half_mul' hθ1 hθ2)
  rw [tan_half_β, sin_β, bb_β] at hg
  have e1 : β - t - β / 2 = β / 2 - t := by ring
  have e2 : t - β / 2 = -(β / 2 - t) := by ring
  have hC2 := kSq_mul_C₂ β (β / 2 - t)
  rw [hk] at hC2
  simp only [Rc, pcoef, Ecoef, Dcoef, P2c, hc]
  rw [e1, e2, C₀_neg', S₁_neg', hk, K₀_β, tan_half_β, sin_β, cos_β, cos_sub, sin_sub, cos_β, sin_β]
  unfold Pm Dm at hz
  rw [bb_β, dd_β, sin_β] at hz
  rw [← ht]
  have hC : 0 < C₀ β (β / 2 - t) := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith)
  generalize C₀ β (β / 2 - t) = C at hC hC2 hz ⊢
  generalize S₁ β (β / 2 - t) = S at hz ⊢
  generalize C₂ β (β / 2 - t) = C2 at hC2 ⊢
  generalize gI β (lam3 β t) t = γ at hg ⊢
  have huv := sin_sq_add_cos_sq t
  generalize cos t = u at hg hz huv ⊢
  generalize hv : sin t = v at hg hz hst huv ⊢
  have h7 : 0 < sqrt 7 := by positivity
  have : C2 = (C - 1) * 7 / 5 := by linarith
  subst this
  field_simp
  linear_combination
    (2400 * sqrt 7 * (C * sqrt 7 ^ 2 * v - 14 * C * sqrt 7 * u + 7 * C * v + S * sqrt 7 ^ 2 * u +
      2 * S * sqrt 7 * v - 5 * S * u - 96 * S)) * hg +
    (1920 * (12 * sqrt 7 ^ 4 * v + 5 * sqrt 7 ^ 3 * u - 134 * sqrt 7 ^ 2 * v - 25 * sqrt 7 * u -
      480 * sqrt 7 + 420 * v)) * hz +
    (120 * (2880 * C * β * v + 12 * C * sqrt 7 ^ 4 * v ^ 2 - 55 * C * sqrt 7 ^ 3 * u * v +
      24 * C * sqrt 7 ^ 3 * v - 25 * C * sqrt 7 ^ 2 * u ^ 2 + 10 * C * sqrt 7 ^ 2 * u -
      15 * C * sqrt 7 ^ 2 * v ^ 2 + 155 * C * sqrt 7 * u * v - 110 * C * sqrt 7 * v -
      5760 * C * t * v - 400 * C * u ^ 2 - 700 * C * v ^ 2 + 400 * C + 60 * S * sqrt 7 ^ 3 * v ^ 2 +
      24 * S * sqrt 7 ^ 2 * v - 180 * S * sqrt 7 * v ^ 2 - 5880 * S * v)) * sqrt7_sq +
    (-336000 * C) * huv

/-! ## Numerical facts -/

lemma sin_upper {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 100 := by
  have h := sin_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  linarith [(abs_le.1 h).2]

lemma sin_lower {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x - x ^ 3 / 6 - x ^ 5 / 100 ≤ sin x := by
  have h := sin_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  linarith [(abs_le.1 h).1]

lemma cos_eq_sin_half (x : ℝ) : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
  have := cos_sq_add_sin_sq (x / 2)
  have h2 := cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h2
  linarith

lemma cos_054_ge' : (0.8577 : ℝ) ≤ cos 0.54 := by
  rw [cos_eq_sin_half]
  have h := sin_upper (x := (0.54 : ℝ) / 2) (by norm_num) (by norm_num)
  have h0 : 0 ≤ sin ((0.54 : ℝ) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])
  norm_num at h h0 ⊢
  nlinarith

lemma cos_054_le : cos 0.54 ≤ (0.8587 : ℝ) := by
  have h := cos_bound (x := (0.54 : ℝ)) (by norm_num [abs_of_pos])
  norm_num [abs_of_pos] at h
  linarith [(abs_le.1 h).2]

lemma sin_054_ge : (0.5132 : ℝ) ≤ sin 0.54 := by
  have h := sin_lower (x := (0.54 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h ⊢; linarith

lemma cos_072_ge : (3 / 4 : ℝ) ≤ cos 0.72 := by
  rw [cos_eq_sin_half]
  have h := sin_upper (x := (0.72 : ℝ) / 2) (by norm_num) (by norm_num)
  have h0 : 0 ≤ sin ((0.72 : ℝ) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])
  norm_num at h h0 ⊢
  nlinarith

lemma cos_074_le : cos 0.74 ≤ (3 / 4 : ℝ) := by
  have h := cos_bound (x := (0.74 : ℝ)) (by norm_num [abs_of_pos])
  norm_num [abs_of_pos] at h
  linarith [(abs_le.1 h).2]

lemma β_eq : β = π - arccos (3 / 4) := by rw [β, arccos_neg]

lemma arccos_three_fourths_ge : (0.72 : ℝ) ≤ arccos (3 / 4) := by
  calc (0.72 : ℝ) = arccos (cos 0.72) := (arccos_cos (by norm_num) (by linarith [pi_gt_three])).symm
    _ ≤ arccos (3 / 4) := arccos_le_arccos cos_072_ge

lemma arccos_three_fourths_le : arccos (3 / 4) ≤ (0.74 : ℝ) := by
  calc arccos (3 / 4) ≤ arccos (cos 0.74) := arccos_le_arccos cos_074_le
    _ = 0.74 := arccos_cos (by norm_num) (by linarith [pi_gt_three])

lemma β_le : β ≤ π - 0.72 := by rw [β_eq]; linarith [arccos_three_fourths_ge]

lemma β_ge : 2.4 ≤ β := by rw [β_eq]; linarith [arccos_three_fourths_le, pi_gt_d4]

lemma sqrt7_bounds : 2.6457 < sqrt 7 ∧ sqrt 7 < 2.6458 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

/-! ## The matching root at `β` -/

lemma Pm_β_054_neg : Pm β 0.54 < 0 := by
  obtain ⟨hθ1, hθ2⟩ := β_obtuse
  have hb1 := β_le
  have hb2 := β_ge
  have hpi := pi_lt_d4
  set h := β / 2 - 0.54 with hh
  have hh0 : 0.66 ≤ h := by rw [hh]; linarith
  have hh1 : h ≤ 0.6709 := by rw [hh]; linarith
  have hC : 0 < C₀ β h := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith [pi_gt_three])
  have hP := S₁_ge_pade hθ1 hθ2 (h := h) (by linarith) (by linarith [pi_gt_three])
  rw [kappa3Sq_β] at hP
  have hρ : 0.59 * C₀ β h ≤ S₁ β h := by
    have : 0.59 * (3 + 5 / 7 * h ^ 2) ≤ 3 * h := by nlinarith
    nlinarith
  obtain ⟨r1, r2⟩ := sqrt7_bounds
  have c1 := cos_054_le
  have c2 := cos_054_ge'
  have s1 := sin_054_ge
  have s2 := sin_054_le
  unfold Pm Dm
  rw [bb_β, dd_β, sin_β, ← hh]
  set a := 5 / 4 * cos 0.54 - 1 / 2 - sqrt 7 / 4 * sin 0.54 with ha
  have hsv1 : 0.3394 ≤ sqrt 7 / 4 * sin 0.54 := by nlinarith
  have hsv2 : sqrt 7 / 4 * sin 0.54 ≤ 0.3402 := by nlinarith
  have ha1 : a ≤ 0.2340 := by rw [ha]; linarith
  have ha2 : 0 ≤ a := by rw [ha]; linarith
  have hS0 : 0 ≤ S₁ β h := by linarith
  have k1 : a * (sqrt 7 / 4 * C₀ β h) ≤ 0.2340 * (0.66145 * C₀ β h) :=
    mul_le_mul ha1 (by nlinarith) (by positivity) (by norm_num)
  have k2 : 0.59 * C₀ β h * (sqrt 7 / 4 * sin 0.54 - a / 4) ≤
      S₁ β h * (sqrt 7 / 4 * sin 0.54 - a / 4) :=
    mul_le_mul_of_nonneg_right hρ (by linarith)
  nlinarith

lemma t₁_β_lt : threePhaseAngle β < 0.54 := by
  obtain ⟨hθ1, hθ2⟩ := β_obtuse
  have hspec := threePhaseAngle_spec hθ1 hθ2
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 hspec
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := Pm_pos_of_lt_root hθ1 hθ2 hspec (by norm_num) hlt
    linarith [Pm_β_054_neg]
  · rw [← heq] at hz; linarith [Pm_β_054_neg]

/-! ## The bound `G₃(β) < 1.92` -/

/-- The numerator of `G₃(β) - 1.92` as a function of the switching angle. -/
def Fβ (t : ℝ) : ℝ :=
  17 - 32 * cos t + 12 * sin t * (3 * β / 2 + sqrt 7 / 2 - 1.92 - 5 * t / 2)

lemma hasDerivAt_Fβ (t : ℝ) : HasDerivAt Fβ
    (2 * sin t + 12 * cos t * (3 * β / 2 + sqrt 7 / 2 - 1.92 - 5 * t / 2)) t := by
  have h1 := ((hasDerivAt_cos t).const_mul 32).const_sub 17
  have h2 := ((hasDerivAt_sin t).const_mul 12).mul
    (((hasDerivAt_id' t).const_mul (5 / 2)).const_sub (3 * β / 2 + sqrt 7 / 2 - 1.92))
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    |>.congr_deriv ?_
  · simp only [Fβ, Pi.add_apply, Pi.mul_apply]; ring
  · ring

lemma Fβ_monotoneOn : MonotoneOn Fβ (Icc 0 0.54) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x _ => (hasDerivAt_Fβ x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_Fβ x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Fβ x).deriv]
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_gt_three])
    have hc := cos_nonneg_of_mem_Icc (x := x)
      ⟨by linarith [hx.1, pi_gt_three], by linarith [hx.2, pi_gt_three]⟩
    have := β_ge
    have := sqrt7_bounds.1
    have hQ : 0 ≤ 3 * β / 2 + sqrt 7 / 2 - 1.92 - 5 * x / 2 := by linarith [hx.2]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hc) hQ
    linarith

lemma Fβ_054_neg : Fβ 0.54 < 0 := by
  unfold Fβ
  have := β_le
  have := pi_lt_d4
  have r2 := sqrt7_bounds.2
  have c2 := cos_054_ge'
  have s1 := sin_054_ge
  have s2 := sin_054_le
  have hQ : 3 * β / 2 + sqrt 7 / 2 - 1.92 - 5 * 0.54 / 2 ≤ 1.6854 := by linarith
  have hQ0 : 0 ≤ 3 * β / 2 + sqrt 7 / 2 - 1.92 - 5 * 0.54 / 2 := by
    linarith [β_ge, sqrt7_bounds.1]
  have : sin 0.54 * (3 * β / 2 + sqrt 7 / 2 - 1.92 - 5 * 0.54 / 2) ≤ 0.51422 * 1.6854 :=
    mul_le_mul s2 hQ hQ0 (by norm_num)
  nlinarith

theorem G3_β_lt : G3 β < 1.92 := by
  obtain ⟨hθ1, hθ2⟩ := β_obtuse
  obtain ⟨⟨h0, hh⟩, -⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have ht := t₁_β_lt
  have hF := (Fβ_monotoneOn ⟨h0.le, ht.le⟩ ⟨by norm_num, le_rfl⟩ ht.le).trans_lt Fβ_054_neg
  have hst : 0 < sin (threePhaseAngle β) := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rw [G3_β_eq]
  unfold Fβ at hF
  have : (17 - 32 * cos (threePhaseAngle β)) / (12 * sin (threePhaseAngle β)) <
      1.92 - (3 * β / 2 - 5 * threePhaseAngle β / 2 + sqrt 7 / 2) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-! ## The bound `T(β) > 1.92` -/

lemma cos_one_le : cos 1 ≤ (0.5414 : ℝ) := by
  rw [cos_eq_sin_half]
  have h := sin_lower (x := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  norm_num at h ⊢
  nlinarith

lemma sin_one_ge : (0.8407 : ℝ) ≤ sin 1 := by
  have h1 := cos_one_le
  have h0 : 0 ≤ cos 1 := cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hs : 0 < sin 1 := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  have := sin_sq_add_cos_sq (1 : ℝ)
  nlinarith

theorem Tarea_β_gt : 1.92 < Tarea β := by
  obtain ⟨hθ1, hθ2⟩ := β_obtuse
  have hA : Teardrop.Angle β := ⟨hθ1.le, hθ2⟩
  have hγ : 0.72 ≤ π - β := by linarith [β_le]
  have hσ : 1.854 < Teardrop.sigmaHat β ∧ Teardrop.sigmaHat β < 1.8541 := by
    unfold Teardrop.sigmaHat
    rw [cos_β]
    constructor
    · rw [lt_sqrt (by norm_num)]; norm_num
    · rw [sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨r1, r2⟩ := sqrt7_bounds
  have hX : 1 ≤ Teardrop.X β := by
    unfold Teardrop.X
    rw [sin_β, le_div_iff₀ (by positivity)]
    have : 0.72 * 1.854 ≤ (π - β) * Teardrop.sigmaHat β :=
      mul_le_mul hγ hσ.1.le (by norm_num) (by linarith [β_lt_pi])
    nlinarith
  have hXu := hA.X_le_pi_div_two
  have hsX : 0.8407 ≤ sin (Teardrop.X β) := by
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hXu hX
    linarith [sin_one_ge]
  have hcX : cos (Teardrop.X β) ≤ 0.5414 := by
    have := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) hX
    linarith [cos_one_le]
  have hcX0 := hA.cos_X_nonneg
  set A := Teardrop.sigmaHat β * cos (Teardrop.X β) with hAdef
  have hAu : A ≤ 1.8541 * 0.5414 := mul_le_mul hσ.2.le hcX hcX0 (by norm_num)
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) hcX0
  unfold Tarea
  rw [cos_β, sin_β]
  have e1 : 0.576 ≤ (π - β) / (2 + -(3 / 4)) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hB := hsX
  have hD : 0 < 4 * (sqrt 7 / 4) * (2 + -(3 / 4)) *
      (A + (2 + -(3 / 4)) * sin (Teardrop.X β)) := by
    have : 0 < sin (Teardrop.X β) := by linarith
    positivity
  have e2 : 1.3441 < ((2 + -(3 / 4)) * (1 - 2 * -(3 / 4)) * Teardrop.sigmaHat β *
        cos (Teardrop.X β) + (4 - 4 * -(3 / 4) - (-(3 / 4)) ^ 2 - 2 * (-(3 / 4)) ^ 3) *
        sin (Teardrop.X β)) /
      (4 * (sqrt 7 / 4) * (2 + -(3 / 4)) * (A + (2 + -(3 / 4)) * sin (Teardrop.X β))) := by
    rw [lt_div_iff₀ hD]
    have : (2 + -(3 / 4)) * (1 - 2 * -(3 / 4)) * Teardrop.sigmaHat β * cos (Teardrop.X β) =
        (2 + -(3 / 4)) * (1 - 2 * -(3 / 4)) * A := by rw [hAdef]; ring
    rw [this]
    have k1 : sqrt 7 * (A + 5 / 4 * sin (Teardrop.X β)) ≤
        2.6458 * (A + 5 / 4 * sin (Teardrop.X β)) :=
      mul_le_mul_of_nonneg_right r2.le (by linarith)
    nlinarith
  linarith

/-- **`G₃(β) < T(β)`** at `β = arccos (-3/4)`: `G₃(β) < 1.92 < T(β)`. -/
theorem gapNegAtβ : GapNegAtβ := G3_β_lt.trans Tarea_β_gt

/-- `θc < β`, given only Theorem 13.6.1(e) (`G3StrictAnti`). -/
theorem θc_lt_β' (hG : G3StrictAnti) : θc < β := θc_lt_β hG gapNegAtβ

/-- `λs² − 1 > 0` on `[θ₂, θc]` and `θc < θ₃`, given only Theorem 13.6.1(e). -/
theorem m₃_pos_on_θ₂_θc' (hG : G3StrictAnti) :
    (∀ θ ∈ Icc θ₂ θc, 0 < m₃ θ) ∧ θc < θ₃ := m₃_pos_on_θ₂_θc hG gapNegAtβ

end Theta3

end AngledSofa
