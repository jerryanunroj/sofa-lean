import SofaProof.Obtuse.PatternI.Ch20ThetaPlus

/-!
# The remaining bounds of (15.27)

`Ch20ThetaPlus.lean` proves `θc < θ₊` and the algebraic parts of (15.27). Here we prove the
rest, `3π/4 < θc` and `√(2√3) < T(θc) < 2`, and assemble `Obtuse.Bounds1527`.

* `S₁_le_pade2`: the Padé upper bound `(15 + 6κ₃²h²) S₁(h) ≤ h (15 + κ₃²h²) C₀(h)` for
  `κ₃² ≥ 0` (the next convergent of Lambert's continued fraction for `tanh`).
* `G3_θp_gt`: `G₃(θp) > 1.8613` (numerically `1.86609…`), from `t₁(θp) > 0.502`. Since `G₃`
  decreases (Theorem 13.6.1(e)) and `θc < θp`, `T(θc) = G₃(θc) > G₃(θp) > √(2√3) ≈ 1.86121`.
* The comparison angle `θr = arccos(−21/29) ≈ 136.40°`, with `sin θr = 20/29` and
  `tan(θr/2) = 5/2`. There `G₃(θr) > 1.859 > T(θr)` (numerically `1.86855…` and
  `1.85660…`), so `θr < θc`. As `cos θr < −√2/2`, `3π/4 < θr < θc`. Also `G₃(θr) < 2`, so
  `T(θc) = G₃(θc) < G₃(θr) < 2`.
-/

noncomputable section
namespace AngledSofa
open Real Set
namespace Obtuse.PatternI
open ThreePhaseMatch Theta3 ObtuseFive

/-- The Padé upper bound `(15 + 6κ₃²h²) S₁(h) ≤ h (15 + κ₃²h²) C₀(h)` for `κ₃² ≥ 0`, `h ≥ 0`
(that is, `tanh y ≤ y (15 + y²)/(15 + 6y²)`). -/
lemma S₁_le_pade2 {θ h : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : 0 ≤ kappa3Sq θ) (h0 : 0 ≤ h)
    (hh : h < π) :
    (15 + 6 * kappa3Sq θ * h ^ 2) * S₁ θ h ≤ h * (15 + kappa3Sq θ * h ^ 2) * C₀ θ h := by
  let E : ℝ → ℝ := fun x => x * (15 + kappa3Sq θ * x ^ 2) * C₀ θ x -
    (15 + 6 * kappa3Sq θ * x ^ 2) * S₁ θ x
  have hd : ∀ x, HasDerivAt E
      (kappa3Sq θ * x * ((3 + kappa3Sq θ * x ^ 2) * S₁ θ x - 3 * x * C₀ θ x)) x := by
    intro x
    have h1 : HasDerivAt (fun x => x * (15 + kappa3Sq θ * x ^ 2))
        (15 + 3 * kappa3Sq θ * x ^ 2) x := by
      have := (hasDerivAt_id x).mul (((hasDerivAt_pow 2 x).const_mul (kappa3Sq θ)).const_add 15)
      refine this.congr_deriv ?_; simp; ring
    have h2 : HasDerivAt (fun x => 15 + 6 * kappa3Sq θ * x ^ 2) (12 * kappa3Sq θ * x) x := by
      have := ((hasDerivAt_pow 2 x).const_mul (6 * kappa3Sq θ)).const_add 15
      refine this.congr_deriv ?_; push_cast; ring
    have := (h1.mul (hasDerivAt_C₀ θ x)).sub (h2.mul (hasDerivAt_S₁ θ x))
    refine this.congr_deriv ?_
    ring
  have hmono : MonotoneOn E (Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have := S₁_ge_pade hθ1 hθ2 hx.1.le (by linarith [hx.2])
    exact mul_nonneg (mul_nonneg hK hx.1.le) (by linarith)
  have := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [E, S₁_zero, C₀_zero] at this
  linarith

/-! ## `G₃(θp) > 1.8613` and `T(θc) > √(2√3)` -/

lemma cos_0502_le : cos 0.502 ≤ (0.87665 : ℝ) := by
  have := cos_le_four (x := (0.502 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma cos_0502_ge : (0.87662 : ℝ) ≤ cos 0.502 := by
  have := cos_ge_six (x := (0.502 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma sin_0502_ge : (0.48117 : ℝ) ≤ sin 0.502 := by
  have := sin_ge_seven (x := (0.502 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma sin_0502_le : sin 0.502 ≤ (0.48119 : ℝ) := by
  have := sin_le_five (x := (0.502 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma Pm_θp_0502_pos : 0 < Pm θp 0.502 := by
  obtain ⟨hθ1, hθ2⟩ := θp_obtuse
  have hb1 := θp_le
  have hb2 := θp_ge
  have hpi := pi_lt_d6
  have hpi' := pi_gt_d6
  set h := θp / 2 - 0.502 with hh
  have hh0 : 0.6934 ≤ h := by rw [hh]; linarith
  have hh1 : h ≤ 0.69355 := by rw [hh]; linarith
  have hC : 0 < C₀ θp h := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith [pi_gt_three])
  have hP := S₁_le_pade2 hθ1 hθ2 (by rw [kappa3Sq_θp]; norm_num) (h := h) (by linarith)
    (by linarith [pi_gt_three])
  rw [kappa3Sq_θp] at hP
  have hρ : S₁ θp h ≤ 0.6328 * C₀ θp h := by
    have h15 : 0 < 15 + 6 * (150253 / 245388) * h ^ 2 := by positivity
    have : h * (15 + 150253 / 245388 * h ^ 2) ≤ 0.6328 * (15 + 6 * (150253 / 245388) * h ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hh0) (sub_nonneg.2 hh1)]
    have := mul_le_mul_of_nonneg_right this hC.le
    nlinarith
  have c1 := cos_0502_le
  have c2 := cos_0502_ge
  have s1 := sin_0502_ge
  have s2 := sin_0502_le
  unfold Pm Dm
  rw [bb_θp, dd_θp, sin_θp, ← hh]
  set W := 1549 / 1258 * cos 0.502 - 1 / 2 - 429 / 629 * sin 0.502 with hW
  have hW1 : 0.2512 ≤ W := by rw [hW]; linarith
  have hneg : -0.27008 ≤ W * (291 / 1258) - 429 / 629 * sin 0.502 := by rw [hW]; linarith
  have hneg' : W * (291 / 1258) - 429 / 629 * sin 0.502 ≤ 0 := by rw [hW]; linarith
  have k1 : (W * (291 / 1258) - 429 / 629 * sin 0.502) * (0.6328 * C₀ θp h) ≤
      (W * (291 / 1258) - 429 / 629 * sin 0.502) * S₁ θp h :=
    mul_le_mul_of_nonpos_left hρ hneg'
  have k2 : -0.27008 * (0.6328 * C₀ θp h) ≤
      (W * (291 / 1258) - 429 / 629 * sin 0.502) * (0.6328 * C₀ θp h) :=
    mul_le_mul_of_nonneg_right hneg (by positivity)
  have k3 := mul_le_mul_of_nonneg_right hW1 hC.le
  linarith

lemma t₁_θp_gt : 0.502 < threePhaseAngle θp := by
  obtain ⟨hθ1, hθ2⟩ := θp_obtuse
  have hspec := threePhaseAngle_spec hθ1 hθ2
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 hspec
  have hb2 := θp_ge
  have hpi' := pi_gt_d6
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := Pm_neg_of_root_lt hθ1 hθ2 hspec (by linarith) hlt
    linarith [Pm_θp_0502_pos]
  · rw [heq] at hz; linarith [Pm_θp_0502_pos]

/-- The numerator of `G₃(θp) − 1.8613` as a function of the switching angle. -/
def FpLow (t : ℝ) : ℝ :=
  545894 - 1035334 * cos t +
    366078 * sin t * (578680 * θp / 366078 + 539682 / 366078 - 1.8613 - 974321 * t / 366078)

lemma hasDerivAt_FpLow (t : ℝ) : HasDerivAt FpLow
    (1035334 * sin t + 366078 * (cos t *
      (578680 * θp / 366078 + 539682 / 366078 - 1.8613 - 974321 * t / 366078) +
      sin t * (-(974321 / 366078)))) t := by
  have h1 := ((hasDerivAt_cos t).const_mul 1035334).const_sub 545894
  have h2 := ((hasDerivAt_sin t).const_mul 366078).mul
    (((hasDerivAt_id' t).const_mul (974321 / 366078)).const_sub
      (578680 * θp / 366078 + 539682 / 366078 - 1.8613))
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    |>.congr_deriv ?_
  · simp only [FpLow, Pi.add_apply, Pi.mul_apply]; ring
  · ring

lemma FpLow_monotoneOn : MonotoneOn FpLow (Icc 0 0.504) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x _ => (hasDerivAt_FpLow x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_FpLow x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_FpLow x).deriv]
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_gt_three])
    have hc := cos_nonneg_of_mem_Icc (x := x)
      ⟨by linarith [hx.1, pi_gt_three], by linarith [hx.2, pi_gt_three]⟩
    have := θp_ge
    have := pi_gt_d6
    have hQ : 0 ≤ 578680 * θp / 366078 + 539682 / 366078 - 1.8613 - 974321 * x / 366078 := by
      linarith [hx.2]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 366078) hc) hQ
    linarith

lemma FpLow_0502_pos : 0 < FpLow 0.502 := by
  unfold FpLow
  have := θp_ge
  have := pi_gt_d6
  have c1 := cos_0502_le
  have s1 := sin_0502_ge
  have hQ : 2.0564 ≤
      578680 * θp / 366078 + 539682 / 366078 - 1.8613 - 974321 * 0.502 / 366078 := by linarith
  have : 0.48117 * 2.0564 ≤
      sin 0.502 * (578680 * θp / 366078 + 539682 / 366078 - 1.8613 - 974321 * 0.502 / 366078) :=
    mul_le_mul s1 hQ (by norm_num) (by linarith)
  linarith

theorem G3_θp_gt : 1.8613 < G3 θp := by
  obtain ⟨hθ1, hθ2⟩ := θp_obtuse
  obtain ⟨⟨h0, hh⟩, -⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have ht := t₁_θp_gt
  have ht' := t₁_θp_lt
  have hF := FpLow_0502_pos.trans_le
    (FpLow_monotoneOn ⟨by norm_num, by norm_num⟩ ⟨h0.le, ht'.le⟩ ht.le)
  have hst : 0 < sin (threePhaseAngle θp) := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rw [G3_θp_eq]
  unfold FpLow at hF
  have : 1.8613 - (578680 * θp / 366078 - 974321 * threePhaseAngle θp / 366078 + 539682 / 366078)
      < (545894 - 1035334 * cos (threePhaseAngle θp)) / (366078 * sin (threePhaseAngle θp)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

/-- **`√(2√3) < T(θc)`** (part of (15.27)): `T(θc) = G₃(θc) > G₃(θp) > 1.8613 > √(2√3)`. -/
theorem sqrt_lt_Tarea_θc : √(2 * √3) < Tarea θc := by
  have hG := g3StrictAnti
  have h := hG (θc_mem hG) θp_mem θc_lt_θp
  rw [← G3_θc hG]
  have h3 := sqrt_three_bounds
  have : √(2 * √3) < 1.8613 := by rw [sqrt_lt' (by norm_num)]; nlinarith
  linarith [G3_θp_gt]

/-! ## The comparison angle `θr = arccos(−21/29)` below `θc` -/

/-- The comparison angle `θr = arccos(−21/29)`: `sin θr = 20/29`, `tan(θr/2) = 5/2`. -/
def θr : ℝ := arccos (-(21 / 29))

lemma cos_θr : cos θr = -(21 / 29) := cos_arccos (by norm_num) (by norm_num)

lemma sin_θr : sin θr = 20 / 29 := by
  rw [θr, sin_arccos, show (1 : ℝ) - (-(21 / 29)) ^ 2 = (20 / 29) ^ 2 by norm_num]
  exact sqrt_sq (by norm_num)

lemma θr_lt_pi : θr < π := arccos_lt_pi.2 (by norm_num)

lemma pi_div_two_lt_θr : π / 2 < θr := by
  rw [θr]; by_contra h
  have := arccos_le_pi_div_two.1 (not_lt.1 h); linarith

lemma θr_obtuse : π / 2 < θr ∧ θr < π := ⟨pi_div_two_lt_θr, θr_lt_pi⟩

lemma tan_half_θr : tan (θr / 2) = 5 / 2 := by
  have h := tan_half_mul' pi_div_two_lt_θr θr_lt_pi
  rw [cos_θr, sin_θr] at h
  linarith

lemma kappa3Sq_θr : kappa3Sq θr = 923 / 1600 := by
  unfold kappa3Sq; rw [cos_θr, sin_θr]; norm_num

lemma K₀_θr : K₀ θr = -(1491 / 640) := by
  unfold K₀; rw [cos_θr, sin_θr]; norm_num

lemma bb_θr : bb θr = 71 / 58 := by unfold bb; rw [cos_θr]; norm_num

lemma dd_θr : dd θr = 13 / 58 := by unfold dd; rw [cos_θr]; norm_num

/-- `G₃(θr)` in closed form in the switching angle `t₁`: the hyperbolic functions are
eliminated by the matching equation. -/
theorem G3_θr_eq : G3 θr = 3654 * θr / 2262 - 6177 * threePhaseAngle θr / 2262 + 3480 / 2262 +
    (3446 - 6554 * cos (threePhaseAngle θr)) / (2262 * sin (threePhaseAngle θr)) := by
  obtain ⟨hθ1, hθ2⟩ := θr_obtuse
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have hk := kappa3Sq_θr
  rw [G3_eq_Rc hθ1 hθ2 (by rw [hk]; norm_num) (by rw [hk]; norm_num)]
  set t := threePhaseAngle θr with ht
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hg := gI_lam3 hst.ne' (sin_pos' hθ1 hθ2).ne' (one_add_cos_pos hθ1 hθ2).ne'
    (tan_half_mul' hθ1 hθ2)
  rw [tan_half_θr, sin_θr, bb_θr] at hg
  have e1 : θr - t - θr / 2 = θr / 2 - t := by ring
  have e2 : t - θr / 2 = -(θr / 2 - t) := by ring
  have hC2 := Theta3.kSq_mul_C₂ θr (θr / 2 - t)
  rw [hk] at hC2
  simp only [Theta3.Rc, pcoef, Ecoef, Dcoef, P2c, hc]
  rw [e1, e2, Theta3.C₀_neg', Theta3.S₁_neg', hk, K₀_θr, tan_half_θr, sin_θr, cos_θr, cos_sub, sin_sub, cos_θr,
    sin_θr]
  unfold Pm Dm at hz
  rw [bb_θr, dd_θr, sin_θr] at hz
  rw [← ht]
  have hC : 0 < C₀ θr (θr / 2 - t) := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith)
  generalize C₀ θr (θr / 2 - t) = C at hC hC2 hz ⊢
  generalize S₁ θr (θr / 2 - t) = S at hz ⊢
  generalize C₂ θr (θr / 2 - t) = C2 at hC2 ⊢
  generalize gI θr (lam3 θr t) t = γ at hg ⊢
  have huv := sin_sq_add_cos_sq t
  generalize cos t = u at hg hz huv ⊢
  generalize hv : sin t = v at hg hz hst huv ⊢
  have : C2 = (C - 1) * 1600 / 923 := by linarith
  subst this
  field_simp
  linear_combination
    (-319145416412160 * (1000 * C * u - 400 * C * v - 52 * S * u - 130 * S * v + 2523 * S)) * hg +
    (1423879550146560 * (52 * u + 130 * v - 2523)) * hz +
    (-453186491305267200 * C) * huv

lemma cos_07610_ge : (21 / 29 : ℝ) ≤ cos 0.7610 := by
  have := cos_ge_six (x := (0.7610 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma cos_07611_le : cos 0.7611 ≤ (21 / 29 : ℝ) := by
  have := cos_le_eight (x := (0.7611 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma θr_eq : θr = π - arccos (21 / 29) := by rw [θr, arccos_neg]

lemma θr_le : θr ≤ π - 0.7610 := by
  have : (0.7610 : ℝ) ≤ arccos (21 / 29) :=
    calc (0.7610 : ℝ) = arccos (cos 0.7610) :=
          (arccos_cos (by norm_num) (by linarith [pi_gt_three])).symm
      _ ≤ arccos (21 / 29) := arccos_le_arccos cos_07610_ge
  rw [θr_eq]; linarith

lemma θr_ge : π - 0.7611 ≤ θr := by
  have : arccos (21 / 29) ≤ (0.7611 : ℝ) :=
    calc arccos (21 / 29) ≤ arccos (cos 0.7611) := arccos_le_arccos cos_07611_le
      _ = 0.7611 := arccos_cos (by norm_num) (by linarith [pi_gt_three])
  rw [θr_eq]; linarith

lemma θr_mem : θr ∈ threePhaseRange :=
  ⟨arccos_le_arccos (by norm_num), arccos_le_arccos (by norm_num)⟩

lemma cos_r052_le : cos 0.52 ≤ (0.86785 : ℝ) := by
  have := cos_le_four (x := (0.52 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma cos_r052_ge : (0.86781 : ℝ) ≤ cos 0.52 := by
  have := cos_ge_six (x := (0.52 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma sin_r052_ge : (0.49688 : ℝ) ≤ sin 0.52 := by
  have := sin_ge_seven (x := (0.52 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma sin_r052_le : sin 0.52 ≤ (0.49689 : ℝ) := by
  have := sin_le_five (x := (0.52 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma cos_04935_le : cos 0.4935 ≤ (0.88071 : ℝ) := by
  have := cos_le_four (x := (0.4935 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma cos_04935_ge : (0.88068 : ℝ) ≤ cos 0.4935 := by
  have := cos_ge_six (x := (0.4935 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma sin_04935_ge : (0.47371 : ℝ) ≤ sin 0.4935 := by
  have := sin_ge_seven (x := (0.4935 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma sin_04935_le : sin 0.4935 ≤ (0.47372 : ℝ) := by
  have := sin_le_five (x := (0.4935 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma Pm_θr_052_neg : Pm θr 0.52 < 0 := by
  obtain ⟨hθ1, hθ2⟩ := θr_obtuse
  have hb1 := θr_le
  have hb2 := θr_ge
  have hpi := pi_lt_d6
  have hpi' := pi_gt_d6
  set h := θr / 2 - 0.52 with hh
  have hh0 : 0.6702 ≤ h := by rw [hh]; linarith
  have hh1 : h ≤ 0.6703 := by rw [hh]; linarith
  have hC : 0 < C₀ θr h := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith [pi_gt_three])
  have hP := S₁_ge_pade hθ1 hθ2 (h := h) (by linarith) (by linarith [pi_gt_three])
  rw [kappa3Sq_θr] at hP
  have hρ : 0.61 * C₀ θr h ≤ S₁ θr h := by
    have : 0.61 * (3 + 923 / 1600 * h ^ 2) ≤ 3 * h := by
      nlinarith [mul_nonneg (sub_nonneg.2 hh0) (sub_nonneg.2 hh1)]
    nlinarith
  have c1 := cos_r052_le
  have c2 := cos_r052_ge
  have s1 := sin_r052_ge
  have s2 := sin_r052_le
  unfold Pm Dm
  rw [bb_θr, dd_θr, sin_θr, ← hh]
  set W := 71 / 58 * cos 0.52 - 1 / 2 - 20 / 29 * sin 0.52 with hW
  have hW1 : W ≤ 0.2197 := by rw [hW]; linarith
  have hneg : W * (13 / 58) - 20 / 29 * sin 0.52 ≤ -0.2934 := by rw [hW]; linarith
  have k1 : (W * (13 / 58) - 20 / 29 * sin 0.52) * S₁ θr h ≤
      (W * (13 / 58) - 20 / 29 * sin 0.52) * (0.61 * C₀ θr h) :=
    mul_le_mul_of_nonpos_left hρ (by linarith)
  have k2 : (W * (13 / 58) - 20 / 29 * sin 0.52) * (0.61 * C₀ θr h) ≤
      -0.2934 * (0.61 * C₀ θr h) :=
    mul_le_mul_of_nonneg_right hneg (by positivity)
  have k3 := mul_le_mul_of_nonneg_right hW1 hC.le
  linarith

lemma t₁_θr_lt : threePhaseAngle θr < 0.52 := by
  obtain ⟨hθ1, hθ2⟩ := θr_obtuse
  have hspec := threePhaseAngle_spec hθ1 hθ2
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 hspec
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := Pm_pos_of_lt_root hθ1 hθ2 hspec (by norm_num) hlt
    linarith [Pm_θr_052_neg]
  · rw [← heq] at hz; linarith [Pm_θr_052_neg]

lemma Pm_θr_04935_pos : 0 < Pm θr 0.4935 := by
  obtain ⟨hθ1, hθ2⟩ := θr_obtuse
  have hb1 := θr_le
  have hb2 := θr_ge
  have hpi := pi_lt_d6
  have hpi' := pi_gt_d6
  set h := θr / 2 - 0.4935 with hh
  have hh0 : 0.6967 ≤ h := by rw [hh]; linarith
  have hh1 : h ≤ 0.6968 := by rw [hh]; linarith
  have hC : 0 < C₀ θr h := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith [pi_gt_three])
  have hP := S₁_le_pade2 hθ1 hθ2 (by rw [kappa3Sq_θr]; norm_num) (h := h) (by linarith)
    (by linarith [pi_gt_three])
  rw [kappa3Sq_θr] at hP
  have hρ : S₁ θr h ≤ 0.6386 * C₀ θr h := by
    have h15 : 0 < 15 + 6 * (923 / 1600) * h ^ 2 := by positivity
    have : h * (15 + 923 / 1600 * h ^ 2) ≤ 0.6386 * (15 + 6 * (923 / 1600) * h ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hh0) (sub_nonneg.2 hh1)]
    have := mul_le_mul_of_nonneg_right this hC.le
    nlinarith
  have c1 := cos_04935_le
  have c2 := cos_04935_ge
  have s1 := sin_04935_ge
  have s2 := sin_04935_le
  unfold Pm Dm
  rw [bb_θr, dd_θr, sin_θr, ← hh]
  set W := 71 / 58 * cos 0.4935 - 1 / 2 - 20 / 29 * sin 0.4935 with hW
  have hW1 : 0.2513 ≤ W := by rw [hW]; linarith
  have hneg : -0.2704 ≤ W * (13 / 58) - 20 / 29 * sin 0.4935 := by rw [hW]; linarith
  have hneg' : W * (13 / 58) - 20 / 29 * sin 0.4935 ≤ 0 := by rw [hW]; linarith
  have k1 : (W * (13 / 58) - 20 / 29 * sin 0.4935) * (0.6386 * C₀ θr h) ≤
      (W * (13 / 58) - 20 / 29 * sin 0.4935) * S₁ θr h :=
    mul_le_mul_of_nonpos_left hρ hneg'
  have k2 : -0.2704 * (0.6386 * C₀ θr h) ≤
      (W * (13 / 58) - 20 / 29 * sin 0.4935) * (0.6386 * C₀ θr h) :=
    mul_le_mul_of_nonneg_right hneg (by positivity)
  have k3 := mul_le_mul_of_nonneg_right hW1 hC.le
  linarith

lemma t₁_θr_gt : 0.4935 < threePhaseAngle θr := by
  obtain ⟨hθ1, hθ2⟩ := θr_obtuse
  have hspec := threePhaseAngle_spec hθ1 hθ2
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 hspec
  have hb2 := θr_ge
  have hpi' := pi_gt_d6
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := Pm_neg_of_root_lt hθ1 hθ2 hspec (by linarith) hlt
    linarith [Pm_θr_04935_pos]
  · rw [heq] at hz; linarith [Pm_θr_04935_pos]

/-- The numerator of `G₃(θr) − M` as a function of the switching angle. -/
def Fr (M t : ℝ) : ℝ :=
  3446 - 6554 * cos t + 2262 * sin t * (3654 * θr / 2262 + 3480 / 2262 - M - 6177 * t / 2262)

lemma hasDerivAt_Fr (M t : ℝ) : HasDerivAt (Fr M)
    (6554 * sin t + 2262 * (cos t * (3654 * θr / 2262 + 3480 / 2262 - M - 6177 * t / 2262) +
      sin t * (-(6177 / 2262)))) t := by
  have h1 := ((hasDerivAt_cos t).const_mul 6554).const_sub 3446
  have h2 := ((hasDerivAt_sin t).const_mul 2262).mul
    (((hasDerivAt_id' t).const_mul (6177 / 2262)).const_sub (3654 * θr / 2262 + 3480 / 2262 - M))
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    |>.congr_deriv ?_
  · simp only [Fr, Pi.add_apply, Pi.mul_apply]; ring
  · ring

lemma Fr_monotoneOn {M : ℝ} (hM : M ≤ 2) : MonotoneOn (Fr M) (Icc 0 0.52) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x _ => (hasDerivAt_Fr M x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_Fr M x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Fr M x).deriv]
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_gt_three])
    have hc := cos_nonneg_of_mem_Icc (x := x)
      ⟨by linarith [hx.1, pi_gt_three], by linarith [hx.2, pi_gt_three]⟩
    have := θr_ge
    have := pi_gt_d6
    have hQ : 0 ≤ 3654 * θr / 2262 + 3480 / 2262 - M - 6177 * x / 2262 := by linarith [hx.2]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2262) hc) hQ
    linarith

lemma Fr_two_052_neg : Fr 2 0.52 < 0 := by
  unfold Fr
  have := θr_le
  have := θr_ge
  have := pi_lt_d6
  have := pi_gt_d6
  have c2 := cos_r052_ge
  have s2 := sin_r052_le
  have hQ : 3654 * θr / 2262 + 3480 / 2262 - 2 - 6177 * 0.52 / 2262 ≤ 1.96404 := by linarith
  have hQ0 : 0 ≤ 3654 * θr / 2262 + 3480 / 2262 - 2 - 6177 * 0.52 / 2262 := by linarith
  have : sin 0.52 * (3654 * θr / 2262 + 3480 / 2262 - 2 - 6177 * 0.52 / 2262) ≤
      0.49689 * 1.96404 := mul_le_mul s2 hQ hQ0 (by norm_num)
  linarith

lemma Fr_low_04935_pos : 0 < Fr 1.859 0.4935 := by
  unfold Fr
  have := θr_ge
  have := pi_gt_d6
  have c1 := cos_04935_le
  have s1 := sin_04935_ge
  have hQ : 2.1772 ≤ 3654 * θr / 2262 + 3480 / 2262 - 1.859 - 6177 * 0.4935 / 2262 := by
    linarith
  have : 0.47371 * 2.1772 ≤
      sin 0.4935 * (3654 * θr / 2262 + 3480 / 2262 - 1.859 - 6177 * 0.4935 / 2262) :=
    mul_le_mul s1 hQ (by norm_num) (by linarith)
  linarith

theorem G3_θr_lt : G3 θr < 2 := by
  obtain ⟨hθ1, hθ2⟩ := θr_obtuse
  obtain ⟨⟨h0, hh⟩, -⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have ht := t₁_θr_lt
  have hF := ((Fr_monotoneOn le_rfl) ⟨h0.le, ht.le⟩ ⟨by norm_num, le_rfl⟩ ht.le).trans_lt
    Fr_two_052_neg
  have hst : 0 < sin (threePhaseAngle θr) := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rw [G3_θr_eq]
  unfold Fr at hF
  have : (3446 - 6554 * cos (threePhaseAngle θr)) / (2262 * sin (threePhaseAngle θr)) <
      2 - (3654 * θr / 2262 - 6177 * threePhaseAngle θr / 2262 + 3480 / 2262) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

theorem G3_θr_gt : 1.859 < G3 θr := by
  obtain ⟨hθ1, hθ2⟩ := θr_obtuse
  obtain ⟨⟨h0, hh⟩, -⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have ht := t₁_θr_gt
  have ht' := t₁_θr_lt
  have hF := Fr_low_04935_pos.trans_le
    ((Fr_monotoneOn (by norm_num)) ⟨by norm_num, by norm_num⟩ ⟨h0.le, ht'.le⟩ ht.le)
  have hst : 0 < sin (threePhaseAngle θr) := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rw [G3_θr_eq]
  unfold Fr at hF
  have : 1.859 - (3654 * θr / 2262 - 6177 * threePhaseAngle θr / 2262 + 3480 / 2262) <
      (3446 - 6554 * cos (threePhaseAngle θr)) / (2262 * sin (threePhaseAngle θr)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

/-! ## The bound `T(θr) < 1.859` -/

theorem Tarea_θr_lt : Tarea θr < 1.859 := by
  obtain ⟨hθ1, hθ2⟩ := θr_obtuse
  have hA : Teardrop.Angle θr := ⟨hθ1.le, hθ2⟩
  have hγ : π - θr ≤ 0.7611 := by linarith [θr_ge]
  have hγ0 : 0 ≤ π - θr := by linarith
  have hσ : 1.8643 < Teardrop.sigmaHat θr ∧ Teardrop.sigmaHat θr < 1.8644 := by
    unfold Teardrop.sigmaHat
    rw [cos_θr]
    constructor
    · rw [lt_sqrt (by norm_num)]; norm_num
    · rw [sqrt_lt' (by norm_num)]; norm_num
  have hX : Teardrop.X θr ≤ 1.0288 := by
    unfold Teardrop.X
    rw [sin_θr, div_le_iff₀ (by norm_num)]
    have : (π - θr) * Teardrop.sigmaHat θr ≤ 0.7611 * 1.8644 :=
      mul_le_mul hγ hσ.2.le (by linarith) (by norm_num)
    linarith
  have hX0 : 0 ≤ Teardrop.X θr := by
    unfold Teardrop.X
    rw [sin_θr]
    have := mul_nonneg hγ0 (by linarith : (0 : ℝ) ≤ Teardrop.sigmaHat θr)
    positivity
  have hsX : sin (Teardrop.X θr) ≤ 0.85692 := by
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_three])
      hX
    have h5 := sin_le_five (x := (1.0288 : ℝ)) (by norm_num)
    norm_num at h5
    linarith
  have hsX0 : 0 ≤ sin (Teardrop.X θr) :=
    sin_nonneg_of_nonneg_of_le_pi hX0 (by linarith [pi_gt_three])
  have hcX : 0.51581 ≤ cos (Teardrop.X θr) := by
    have := cos_le_cos_of_nonneg_of_le_pi hX0 (by linarith [pi_gt_three]) hX
    have h6 := cos_ge_six (x := (1.0288 : ℝ)) (by norm_num)
    norm_num at h6
    linarith
  set A := Teardrop.sigmaHat θr * cos (Teardrop.X θr) with hAdef
  have hAl : 1.8643 * 0.51581 ≤ A := mul_le_mul hσ.1.le hcX (by norm_num) (by linarith)
  unfold Tarea
  rw [cos_θr, sin_θr]
  have e1 : (π - θr) / (2 + -(21 / 29)) ≤ 0.59655 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hD : 0 < 4 * (20 / 29) * (2 + -(21 / 29)) *
      (A + (2 + -(21 / 29)) * sin (Teardrop.X θr)) := by
    have : 0 < A := by linarith
    positivity
  have e2 : ((2 + -(21 / 29)) * (1 - 2 * -(21 / 29)) * Teardrop.sigmaHat θr *
        cos (Teardrop.X θr) + (4 - 4 * -(21 / 29) - (-(21 / 29)) ^ 2 - 2 * (-(21 / 29)) ^ 3) *
        sin (Teardrop.X θr)) /
      (4 * (20 / 29) * (2 + -(21 / 29)) * (A + (2 + -(21 / 29)) * sin (Teardrop.X θr))) <
      1.26245 := by
    rw [div_lt_iff₀ hD]
    have : (2 + -(21 / 29)) * (1 - 2 * -(21 / 29)) * Teardrop.sigmaHat θr *
        cos (Teardrop.X θr) = (2 + -(21 / 29)) * (1 - 2 * -(21 / 29)) * A := by
      rw [hAdef]; ring
    rw [this]
    norm_num
    linarith
  linarith

/-! ## `3π/4 < θr < θc` and `T(θc) < 2` -/

/-- `θr < θc`: the gap `G₃ − T` is positive at `θr` and decreases (Theorem 13.6.1(e),
Lemma 14.3.2). -/
theorem θr_lt_θc : θr < θc := by
  have hG := g3StrictAnti
  by_contra hle
  push Not at hle
  have h0 := G3_θc hG
  have hgap : Tarea θr < G3 θr := Tarea_θr_lt.trans G3_θr_gt
  rcases hle.lt_or_eq with hlt | heq
  · have := gap_strictAntiOn hG (θc_mem hG) θr_mem hlt
    simp only at this
    linarith
  · rw [heq] at h0
    linarith

/-- `3π/4 < θr`: `cos θr = −21/29 < −√2/2 = cos (3π/4)`. -/
lemma three_pi_div_four_lt_θr : 3 * π / 4 < θr := by
  obtain ⟨hθ1, hθ2⟩ := θr_obtuse
  by_contra hle
  push Not at hle
  have h := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) hle
  have e : cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  rw [e, cos_θr] at h
  have : √2 < 1.4143 := by rw [sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **`3π/4 < θc`** (part of (15.27)). -/
theorem three_pi_div_four_lt_θc : 3 * π / 4 < θc := three_pi_div_four_lt_θr.trans θr_lt_θc

/-- **`T(θc) < 2`** (part of (15.27)): `T(θc) = G₃(θc) < G₃(θr) < 2`. -/
theorem Tarea_θc_lt_two : Tarea θc < 2 := by
  have hG := g3StrictAnti
  have h := hG θr_mem (θc_mem hG) θr_lt_θc
  rw [← G3_θc hG]
  linarith [G3_θr_lt]

/-- **(15.27)** in full: `Obtuse.Bounds1527`. -/
theorem bounds1527 : Obtuse.Bounds1527 :=
  ⟨three_pi_div_four_lt_θc, θc_lt_thetaPlus, sqrt_lt_Tarea_θc, Tarea_θc_lt_two,
    sin_thetaPlus_lt_sin_θc, sin_thetaPlus, two_thirds_lt_sqrt⟩

end Obtuse.PatternI

end AngledSofa
