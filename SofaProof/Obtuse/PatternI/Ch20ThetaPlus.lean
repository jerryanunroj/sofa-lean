import SofaProof.Theta3.Gap
import SofaProof.Obtuse.PatternI.Ch20Overlap
import SofaProof.ObtuseFive.TrigTaylor

/-!
# The bound `θc < θ₊` (part of (15.27))

(15.27) asks for `θc < θ₊ = arccos (−(√3 − 1))`, that is `|cos θc| < h₊ = √3 − 1`. The margin is
thin: `θc ≈ 136.67°`, `θ₊ ≈ 137.06°`. We compare the three-phase area and the teardrop at the
angle `θp = arccos(−460/629) ≈ 137.00°`. Its sine is `429/629` and `tan(θp/2) = 33/13` is
rational, so every constant of the middle phase is rational. The method is that of
`Ch20SinThetaC.lean` (the bound `θc < θq`).

* `G3_θp_eq`: `G₃(θp)` in closed form in the switching angle `t₁`, with the hyperbolic
  functions eliminated by the matching equation.
* `t₁_θp_lt`: `t₁(θp) < 0.504`, from the sign of the residual and the Padé bound on `S₁`.
* `G3_θp_lt`: `G₃(θp) < 1.876` (numerically `1.86609…`).
* `Tarea_θp_gt`: `T(θp) > 1.876` (numerically `1.88039…`).
* `θc_lt_θp`, from Theorem 13.6.1(e) (`ThreePhaseMatch.g3StrictAnti`).
* `θc_lt_thetaPlus : θc < θ₊`, since `460/629 < √3 − 1`.
* The algebraic parts of (15.27): `sin_thetaPlus : sin θ₊ = √(2√3 − 3)`,
  `two_thirds_lt_sqrt : 2/3 < √(2√3 − 3)`, and `sin_thetaPlus_lt_sin_θc : sin θ₊ < sin θc`.
-/

noncomputable section
namespace AngledSofa
open Real Set
namespace Obtuse.PatternI
open ThreePhaseMatch Theta3 ObtuseFive

/-- The comparison angle `θp = arccos(−460/629)`: `sin θp = 429/629`, `tan(θp/2) = 33/13`. -/
def θp : ℝ := arccos (-(460 / 629))

lemma cos_θp : cos θp = -(460 / 629) := cos_arccos (by norm_num) (by norm_num)

lemma sin_θp : sin θp = 429 / 629 := by
  rw [θp, sin_arccos, show (1 : ℝ) - (-(460 / 629)) ^ 2 = (429 / 629) ^ 2 by norm_num]
  exact sqrt_sq (by norm_num)

lemma θp_lt_pi : θp < π := arccos_lt_pi.2 (by norm_num)

lemma pi_div_two_lt_θp : π / 2 < θp := by
  rw [θp]; by_contra h
  have := arccos_le_pi_div_two.1 (not_lt.1 h); linarith

lemma θp_obtuse : π / 2 < θp ∧ θp < π := ⟨pi_div_two_lt_θp, θp_lt_pi⟩

lemma tan_half_θp : tan (θp / 2) = 33 / 13 := by
  have h := tan_half_mul' pi_div_two_lt_θp θp_lt_pi
  rw [cos_θp, sin_θp] at h
  linarith

lemma kappa3Sq_θp : kappa3Sq θp = 150253 / 245388 := by
  unfold kappa3Sq; rw [cos_θp, sin_θp]; norm_num

lemma K₀_θp : K₀ θp = -(178135 / 72501) := by
  unfold K₀; rw [cos_θp, sin_θp]; norm_num

lemma bb_θp : bb θp = 1549 / 1258 := by unfold bb; rw [cos_θp]; norm_num

lemma dd_θp : dd θp = 291 / 1258 := by unfold dd; rw [cos_θp]; norm_num

/-- `G₃(θp)` in closed form in the switching angle `t₁`: the hyperbolic functions are
eliminated by the matching equation. -/
theorem G3_θp_eq : G3 θp = 578680 * θp / 366078 - 974321 * threePhaseAngle θp / 366078 +
    539682 / 366078 +
    (545894 - 1035334 * cos (threePhaseAngle θp)) / (366078 * sin (threePhaseAngle θp)) := by
  obtain ⟨hθ1, hθ2⟩ := θp_obtuse
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have hk := kappa3Sq_θp
  rw [G3_eq_Rc hθ1 hθ2 (by rw [hk]; norm_num) (by rw [hk]; norm_num)]
  set t := threePhaseAngle θp with ht
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hg := gI_lam3 hst.ne' (sin_pos' hθ1 hθ2).ne' (one_add_cos_pos hθ1 hθ2).ne'
    (tan_half_mul' hθ1 hθ2)
  rw [tan_half_θp, sin_θp, bb_θp] at hg
  have e1 : θp - t - θp / 2 = θp / 2 - t := by ring
  have e2 : t - θp / 2 = -(θp / 2 - t) := by ring
  have hC2 := Theta3.kSq_mul_C₂ θp (θp / 2 - t)
  rw [hk] at hC2
  simp only [Theta3.Rc, pcoef, Ecoef, Dcoef, P2c, hc]
  rw [e1, e2, Theta3.C₀_neg', Theta3.S₁_neg', hk, K₀_θp, tan_half_θp, sin_θp, cos_θp, cos_sub, sin_sub, cos_θp,
    sin_θp]
  unfold Pm Dm at hz
  rw [bb_θp, dd_θp, sin_θp] at hz
  rw [← ht]
  have hC : 0 < C₀ θp (θp / 2 - t) := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith)
  generalize C₀ θp (θp / 2 - t) = C at hC hC2 hz ⊢
  generalize S₁ θp (θp / 2 - t) = S at hz ⊢
  generalize C₂ θp (θp / 2 - t) = C2 at hC2 ⊢
  generalize gI θp (lam3 θp t) t = γ at hg ⊢
  have huv := sin_sq_add_cos_sq t
  generalize cos t = u at hg hz huv ⊢
  generalize hv : sin t = v at hg hz hst huv ⊢
  have : C2 = (C - 1) * 245388 / 150253 := by linarith
  subst this
  field_simp
  linear_combination
    (-31771435666125861204891678 *
      (311454 * C * u - 122694 * C * v - 16393 * S * u - 41613 * S * v + 791282 * S)) * hg +
    (137348680646001145689875364 * (16393 * u + 41613 * v - 791282)) * hz +
    (-14075190800193082275823881837492 * C) * huv

/-! ## Numerical facts -/

/-- The Taylor upper bound of degree eight for `cos`. -/
theorem cos_le_eight {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have := nonneg_of_hasDerivAt
    (g := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t)
    (g' := fun t => -t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 + sin t)
    (fun t => by
      have := (((((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub ((hasDerivAt_pow 6 t).div_const 720)).fun_add
        ((hasDerivAt_pow 8 t).div_const 40320)).fun_sub (hasDerivAt_cos t))
      exact this.congr_deriv (by simp; ring))
    (by simp) (fun t ht => by have := sin_ge_seven ht; linarith) hx
  linarith

lemma cos_07505_ge : (460 / 629 : ℝ) ≤ cos 0.7505 := by
  have := cos_ge_six (x := (0.7505 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma cos_07506_le : cos 0.7506 ≤ (460 / 629 : ℝ) := by
  have := cos_le_eight (x := (0.7506 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma θp_eq : θp = π - arccos (460 / 629) := by rw [θp, arccos_neg]

lemma arccos_460_629_ge : (0.7505 : ℝ) ≤ arccos (460 / 629) := by
  calc (0.7505 : ℝ) = arccos (cos 0.7505) :=
        (arccos_cos (by norm_num) (by linarith [pi_gt_three])).symm
    _ ≤ arccos (460 / 629) := arccos_le_arccos cos_07505_ge

lemma arccos_460_629_le : arccos (460 / 629) ≤ (0.7506 : ℝ) := by
  calc arccos (460 / 629) ≤ arccos (cos 0.7506) := arccos_le_arccos cos_07506_le
    _ = 0.7506 := arccos_cos (by norm_num) (by linarith [pi_gt_three])

lemma θp_le : θp ≤ π - 0.7505 := by rw [θp_eq]; linarith [arccos_460_629_ge]

lemma θp_ge : π - 0.7506 ≤ θp := by rw [θp_eq]; linarith [arccos_460_629_le]

lemma cos_0504_ge : (0.87565 : ℝ) ≤ cos 0.504 := by
  have := cos_ge_six (x := (0.504 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma cos_0504_le : cos 0.504 ≤ (0.87569 : ℝ) := by
  have := cos_le_four (x := (0.504 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma sin_0504_ge : (0.48293 : ℝ) ≤ sin 0.504 := by
  have := sin_ge_seven (x := (0.504 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

lemma sin_0504_le : sin 0.504 ≤ (0.48294 : ℝ) := by
  have := sin_le_five (x := (0.504 : ℝ)) (by norm_num)
  norm_num at this ⊢; linarith

/-! ## The matching root at `θp` -/

lemma Pm_θp_0504_neg : Pm θp 0.504 < 0 := by
  obtain ⟨hθ1, hθ2⟩ := θp_obtuse
  have hb1 := θp_le
  have hb2 := θp_ge
  have hpi := pi_lt_d6
  have hpi' := pi_gt_d6
  set h := θp / 2 - 0.504 with hh
  have hh0 : 0.6914 ≤ h := by rw [hh]; linarith
  have hh1 : h ≤ 0.6916 := by rw [hh]; linarith
  have hC : 0 < C₀ θp h := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith [pi_gt_three])
  have hP := S₁_ge_pade hθ1 hθ2 (h := h) (by linarith) (by linarith [pi_gt_three])
  rw [kappa3Sq_θp] at hP
  have hρ : 0.629 * C₀ θp h ≤ S₁ θp h := by
    have : 0.629 * (3 + 150253 / 245388 * h ^ 2) ≤ 3 * h := by
      nlinarith [mul_nonneg (sub_nonneg.2 hh0) (sub_nonneg.2 hh1)]
    nlinarith
  have c1 := cos_0504_le
  have c2 := cos_0504_ge
  have s1 := sin_0504_ge
  have s2 := sin_0504_le
  unfold Pm Dm
  rw [bb_θp, dd_θp, sin_θp, ← hh]
  set W := 1549 / 1258 * cos 0.504 - 1 / 2 - 429 / 629 * sin 0.504 with hW
  have hW1 : W ≤ 0.2489 := by rw [hW]; linarith
  have hneg : W * (291 / 1258) - 429 / 629 * sin 0.504 ≤ -0.2718 := by rw [hW]; linarith
  have k1 : (W * (291 / 1258) - 429 / 629 * sin 0.504) * S₁ θp h ≤
      (W * (291 / 1258) - 429 / 629 * sin 0.504) * (0.629 * C₀ θp h) :=
    mul_le_mul_of_nonpos_left hρ (by linarith)
  have k2 : (W * (291 / 1258) - 429 / 629 * sin 0.504) * (0.629 * C₀ θp h) ≤
      -0.2718 * (0.629 * C₀ θp h) :=
    mul_le_mul_of_nonneg_right hneg (by positivity)
  have k3 := mul_le_mul_of_nonneg_right hW1 hC.le
  linarith

lemma t₁_θp_lt : threePhaseAngle θp < 0.504 := by
  obtain ⟨hθ1, hθ2⟩ := θp_obtuse
  have hspec := threePhaseAngle_spec hθ1 hθ2
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 hspec
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := Pm_pos_of_lt_root hθ1 hθ2 hspec (by norm_num) hlt
    linarith [Pm_θp_0504_neg]
  · rw [← heq] at hz; linarith [Pm_θp_0504_neg]

/-! ## The bound `G₃(θp) < 1.876` -/

/-- The numerator of `G₃(θp) − 1.876` as a function of the switching angle. -/
def Fp (t : ℝ) : ℝ :=
  545894 - 1035334 * cos t +
    366078 * sin t * (578680 * θp / 366078 + 539682 / 366078 - 1.876 - 974321 * t / 366078)

lemma hasDerivAt_Fp (t : ℝ) : HasDerivAt Fp
    (1035334 * sin t + 366078 * (cos t *
      (578680 * θp / 366078 + 539682 / 366078 - 1.876 - 974321 * t / 366078) +
      sin t * (-(974321 / 366078)))) t := by
  have h1 := ((hasDerivAt_cos t).const_mul 1035334).const_sub 545894
  have h2 := ((hasDerivAt_sin t).const_mul 366078).mul
    (((hasDerivAt_id' t).const_mul (974321 / 366078)).const_sub
      (578680 * θp / 366078 + 539682 / 366078 - 1.876))
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    |>.congr_deriv ?_
  · simp only [Fp, Pi.add_apply, Pi.mul_apply]; ring
  · ring

lemma Fp_monotoneOn : MonotoneOn Fp (Icc 0 0.504) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x _ => (hasDerivAt_Fp x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_Fp x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Fp x).deriv]
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_gt_three])
    have hc := cos_nonneg_of_mem_Icc (x := x)
      ⟨by linarith [hx.1, pi_gt_three], by linarith [hx.2, pi_gt_three]⟩
    have := θp_ge
    have := pi_gt_d6
    have hQ : 0 ≤ 578680 * θp / 366078 + 539682 / 366078 - 1.876 - 974321 * x / 366078 := by
      linarith [hx.2]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 366078) hc) hQ
    linarith

lemma Fp_0504_neg : Fp 0.504 < 0 := by
  unfold Fp
  have := θp_le
  have := θp_ge
  have := pi_lt_d6
  have := pi_gt_d6
  have c2 := cos_0504_ge
  have s2 := sin_0504_le
  have hQ : 578680 * θp / 366078 + 539682 / 366078 - 1.876 - 974321 * 0.504 / 366078 ≤
      2.03658 := by linarith
  have hQ0 : 0 ≤ 578680 * θp / 366078 + 539682 / 366078 - 1.876 - 974321 * 0.504 / 366078 := by
    linarith
  have : sin 0.504 * (578680 * θp / 366078 + 539682 / 366078 - 1.876 - 974321 * 0.504 / 366078)
      ≤ 0.48294 * 2.03658 :=
    mul_le_mul s2 hQ hQ0 (by norm_num)
  linarith

theorem G3_θp_lt : G3 θp < 1.876 := by
  obtain ⟨hθ1, hθ2⟩ := θp_obtuse
  obtain ⟨⟨h0, hh⟩, -⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have ht := t₁_θp_lt
  have hF := (Fp_monotoneOn ⟨h0.le, ht.le⟩ ⟨by norm_num, le_rfl⟩ ht.le).trans_lt Fp_0504_neg
  have hst : 0 < sin (threePhaseAngle θp) := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rw [G3_θp_eq]
  unfold Fp at hF
  have : (545894 - 1035334 * cos (threePhaseAngle θp)) / (366078 * sin (threePhaseAngle θp)) <
      1.876 - (578680 * θp / 366078 - 974321 * threePhaseAngle θp / 366078 + 539682 / 366078) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-! ## The bound `T(θp) > 1.876` -/

theorem Tarea_θp_gt : 1.876 < Tarea θp := by
  obtain ⟨hθ1, hθ2⟩ := θp_obtuse
  have hA : Teardrop.Angle θp := ⟨hθ1.le, hθ2⟩
  have hγ : 0.7505 ≤ π - θp := by linarith [θp_le]
  have hσ : 1.8614 < Teardrop.sigmaHat θp ∧ Teardrop.sigmaHat θp < 1.8615 := by
    unfold Teardrop.sigmaHat
    rw [cos_θp]
    constructor
    · rw [lt_sqrt (by norm_num)]; norm_num
    · rw [sqrt_lt' (by norm_num)]; norm_num
  have hX : 1.0241 ≤ Teardrop.X θp := by
    unfold Teardrop.X
    rw [sin_θp, le_div_iff₀ (by norm_num)]
    have : 0.7505 * 1.8614 ≤ (π - θp) * Teardrop.sigmaHat θp :=
      mul_le_mul hγ hσ.1.le (by norm_num) (by linarith [θp_lt_pi])
    linarith
  have hXu := hA.X_le_pi_div_two
  have hsX : 0.85424 ≤ sin (Teardrop.X θp) := by
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hXu hX
    have h7 := sin_ge_seven (x := (1.0241 : ℝ)) (by norm_num)
    norm_num at h7
    linarith
  have hcX : cos (Teardrop.X θp) ≤ 0.51988 := by
    have := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) hX
    have h8 := cos_le_eight (x := (1.0241 : ℝ)) (by norm_num)
    norm_num at h8
    linarith
  have hcX0 := hA.cos_X_nonneg
  set A := Teardrop.sigmaHat θp * cos (Teardrop.X θp) with hAdef
  have hAu : A ≤ 1.8615 * 0.51988 := mul_le_mul hσ.2.le hcX hcX0 (by norm_num)
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) hcX0
  unfold Tarea
  rw [cos_θp, sin_θp]
  have e1 : 0.59154 ≤ (π - θp) / (2 + -(460 / 629)) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hD : 0 < 4 * (429 / 629) * (2 + -(460 / 629)) *
      (A + (2 + -(460 / 629)) * sin (Teardrop.X θp)) := by
    have : 0 < sin (Teardrop.X θp) := by linarith
    positivity
  have e2 : 1.285 < ((2 + -(460 / 629)) * (1 - 2 * -(460 / 629)) * Teardrop.sigmaHat θp *
        cos (Teardrop.X θp) + (4 - 4 * -(460 / 629) - (-(460 / 629)) ^ 2 - 2 * (-(460 / 629)) ^ 3) *
        sin (Teardrop.X θp)) /
      (4 * (429 / 629) * (2 + -(460 / 629)) * (A + (2 + -(460 / 629)) * sin (Teardrop.X θp))) := by
    rw [lt_div_iff₀ hD]
    have : (2 + -(460 / 629)) * (1 - 2 * -(460 / 629)) * Teardrop.sigmaHat θp *
        cos (Teardrop.X θp) = (2 + -(460 / 629)) * (1 - 2 * -(460 / 629)) * A := by
      rw [hAdef]; ring
    rw [this]
    norm_num
    linarith
  linarith

/-! ## `θc < θp < θ₊` -/

lemma θp_mem : θp ∈ threePhaseRange :=
  ⟨arccos_le_arccos (by norm_num), arccos_le_arccos (by norm_num)⟩

/-- `θc < θp = arccos(−460/629)`, from Theorem 13.6.1(e) and the comparison at `θp`. -/
theorem θc_lt_θp : θc < θp := by
  have hG := g3StrictAnti
  by_contra hle
  push Not at hle
  have h0 := G3_θc hG
  have hgap : G3 θp < Tarea θp := G3_θp_lt.trans Tarea_θp_gt
  rcases hle.lt_or_eq with hlt | heq
  · have := gap_strictAntiOn hG θp_mem (θc_mem hG) hlt
    simp only at this
    linarith
  · rw [← heq] at h0
    linarith

lemma sqrt_three_bounds : (1.732 : ℝ) < √3 ∧ √3 < 1.7321 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

/-- `θp ≤ θ₊`: `460/629 < √3 − 1`. -/
lemma θp_le_thetaPlus : θp ≤ Obtuse.thetaPlus := by
  unfold θp Obtuse.thetaPlus
  apply arccos_le_arccos
  have : (1089 / 629 : ℝ) < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  linarith

/-- **`θc < θ₊`** (part of (15.27)): `|cos θc| < h₊ = √3 − 1`. -/
theorem θc_lt_thetaPlus : θc < Obtuse.thetaPlus := θc_lt_θp.trans_le θp_le_thetaPlus

/-- `θ₊ ∈ (π/2, π)`. -/
lemma thetaPlus_mem : π / 2 < Obtuse.thetaPlus ∧ Obtuse.thetaPlus < π := by
  have h3 := sqrt_three_bounds
  unfold Obtuse.thetaPlus
  constructor
  · by_contra h
    have := arccos_le_pi_div_two.1 (not_lt.1 h); linarith
  · exact arccos_lt_pi.2 (by linarith)

/-- `sin θ₊ = √(2√3 − 3)` (part of (15.27)). -/
theorem sin_thetaPlus : sin Obtuse.thetaPlus = √(2 * √3 - 3) := by
  unfold Obtuse.thetaPlus
  rw [sin_arccos]
  congr 1
  have := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith

/-- `2/3 < √(2√3 − 3)` (part of (15.27)). -/
theorem two_thirds_lt_sqrt : (2 / 3 : ℝ) < √(2 * √3 - 3) := by
  have h3 := sqrt_three_bounds
  rw [lt_sqrt (by norm_num)]
  nlinarith

/-- `sin θ₊ < sin θc` (part of (15.27)): `π/2 < θc < θ₊ < π`. -/
theorem sin_thetaPlus_lt_sin_θc : sin Obtuse.thetaPlus < sin θc := by
  have h1 := θc_lt_thetaPlus
  obtain ⟨-, h4⟩ := thetaPlus_mem
  have h2 : π / 2 < θc := by
    have := two_pi_div_three_lt_θc g3StrictAnti
    linarith [pi_pos]
  rw [← sin_pi_sub Obtuse.thetaPlus, ← sin_pi_sub θc]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

end Obtuse.PatternI

end AngledSofa
