import SofaProof.Theta3.Gap
import SofaProof.Obtuse.PatternI.Ch20Overlap

/-!
# The bound `sin θc > 2/3` (part of (15.27))

We compare the three-phase area and the teardrop at the angle `θq = arccos(−72/97)`. Its
sine `65/97` exceeds `2/3`, and `tan(θq/2) = 13/5` is rational, so every constant of the
middle phase is rational. Here `θq ≈ 2.40724`, about 137.92°, while the paper's crossing is
`θc ≈ 136.67°`.

* `G3_θq_eq`: `G₃(θq) = 72θq/47 − 241t₁/94 + 65/47 + (19777 − 37345 cos t₁)/(13677 sin t₁)`,
  with the hyperbolic functions eliminated by the matching equation (as in `Theta3.G3_β_eq`).
* `t₁_θq_lt`: `t₁(θq) < 0.52`, from the sign of the residual at `0.52` and the Padé bound on
  `S₁`.
* `G3_θq_lt`: `G₃(θq) < 1.89` (numerically `1.8623…`).
* `Tarea_θq_gt`: `T(θq) > 1.89` (numerically `1.9186…`).
* `θc_lt_θq`, from Theorem 13.6.1(e) (`ThreePhaseMatch.g3StrictAnti`) as in `Theta3.θc_lt_β`.
* `two_thirds_lt_sin_θc : 2/3 < sin θc`, hence `Lem2064overlap` and `Lem2065` outright.
-/

noncomputable section
namespace AngledSofa
open Real Set
namespace Obtuse.PatternI
open ThreePhaseMatch Theta3

/-- The comparison angle `θq = arccos(−72/97)`: `sin θq = 65/97`, `tan(θq/2) = 13/5`. -/
def θq : ℝ := arccos (-(72 / 97))

lemma cos_θq : cos θq = -(72 / 97) := cos_arccos (by norm_num) (by norm_num)

lemma sin_θq : sin θq = 65 / 97 := by
  rw [θq, sin_arccos, show (1 : ℝ) - (-(72 / 97)) ^ 2 = (65 / 97) ^ 2 by norm_num]
  exact sqrt_sq (by norm_num)

lemma θq_lt_pi : θq < π := arccos_lt_pi.2 (by norm_num)

lemma pi_div_two_lt_θq : π / 2 < θq := by
  rw [θq]; by_contra h
  have := arccos_le_pi_div_two.1 (not_lt.1 h); linarith

lemma θq_obtuse : π / 2 < θq ∧ θq < π := ⟨pi_div_two_lt_θq, θq_lt_pi⟩

lemma tan_half_θq : tan (θq / 2) = 13 / 5 := by
  have h := tan_half_mul' pi_div_two_lt_θq θq_lt_pi
  rw [cos_θq, sin_θq] at h
  linarith

lemma kappa3Sq_θq : kappa3Sq θq = 11327 / 16900 := by
  unfold kappa3Sq; rw [cos_θq, sin_θq]; norm_num

lemma K₀_θq : K₀ θq = -(72 * 169 * 241 * 97 / (2 * 194 * 274625)) := by
  unfold K₀; rw [cos_θq, sin_θq]; norm_num

lemma bb_θq : bb θq = 241 / 194 := by unfold bb; rw [cos_θq]; norm_num

lemma dd_θq : dd θq = 47 / 194 := by unfold dd; rw [cos_θq]; norm_num

theorem G3_θq_eq : G3 θq = 72 * θq / 47 - 241 * threePhaseAngle θq / 94 + 65 / 47 +
    (19777 - 37345 * cos (threePhaseAngle θq)) / (13677 * sin (threePhaseAngle θq)) := by
  obtain ⟨hθ1, hθ2⟩ := θq_obtuse
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have hk := kappa3Sq_θq
  rw [G3_eq_Rc hθ1 hθ2 (by rw [hk]; norm_num) (by rw [hk]; norm_num)]
  set t := threePhaseAngle θq with ht
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hg := gI_lam3 hst.ne' (sin_pos' hθ1 hθ2).ne' (one_add_cos_pos hθ1 hθ2).ne'
    (tan_half_mul' hθ1 hθ2)
  rw [tan_half_θq, sin_θq, bb_θq] at hg
  have e1 : θq - t - θq / 2 = θq / 2 - t := by ring
  have e2 : t - θq / 2 = -(θq / 2 - t) := by ring
  have hC2 := Theta3.kSq_mul_C₂ θq (θq / 2 - t)
  rw [hk] at hC2
  simp only [Theta3.Rc, pcoef, Ecoef, Dcoef, P2c, hc]
  rw [e1, e2, Theta3.C₀_neg', Theta3.S₁_neg', hk, K₀_θq, tan_half_θq, sin_θq, cos_θq, cos_sub, sin_sub, cos_θq,
    sin_θq]
  unfold Pm Dm at hz
  rw [bb_θq, dd_θq, sin_θq] at hz
  rw [← ht]
  have hC : 0 < C₀ θq (θq / 2 - t) := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith)
  generalize C₀ θq (θq / 2 - t) = C at hC hC2 hz ⊢
  generalize S₁ θq (θq / 2 - t) = S at hz ⊢
  generalize C₂ θq (θq / 2 - t) = C2 at hC2 ⊢
  generalize gI θq (lam3 θq t) t = γ at hg ⊢
  have huv := sin_sq_add_cos_sq t
  generalize cos t = u at hg hz huv ⊢
  generalize hv : sin t = v at hg hz hst huv ⊢
  have : C2 = (C - 1) * 16900 / 11327 := by linarith
  subst this
  field_simp
  linear_combination
    (-413431700991706891136077500 *
      (21970 * C * u - 8450 * C * v - 1175 * S * u - 3055 * S * v + 56454 * S)) * hg +
    (1706505318987045465540405000 * (1175 * u + 3055 * v - 56454)) * hz +
    (-12952815192070176899293308075000 * C) * huv

/-! ## Numerical facts -/

lemma cos_0733_ge : (72 / 97 : ℝ) ≤ cos 0.733 := by
  rw [cos_eq_sin_half]
  have h := sin_upper (x := (0.733 : ℝ) / 2) (by norm_num) (by norm_num)
  have h0 : 0 ≤ sin ((0.733 : ℝ) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])
  norm_num at h h0 ⊢
  nlinarith

lemma cos_0736_le : cos 0.736 ≤ (72 / 97 : ℝ) := by
  rw [cos_eq_sin_half]
  have h := sin_lower (x := (0.736 : ℝ) / 2) (by norm_num) (by norm_num)
  norm_num at h ⊢
  have h0 : (0 : ℝ) ≤ 823119746518 / 2288818359375 := by norm_num
  have := pow_le_pow_left₀ h0 h 2
  norm_num at this ⊢
  linarith

lemma θq_eq : θq = π - arccos (72 / 97) := by rw [θq, arccos_neg]

lemma arccos_72_97_ge : (0.733 : ℝ) ≤ arccos (72 / 97) := by
  calc (0.733 : ℝ) = arccos (cos 0.733) :=
        (arccos_cos (by norm_num) (by linarith [pi_gt_three])).symm
    _ ≤ arccos (72 / 97) := arccos_le_arccos cos_0733_ge

lemma arccos_72_97_le : arccos (72 / 97) ≤ (0.736 : ℝ) := by
  calc arccos (72 / 97) ≤ arccos (cos 0.736) := arccos_le_arccos cos_0736_le
    _ = 0.736 := arccos_cos (by norm_num) (by linarith [pi_gt_three])

lemma θq_le : θq ≤ π - 0.733 := by rw [θq_eq]; linarith [arccos_72_97_ge]

lemma θq_ge : π - 0.736 ≤ θq := by rw [θq_eq]; linarith [arccos_72_97_le]

lemma sin_026_bounds : (0.2570587 : ℝ) ≤ sin 0.26 ∧ sin 0.26 ≤ (0.2570826 : ℝ) := by
  have h1 := sin_lower (x := (0.26 : ℝ)) (by norm_num) (by norm_num)
  have h2 := sin_upper (x := (0.26 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h1 h2 ⊢
  constructor <;> linarith

lemma cos_052_ge : (0.86781 : ℝ) ≤ cos 0.52 := by
  rw [cos_eq_sin_half]
  obtain ⟨h1, h2⟩ := sin_026_bounds
  norm_num
  nlinarith

lemma cos_052_le : cos 0.52 ≤ (0.86785 : ℝ) := by
  rw [cos_eq_sin_half]
  obtain ⟨h1, h2⟩ := sin_026_bounds
  norm_num
  nlinarith

lemma sin_052_pos : 0 < sin 0.52 :=
  sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])

lemma sin_052_ge : (0.49682 : ℝ) ≤ sin 0.52 := by
  have := sin_sq_add_cos_sq (0.52 : ℝ)
  have h1 := cos_052_le
  have h2 := cos_052_ge
  have h0 := sin_052_pos
  nlinarith

lemma sin_052_le : sin 0.52 ≤ (0.49690 : ℝ) := by
  have := sin_sq_add_cos_sq (0.52 : ℝ)
  have h1 := cos_052_le
  have h2 := cos_052_ge
  have h0 := sin_052_pos
  nlinarith

/-! ## The matching root at `θq` -/

lemma Pm_θq_052_neg : Pm θq 0.52 < 0 := by
  obtain ⟨hθ1, hθ2⟩ := θq_obtuse
  have hb1 := θq_le
  have hb2 := θq_ge
  have hpi := pi_lt_d6
  have hpi' := pi_gt_d6
  set h := θq / 2 - 0.52 with hh
  have hh0 : 0.6827 ≤ h := by rw [hh]; linarith
  have hh1 : h ≤ 0.6843 := by rw [hh]; linarith
  have hC : 0 < C₀ θq h := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith [pi_gt_three])
  have hP := S₁_ge_pade hθ1 hθ2 (h := h) (by linarith) (by linarith [pi_gt_three])
  rw [kappa3Sq_θq] at hP
  have hρ : 0.618 * C₀ θq h ≤ S₁ θq h := by
    have : 0.618 * (3 + 11327 / 16900 * h ^ 2) ≤ 3 * h := by
      nlinarith [mul_nonneg (sub_nonneg.2 hh0) (sub_nonneg.2 hh1)]
    nlinarith
  have c1 := cos_052_le
  have c2 := cos_052_ge
  have s1 := sin_052_ge
  have s2 := sin_052_le
  unfold Pm Dm
  rw [bb_θq, dd_θq, sin_θq, ← hh]
  set W := 241 / 194 * cos 0.52 - 1 / 2 - 65 / 97 * sin 0.52 with hW
  have hW1 : W ≤ 0.24519 := by rw [hW]; linarith
  have hneg : W * (47 / 194) - 65 / 97 * sin 0.52 ≤ -0.2735 := by rw [hW]; linarith
  have k1 : (W * (47 / 194) - 65 / 97 * sin 0.52) * S₁ θq h ≤
      (W * (47 / 194) - 65 / 97 * sin 0.52) * (0.618 * C₀ θq h) :=
    mul_le_mul_of_nonpos_left hρ (by linarith)
  have k2 : (W * (47 / 194) - 65 / 97 * sin 0.52) * (0.618 * C₀ θq h) ≤
      -0.2735 * (0.618 * C₀ θq h) :=
    mul_le_mul_of_nonneg_right hneg (by positivity)
  have k3 := mul_le_mul_of_nonneg_right hW1 hC.le
  linarith

lemma t₁_θq_lt : threePhaseAngle θq < 0.52 := by
  obtain ⟨hθ1, hθ2⟩ := θq_obtuse
  have hspec := threePhaseAngle_spec hθ1 hθ2
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 hspec
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := Pm_pos_of_lt_root hθ1 hθ2 hspec (by norm_num) hlt
    linarith [Pm_θq_052_neg]
  · rw [← heq] at hz; linarith [Pm_θq_052_neg]

/-! ## The bound `G₃(θq) < 1.89` -/

/-- The numerator of `G₃(θq) − 1.89` as a function of the switching angle. -/
def Fq (t : ℝ) : ℝ :=
  19777 - 37345 * cos t + 13677 * sin t * (72 * θq / 47 + 65 / 47 - 1.89 - 241 * t / 94)

lemma hasDerivAt_Fq (t : ℝ) : HasDerivAt Fq
    (37345 * sin t + 13677 * (cos t * (72 * θq / 47 + 65 / 47 - 1.89 - 241 * t / 94) +
      sin t * (-(241 / 94)))) t := by
  have h1 := ((hasDerivAt_cos t).const_mul 37345).const_sub 19777
  have h2 := ((hasDerivAt_sin t).const_mul 13677).mul
    (((hasDerivAt_id' t).const_mul (241 / 94)).const_sub (72 * θq / 47 + 65 / 47 - 1.89))
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    |>.congr_deriv ?_
  · simp only [Fq, Pi.add_apply, Pi.mul_apply]; ring
  · ring

lemma Fq_monotoneOn : MonotoneOn Fq (Icc 0 0.52) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x _ => (hasDerivAt_Fq x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_Fq x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Fq x).deriv]
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_gt_three])
    have hc := cos_nonneg_of_mem_Icc (x := x)
      ⟨by linarith [hx.1, pi_gt_three], by linarith [hx.2, pi_gt_three]⟩
    have := θq_ge
    have := pi_gt_d6
    have hQ : 0 ≤ 72 * θq / 47 + 65 / 47 - 1.89 - 241 * x / 94 := by linarith [hx.2]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13677) hc) hQ
    linarith

lemma Fq_052_neg : Fq 0.52 < 0 := by
  unfold Fq
  have := θq_le
  have := θq_ge
  have := pi_lt_d6
  have := pi_gt_d6
  have c2 := cos_052_ge
  have s2 := sin_052_le
  have hQ : 72 * θq / 47 + 65 / 47 - 1.89 - 241 * 0.52 / 94 ≤ 1.84955 := by linarith
  have hQ0 : 0 ≤ 72 * θq / 47 + 65 / 47 - 1.89 - 241 * 0.52 / 94 := by linarith
  have : sin 0.52 * (72 * θq / 47 + 65 / 47 - 1.89 - 241 * 0.52 / 94) ≤ 0.49690 * 1.84955 :=
    mul_le_mul s2 hQ hQ0 (by norm_num)
  linarith

theorem G3_θq_lt : G3 θq < 1.89 := by
  obtain ⟨hθ1, hθ2⟩ := θq_obtuse
  obtain ⟨⟨h0, hh⟩, -⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have ht := t₁_θq_lt
  have hF := (Fq_monotoneOn ⟨h0.le, ht.le⟩ ⟨by norm_num, le_rfl⟩ ht.le).trans_lt Fq_052_neg
  have hst : 0 < sin (threePhaseAngle θq) := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rw [G3_θq_eq]
  unfold Fq at hF
  have : (19777 - 37345 * cos (threePhaseAngle θq)) / (13677 * sin (threePhaseAngle θq)) <
      1.89 - (72 * θq / 47 - 241 * threePhaseAngle θq / 94 + 65 / 47) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-! ## The bound `T(θq) > 1.89` -/

theorem Tarea_θq_gt : 1.89 < Tarea θq := by
  obtain ⟨hθ1, hθ2⟩ := θq_obtuse
  have hA : Teardrop.Angle θq := ⟨hθ1.le, hθ2⟩
  have hγ : 0.733 ≤ π - θq := by linarith [θq_le]
  have hσ : 1.857 < Teardrop.sigmaHat θq ∧ Teardrop.sigmaHat θq < 1.8572 := by
    unfold Teardrop.sigmaHat
    rw [cos_θq]
    constructor
    · rw [lt_sqrt (by norm_num)]; norm_num
    · rw [sqrt_lt' (by norm_num)]; norm_num
  have hX : 1 ≤ Teardrop.X θq := by
    unfold Teardrop.X
    rw [sin_θq, le_div_iff₀ (by norm_num)]
    have : 0.733 * 1.857 ≤ (π - θq) * Teardrop.sigmaHat θq :=
      mul_le_mul hγ hσ.1.le (by norm_num) (by linarith [θq_lt_pi])
    linarith
  have hXu := hA.X_le_pi_div_two
  have hsX : 0.8407 ≤ sin (Teardrop.X θq) := by
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hXu hX
    linarith [Theta3.sin_one_ge]
  have hcX : cos (Teardrop.X θq) ≤ 0.5414 := by
    have := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) hX
    linarith [Theta3.cos_one_le]
  have hcX0 := hA.cos_X_nonneg
  set A := Teardrop.sigmaHat θq * cos (Teardrop.X θq) with hAdef
  have hAu : A ≤ 1.8572 * 0.5414 := mul_le_mul hσ.2.le hcX hcX0 (by norm_num)
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) hcX0
  unfold Tarea
  rw [cos_θq, sin_θq]
  have e1 : 0.5827 ≤ (π - θq) / (2 + -(72 / 97)) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hD : 0 < 4 * (65 / 97) * (2 + -(72 / 97)) *
      (A + (2 + -(72 / 97)) * sin (Teardrop.X θq)) := by
    have : 0 < sin (Teardrop.X θq) := by linarith
    positivity
  have e2 : 1.31 < ((2 + -(72 / 97)) * (1 - 2 * -(72 / 97)) * Teardrop.sigmaHat θq *
        cos (Teardrop.X θq) + (4 - 4 * -(72 / 97) - (-(72 / 97)) ^ 2 - 2 * (-(72 / 97)) ^ 3) *
        sin (Teardrop.X θq)) /
      (4 * (65 / 97) * (2 + -(72 / 97)) * (A + (2 + -(72 / 97)) * sin (Teardrop.X θq))) := by
    rw [lt_div_iff₀ hD]
    have : (2 + -(72 / 97)) * (1 - 2 * -(72 / 97)) * Teardrop.sigmaHat θq *
        cos (Teardrop.X θq) = (2 + -(72 / 97)) * (1 - 2 * -(72 / 97)) * A := by
      rw [hAdef]; ring
    rw [this]
    norm_num
    linarith
  linarith

/-! ## `θc < θq` and `sin θc > 2/3` -/

lemma θq_mem : θq ∈ threePhaseRange :=
  ⟨arccos_le_arccos (by norm_num), arccos_le_arccos (by norm_num)⟩

/-- `θc < θq = arccos(−72/97)`, from Theorem 13.6.1(e) and the comparison at `θq`. -/
theorem θc_lt_θq : θc < θq := by
  have hG := g3StrictAnti
  by_contra hle
  push Not at hle
  have h0 := G3_θc hG
  have hgap : G3 θq < Tarea θq := G3_θq_lt.trans Tarea_θq_gt
  rcases hle.lt_or_eq with hlt | heq
  · have := gap_strictAntiOn hG θq_mem (θc_mem hG) hlt
    simp only at this
    linarith
  · rw [← heq] at h0
    linarith

/-- **`sin θc > 2/3`** (part of (15.27)): `sin θc > sin θq = 65/97 > 2/3`. -/
theorem two_thirds_lt_sin_θc : 2 / 3 < sin θc := by
  have h1 := θc_lt_θq
  have h2 : π / 2 < θc := by
    have := two_pi_div_three_lt_θc g3StrictAnti
    linarith [pi_pos]
  have h3 : sin θq < sin θc := by
    rw [← sin_pi_sub θq, ← sin_pi_sub θc]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [θq_lt_pi, pi_pos]) (by linarith)
      (by linarith)
  rw [sin_θq] at h3
  linarith

/-- **Lemma 20.6.4** (horizontal overlap), unconditionally. -/
theorem lem2064overlap : Lem2064overlap := lem2064overlap_of two_thirds_lt_sin_θc

/-- **Lemmas 20.6.4 and 20.6.5**, unconditionally. -/
theorem lem2065 : Lem2065 := lem2065_of_sin two_thirds_lt_sin_θc

end Obtuse.PatternI

end AngledSofa
