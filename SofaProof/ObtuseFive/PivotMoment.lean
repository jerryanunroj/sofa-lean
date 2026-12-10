import SofaProof.ObtuseFive.JacobianO
import SofaProof.ObtuseFive.SharpTheta2
import SofaProof.FiveSofa.BoundsMain

/-!
# The moment matrix is invertible (Section 16.4.1 and Section 16.4.3)

Section 16.4.1 ("two nonzero pivots") and Section 16.4.3 ("the moment matrix is invertible")
use that the `(u, v)` block of the two moments is invertible. We prove this here at every
obtuse-type root with `ψ > θ/2` on `[π/2, θ₂)` (`momentPivotO`), with no hypothesis: in
particular no bound on `λ` is used. Only the domain conditions `0 < L < θ/2` of the root and
the bound `-cos θ < 7/20` on `[π/2, θ₂]` enter.

The arm `Y` is affine in the initial values `(u, v)`:
`Y(x) = Y₀(x) + v e^{-k x} - u E(x) / (2 s)`, with `k = cot θ` and
`E(x) = ∫₀ˣ e^{-k(x-y)} e^{k y} dy ≥ 0` (`Yw_affine`). So the moments are affine in `(u, v)`
and the moment matrix is explicit (`momDet_eq`):
`det = (-I_u J_v + I_v J_u)/(2s) + s I_v`, where `I_u, J_u` (resp. `I_v, J_v`) are the sine and
cosine moments of `E` (resp. `e^{-k x}`) over `[0, L]`. With `t = -k ∈ [0, 3/8]` and
`0 < L ≤ 1`, all four moments are nonnegative, `I_v ≥ 1 - cos L`, `I_u ≤ M (1 - cos L)` with
`M = L + t² L³/3 ≥ E` (from `e^z ≤ 1 + z + z²`), and `J_v ≤ L e^{t L} ≤ 1/(1 - t)`. Then
`2 s² I_v - I_u J_v ≥ (1 - cos L) (2 s² - (1 + t²/3)/(1 - t)) > 0`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

local notation "E3" => ℝ × ℝ × ℝ

/-! ## The arms are affine in the initial values -/

/-- The `u`-response kernel of the arm `g`: `E(x) = ∫₀ˣ e^{-k(x-y)} e^{k y} dy`. -/
def Ew (θ x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, exp (-(cos θ / sin θ) * (x - y)) * exp (cos θ / sin θ * y)

theorem continuous_fw (θ u : ℝ) : Continuous (fw θ u) := by
  have h := cd_fw (θ := θ) (Z := ℝ) (S := univ) isOpen_univ (U := fun _ => u)
    (X := fun x => x) contDiffOn_const contDiffOn_id
  exact (contDiffOn_univ.mp h).continuous

theorem continuous_Yw (θ u v : ℝ) : Continuous (Yw θ u v) := by
  have h := cd_Yw (θ := θ) (Z := ℝ) (S := univ) isOpen_univ (U := fun _ => u)
    (V := fun _ => v) (X := fun x => x) contDiffOn_const contDiffOn_const contDiffOn_id
  exact (contDiffOn_univ.mp h).continuous

theorem fw_affine (θ u x : ℝ) :
    fw θ u x = fw θ 0 x + sin θ * u * exp (cos θ / sin θ * x) := by
  simp only [fw, linODE, sub_zero]
  ring

theorem gw_affine {θ : ℝ} (hs : sin θ ≠ 0) (u v x : ℝ) :
    gw θ u v x = gw θ 0 0 x + sin θ * v * exp (-(cos θ / sin θ) * x) - u / 2 * Ew θ x := by
  have hc := continuous_fw θ 0
  have hi1 : IntervalIntegrable (fun y => exp (-(cos θ / sin θ) * (x - y)) *
      (1 / 2 - tan (θ / 2) / (2 * sin θ) - fw θ 0 y / (2 * sin θ))) MeasureTheory.volume 0 x := by
    apply Continuous.intervalIntegrable; fun_prop
  have hi2 : IntervalIntegrable (fun y => exp (-(cos θ / sin θ) * (x - y)) *
      exp (cos θ / sin θ * y)) MeasureTheory.volume 0 x := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint : (∫ y in (0 : ℝ)..x, exp (-(cos θ / sin θ) * (x - y)) *
      (1 / 2 - tan (θ / 2) / (2 * sin θ) - fw θ u y / (2 * sin θ))) =
      (∫ y in (0 : ℝ)..x, exp (-(cos θ / sin θ) * (x - y)) *
      (1 / 2 - tan (θ / 2) / (2 * sin θ) - fw θ 0 y / (2 * sin θ))) - u / 2 * Ew θ x := by
    rw [Ew, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 (hi2.const_mul _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [fw_affine θ u y]
    field_simp
    ring
  simp only [gw, linODE, sub_zero] at hint ⊢
  rw [hint]
  ring

theorem Yw_affine {θ : ℝ} (hs : sin θ ≠ 0) (u v x : ℝ) :
    Yw θ u v x = Yw θ 0 0 x + v * exp (-(cos θ / sin θ) * x) - u / (2 * sin θ) * Ew θ x := by
  unfold Yw
  rw [gw_affine hs u v x]
  field_simp
  ring

theorem continuous_Ew {θ : ℝ} (hs : sin θ ≠ 0) : Continuous (Ew θ) := by
  have h : Ew θ = fun x => 2 * sin θ * (Yw θ 0 0 x - Yw θ 1 0 x) := by
    funext x
    rw [Yw_affine hs 1 0 x]
    field_simp
    ring
  rw [h]
  have := continuous_Yw θ 0 0
  have := continuous_Yw θ 1 0
  fun_prop

/-! ## The moments are affine in the initial values -/

/-- The sine moment of `e^{-k x}` over `[0, L]`. -/
def Ivw (θ L : ℝ) : ℝ := ∫ x in (0 : ℝ)..L, exp (-(cos θ / sin θ) * x) * sin x

/-- The cosine moment of `e^{-k x}` over `[0, L]`. -/
def Jvw (θ L : ℝ) : ℝ := ∫ x in (0 : ℝ)..L, exp (-(cos θ / sin θ) * x) * cos x

/-- The sine moment of the kernel `E` over `[0, L]`. -/
def Iuw (θ L : ℝ) : ℝ := ∫ x in (0 : ℝ)..L, Ew θ x * sin x

/-- The cosine moment of the kernel `E` over `[0, L]`. -/
def Juw (θ L : ℝ) : ℝ := ∫ x in (0 : ℝ)..L, Ew θ x * cos x

theorem moment_affine {θ : ℝ} (hs : sin θ ≠ 0) (T : ℝ → ℝ) (hT : Continuous T) (L u v : ℝ) :
    (∫ x in (0 : ℝ)..L, Yw θ u v x * T x) =
      (∫ x in (0 : ℝ)..L, Yw θ 0 0 x * T x) +
        v * (∫ x in (0 : ℝ)..L, exp (-(cos θ / sin θ) * x) * T x) -
        u / (2 * sin θ) * ∫ x in (0 : ℝ)..L, Ew θ x * T x := by
  have hY := continuous_Yw θ 0 0
  have hE := continuous_Ew hs
  have h1 : IntervalIntegrable (fun x => Yw θ 0 0 x * T x) MeasureTheory.volume 0 L := by
    apply Continuous.intervalIntegrable; fun_prop
  have h2 : IntervalIntegrable (fun x => exp (-(cos θ / sin θ) * x) * T x)
      MeasureTheory.volume 0 L := by
    apply Continuous.intervalIntegrable; fun_prop
  have h3 : IntervalIntegrable (fun x => Ew θ x * T x) MeasureTheory.volume 0 L := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h1 (h2.const_mul _),
    ← intervalIntegral.integral_sub (h1.add (h2.const_mul _)) (h3.const_mul _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [Yw_affine hs u v x]
  ring

theorem MIw_affine {θ : ℝ} (hs : sin θ ≠ 0) (L u v : ℝ) :
    MIw θ (L, u, v) = MIw θ (L, 0, 0) + v * Ivw θ L - u / (2 * sin θ) * Iuw θ L := by
  simp only [MIw]
  exact moment_affine hs sin continuous_sin L u v

theorem MRw_affine {θ : ℝ} (hs : sin θ ≠ 0) (L u v : ℝ) :
    MRw θ (L, u, v) =
      MRw θ (L, 0, 0) + v * Jvw θ L - u / (2 * sin θ) * Juw θ L - sin θ * u := by
  simp only [MRw]
  rw [moment_affine hs cos continuous_cos L u v]
  unfold Jvw Juw
  ring

/-! ## The `(u, v)` derivatives of the moments -/

theorem fderiv_apply_of_line {f : E3 → ℝ} {w d : E3} (hf : DifferentiableAt ℝ f w) {A : ℝ}
    (h : ∀ r : ℝ, f (w + r • d) = f w + r * A) : fderiv ℝ f w d = A := by
  have hl : HasDerivAt (fun r : ℝ => w + r • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w
  have h1 : HasDerivAt (fun r : ℝ => f (w + r • d)) (fderiv ℝ f w d) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun r : ℝ => f w + r * A) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const A).const_add (f w)
  rw [show (fun r : ℝ => f (w + r • d)) = fun r => f w + r * A from funext h] at h1
  exact h1.unique h2

theorem line_u (w : E3) (r : ℝ) : w + r • ((0, 1, 0) : E3) = (w.1, w.2.1 + r, w.2.2) := by
  ext <;> simp

theorem line_v (w : E3) (r : ℝ) : w + r • ((0, 0, 1) : E3) = (w.1, w.2.1, w.2.2 + r) := by
  ext <;> simp

theorem fderiv_MIw_u {θ : ℝ} (hs : sin θ ≠ 0) (w : E3) :
    fderiv ℝ (MIw θ) w (0, 1, 0) = -(Iuw θ w.1 / (2 * sin θ)) := by
  refine fderiv_apply_of_line ((contDiff_MIw θ).differentiable (by norm_num) w) fun r => ?_
  rw [line_u, MIw_affine hs, MIw_affine hs w.1 w.2.1 w.2.2]
  ring

theorem fderiv_MIw_v {θ : ℝ} (hs : sin θ ≠ 0) (w : E3) :
    fderiv ℝ (MIw θ) w (0, 0, 1) = Ivw θ w.1 := by
  refine fderiv_apply_of_line ((contDiff_MIw θ).differentiable (by norm_num) w) fun r => ?_
  rw [line_v, MIw_affine hs, MIw_affine hs w.1 w.2.1 w.2.2]
  ring

theorem fderiv_MRw_u {θ : ℝ} (hs : sin θ ≠ 0) (w : E3) :
    fderiv ℝ (MRw θ) w (0, 1, 0) = -(Juw θ w.1 / (2 * sin θ)) - sin θ := by
  refine fderiv_apply_of_line ((contDiff_MRw θ).differentiable (by norm_num) w) fun r => ?_
  rw [line_u, MRw_affine hs, MRw_affine hs w.1 w.2.1 w.2.2]
  ring

theorem fderiv_MRw_v {θ : ℝ} (hs : sin θ ≠ 0) (w : E3) :
    fderiv ℝ (MRw θ) w (0, 0, 1) = Jvw θ w.1 := by
  refine fderiv_apply_of_line ((contDiff_MRw θ).differentiable (by norm_num) w) fun r => ?_
  rw [line_v, MRw_affine hs, MRw_affine hs w.1 w.2.1 w.2.2]
  ring

/-- **The moment matrix in closed form.** -/
theorem momDet_eq {θ : ℝ} (hs : sin θ ≠ 0) (w : E3) :
    momDet (fderiv ℝ (MIw θ) w) (fderiv ℝ (MRw θ) w) =
      (-(Iuw θ w.1) * Jvw θ w.1 + Ivw θ w.1 * Juw θ w.1) / (2 * sin θ) +
        sin θ * Ivw θ w.1 := by
  unfold momDet
  rw [fderiv_MIw_u hs, fderiv_MIw_v hs, fderiv_MRw_u hs, fderiv_MRw_v hs]
  field_simp
  ring

/-! ## Bounds on the four moments -/

/-- `∫₀ˣ (1 + t(x - 2y) + t²(x - 2y)²) dy = x + t² x³/3`. -/
theorem integral_quad_kernel (x t : ℝ) :
    ∫ y in (0 : ℝ)..x, (1 + t * (x - 2 * y) + t ^ 2 * (x - 2 * y) ^ 2) = x + t ^ 2 * x ^ 3 / 3 := by
  have hF : ∀ y, HasDerivAt (fun y : ℝ => y + t * (x * y - y ^ 2) - t ^ 2 * (x - 2 * y) ^ 3 / 6)
      (1 + t * (x - 2 * y) + t ^ 2 * (x - 2 * y) ^ 2) y := by
    intro y
    have h := ((hasDerivAt_id' y).add ((((hasDerivAt_id' y).const_mul x).sub
      (hasDerivAt_pow 2 y)).const_mul t)).sub
      (((((hasDerivAt_id' y).const_mul 2).const_sub x).pow 3).const_mul (t ^ 2) |>.div_const 6)
    exact h.congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

section Bounds

variable {θ t L : ℝ}

/-- The integrand of `E` is `e^{t(x - 2y)}` with `t = -cot θ`. -/
theorem Ew_eq (θ x : ℝ) :
    Ew θ x = ∫ y in (0 : ℝ)..x, exp (-(cos θ / sin θ) * (x - 2 * y)) := by
  unfold Ew
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [← exp_add]
  ring_nf

theorem Ew_nonneg (θ : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Ew θ x := by
  rw [Ew_eq]
  exact intervalIntegral.integral_nonneg hx fun y _ => (exp_pos _).le

theorem Ew_le (ht : t = -(cos θ / sin θ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) : Ew θ x ≤ x + t ^ 2 * x ^ 3 / 3 := by
  rw [Ew_eq, ← integral_quad_kernel x t]
  refine intervalIntegral.integral_mono_on hx
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun y hy => ?_
  have hz : |t * (x - 2 * y)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hy.1, hy.2]
  have h := abs_exp_sub_one_sub_id_le hz
  rw [abs_le] at h
  rw [← ht]
  nlinarith [h.2]

theorem Ivw_ge (ht : t = -(cos θ / sin θ)) (ht0 : 0 ≤ t) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    1 - cos L ≤ Ivw θ L := by
  have h : (∫ x in (0 : ℝ)..L, sin x) = 1 - cos L := by
    rw [integral_sin, cos_zero]
  rw [← h, Ivw]
  refine intervalIntegral.integral_mono_on hL0
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
  have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_gt_three])
  have he : 1 ≤ exp (-(cos θ / sin θ) * x) := by
    rw [← ht]; exact one_le_exp (mul_nonneg ht0 hx.1)
  nlinarith

theorem Iuw_nonneg (hL0 : 0 ≤ L) (hL1 : L ≤ 1) : 0 ≤ Iuw θ L :=
  intervalIntegral.integral_nonneg hL0 fun x hx =>
    mul_nonneg (Ew_nonneg θ hx.1)
      (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_gt_three]))

theorem Iuw_le (hs : sin θ ≠ 0) (ht : t = -(cos θ / sin θ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hL0 : 0 ≤ L) (hL1 : L ≤ 1) : Iuw θ L ≤ (L + t ^ 2 * L ^ 3 / 3) * (1 - cos L) := by
  have h : (∫ x in (0 : ℝ)..L, (L + t ^ 2 * L ^ 3 / 3) * sin x) =
      (L + t ^ 2 * L ^ 3 / 3) * (1 - cos L) := by
    rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero]
  have hE := continuous_Ew hs
  rw [← h, Iuw]
  refine intervalIntegral.integral_mono_on hL0
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
  have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_gt_three])
  have h1 := Ew_le ht ht0 ht1 hx.1 (hx.2.trans hL1)
  have h2 : x + t ^ 2 * x ^ 3 / 3 ≤ L + t ^ 2 * L ^ 3 / 3 := by
    have : x ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hx.1 hx.2 3
    nlinarith [sq_nonneg t, hx.2]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) hsx

theorem cos_nonneg_of_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ cos x :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith [pi_gt_three])

theorem Juw_nonneg (hL0 : 0 ≤ L) (hL1 : L ≤ 1) : 0 ≤ Juw θ L :=
  intervalIntegral.integral_nonneg hL0 fun _ hx =>
    mul_nonneg (Ew_nonneg θ hx.1) (cos_nonneg_of_le_one hx.1 (hx.2.trans hL1))

theorem Jvw_nonneg (hL0 : 0 ≤ L) (hL1 : L ≤ 1) : 0 ≤ Jvw θ L :=
  intervalIntegral.integral_nonneg hL0 fun _ hx =>
    mul_nonneg (exp_pos _).le (cos_nonneg_of_le_one hx.1 (hx.2.trans hL1))

theorem Jvw_le (ht : t = -(cos θ / sin θ)) (ht0 : 0 ≤ t) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    Jvw θ L ≤ L * exp (t * L) := by
  have h : (∫ _ in (0 : ℝ)..L, exp (t * L)) = L * exp (t * L) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [← h, Jvw]
  refine intervalIntegral.integral_mono_on hL0
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
  have hc0 := cos_nonneg_of_le_one hx.1 (hx.2.trans hL1)
  have hc1 := cos_le_one x
  have he : exp (-(cos θ / sin θ) * x) ≤ exp (t * L) := by
    rw [← ht]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 ht0)
  have he0 := exp_pos (-(cos θ / sin θ) * x)
  nlinarith

end Bounds

/-- **The moment matrix is positive** for `t = -cot θ ∈ [0, 3/8]`, `sin² θ > 351/400` and
`0 < L ≤ 1`. -/
theorem momDet_pos {θ : ℝ} (hs : 0 < sin θ) (ht0 : 0 ≤ -(cos θ / sin θ))
    (ht1 : -(cos θ / sin θ) ≤ 3 / 8) (hs2 : 351 / 400 < sin θ ^ 2) {w : E3} (hL0 : 0 < w.1)
    (hL1 : w.1 ≤ 1) :
    0 < momDet (fderiv ℝ (MIw θ) w) (fderiv ℝ (MRw θ) w) := by
  set t := -(cos θ / sin θ) with ht
  set L := w.1 with hL
  rw [momDet_eq hs.ne']
  have hS : 0 < 1 - cos L := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_gt_three]) hL0
    rw [cos_zero] at this
    linarith
  have hIv := Ivw_ge (θ := θ) ht ht0 hL0.le hL1
  have hIu0 := Iuw_nonneg (θ := θ) hL0.le hL1
  have hIu := Iuw_le hs.ne' ht ht0 (by linarith) hL0.le hL1
  have hJu := Juw_nonneg (θ := θ) hL0.le hL1
  have hJv0 := Jvw_nonneg (θ := θ) hL0.le hL1
  have hJv := Jvw_le ht ht0 hL0.le hL1
  -- `L e^{t L} ≤ e^{t} ≤ 1/(1 - t)`
  have he1 : exp (t * L) ≤ 1 / (1 - t) := by
    have h1 : exp (t * L) ≤ exp t := exp_le_exp.mpr (by nlinarith)
    exact h1.trans (exp_bound_div_one_sub_of_interval ht0 (by linarith))
  have hLe : L * exp (t * L) ≤ 1 / (1 - t) := by
    have := exp_pos (t * L)
    nlinarith
  have hM : L + t ^ 2 * L ^ 3 / 3 ≤ 1 + t ^ 2 / 3 := by
    have : L ^ 3 ≤ 1 := pow_le_one₀ hL0.le hL1
    nlinarith [sq_nonneg t]
  have hM0 : 0 ≤ L + t ^ 2 * L ^ 3 / 3 := by positivity
  -- `I_u J_v ≤ (1 + t²/3)(1 - cos L)/(1 - t)`
  have hprod : Iuw θ L * Jvw θ L ≤ (1 + t ^ 2 / 3) * (1 - cos L) * (1 / (1 - t)) := by
    calc Iuw θ L * Jvw θ L ≤ ((L + t ^ 2 * L ^ 3 / 3) * (1 - cos L)) * (1 / (1 - t)) :=
          mul_le_mul hIu (hJv.trans hLe) hJv0 (by positivity)
      _ ≤ (1 + t ^ 2 / 3) * (1 - cos L) * (1 / (1 - t)) := by
          gcongr
          linarith
  have h1t : 0 < 1 - t := by linarith
  have hkey : (1 + t ^ 2 / 3) * (1 / (1 - t)) < 2 * sin θ ^ 2 := by
    rw [mul_one_div, div_lt_iff₀ h1t]
    nlinarith
  have hmain : Iuw θ L * Jvw θ L < 2 * sin θ ^ 2 * Ivw θ L := by
    calc Iuw θ L * Jvw θ L ≤ (1 + t ^ 2 / 3) * (1 / (1 - t)) * (1 - cos L) := by
          linarith [hprod]
      _ < 2 * sin θ ^ 2 * (1 - cos L) := by gcongr
      _ ≤ 2 * sin θ ^ 2 * Ivw θ L := by gcongr
  have h2 : 0 < (-(Iuw θ L) * Jvw θ L + Ivw θ L * Juw θ L) / (2 * sin θ) + sin θ * Ivw θ L := by
    rw [div_add' _ _ _ (by positivity), lt_div_iff₀ (by positivity), zero_mul]
    nlinarith [mul_nonneg (hS.le.trans hIv) hJu]
  exact h2

/-- On `[π/2, θ₂)`: `t = -cot θ ∈ [0, 3/8]` and `sin² θ > 351/400`. -/
theorem trig_bounds_Ico {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) :
    0 < sin θ ∧ 0 ≤ -(cos θ / sin θ) ∧ -(cos θ / sin θ) ≤ 3 / 8 ∧ 351 / 400 < sin θ ^ 2 := by
  have hs := sin_pos_W (Ico_sub_W hθ)
  have hc0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1
    (by linarith [hθ.2, θ₂_lt_pi', pi_pos])
  have hc1 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2.le
  have hsc := sin_sq_add_cos_sq θ
  have hs2 : 351 / 400 < sin θ ^ 2 := by nlinarith
  refine ⟨hs, ?_, ?_, hs2⟩
  · rw [neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg hc0 hs.le
  · rw [neg_div', div_le_iff₀ hs]
    nlinarith

/-- **The moment matrix is invertible** (Section 16.4.1, "two nonzero pivots"; Section 16.4.3,
"the moment matrix is invertible"), with no hypothesis. -/
theorem momentPivotO : MomentPivotO := by
  intro θ hθ c hc hψ
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_bounds_Ico hθ
  have hL0 : 0 < (sig θ c).1 := by
    simp only [sig]; linarith [hc.2.2.1]
  have hL1 : (sig θ c).1 ≤ 1 := by
    simp only [sig]; linarith [hc.1, hθ.2, FiveSofa.θ₂_lt_two]
  exact (momDet_pos hs ht0 ht1 hs2 hL0 hL1).ne'

end AngledSofa.ObtuseFive
