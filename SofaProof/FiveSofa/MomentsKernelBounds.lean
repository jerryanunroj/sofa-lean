import SofaProof.FiveSofa.MomentsKernel
import SofaProof.ObtuseFive.TrigTaylor

/-!
# Further kernel bounds of Section 16.1 ((16.1.4)–(16.1.6))

For a contact length `0 < L ≤ π/2` (in the application `L ≤ 0.966`) we prove:

* the derivatives and endpoint values of `W_L` and `K_L`;
* `W_L ≥ 0` and `W_L` decreases, `K_L ≥ 0`, and `W_L - K_L ≥ 0` decreases (the observation on
  `W_L - K_L` in the proof of Lemma 16.1.2);
* the lower comparison `x (L - x) / L ≤ K_L(x)` of (16.1.4) and its mass `L²/6 ≤ k_L`
  ((16.1.5));
* the two monotone-ratio properties used in the weighted comparisons of the proof of
  Lemma 16.1.2: `q(x)/x²` decreases (`RatioSq`, the centroid bound (16.1.6)), and `q(x)/sin x`
  decreases (`RatioSin`), for the weights `q = K_L, W_L, 1 - W_L, W_L - K_L` as needed;
* the numerical bounds `k_L < 1/6` and `m_L < 1/3` for `L ≤ 0.966` ((16.1.5)).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace Moments

open Real Set intervalIntegral

/-! ### Two elementary trigonometric inequalities -/

/-- Concavity of the sine on `[0, π]`: `x sin y ≤ y sin x` for `0 ≤ x ≤ y ≤ π`. -/
theorem mul_sin_le_mul_sin {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) :
    x * sin y ≤ y * sin x := by
  rcases eq_or_lt_of_le (hx.trans hxy) with h | h
  · have hx0 : x = 0 := by linarith
    simp [hx0, ← h]
  · have hc := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩) (show y ∈ Icc 0 π from ⟨h.le, hy⟩)
      (show (0 : ℝ) ≤ 1 - x / y by rw [sub_nonneg, div_le_one h]; exact hxy)
      (div_nonneg hx h.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hc
    rw [div_mul_cancel₀ _ h.ne'] at hc
    have := mul_le_mul_of_nonneg_left hc h.le
    rw [← mul_assoc, mul_div_cancel₀ _ h.ne'] at this
    linarith

/-- `t cos t ≤ sin t` on `[0, π/2]`, i.e. `t ≤ tan t`. -/
theorem mul_cos_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : t * cos t ≤ sin t := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h, cos_pi_div_two, mul_zero]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  · have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
    have := le_tan h0 h
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at this
    exact this

/-- The Taylor bound `cos x ≤ 1 - x²/2 + x⁴/24 - x⁶/720 + x⁸/8!` for `x ≥ 0`. -/
theorem cos_le_eight {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have := ObtuseFive.nonneg_of_hasDerivAt
    (g := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t)
    (g' := fun t => -t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 + sin t)
    (fun t => by
      have := ((((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub ((hasDerivAt_pow 6 t).div_const 720)).fun_add
        ((hasDerivAt_pow 8 t).div_const 40320)).fun_sub (hasDerivAt_cos t)
      exact this.congr_deriv (by simp; ring))
    (by simp) (fun t ht => by have := ObtuseFive.sin_ge_seven ht; linarith) hx
  linarith

/-! ### The kernels: derivatives, endpoint values, signs -/

variable {L : ℝ}

theorem hasDerivAt_WL (L x : ℝ) : HasDerivAt (WL L) (-sin x / (1 - cos L)) x := by
  have := ((hasDerivAt_cos x).sub_const (cos L)).div_const (1 - cos L)
  exact this

theorem hasDerivAt_KL (L x : ℝ) :
    HasDerivAt (KL L) (cos x - sin x * (cos (L / 2) / sin (L / 2))) x := by
  have := (hasDerivAt_sin x).sub (((hasDerivAt_cos x).const_sub 1).mul_const
    (cos (L / 2) / sin (L / 2)))
  exact this.congr_deriv (by ring)

theorem continuous_WL (L : ℝ) : Continuous (WL L) := by unfold WL; fun_prop

theorem continuous_KL (L : ℝ) : Continuous (KL L) := by unfold KL; fun_prop

theorem WL_zero (h0 : 0 < L) (h1 : L ≤ π) : WL L 0 = 1 := by
  rw [WL, cos_zero, div_self (one_sub_cos_pos h0 h1).ne']

theorem WL_self (L : ℝ) : WL L L = 0 := by simp [WL]

theorem KL_zero (L : ℝ) : KL L 0 = 0 := by simp [KL]

theorem KL_self (h0 : 0 < L) (h1 : L ≤ π) : KL L L = 0 := by
  rw [KL_eq h0 h1]; simp

theorem WL_nonneg (h0 : 0 < L) (h1 : L ≤ π) {x : ℝ} (hx : x ∈ Icc 0 L) : 0 ≤ WL L x :=
  div_nonneg (by linarith [cos_le_cos_of_nonneg_of_le_pi hx.1 h1 hx.2])
    (one_sub_cos_pos h0 h1).le

theorem WL_le_one (h0 : 0 < L) (h1 : L ≤ π) (x : ℝ) : WL L x ≤ 1 := by
  rw [WL, div_le_one (one_sub_cos_pos h0 h1)]; linarith [cos_le_one x]

theorem WL_anti (h0 : 0 < L) (h1 : L ≤ π) : AntitoneOn (WL L) (Icc 0 L) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right
    (by linarith [cos_le_cos_of_nonneg_of_le_pi hx.1 (hy.2.trans h1) hxy])
    (one_sub_cos_pos h0 h1).le

theorem KL_nonneg (h0 : 0 < L) (h1 : L ≤ π) {x : ℝ} (hx : x ∈ Icc 0 L) : 0 ≤ KL L x := by
  rw [KL_eq h0 h1]
  have a := sin_nonneg_of_nonneg_of_le_pi (x := x / 2) (by linarith [hx.1])
    (by linarith [hx.2, pi_pos])
  have b := sin_nonneg_of_nonneg_of_le_pi (x := (L - x) / 2) (by linarith [hx.2])
    (by linarith [hx.1, pi_pos])
  have c := sin_half_pos h0 h1
  positivity

/-- `cot (L/2) (1 - cos L) = sin L`. -/
theorem cot_mul_one_sub_cos (h0 : 0 < L) (h1 : L ≤ π) :
    cos (L / 2) / sin (L / 2) * (1 - cos L) = sin L := by
  have hs := (sin_half_pos h0 h1).ne'
  have e1 : sin L = 2 * sin (L / 2) * cos (L / 2) := by rw [← sin_two_mul]; ring_nf
  rw [one_sub_cos_eq L, e1]
  field_simp

/-- **`W_L - K_L` decreases on `[0, L]`** for `L ≤ π/2` (proof of Lemma 16.1.2): its
derivative is `-(1 - sin L) sin x / (1 - cos L) - cos x ≤ 0`. -/
theorem WK_anti (h0 : 0 < L) (h1 : L ≤ π / 2) :
    AntitoneOn (fun x => WL L x - KL L x) (Icc 0 L) := by
  have hL : L ≤ π := by linarith [pi_pos]
  have hc := one_sub_cos_pos h0 hL
  have hd : ∀ x, HasDerivAt (fun x => WL L x - KL L x)
      (-sin x / (1 - cos L) - (cos x - sin x * (cos (L / 2) / sin (L / 2)))) x :=
    fun x => (hasDerivAt_WL L x).sub (hasDerivAt_KL L x)
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
    ((continuous_WL L).sub (continuous_KL L)).continuousOn
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_pos])
  have hcx : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  have hcot : cos (L / 2) / sin (L / 2) * (1 - cos L) ≤ 1 := by
    rw [cot_mul_one_sub_cos h0 hL]; exact sin_le_one L
  have : sin x * (cos (L / 2) / sin (L / 2)) ≤ sin x / (1 - cos L) := by
    rw [le_div_iff₀ hc, mul_assoc]
    nlinarith
  have e : -sin x / (1 - cos L) = -(sin x / (1 - cos L)) := by ring
  linarith

theorem WK_nonneg (h0 : 0 < L) (h1 : L ≤ π / 2) {x : ℝ} (hx : x ∈ Icc 0 L) :
    0 ≤ WL L x - KL L x := by
  have := WK_anti h0 h1 hx ⟨h0.le, le_rfl⟩ hx.2
  simp only at this
  rw [WL_self, KL_self h0 (by linarith [pi_pos]), sub_zero] at this
  exact this

/-! ### The lower comparison for `K_L` and the mass `k_L ≥ L²/6` -/

/-- **(16.1.4), the lower comparison**: `x (L - x) / L ≤ K_L(x)` on `[0, L]`, from
`2/K_L(x) = cot (x/2) + cot ((L - x)/2)` and `cot t ≤ 1/t`. -/
theorem KL_ge (h0 : 0 < L) (h1 : L ≤ π) {x : ℝ} (hx : x ∈ Icc 0 L) :
    x * (L - x) / L ≤ KL L x := by
  rw [KL_eq h0 h1]
  set A := x / 2
  set B := (L - x) / 2
  have hA0 : 0 ≤ A := by simp only [A]; linarith [hx.1]
  have hB0 : 0 ≤ B := by simp only [B]; linarith [hx.2]
  have hA1 : A ≤ π / 2 := by simp only [A]; linarith [hx.2]
  have hB1 : B ≤ π / 2 := by simp only [B]; linarith [hx.1]
  have hAB : L / 2 = A + B := by simp only [A, B]; ring
  have hsL := sin_half_pos h0 h1
  rw [hAB, sin_add] at hsL ⊢
  have hsA := sin_nonneg_of_nonneg_of_le_pi hA0 (by linarith [pi_pos])
  have hsB := sin_nonneg_of_nonneg_of_le_pi hB0 (by linarith [pi_pos])
  have hcA := mul_cos_le_sin hA0 hA1
  have hcB := mul_cos_le_sin hB0 hB1
  have hx' : x = 2 * A := by simp only [A]; ring
  have hLx : L - x = 2 * B := by simp only [B]; ring
  have hL' : L = 2 * (A + B) := by linarith
  rw [div_le_div_iff₀ h0 hsL, hLx, hx', hL']
  have e1 : A * sin A * (B * cos B) ≤ A * sin A * sin B :=
    mul_le_mul_of_nonneg_left hcB (mul_nonneg hA0 hsA)
  have e2 : (A * cos A) * (B * sin B) ≤ sin A * (B * sin B) :=
    mul_le_mul_of_nonneg_right hcA (mul_nonneg hB0 hsB)
  nlinarith

theorem integral_quad (h0 : 0 < L) : ∫ x in (0 : ℝ)..L, x * (L - x) / L = L ^ 2 / 6 := by
  have e : (fun x : ℝ => x * (L - x) / L) = fun x => x - (1 / L) * x ^ 2 := by
    funext x; field_simp
  rw [e, intervalIntegral.integral_sub intervalIntegrable_id
    ((continuous_pow 2).intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  field_simp
  push_cast
  ring

/-- **`k_L ≥ L²/6`** ((16.1.5)). -/
theorem sixth_sq_le_kL (h0 : 0 < L) (h1 : L ≤ π) : L ^ 2 / 6 ≤ kL L := by
  rw [← integral_KL h0 h1, ← integral_quad h0]
  exact intervalIntegral.integral_mono_on h0.le
    ((by fun_prop : Continuous fun x : ℝ => x * (L - x) / L).intervalIntegrable _ _)
    ((continuous_KL L).intervalIntegrable _ _) fun x hx => KL_ge h0 h1 hx

theorem integral_WL (h0 : 0 < L) (h1 : L ≤ π) : ∫ x in (0 : ℝ)..L, WL L x = L - mL L := by
  have := integral_one_sub_WL h0 h1
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_WL L).intervalIntegrable _ _), integral_const] at this
  simp only [sub_zero, smul_eq_mul, mul_one] at this
  linarith

/-! ### Monotone ratios -/

/-- `q(x)/x²` decreases on `[0, L]` (in multiplied form). -/
def RatioSq (q : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → q y * x ^ 2 ≤ q x * y ^ 2

/-- `q(x)/sin x` decreases on `[0, L]` (in multiplied form). -/
def RatioSin (q : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → q y * sin x ≤ q x * sin y

/-- A nonnegative decreasing weight on `[0, L]`, `L ≤ π/2`, has both monotone ratios. -/
theorem ratio_of_anti {q : ℝ → ℝ} (h1 : L ≤ π / 2) (hq : AntitoneOn q (Icc 0 L))
    (hq0 : ∀ x ∈ Icc 0 L, 0 ≤ q x) : RatioSq q L ∧ RatioSin q L := by
  constructor
  · intro x y hx hxy hy
    have hxm : x ∈ Icc 0 L := ⟨hx, hxy.trans hy⟩
    have hym : y ∈ Icc 0 L := ⟨hx.trans hxy, hy⟩
    have h1 := hq hxm hym hxy
    have h2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    calc q y * x ^ 2 ≤ q x * x ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
      _ ≤ q x * y ^ 2 := mul_le_mul_of_nonneg_left h2 (hq0 x hxm)
  · intro x y hx hxy hy
    have hxm : x ∈ Icc 0 L := ⟨hx, hxy.trans hy⟩
    have hym : y ∈ Icc 0 L := ⟨hx.trans hxy, hy⟩
    have h1 := hq hxm hym hxy
    have h2 : sin x ≤ sin y :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hxy
    have h3 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
    calc q y * sin x ≤ q x * sin x := mul_le_mul_of_nonneg_right h1 h3
      _ ≤ q x * sin y := mul_le_mul_of_nonneg_left h2 (hq0 x hxm)

theorem ratio_WL (h0 : 0 < L) (h1 : L ≤ π / 2) : RatioSq (WL L) L ∧ RatioSin (WL L) L :=
  ratio_of_anti h1 (WL_anti h0 (by linarith [pi_pos])) fun _ hx =>
    WL_nonneg h0 (by linarith [pi_pos]) hx

theorem ratio_WK (h0 : 0 < L) (h1 : L ≤ π / 2) :
    RatioSq (fun x => WL L x - KL L x) L ∧ RatioSin (fun x => WL L x - KL L x) L :=
  ratio_of_anti h1 (WK_anti h0 h1) fun _ hx => WK_nonneg h0 h1 hx

/-- `K_L(x)/x²` decreases: `K_L(x)/x` is the product of the decreasing positive factors
`sin (x/2)/x` and `sin ((L - x)/2)`. -/
theorem ratioSq_KL (h0 : 0 < L) (h1 : L ≤ π) : RatioSq (KL L) L := by
  intro x y hx hxy hy
  rw [KL_eq h0 h1, KL_eq h0 h1]
  have hs := sin_half_pos h0 h1
  have hA : x / 2 * sin (y / 2) ≤ y / 2 * sin (x / 2) :=
    mul_sin_le_mul_sin (by linarith) (by linarith) (by linarith [pi_pos])
  have hB : sin ((L - y) / 2) ≤ sin ((L - x) / 2) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
      (by linarith)
  have hB0 : 0 ≤ sin ((L - y) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hy0 : 0 ≤ sin (y / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hC : x * sin ((L - y) / 2) ≤ y * sin ((L - x) / 2) :=
    mul_le_mul hxy hB hB0 (hx.trans hxy)
  have hA' : x * sin (y / 2) ≤ y * sin (x / 2) := by linarith
  have hD := mul_le_mul hA' hC (mul_nonneg hx hB0) (by nlinarith)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs]
  nlinarith

/-- `K_L(x)/sin x = 1 - tan (x/2) cot (L/2)` decreases. -/
theorem ratioSin_KL (h0 : 0 < L) (h1 : L ≤ π / 2) : RatioSin (KL L) L := by
  intro x y hx hxy hy
  have hL : L ≤ π := by linarith [pi_pos]
  have hcot : 0 ≤ cos (L / 2) / sin (L / 2) :=
    div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
      (sin_half_pos h0 hL).le
  have e1 : sin y = sin x * cos (y - x) + cos x * sin (y - x) := by
    rw [← sin_add]; ring_nf
  have e2 : cos y = cos x * cos (y - x) - sin x * sin (y - x) := by
    rw [← cos_add]; ring_nf
  have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  have hsd : 0 ≤ sin (y - x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hcx := cos_le_one x
  have hcd := cos_le_one (y - x)
  have hsc := sin_sq_add_cos_sq x
  have key : 0 ≤ (1 - cos y) * sin x - (1 - cos x) * sin y := by
    rw [e1, e2]
    have : (1 - (cos x * cos (y - x) - sin x * sin (y - x))) * sin x -
        (1 - cos x) * (sin x * cos (y - x) + cos x * sin (y - x)) =
        sin x * (1 - cos (y - x)) + sin (y - x) * (1 - cos x) := by
      linear_combination (sin (y - x)) * hsc
    rw [this]
    have := mul_nonneg hsx (sub_nonneg.2 hcd)
    have := mul_nonneg hsd (sub_nonneg.2 hcx)
    linarith
  unfold KL
  nlinarith [mul_nonneg hcot key]

/-- `(1 - W_L(x))/x² = (sin (x/2)/x)² / sin² (L/2)` decreases. -/
theorem ratioSq_one_sub_WL (h0 : 0 < L) (h1 : L ≤ π) : RatioSq (fun x => 1 - WL L x) L := by
  intro x y hx hxy hy
  simp only
  rw [one_sub_WL h0 h1, one_sub_WL h0 h1]
  have hs := sin_half_pos h0 h1
  have hA : x / 2 * sin (y / 2) ≤ y / 2 * sin (x / 2) :=
    mul_sin_le_mul_sin (by linarith) (by linarith) (by linarith [pi_pos])
  have hy0 : 0 ≤ sin (y / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hA' : x * sin (y / 2) ≤ y * sin (x / 2) := by linarith
  have h2 := pow_le_pow_left₀ (mul_nonneg hx hy0) hA' 2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-! ### Numerical bounds on the masses -/

/-- **`k_L < 1/6`** for `0 < L ≤ 0.966` ((16.1.5), "In particular `k_L < 1/6`"). -/
theorem kL_lt (h0 : 0 < L) (h1 : L ≤ 0.966) : kL L < 1 / 6 := by
  set h := L / 2 with hh
  have hL : L = 2 * h := by rw [hh]; ring
  have hh0 : 0 < h := by rw [hh]; linarith
  have hh1 : h ≤ 0.483 := by rw [hh]; linarith
  have hsin := ObtuseFive.sin_le_five hh0.le
  have hcos := ObtuseFive.cos_ge_six hh0.le
  have hs : 0 < sin h := sin_pos_of_pos_of_lt_pi hh0 (by linarith [pi_gt_three])
  have hpoly : 0 < 1 / 6 - (25 / 36) * h ^ 2 + (49 / 720) * h ^ 4 - h ^ 6 / 360 := by
    nlinarith [mul_pos hh0 hh0, pow_pos hh0 4, pow_pos hh0 6, mul_nonneg (sub_nonneg.2 hh1) hh0.le]
  have key : 11 / 6 * sin h < 2 * h * cos h := by
    have e1 : 11 / 6 * sin h ≤ 11 / 6 * (h - h ^ 3 / 6 + h ^ 5 / 120) := by linarith
    have e2 : 2 * h * (1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720) ≤ 2 * h * cos h :=
      mul_le_mul_of_nonneg_left hcos (by linarith)
    nlinarith
  rw [kL, ← hh, hL]
  rw [show 2 * h * (cos h / sin h) = 2 * h * cos h / sin h by ring, sub_lt_iff_lt_add,
    ← sub_lt_iff_lt_add', lt_div_iff₀ hs]
  linarith

/-- **`m_L < 1/3`** for `0 < L ≤ 0.966` ((16.1.5)). -/
theorem mL_lt (h0 : 0 < L) (h1 : L ≤ 0.966) : mL L < 1 / 3 := by
  have hL : L ≤ π := by linarith [pi_gt_three]
  have hc := one_sub_cos_pos h0 hL
  have hsin := ObtuseFive.sin_ge_seven h0.le
  have hcos := cos_le_eight h0.le
  have hpoly : 0 < 1 / 2 - L / 2 - L ^ 2 / 24 + L ^ 3 / 40 + L ^ 4 / 720 - L ^ 5 / 1680 -
      L ^ 6 / 40320 := by
    nlinarith [mul_pos h0 h0, mul_nonneg (sub_nonneg.2 h1) h0.le, pow_pos h0 3, pow_pos h0 4,
      pow_pos h0 5, mul_nonneg (mul_nonneg (sub_nonneg.2 h1) h0.le) h0.le]
  have hL2 : 0 < L ^ 2 := by positivity
  have key : 3 * (L - sin L) < 1 - cos L := by
    have : 3 * (L ^ 3 / 6 - L ^ 5 / 120 + L ^ 7 / 5040) <
        L ^ 2 / 2 - L ^ 4 / 24 + L ^ 6 / 720 - L ^ 8 / 40320 := by
      have := mul_pos hL2 hpoly
      nlinarith
    linarith
  rw [mL, div_lt_iff₀ hc]
  linarith

/-- `L ≤ 0.966` from `2 L < θ* = arccos (-7/20)`, i.e. `cos (2L) > -7/20`. -/
theorem le_of_cos_two_mul (h0 : 0 < L) (h1 : L < π / 2) (h : -(7 / 20) < cos (2 * L)) :
    L ≤ 0.966 := by
  by_contra hn
  push Not at hn
  have hc2 : cos (2 * L) = 2 * cos L ^ 2 - 1 := cos_two_mul L
  have hc0 : 0 ≤ cos L := cos_nonneg_of_mem_Icc ⟨by linarith, h1.le⟩
  have hc4 := ObtuseFive.cos_le_four h0.le
  have hL1 : L < 1.58 := by linarith [pi_lt_d2]
  have hsq : 0.966 ^ 2 < L ^ 2 := by nlinarith
  have hsq2 : L ^ 2 < 2.5 := by nlinarith
  have hP : 1 - L ^ 2 / 2 + L ^ 4 / 24 < 0.5697 := by
    nlinarith [mul_pos (sub_pos.2 hsq) (by nlinarith : (0 : ℝ) < 1 / 2 - (L ^ 2 + 0.966 ^ 2) / 24)]
  have : cos L < 0.5697 := by linarith
  nlinarith

end Moments

end FiveSofa

end AngledSofa
