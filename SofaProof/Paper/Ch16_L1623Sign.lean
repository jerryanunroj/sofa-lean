import SofaProof.Paper.Ch16_L1623Lin

/-!
# Lemma 16.2.3, part 3: the comparison argument for `V_L < 0`

Fix the moment problem on the diagonal `d = L` (a `MomentSetup` with `d = L`), and write
`k = a/s`, `z(x) = ((1 + X(x))/2 - a Y(x))/s = -Y'(x)` for the speed of the lower arm.

* `weight_pos`: for `0 < x < L ≤ π`, `sin x - sin L (1 - W_L(x)) > 0`.
* `ez_monotone`: `e^{-kx} z(x)` increases on `[0, L]` and `z > 0` there.
* `comparison`: if `g` is continuous, `e^{-kx} g(x)` decreases on `[0, L]` and
  `∫₀^L g sin = (1 - V) sin L`, then `g(L) < z(L)`. This is the comparison step behind
  (16.15)-(16.16): if `g(L) ≥ z(L)` then `g ≥ z` on `[0, L]`, and the sine moment of `g`
  together with `1 - V = ∫₀^L (1 - W_L) z` (the bridge identity) contradicts the positivity of
  the weight.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Paper.L1623

open Real Set Filter Topology intervalIntegral AngledSofa.Paper.L1622

/-- **The weight of the comparison is positive**: for `0 < x < L ≤ π`,
`sin x (1 - cos L) - sin L (1 - cos x) = 4 sin(x/2) sin(L/2) sin((L-x)/2) > 0`. -/
theorem weight_pos {x L : ℝ} (hx : 0 < x) (hxL : x < L) (hL : L ≤ π) :
    0 < sin x - sin L * (1 - FiveSofa.Moments.WL L x) := by
  have hc : 0 < 1 - cos L := FiveSofa.Moments.one_sub_cos_pos (by linarith) hL
  have e : 1 - FiveSofa.Moments.WL L x = (1 - cos x) / (1 - cos L) := by
    unfold FiveSofa.Moments.WL; field_simp; ring
  rw [e]
  have h2x : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← sin_two_mul]; ring_nf
  have h2L : sin L = 2 * sin (L / 2) * cos (L / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hcx : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
    have : cos x = cos (2 * (x / 2)) := by ring_nf
    rw [this, cos_two_mul]; nlinarith [sin_sq_add_cos_sq (x / 2)]
  have hcL : 1 - cos L = 2 * sin (L / 2) ^ 2 := by
    have : cos L = cos (2 * (L / 2)) := by ring_nf
    rw [this, cos_two_mul]; nlinarith [sin_sq_add_cos_sq (L / 2)]
  have hsub := sin_sub (L / 2) (x / 2)
  have key : sin x * (1 - cos L) - sin L * (1 - cos x) =
      4 * sin (x / 2) * sin (L / 2) * sin (L / 2 - x / 2) := by
    rw [h2x, h2L, hcx, hcL, hsub]; ring
  have h1 : 0 < sin (x / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 : 0 < sin (L / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : 0 < sin (L / 2 - x / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have : 0 < sin x * (1 - cos L) - sin L * (1 - cos x) := by rw [key]; positivity
  rw [mul_div_assoc', sub_div' hc.ne']
  exact div_pos this hc

section Cmp

variable {a s L u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (hM : FiveSofa.Moments.MomentSetup a s L L u X Y₁ Y₂)
include hM

/-- The speed `z = -Y'` of the lower arm. -/
def zspd (a s : ℝ) (X Y : ℝ → ℝ) (x : ℝ) : ℝ := ((1 + X x) / 2 - a * Y x) / s

omit hM in
theorem continuous_zspd {a s : ℝ} {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y) :
    Continuous (zspd a s X Y) := by
  unfold zspd; fun_prop

theorem s_ge_93 : 93 / 100 ≤ s := by
  have := hM.sa; have := hM.a_lt; have := hM.a_nonneg; have := hM.s_pos
  nlinarith

/-- `a X < 1` on `[0, L]`. -/
theorem aX_lt {x : ℝ} (hx : x ∈ Icc 0 L) : a * X x < 1 := by
  have h1 := hM.X_le hx.1
  have hu := hM.u_lt
  have hs := s_ge_93 hM
  have ha := hM.a_lt
  have ha0 := hM.a_nonneg
  have hL := hM.L_le
  have hxs : x / s ≤ 1.04 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [hx.2]
  nlinarith

theorem hasDerivAt_ez (x : ℝ) :
    HasDerivAt (fun y => exp (-(a / s) * y) * zspd a s X Y₁ y)
      (exp (-(a / s) * x) * ((1 - a * X x) / (2 * s ^ 2))) x := by
  have hs := hM.s_pos.ne'
  have h1 : HasDerivAt (fun y => exp (-(a / s) * y)) (exp (-(a / s) * x) * (-(a / s) * 1)) x :=
    ((hasDerivAt_id x).const_mul _).exp
  have h2 : HasDerivAt (zspd a s X Y₁)
      ((((1 - a * X x) / s) / 2 - a * ((a * Y₁ x - (1 + X x) / 2) / s)) / s) x := by
    exact ((((hM.hX x).const_add 1).div_const 2).sub ((hM.hY₁ x).const_mul a)).div_const s
  refine (h1.mul h2).congr_deriv ?_
  unfold zspd
  field_simp
  ring

/-- **`e^{-kx} z(x)` increases on `[0, L]`.** -/
theorem ez_monotone :
    MonotoneOn (fun y => exp (-(a / s) * y) * zspd a s X Y₁ y) (Icc 0 L) := by
  have hs := hM.s_pos
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L) ?_ ?_ ?_
  · exact fun y _ => (hasDerivAt_ez hM y).continuousAt.continuousWithinAt
  · exact fun y _ => (hasDerivAt_ez hM y).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(hasDerivAt_ez hM y).deriv]
    have := aX_lt hM (Ioo_subset_Icc_self hy)
    have : 0 < (1 - a * X y) / (2 * s ^ 2) := div_pos (by linarith) (by positivity)
    positivity

/-- **`z > 0` on `[0, L]`.** -/
theorem zspd_pos {x : ℝ} (hx : x ∈ Icc 0 L) : 0 < zspd a s X Y₁ x := by
  have hs := hM.s_pos
  have h0 : 0 < zspd a s X Y₁ 0 := by
    unfold zspd
    rw [hM.X_zero]
    have := hM.two_av_lt
    exact div_pos (by linarith) hs
  have hm := ez_monotone hM ⟨le_rfl, hM.L_pos.le⟩ hx hx.1
  simp only [mul_zero, exp_zero, one_mul] at hm
  have hex := exp_pos (-(a / s) * x)
  by_contra hneg
  push Not at hneg
  nlinarith

/-- `1 - V = ∫₀^L (1 - W_L) z` (the bridge identity on the diagonal). -/
theorem one_sub_V_eq :
    ∫ x in (0 : ℝ)..L, (1 - FiveSofa.Moments.WL L x) * zspd a s X Y₁ x = 1 - Y₁ L := by
  have hs := hM.s_pos
  have hb := hM.bridge_one_sub_WL
  simp only [FiveSofa.Moments.pw, le_refl, if_true] at hb
  unfold FiveSofa.Moments.Zs at hb
  have hW := FiveSofa.Moments.continuous_WL L
  have hXc := hM.contX
  have hYc := hM.contY₁
  have e1 : ∫ x in (0 : ℝ)..L, (1 - FiveSofa.Moments.WL L x) *
      (1 - a * FiveSofa.Moments.pw L Y₁ Y₂ x) =
      ∫ x in (0 : ℝ)..L, (1 - FiveSofa.Moments.WL L x) * (1 - a * Y₁ x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hM.L_pos.le] at hx
    simp only [FiveSofa.Moments.pw, if_pos hx.2]
  rw [e1] at hb
  have e2 : ∫ x in (0 : ℝ)..L, (1 - FiveSofa.Moments.WL L x) * zspd a s X Y₁ x =
      ((∫ x in (0 : ℝ)..L, (1 - FiveSofa.Moments.WL L x) * (1 - a * Y₁ x)) +
        (1 / 2) * ∫ x in (0 : ℝ)..L, (1 - FiveSofa.Moments.WL L x) * (X x - 1)) / s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [zspd]
    field_simp
    ring
  rw [e2, hb]
  field_simp

/-- **The comparison step** (proof of Lemma 16.2.3): if `g` is continuous, `e^{-kx} g(x)`
decreases on `[0, L]` (in the sense `e^{-kL} g(L) ≤ e^{-kx} g(x)`) and
`∫₀^L g sin = (1 - V) sin L`, then `g(L) < z(L)`. -/
theorem comparison {g : ℝ → ℝ} (hgc : Continuous g)
    (hmono : ∀ x ∈ Icc 0 L, exp (-(a / s) * L) * g L ≤ exp (-(a / s) * x) * g x)
    (h1 : ∫ x in (0 : ℝ)..L, g x * sin x = (1 - Y₁ L) * sin L) :
    g L < zspd a s X Y₁ L := by
  have hs := hM.s_pos
  have hL0 := hM.L_pos
  have hLpi : L ≤ π := by linarith [hM.L_le, pi_gt_three]
  by_contra hcon
  push Not at hcon
  have hz : Continuous (zspd a s X Y₁) := continuous_zspd hM.contX hM.contY₁
  have hW := FiveSofa.Moments.continuous_WL L
  -- `z ≤ g` on `[0, L]`
  have hzg : ∀ x ∈ Icc 0 L, zspd a s X Y₁ x ≤ g x := by
    intro x hx
    have hm := ez_monotone hM hx ⟨hL0.le, le_rfl⟩ hx.2
    simp only at hm
    have h2 := hmono x hx
    have h3 := mul_le_mul_of_nonneg_left hcon (exp_pos (-(a / s) * L)).le
    have hex := exp_pos (-(a / s) * x)
    have : exp (-(a / s) * x) * zspd a s X Y₁ x ≤ exp (-(a / s) * x) * g x := by linarith
    exact le_of_mul_le_mul_left this hex
  have hint : ∫ x in (0 : ℝ)..L, zspd a s X Y₁ x * sin x ≤ ∫ x in (0 : ℝ)..L, g x * sin x := by
    refine intervalIntegral.integral_mono_on hL0.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    have : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans hLpi)
    exact mul_le_mul_of_nonneg_right (hzg x hx) this
  have hpos : 0 < ∫ x in (0 : ℝ)..L,
      zspd a s X Y₁ x * (sin x - sin L * (1 - FiveSofa.Moments.WL L x)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (by apply Continuous.intervalIntegrable; fun_prop) (fun x hx => ?_) hL0
    exact mul_pos (zspd_pos hM (Ioo_subset_Icc_self hx)) (weight_pos hx.1 hx.2 hLpi)
  have hsplit : ∫ x in (0 : ℝ)..L,
      zspd a s X Y₁ x * (sin x - sin L * (1 - FiveSofa.Moments.WL L x)) =
      (∫ x in (0 : ℝ)..L, zspd a s X Y₁ x * sin x) -
        sin L * ∫ x in (0 : ℝ)..L, (1 - FiveSofa.Moments.WL L x) * zspd a s X Y₁ x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [hsplit, one_sub_V_eq hM] at hpos
  linarith

end Cmp

end AngledSofa.Paper.L1623
