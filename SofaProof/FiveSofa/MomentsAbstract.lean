import SofaProof.FiveSofa.MomentsKernelBounds
import SofaProof.ObtuseFive.Centered

/-!
# The moment equations (16.1.3) and the bounds of Lemma 16.1.2, abstractly

We work in the time `x = t - φ ∈ [0, L]` of Section 16.1, with `𝖺 = a`, `s`, `s² + a² = 1`,
`r = 1/s`, `𝗄 = a/s`.  The data (`MomentSetup`) are:

* the arm `X` with `X' = r - 𝗄 X`, `X(0) = u > 0`;
* the reflected arm `Y = pw d Y₁ Y₂`, equal to `Y₁` on `[0, d]` and to `Y₂` on `[d, L]`, with
  `Y₁' = 𝗄 Y₁ - r (1 + X)/2` (contact with the first tail) and `Y₂' = 𝗄 Y₂ - r`, continuous at
  the cut `d`;
* the sine and cosine moments `∫₀^L (Y - 1) sin x = 0`, `∫₀^L (Y - 1) cos x = s u`.

The Gerver order has `d = ψ - φ < L` and the obtuse order `d = L`.  This file proves:

* `bridge`: the integration by parts behind (16.1.3).  With `z = -Y'`, it gives
  `v - 1 = ∫ W_L z`, `𝗽 = s u = ∫ K_L z`, `1 - V = ∫ (1 - W_L) z` (`bridge_WL`, `bridge_KL`,
  `bridge_one_sub_WL`) and `v - 1 - 𝗽 = ∫ (W_L - K_L) z` (`bridge_WK`);
* the two comparisons of the proof of Lemma 16.1.2: the centroid bound (16.1.6) with
  `X ≤ u + x/s` (`first_comparison`), and `∫ q Y ≥ ∫ q` for `q/sin x` decreasing
  (`second_comparison`), from the single sign change of `Y - 1`;
* the bounds `u ≤ k_L/(1 + 𝖺) < 1/6`, `v - 1 ≤ (1 - 𝖺)(L - m_L)/s ≤ 2 L p₀/3`,
  `1 - V ≤ m_L < 1/3` and `Y' < 0` (`MomentSetup.bounds`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace Moments

open Real Set intervalIntegral

/-- The reflected arm on `[0, L]`: `Y₁` up to the cut `d`, `Y₂` after it. -/
def pw (d : ℝ) (Y₁ Y₂ : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ d then Y₁ x else Y₂ x

/-- The weighted deficit `s ∫₀^L q z`, with `s z = (1 - 𝖺 Y) + [x < d] (X - 1)/2`. -/
def Zs (a L d : ℝ) (X Y₁ Y₂ : ℝ → ℝ) (q : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, q x * (1 - a * pw d Y₁ Y₂ x)) + (1 / 2) * ∫ x in (0 : ℝ)..d, q x * (X x - 1)

/-- The data of the moment problem of Section 16.1 at prescribed lengths `0 < L ≤ 0.966`,
`0 ≤ d ≤ L`, for `0 ≤ 𝖺 < 7/20`. -/
structure MomentSetup (a s L d u : ℝ) (X Y₁ Y₂ : ℝ → ℝ) : Prop where
  s_pos : 0 < s
  sa : s ^ 2 + a ^ 2 = 1
  a_nonneg : 0 ≤ a
  a_lt : a < 7 / 20
  L_pos : 0 < L
  L_le : L ≤ 0.966
  d_nonneg : 0 ≤ d
  d_le : d ≤ L
  u_pos : 0 < u
  X_zero : X 0 = u
  hX : ∀ x, HasDerivAt X ((1 - a * X x) / s) x
  hY₁ : ∀ x, HasDerivAt Y₁ ((a * Y₁ x - (1 + X x) / 2) / s) x
  hY₂ : ∀ x, HasDerivAt Y₂ ((a * Y₂ x - 1) / s) x
  junction : Y₁ d = Y₂ d
  sine : ∫ x in (0 : ℝ)..L, (pw d Y₁ Y₂ x - 1) * sin x = 0
  cosine : ∫ x in (0 : ℝ)..L, (pw d Y₁ Y₂ x - 1) * cos x = s * u

/-- **The centroid bound (16.1.6)**: if `q(x)/x²` decreases, then
`∫₀^d x q ≤ (3d/4) ∫₀^d q`. -/
theorem centroid {q : ℝ → ℝ} {d L : ℝ} (hq : Continuous q) (hd0 : 0 ≤ d) (hdL : d ≤ L)
    (hr : RatioSq q L) :
    ∫ x in (0 : ℝ)..d, x * q x ≤ 3 * d / 4 * ∫ x in (0 : ℝ)..d, q x := by
  rcases eq_or_lt_of_le hd0 with h | h
  · rw [← h]; simp
  set c := 3 * d / 4 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set κ := q c / c ^ 2 with hκ
  have hpt : ∀ x ∈ Icc 0 d, x * q x - c * q x ≤ κ * (x ^ 3 - c * x ^ 2) := by
    intro x hx
    rcases le_total x c with hxc | hxc
    · have := hr x c hx.1 hxc (by rw [hc]; linarith [hx.1])
      have h1 : κ * x ^ 2 ≤ q x := by
        rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      nlinarith
    · have := hr c x hc0.le hxc (hx.2.trans hdL)
      have h1 : q x ≤ κ * x ^ 2 := by
        rw [hκ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      nlinarith
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hd0
    ((by fun_prop : Continuous fun x => x * q x - c * q x).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => κ * (x ^ 3 - c * x ^ 2)).intervalIntegrable _ _) hpt
  have e1 : ∫ x in (0 : ℝ)..d, κ * (x ^ 3 - c * x ^ 2) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((continuous_pow 3).intervalIntegrable _ _) (((continuous_pow 2).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, hc]
    ring
  rw [e1, intervalIntegral.integral_sub ((by fun_prop : Continuous fun x => x * q x).intervalIntegrable _ _)
    ((hq.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul] at hint
  linarith

namespace MomentSetup

variable {a s L d u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h : MomentSetup a s L d u X Y₁ Y₂)
include h

theorem contX : Continuous X := continuous_iff_continuousAt.mpr fun x => (h.hX x).continuousAt

theorem contY₁ : Continuous Y₁ := continuous_iff_continuousAt.mpr fun x => (h.hY₁ x).continuousAt

theorem contY₂ : Continuous Y₂ := continuous_iff_continuousAt.mpr fun x => (h.hY₂ x).continuousAt

theorem cont_pw : Continuous (pw d Y₁ Y₂) := by
  have := Continuous.if_le h.contY₁ h.contY₂ continuous_id continuous_const fun x hx => by
    have hx' : x = d := hx
    rw [hx', h.junction]
  exact this

omit h in
theorem pw_of_le {x : ℝ} (hx : x ≤ d) : pw d Y₁ Y₂ x = Y₁ x := by simp [pw, hx]

theorem pw_of_ge {x : ℝ} (hx : d ≤ x) : pw d Y₁ Y₂ x = Y₂ x := by
  rcases eq_or_lt_of_le hx with e | e
  · rw [← e, pw_of_le le_rfl, h.junction]
  · simp [pw, not_le.mpr e]

theorem s_ge : 0.93 ≤ s := by
  have := h.sa; have := h.a_lt; have := h.a_nonneg; have := h.s_pos
  nlinarith

theorem s_le : s ≤ 1 := by
  have := h.sa; have := h.s_pos; nlinarith [sq_nonneg a]

theorem L_lt : L < π / 2 := by linarith [h.L_le, pi_gt_three]

theorem L_le_pi : L ≤ π := by linarith [h.L_le, pi_gt_three]

/-! ### The arm `X` -/

/-- `e^{-𝗄x} (u + x/s) ≤ X(x) ≤ u e^{-𝗄x} + x/s` for `x ≥ 0`. -/
theorem X_bounds {x : ℝ} (hx : 0 ≤ x) :
    exp (-(a / s) * x) * (u + x / s) ≤ X x ∧ X x ≤ u * exp (-(a / s) * x) + x / s := by
  have hs := h.s_pos
  set k := a / s with hk
  have hk0 : 0 ≤ k := div_nonneg h.a_nonneg hs.le
  have hG : ∀ y, HasDerivAt (fun y => exp (k * y) * X y) (exp (k * y) / s) y := by
    intro y
    have h1 : HasDerivAt (fun y => exp (k * y)) (exp (k * y) * k) y := by
      simpa using ((hasDerivAt_id y).const_mul k).exp
    refine (h1.mul (h.hX y)).congr_deriv ?_
    rw [hk]; field_simp; ring
  have lo := ObtuseFive.nonneg_of_hasDerivAt (g := fun y => exp (k * y) * X y - u - y / s)
    (g' := fun y => exp (k * y) / s - 1 / s)
    (fun y => ((hG y).sub_const u).sub ((hasDerivAt_id y).div_const s))
    (by simp [h.X_zero]) (fun y hy => by
      have : 1 ≤ exp (k * y) := one_le_exp (mul_nonneg hk0 hy)
      rw [sub_nonneg]; exact div_le_div_of_nonneg_right this hs.le) hx
  have up := ObtuseFive.nonneg_of_hasDerivAt
    (g := fun y => u + y * exp (k * y) / s - exp (k * y) * X y)
    (g' := fun y => y * k * exp (k * y) / s)
    (fun y => by
      have h1 : HasDerivAt (fun y => exp (k * y)) (exp (k * y) * k) y := by
        simpa using ((hasDerivAt_id y).const_mul k).exp
      have := ((((hasDerivAt_id y).mul h1).div_const s).const_add u).sub (hG y)
      refine this.congr_deriv ?_
      simp only [id]; field_simp; ring)
    (by simp [h.X_zero]) (fun y hy => by positivity) hx
  have he := exp_pos (k * x)
  have hinv : exp (-k * x) * exp (k * x) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have hX : X x = exp (-k * x) * (exp (k * x) * X x) := by rw [← mul_assoc, hinv, one_mul]
  have hen := exp_pos (-k * x)
  constructor
  · rw [hX]; exact mul_le_mul_of_nonneg_left (by linarith) hen.le
  · rw [hX]
    calc exp (-k * x) * (exp (k * x) * X x) ≤ exp (-k * x) * (u + x * exp (k * x) / s) :=
          mul_le_mul_of_nonneg_left (by linarith) hen.le
      _ = u * exp (-k * x) + x / s * (exp (-k * x) * exp (k * x)) := by ring
      _ = u * exp (-k * x) + x / s := by rw [hinv, mul_one]

theorem X_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ X x := by
  have := (h.X_bounds hx).1
  have : 0 ≤ u + x / s := by have := h.u_pos; have := h.s_pos; positivity
  have := exp_pos (-(a / s) * x)
  nlinarith

theorem X_le {x : ℝ} (hx : 0 ≤ x) : X x ≤ u + x / s := by
  have h1 := (h.X_bounds hx).2
  have : exp (-(a / s) * x) ≤ 1 := by
    rw [exp_le_one_iff]
    have := div_nonneg h.a_nonneg h.s_pos.le
    nlinarith
  have := h.u_pos
  nlinarith

/-! ### The integration by parts (16.1.3) -/

/-- **The integration by parts behind (16.1.3)**: for a `C¹` weight `g`, with `z = -Y'`,
`∫₀^L g' (Y - 1) + ∫₀^L g z = g(0) (v - 1) - g(L) (V - 1)`, written with
`s z = (1 - 𝖺 Y) + [x < d] (X - 1)/2`. -/
theorem bridge {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') :
    (∫ x in (0 : ℝ)..L, g' x * (pw d Y₁ Y₂ x - 1)) -
      ((∫ x in (0 : ℝ)..L, g x * (1 - a * pw d Y₁ Y₂ x)) +
        (1 / 2) * ∫ x in (0 : ℝ)..d, g x * (X x - 1)) / s =
      g L * (pw d Y₁ Y₂ L - 1) - g 0 * (pw d Y₁ Y₂ 0 - 1) := by
  have hs := h.s_pos.ne'
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hXc := h.contX
  have hY₁c := h.contY₁
  have hY₂c := h.contY₂
  have hPc := h.cont_pw
  have F1 : ∫ x in (0 : ℝ)..d, (g' x * (Y₁ x - 1) + g x * ((a * Y₁ x - (1 + X x) / 2) / s)) =
      g d * (Y₁ d - 1) - g 0 * (Y₁ 0 - 1) :=
    integral_eq_sub_of_hasDerivAt (fun x _ => (hg x).mul ((h.hY₁ x).sub_const 1))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have F2 : ∫ x in d..L, (g' x * (Y₂ x - 1) + g x * ((a * Y₂ x - 1) / s)) =
      g L * (Y₂ L - 1) - g d * (Y₂ d - 1) :=
    integral_eq_sub_of_hasDerivAt (fun x _ => (hg x).mul ((h.hY₂ x).sub_const 1))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  -- rewrite the integrands
  have E1 : ∫ x in (0 : ℝ)..d, (g' x * (Y₁ x - 1) + g x * ((a * Y₁ x - (1 + X x) / 2) / s)) =
      (∫ x in (0 : ℝ)..d, g' x * (pw d Y₁ Y₂ x - 1)) -
        ((∫ x in (0 : ℝ)..d, g x * (1 - a * pw d Y₁ Y₂ x)) +
          (1 / 2) * ∫ x in (0 : ℝ)..d, g x * (X x - 1)) / s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((Continuous.intervalIntegrable (by fun_prop) _ _).div_const _)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h.d_nonneg] at hx
    simp only [pw_of_le hx.2]
    field_simp
    ring
  have E2 : ∫ x in d..L, (g' x * (Y₂ x - 1) + g x * ((a * Y₂ x - 1) / s)) =
      (∫ x in d..L, g' x * (pw d Y₁ Y₂ x - 1)) -
        (∫ x in d..L, g x * (1 - a * pw d Y₁ Y₂ x)) / s := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((Continuous.intervalIntegrable (by fun_prop) _ _).div_const _)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h.d_le] at hx
    simp only [h.pw_of_ge hx.1]
    field_simp
    ring
  have S1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((by fun_prop : Continuous fun x => g' x * (pw d Y₁ Y₂ x - 1)).intervalIntegrable 0 d)
    ((by fun_prop : Continuous fun x => g' x * (pw d Y₁ Y₂ x - 1)).intervalIntegrable d L)
  have S2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((by fun_prop : Continuous fun x => g x * (1 - a * pw d Y₁ Y₂ x)).intervalIntegrable 0 d)
    ((by fun_prop : Continuous fun x => g x * (1 - a * pw d Y₁ Y₂ x)).intervalIntegrable d L)
  rw [pw_of_le h.d_nonneg, h.pw_of_ge h.d_le, ← S1, ← S2]
  rw [E1] at F1
  rw [E2] at F2
  rw [h.junction] at F1
  have e : ∀ p q r : ℝ, (p + q + r) / s = (p + r) / s + q / s := fun p q r => by ring
  rw [e]
  linarith

/-- `bridge` solved for the weighted deficit. -/
theorem bridge' {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') :
    Zs a L d X Y₁ Y₂ g = s * ((∫ x in (0 : ℝ)..L, g' x * (pw d Y₁ Y₂ x - 1)) -
      g L * (pw d Y₁ Y₂ L - 1) + g 0 * (pw d Y₁ Y₂ 0 - 1)) := by
  have hs := h.s_pos.ne'
  have := h.bridge hg hg'
  have e : Zs a L d X Y₁ Y₂ g / s = (∫ x in (0 : ℝ)..L, g' x * (pw d Y₁ Y₂ x - 1)) -
      g L * (pw d Y₁ Y₂ L - 1) + g 0 * (pw d Y₁ Y₂ 0 - 1) := by
    rw [Zs]; linarith
  rw [← e]; field_simp

/-- **(16.1.3), first moment**: `s (v - 1) = s ∫ W_L z`. -/
theorem bridge_WL :
    Zs a L d X Y₁ Y₂ (WL L) = s * (Y₁ 0 - 1) := by
  have hs := h.s_pos.ne'
  have hc := (one_sub_cos_pos h.L_pos h.L_le_pi).ne'
  have e : ∫ x in (0 : ℝ)..L, -sin x / (1 - cos L) * (pw d Y₁ Y₂ x - 1) = 0 := by
    have : (fun x => -sin x / (1 - cos L) * (pw d Y₁ Y₂ x - 1)) =
        fun x => (-1 / (1 - cos L)) * ((pw d Y₁ Y₂ x - 1) * sin x) := by funext x; ring
    rw [this, intervalIntegral.integral_const_mul, h.sine, mul_zero]
  rw [h.bridge' (hasDerivAt_WL L) (by fun_prop), e, WL_self, WL_zero h.L_pos h.L_le_pi,
    pw_of_le h.d_nonneg]
  ring

/-- **(16.1.3), third moment**: `s (1 - V) = s ∫ (1 - W_L) z`. -/
theorem bridge_one_sub_WL :
    Zs a L d X Y₁ Y₂ (fun x => 1 - WL L x) =
      s * (1 - pw d Y₁ Y₂ L) := by
  have hs := h.s_pos.ne'
  have e : ∫ x in (0 : ℝ)..L, -(-sin x / (1 - cos L)) * (pw d Y₁ Y₂ x - 1) = 0 := by
    have : (fun x => -(-sin x / (1 - cos L)) * (pw d Y₁ Y₂ x - 1)) =
        fun x => (1 / (1 - cos L)) * ((pw d Y₁ Y₂ x - 1) * sin x) := by funext x; ring
    rw [this, intervalIntegral.integral_const_mul, h.sine, mul_zero]
  rw [h.bridge' (g := fun x => 1 - WL L x) (g' := fun x => -(-sin x / (1 - cos L)))
    (fun x => (hasDerivAt_WL L x).const_sub 1) (by fun_prop), e]
  simp only [WL_self, WL_zero h.L_pos h.L_le_pi]
  ring

/-- **(16.1.3), second moment**: `s 𝗽 = s² u = s ∫ K_L z`. -/
theorem bridge_KL :
    Zs a L d X Y₁ Y₂ (KL L) = s ^ 2 * u := by
  have hs := h.s_pos.ne'
  have hPc := h.cont_pw
  have e : ∫ x in (0 : ℝ)..L, (cos x - sin x * (cos (L / 2) / sin (L / 2))) *
      (pw d Y₁ Y₂ x - 1) = s * u := by
    have : (fun x => (cos x - sin x * (cos (L / 2) / sin (L / 2))) * (pw d Y₁ Y₂ x - 1)) =
        fun x => (pw d Y₁ Y₂ x - 1) * cos x -
          (cos (L / 2) / sin (L / 2)) * ((pw d Y₁ Y₂ x - 1) * sin x) := by funext x; ring
    rw [this, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x => (pw d Y₁ Y₂ x - 1) * cos x).intervalIntegrable _ _)
      (((by fun_prop : Continuous fun x => (pw d Y₁ Y₂ x - 1) * sin x).intervalIntegrable
        _ _).const_mul _),
      intervalIntegral.integral_const_mul, h.sine, h.cosine, mul_zero, sub_zero]
  rw [h.bridge' (hasDerivAt_KL L) (by fun_prop), e, KL_self h.L_pos h.L_le_pi, KL_zero]
  ring

/-- **The difference of the first two moments**: `s (v - 1 - 𝗽) = s ∫ (W_L - K_L) z`. -/
theorem bridge_WK :
    Zs a L d X Y₁ Y₂ (fun x => WL L x - KL L x) =
      s * (Y₁ 0 - 1) - s ^ 2 * u := by
  have e1 := h.bridge_WL
  have e2 := h.bridge_KL
  rw [Zs] at e1 e2 ⊢
  have hPc := h.cont_pw
  have hXc := h.contX
  have hW := continuous_WL L
  have hK := continuous_KL L
  have i1 : ∫ x in (0 : ℝ)..L, (WL L x - KL L x) * (1 - a * pw d Y₁ Y₂ x) =
      (∫ x in (0 : ℝ)..L, WL L x * (1 - a * pw d Y₁ Y₂ x)) -
        ∫ x in (0 : ℝ)..L, KL L x * (1 - a * pw d Y₁ Y₂ x) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; ring
  have i2 : ∫ x in (0 : ℝ)..d, (WL L x - KL L x) * (X x - 1) =
      (∫ x in (0 : ℝ)..d, WL L x * (X x - 1)) - ∫ x in (0 : ℝ)..d, KL L x * (X x - 1) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; ring
  rw [i1, i2]
  linarith

/-! ### The sign change of `Y - 1` -/

/-- `w = e^{-𝗄x} (Y - 1)` decreases strictly on `[0, L]` (the centered primitive of
Lemma 16.1.1): `w' = e^{-𝗄x} (𝖺 - 𝖧)/s < 0`. -/
theorem w_anti :
    StrictAntiOn (fun x => exp (-(a / s) * x) * (pw d Y₁ Y₂ x - 1)) (Icc 0 L) := by
  have hs := h.s_pos
  set k := a / s with hk
  have h1 : ∀ x, HasDerivAt (fun x => exp (-k * x)) (exp (-k * x) * (-k)) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (-k)).exp
  have hA : StrictAntiOn (fun x => exp (-k * x) * (Y₁ x - 1)) (Icc 0 d) := by
    have hd : ∀ x, HasDerivAt (fun x => exp (-k * x) * (Y₁ x - 1))
        (exp (-k * x) * ((a - (1 + X x) / 2) / s)) x := fun x => by
      refine ((h1 x).mul ((h.hY₁ x).sub_const 1)).congr_deriv ?_
      rw [hk]; field_simp; ring
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 d)
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt))
      fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have := h.X_nonneg hx.1.le
    have := h.a_lt
    exact mul_neg_of_pos_of_neg (exp_pos _) (div_neg_of_neg_of_pos (by linarith) hs)
  have hB : StrictAntiOn (fun x => exp (-k * x) * (Y₂ x - 1)) (Icc d L) := by
    have hd : ∀ x, HasDerivAt (fun x => exp (-k * x) * (Y₂ x - 1))
        (exp (-k * x) * ((a - 1) / s)) x := fun x => by
      refine ((h1 x).mul ((h.hY₂ x).sub_const 1)).congr_deriv ?_
      rw [hk]; field_simp; ring
    refine strictAntiOn_of_deriv_neg (convex_Icc d L)
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt))
      fun x hx => ?_
    rw [(hd x).deriv]
    have := h.a_lt
    exact mul_neg_of_pos_of_neg (exp_pos _) (div_neg_of_neg_of_pos (by linarith) hs)
  have hA' : StrictAntiOn (fun x => exp (-k * x) * (pw d Y₁ Y₂ x - 1)) (Icc 0 d) :=
    fun x hx y hy hxy => by
      simp only [pw_of_le hx.2, pw_of_le hy.2]; exact hA hx hy hxy
  have hB' : StrictAntiOn (fun x => exp (-k * x) * (pw d Y₁ Y₂ x - 1)) (Icc d L) :=
    fun x hx y hy hxy => by
      simp only [h.pw_of_ge hx.1, h.pw_of_ge hy.1]; exact hB hx hy hxy
  have := hA'.union hB' (isGreatest_Icc h.d_nonneg) (isLeast_Icc h.d_le)
  rwa [Icc_union_Icc_eq_Icc h.d_nonneg h.d_le] at this

/-- **The single sign change of `Y - 1`**: `Y > 1` before an interior point `x₀` and `Y < 1`
after it. -/
theorem sign_change :
    ∃ x₀ ∈ Ioo 0 L, (∀ x ∈ Ico 0 x₀, 1 < pw d Y₁ Y₂ x) ∧ ∀ x ∈ Ioc x₀ L, pw d Y₁ Y₂ x < 1 := by
  have hs := h.s_pos
  set k := a / s with hk
  have hwc : Continuous fun x => exp (-k * x) * (pw d Y₁ Y₂ x - 1) := by
    have := h.cont_pw; fun_prop
  have hsine : ∫ x in (0 : ℝ)..L, (exp (-k * x) * (pw d Y₁ Y₂ x - 1)) *
      (exp (k * x) * sin (x - 0)) = 0 := by
    have e : ∫ x in (0 : ℝ)..L, (exp (-k * x) * (pw d Y₁ Y₂ x - 1)) *
        (exp (k * x) * sin (x - 0)) = ∫ x in (0 : ℝ)..L, (pw d Y₁ Y₂ x - 1) * sin x := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [sub_zero]
      have : exp (-k * x) * exp (k * x) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
      linear_combination (pw d Y₁ Y₂ x - 1) * sin x * this
    rw [e, h.sine]
  have hec : Continuous fun x : ℝ => exp (k * x) := by fun_prop
  obtain ⟨x₀, hx₀, hpos, hneg⟩ := ObtuseFive.centered_sign (e := fun x => exp (k * x))
    (m := fun x => exp (-k * x) * (pw d Y₁ Y₂ x - 1)) h.L_pos (by linarith [h.L_lt, pi_pos])
    (fun x => exp_pos _) hec hwc h.w_anti hsine
  refine ⟨x₀, hx₀, fun x hx => ?_, fun x hx => ?_⟩
  · have := hpos x hx
    have := (mul_pos_iff_of_pos_left (exp_pos (-k * x))).mp this
    linarith
  · have := hneg x hx
    have : pw d Y₁ Y₂ x - 1 < 0 := by
      by_contra hn; push Not at hn
      have := mul_nonneg (exp_pos (-k * x)).le hn
      linarith
    linarith

/-- `V = Y(L) < 1`. -/
theorem V_lt_one : pw d Y₁ Y₂ L < 1 := by
  obtain ⟨x₀, hx₀, -, hneg⟩ := h.sign_change
  exact hneg L ⟨hx₀.2, le_rfl⟩

/-- `Y ≥ V` on `[0, L]` (Lemma 16.1.1). -/
theorem V_le {x : ℝ} (hx : x ∈ Icc 0 L) : pw d Y₁ Y₂ L ≤ pw d Y₁ Y₂ x := by
  rcases eq_or_lt_of_le hx.2 with e | e
  · rw [e]
  have hw := h.w_anti hx ⟨h.L_pos.le, le_rfl⟩ e
  simp only at hw
  have hV := h.V_lt_one
  have hk : 0 ≤ a / s := div_nonneg h.a_nonneg h.s_pos.le
  have e1 : exp (-(a / s) * L) ≤ exp (-(a / s) * x) := exp_le_exp.mpr (by nlinarith [hx.1])
  have := exp_pos (-(a / s) * L)
  have h2 : exp (-(a / s) * L) * (pw d Y₁ Y₂ L - 1) ≥ exp (-(a / s) * x) * (pw d Y₁ Y₂ L - 1) :=
    mul_le_mul_of_nonpos_right e1 (by linarith)
  have h3 : exp (-(a / s) * x) * (pw d Y₁ Y₂ L - 1) < exp (-(a / s) * x) * (pw d Y₁ Y₂ x - 1) := by
    linarith
  have := (mul_lt_mul_iff_of_pos_left (exp_pos (-(a / s) * x))).mp h3
  linarith

/-! ### The two comparisons -/

/-- **The second comparison** of the proof of Lemma 16.1.2: if `q(x)/sin x` decreases, then
`∫₀^L q (Y - 1) ≥ 0` ("subtract the value of `q / sin x` at the sign change"). -/
theorem second_comparison {q : ℝ → ℝ} (hq : Continuous q) (hr : RatioSin q L) :
    0 ≤ ∫ x in (0 : ℝ)..L, q x * (pw d Y₁ Y₂ x - 1) := by
  obtain ⟨x₀, hx₀, hpos, hneg⟩ := h.sign_change
  have hsx : 0 < sin x₀ := sin_pos_of_pos_of_lt_pi hx₀.1 (by linarith [hx₀.2, h.L_lt, pi_pos])
  have hPc := h.cont_pw
  have hpt : ∀ x ∈ Icc 0 L, 0 ≤ (q x * sin x₀ - q x₀ * sin x) * (pw d Y₁ Y₂ x - 1) := by
    intro x hx
    rcases lt_trichotomy x x₀ with hl | he | hg
    · have h1 := hr x x₀ hx.1 hl.le hx₀.2.le
      have h2 := hpos x ⟨hx.1, hl⟩
      exact mul_nonneg (by linarith) (by linarith)
    · rw [he]; simp
    · have h1 := hr x₀ x hx₀.1.le hg.le hx.2
      have h2 := hneg x ⟨hg, hx.2⟩
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hint := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h.L_pos.le hpt
  have e : ∫ x in (0 : ℝ)..L, (q x * sin x₀ - q x₀ * sin x) * (pw d Y₁ Y₂ x - 1) =
      sin x₀ * (∫ x in (0 : ℝ)..L, q x * (pw d Y₁ Y₂ x - 1)) -
        q x₀ * ∫ x in (0 : ℝ)..L, (pw d Y₁ Y₂ x - 1) * sin x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; ring
  rw [e, h.sine, mul_zero, sub_zero] at hint
  exact (mul_nonneg_iff_of_pos_left hsx).mp hint

/-- **The first comparison** of the proof of Lemma 16.1.2: for a weight `q ≥ 0` with `q/x²`
decreasing, `∫₀^d q (X - 1) ≤ (u - 1 + 3d/(4s)) ∫₀^d q`, from `X ≤ u + x/s` and the centroid
bound (16.1.6). -/
theorem first_comparison {q : ℝ → ℝ} (hq : Continuous q) (hq0 : ∀ x ∈ Icc 0 L, 0 ≤ q x)
    (hr : RatioSq q L) :
    ∫ x in (0 : ℝ)..d, q x * (X x - 1) ≤
      (u - 1 + 3 * d / (4 * s)) * ∫ x in (0 : ℝ)..d, q x := by
  have hs := h.s_pos
  have hXc := h.contX
  have h1 : ∫ x in (0 : ℝ)..d, q x * (X x - 1) ≤ ∫ x in (0 : ℝ)..d, q x * (u - 1 + x / s) :=
    intervalIntegral.integral_mono_on h.d_nonneg (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx =>
        mul_le_mul_of_nonneg_left (by linarith [h.X_le hx.1]) (hq0 x ⟨hx.1, hx.2.trans h.d_le⟩)
  have e : ∫ x in (0 : ℝ)..d, q x * (u - 1 + x / s) =
      (u - 1) * (∫ x in (0 : ℝ)..d, q x) + (1 / s) * ∫ x in (0 : ℝ)..d, x * q x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; ring
  have hc := centroid hq h.d_nonneg h.d_le hr
  have hs1 : 0 < 1 / s := by positivity
  have := mul_le_mul_of_nonneg_left hc hs1.le
  rw [e] at h1
  have e2 : 1 / s * (3 * d / 4 * ∫ x in (0 : ℝ)..d, q x) =
      3 * d / (4 * s) * ∫ x in (0 : ℝ)..d, q x := by field_simp
  linarith

/-- For a weight with both monotone ratios:
`s ∫ q z ≤ (1 - 𝖺) ∫₀^L q + (u - 1 + 3d/(4s)) ∫₀^d q / 2`. -/
theorem Zs_le {q : ℝ → ℝ} (hq : Continuous q) (hq0 : ∀ x ∈ Icc 0 L, 0 ≤ q x)
    (hr : RatioSq q L) (hr' : RatioSin q L) :
    Zs a L d X Y₁ Y₂ q ≤
      (1 - a) * (∫ x in (0 : ℝ)..L, q x) +
        (1 / 2) * ((u - 1 + 3 * d / (4 * s)) * ∫ x in (0 : ℝ)..d, q x) := by
  have h2 := h.second_comparison hq hr'
  have h1 := h.first_comparison hq hq0 hr
  have hPc := h.cont_pw
  have e : ∫ x in (0 : ℝ)..L, q x * (1 - a * pw d Y₁ Y₂ x) =
      (1 - a) * (∫ x in (0 : ℝ)..L, q x) - a * ∫ x in (0 : ℝ)..L, q x * (pw d Y₁ Y₂ x - 1) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; ring
  rw [Zs, e]
  have := mul_nonneg h.a_nonneg h2
  nlinarith

/-! ### The bounds of Lemma 16.1.2 -/

theorem integral_KL_le_d :
    0 ≤ ∫ x in (0 : ℝ)..d, KL L x ∧ ∫ x in (0 : ℝ)..d, KL L x ≤ kL L := by
  have hK := continuous_KL L
  have h0 : ∀ x ∈ Icc 0 L, 0 ≤ KL L x := fun x hx => KL_nonneg h.L_pos h.L_le_pi hx
  have a1 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h.d_nonneg fun x hx => h0 x ⟨hx.1, hx.2.trans h.d_le⟩
  have a2 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h.d_le fun x hx => h0 x ⟨h.d_nonneg.trans hx.1, hx.2⟩
  have S := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (hK.intervalIntegrable 0 d)
    (hK.intervalIntegrable d L)
  rw [integral_KL h.L_pos h.L_le_pi] at S
  exact ⟨a1, by linarith⟩

/-- **`u ≤ k_L/(1 + 𝖺)`** ((16.1.2)): the weighted comparison for `K_L`. -/
theorem u_le : u ≤ kL L / (1 + a) := by
  have hs := h.s_pos
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  have hZ := h.Zs_le (continuous_KL L) (fun x hx => KL_nonneg h.L_pos h.L_le_pi hx)
    (ratioSq_KL h.L_pos h.L_le_pi) (ratioSin_KL h.L_pos h.L_lt.le)
  rw [h.bridge_KL, integral_KL h.L_pos h.L_le_pi] at hZ
  obtain ⟨hI0, hI1⟩ := h.integral_KL_le_d
  set I₀ := ∫ x in (0 : ℝ)..d, KL L x
  have hk := kL_lt h.L_pos h.L_le
  have hk0 : 0 ≤ kL L := le_trans (by positivity) (sixth_sq_le_kL h.L_pos h.L_le_pi)
  have hsg := h.s_ge
  have hsa := h.sa
  have hds : 3 * d / (4 * s) ≤ 0.78 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [h.d_le, h.L_le]
  set us := (1 - a) * kL L / s ^ 2 with hus
  have hs2 : s ^ 2 = (1 - a) * (1 + a) := by nlinarith
  have hus' : us = kL L / (1 + a) := by
    rw [hus, hs2]; field_simp [show (1 - a) ≠ 0 by linarith]
  have hus1 : us ≤ kL L := by
    rw [hus']; exact div_le_self hk0 (by linarith)
  -- `s² (u - u*) ≤ (I₀/2)(u - u*)`
  have key : s ^ 2 * (u - us) ≤ I₀ / 2 * (u - us) := by
    have e1 : s ^ 2 * us = (1 - a) * kL L := by rw [hus]; field_simp
    have : (u - 1 + 3 * d / (4 * s)) ≤ u - us := by linarith
    have := mul_le_mul_of_nonneg_left this hI0
    nlinarith
  rw [← hus']
  by_contra hn
  push Not at hn
  have : s ^ 2 - I₀ / 2 > 0 := by nlinarith
  nlinarith

/-- **`u < 1/6`** ((16.1.2)). -/
theorem u_lt : u < 1 / 6 := by
  have := h.u_le
  have hk := kL_lt h.L_pos h.L_le
  have hk0 : 0 ≤ kL L := le_trans (by positivity) (sixth_sq_le_kL h.L_pos h.L_le_pi)
  have : kL L / (1 + a) ≤ kL L := div_le_self hk0 (by linarith [h.a_nonneg])
  linarith

theorem dterm_nonpos : u - 1 + 3 * d / (4 * s) ≤ 0 := by
  have hs := h.s_pos
  have hsg := h.s_ge
  have hds : 3 * d / (4 * s) ≤ 0.78 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [h.d_le, h.L_le]
  linarith [h.u_lt]

/-- **`v - 1 ≤ (1 - 𝖺)(L - m_L)/s`** (proof of Lemma 16.1.2). -/
theorem v_le : Y₁ 0 - 1 ≤ (1 - a) * (L - mL L) / s := by
  have hs := h.s_pos
  obtain ⟨hr1, hr2⟩ := ratio_WL h.L_pos h.L_lt.le
  have hZ := h.Zs_le (continuous_WL L) (fun x hx => WL_nonneg h.L_pos h.L_le_pi hx) hr1 hr2
  rw [h.bridge_WL, integral_WL h.L_pos h.L_le_pi] at hZ
  have hI : 0 ≤ ∫ x in (0 : ℝ)..d, WL L x := intervalIntegral.integral_nonneg h.d_nonneg
    fun x hx => WL_nonneg h.L_pos h.L_le_pi ⟨hx.1, hx.2.trans h.d_le⟩
  have := mul_nonpos_of_nonpos_of_nonneg h.dterm_nonpos hI
  rw [le_div_iff₀ hs]
  nlinarith

/-- **`1 - V ≤ m_L`** (proof of Lemma 16.1.2). -/
theorem one_sub_V_le : 1 - pw d Y₁ Y₂ L ≤ mL L := by
  have hs := h.s_pos
  have hsg := h.s_ge
  have hsl := h.s_le
  have ha0 := h.a_nonneg
  have hsa := h.sa
  have hPc := h.cont_pw
  have hW := continuous_WL L
  have hq0 : ∀ x ∈ Icc 0 L, 0 ≤ 1 - WL L x := fun x _ => by
    linarith [WL_le_one h.L_pos h.L_le_pi x]
  have h1 := h.first_comparison (q := fun x => 1 - WL L x) (by fun_prop)
    hq0 (ratioSq_one_sub_WL h.L_pos h.L_le_pi)
  have hZ := h.bridge_one_sub_WL
  rw [Zs] at hZ
  have hI : 0 ≤ ∫ x in (0 : ℝ)..d, (1 - WL L x) := intervalIntegral.integral_nonneg h.d_nonneg
    fun x hx => hq0 x ⟨hx.1, hx.2.trans h.d_le⟩
  have hd := mul_nonpos_of_nonpos_of_nonneg h.dterm_nonpos hI
  set V := pw d Y₁ Y₂ L
  have h2 : ∫ x in (0 : ℝ)..L, (1 - WL L x) * (1 - a * pw d Y₁ Y₂ x) ≤
      ∫ x in (0 : ℝ)..L, (1 - WL L x) * (1 - a * V) :=
    intervalIntegral.integral_mono_on h.L_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx =>
        mul_le_mul_of_nonneg_left (by nlinarith [h.V_le hx]) (hq0 x hx)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_WL h.L_pos h.L_le_pi] at h2
  have hm := mL_lt h.L_pos h.L_le
  have hm0 : 0 ≤ mL L := le_trans (by linarith [h.L_pos]) (third_le_mL h.L_pos h.L_le_pi)
  -- `s (1 - V) ≤ m_L (1 - 𝖺 V)`
  have key : s * (1 - V) ≤ mL L * (1 - a * V) := by nlinarith
  have hV := h.V_lt_one
  have h1s : 1 - s ≤ a * (1 - mL L) := by
    have : (1 - s) * (1 + s) = a ^ 2 := by nlinarith
    nlinarith
  have ha1 := h.a_lt
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (show 0 ≤ s - a * mL L - (1 - a) by linarith) (show 0 ≤ 1 - V by linarith),
    mul_pos (show 0 < 1 - a by linarith) (show 0 < 1 - V - mL L by linarith)]

/-- `2/3 < V` ((16.1.2)). -/
theorem V_gt : 2 / 3 < pw d Y₁ Y₂ L := by
  have := h.one_sub_V_le
  have := mL_lt h.L_pos h.L_le
  linarith

/-- **The sharp bound `v - 1 ≤ 2 L p₀ / 3`**, `p₀ = (1 - 𝖺)/s`. -/
theorem v_sharp : Y₁ 0 - 1 ≤ 2 / 3 * L * ((1 - a) / s) := by
  have := h.v_le
  have hm := third_le_mL h.L_pos h.L_le_pi
  have hs := h.s_pos
  have : (1 - a) * (L - mL L) / s ≤ (1 - a) * (2 / 3 * L) / s :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.a_lt]))
      hs.le
  have e : (1 - a) * (2 / 3 * L) / s = 2 / 3 * L * ((1 - a) / s) := by ring
  linarith

/-- **The bootstrap `2 𝖺 v < 1 + u`** (proof of Lemma 16.1.2), from
`v - 1 - 𝗽 = ∫ (W_L - K_L) z ≤ p₀ (L - m_L - k_L) ≤ p₀/2`. -/
theorem two_av_lt : 2 * a * Y₁ 0 < 1 + u := by
  have hs := h.s_pos
  have hsg := h.s_ge
  have hsl := h.s_le
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  obtain ⟨hr1, hr2⟩ := ratio_WK h.L_pos h.L_lt.le
  have hW := continuous_WL L
  have hK := continuous_KL L
  have hZ := h.Zs_le (by fun_prop)
    (fun x hx => WK_nonneg h.L_pos h.L_lt.le hx) hr1 hr2
  rw [h.bridge_WK] at hZ
  have hint : ∫ x in (0 : ℝ)..L, (WL L x - KL L x) = L - mL L - kL L := by
    rw [intervalIntegral.integral_sub ((continuous_WL L).intervalIntegrable _ _)
      ((continuous_KL L).intervalIntegrable _ _), integral_WL h.L_pos h.L_le_pi,
      integral_KL h.L_pos h.L_le_pi]
  rw [hint] at hZ
  have hI : 0 ≤ ∫ x in (0 : ℝ)..d, (WL L x - KL L x) := intervalIntegral.integral_nonneg
    h.d_nonneg fun x hx => WK_nonneg h.L_pos h.L_lt.le ⟨hx.1, hx.2.trans h.d_le⟩
  have hd := mul_nonpos_of_nonpos_of_nonneg h.dterm_nonpos hI
  have hm := third_le_mL h.L_pos h.L_le_pi
  have hk := sixth_sq_le_kL h.L_pos h.L_le_pi
  have hL1 := h.L_le
  have hL0 := h.L_pos
  -- `s (v - 1 - s u) ≤ (1 - 𝖺)/2`
  have h1 : L - mL L - kL L ≤ 1 / 2 := by nlinarith
  have h2 : s * (Y₁ 0 - 1) - s ^ 2 * u ≤ (1 - a) / 2 := by nlinarith
  have hu := h.u_pos
  have hsa := h.sa
  -- `v ≤ 1 + s u + (1 - 𝖺)/(2 s)`
  have h3 : s * Y₁ 0 ≤ s + s ^ 2 * u + (1 - a) / 2 := by linarith
  have h4 : 2 * a * s * Y₁ 0 ≤ 2 * a * s + 2 * a * s ^ 2 * u + a * (1 - a) := by nlinarith
  have h5 : 2 * a * s + a * (1 - a) < s := by nlinarith
  have h6 : 2 * a * s ^ 2 * u < s * u := by
    nlinarith [mul_pos (mul_pos hs hu) (show 0 < 1 - 2 * a * s by nlinarith)]
  have h7 : s * (2 * a * Y₁ 0) < s * (1 + u) := by nlinarith
  exact lt_of_mul_lt_mul_left h7 hs.le

/-- **`Y' < 0`** ((16.1.2)): `Y` decreases strictly on `[0, L]`.  With `E₁ = 𝖺 Y₁ - (1 + X)/2`
we have `(e^{-𝗄x} E₁)' = -e^{-𝗄x} X'/2 ≤ 0` and `E₁(0) = 𝖺 v - (1 + u)/2 < 0`; after the cut,
`𝖺 Y₂ - 1` keeps the sign of `𝖺 Y(d) - 1 ≤ 𝖺 v - 1 < 0`. -/
theorem Y_anti : StrictAntiOn (pw d Y₁ Y₂) (Icc 0 L) := by
  have hs := h.s_pos
  have hsg := h.s_ge
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  set k := a / s with hk
  have h1 : ∀ x, HasDerivAt (fun x => exp (-k * x)) (exp (-k * x) * (-k)) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (-k)).exp
  have hav := h.two_av_lt
  have hu := h.u_lt
  -- the first piece
  have hF : ∀ x, HasDerivAt (fun x => exp (-k * x) * (a * Y₁ x - (1 + X x) / 2))
      (-(exp (-k * x) * ((1 - a * X x) / s) / 2)) x := fun x => by
    refine ((h1 x).mul ((((h.hY₁ x).const_mul a).sub (((h.hX x).const_add 1).div_const 2)))).congr_deriv ?_
    rw [hk]; simp only [Pi.sub_apply]; field_simp; ring
  have hFanti : AntitoneOn (fun x => exp (-k * x) * (a * Y₁ x - (1 + X x) / 2)) (Icc 0 d) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 d)
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt))
      (fun x _ => (hF x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hF x).deriv]
    have hX1 : a * X x ≤ 1 := by
      have := h.X_le hx.1.le
      have := h.X_nonneg hx.1.le
      have : x / s ≤ 1.04 := by
        rw [div_le_iff₀ hs]; nlinarith [hx.2, h.d_le, h.L_le]
      nlinarith
    have := exp_pos (-k * x)
    have : 0 ≤ exp (-k * x) * ((1 - a * X x) / s) :=
      mul_nonneg this.le (div_nonneg (by linarith) hs.le)
    linarith
  have hE₁ : ∀ x ∈ Icc 0 d, a * Y₁ x - (1 + X x) / 2 < 0 := by
    intro x hx
    have := hFanti ⟨le_rfl, h.d_nonneg⟩ hx hx.1
    simp only [mul_zero, exp_zero, one_mul, h.X_zero] at this
    have hneg : exp (-k * x) * (a * Y₁ x - (1 + X x) / 2) < 0 := by linarith
    exact neg_of_mul_neg_right hneg (exp_pos _).le
  have hA : StrictAntiOn Y₁ (Icc 0 d) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 d) h.contY₁.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(h.hY₁ x).deriv]
    exact div_neg_of_neg_of_pos (hE₁ x ⟨hx.1.le, hx.2.le⟩) hs
  -- the second piece
  have hE₂d : a * Y₂ d - 1 < 0 := by
    rw [← h.junction]
    have hle : Y₁ d ≤ Y₁ 0 := hA.antitoneOn ⟨le_rfl, h.d_nonneg⟩ ⟨h.d_nonneg, le_rfl⟩ h.d_nonneg
    nlinarith
  have hG : ∀ x, HasDerivAt (fun x => exp (-k * x) * (a * Y₂ x - 1)) 0 x := fun x => by
    refine ((h1 x).mul (((h.hY₂ x).const_mul a).sub_const 1)).congr_deriv ?_
    rw [hk]; field_simp; ring
  have hGc : ∀ x, exp (-k * x) * (a * Y₂ x - 1) = exp (-k * d) * (a * Y₂ d - 1) := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hG y).differentiableAt) (fun y => (hG y).deriv) x d
  have hE₂ : ∀ x, a * Y₂ x - 1 < 0 := by
    intro x
    have : exp (-k * x) * (a * Y₂ x - 1) < 0 := by
      rw [hGc x]; exact mul_neg_of_pos_of_neg (exp_pos _) hE₂d
    exact neg_of_mul_neg_right this (exp_pos _).le
  have hB : StrictAntiOn Y₂ (Icc d L) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc d L) h.contY₂.continuousOn fun x _ => ?_
    rw [(h.hY₂ x).deriv]
    exact div_neg_of_neg_of_pos (hE₂ x) hs
  have hA' : StrictAntiOn (pw d Y₁ Y₂) (Icc 0 d) := fun x hx y hy hxy => by
    rw [pw_of_le hx.2, pw_of_le hy.2]; exact hA hx hy hxy
  have hB' : StrictAntiOn (pw d Y₁ Y₂) (Icc d L) := fun x hx y hy hxy => by
    rw [h.pw_of_ge hx.1, h.pw_of_ge hy.1]; exact hB hx hy hxy
  have := hA'.union hB' (isGreatest_Icc h.d_nonneg) (isLeast_Icc h.d_le)
  rwa [Icc_union_Icc_eq_Icc h.d_nonneg h.d_le] at this

end MomentSetup

end Moments

end FiveSofa

end AngledSofa
