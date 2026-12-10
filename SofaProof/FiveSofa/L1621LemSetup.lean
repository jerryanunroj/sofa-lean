import SofaProof.FiveSofa.GapMain
import SofaProof.FiveSofa.L1621LemResp

/-!
# Static facts of the obtuse moment problem used in Lemma 16.2.1 and (16.22)

For a `MomentSetup` with the obtuse cut `d = L`:

* `X_ge_u`: `u ≤ X` on `[0, L]`, since `X` increases.
* `u_add_a_lt`: `u + a < 1/2`, from `u ≤ k_L/(1 + a)` and `k_L < 1/6`. This is the step
  `a(u + a) ≤ a/2` of the proof of Lemma 16.2.1.
* `p_le_sin`: `p = s u ≤ (v - 1) sin L` (proof of Lemma 16.1.2, "Recovery of the angle":
  "Since `Y` decreases, `R = 0` gives `p ≤ (v − 1) sin L`").
* `chord_le`: at a match `Y` is concave on `[0, L]` (proof of Lemma 16.3.1: "`z` is nondecreasing
  by the argument for (16.18), so `Y` is concave"). Hence `Y ≥ V + (v - V)(1 - x/L)`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set intervalIntegral AngledSofa.FiveSofa.Moments

namespace SetupO

variable {a s L u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h : MomentSetup a s L L u X Y₁ Y₂)
include h

omit h in
theorem pw_eq {x : ℝ} (hx : x ≤ L) : pw L Y₁ Y₂ x = Y₁ x := MomentSetup.pw_of_le hx

theorem L_le_one : L ≤ 1 := by linarith [h.L_le]

/-- `u ≤ X` on `[0, L]`. -/
theorem X_ge_u {x : ℝ} (hx : x ∈ Icc 0 L) : u ≤ X x := by
  have := h.X_mono le_rfl hx.1 (hx.2.trans (L_le_one h))
  rwa [h.X_zero] at this

/-- `a X < 1` on `[0, L]`. -/
theorem aX_lt {x : ℝ} (hx : x ∈ Icc 0 L) : a * X x < 1 := by
  have hs := h.s_pos
  have hsg := h.s_ge
  have hX := h.X_le hx.1
  have hu := h.u_lt
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  have hX0 := h.X_nonneg hx.1
  have hxs : x / s ≤ 0.966 / 0.93 := by
    rw [div_le_div_iff₀ hs (by norm_num)]; nlinarith [hx.2, h.L_le]
  have : X x ≤ 1.25 := by norm_num at hxs ⊢; linarith
  nlinarith

/-- **`u + a < 1/2`** (proof of Lemma 16.2.1, `a(u + a) ≤ a/2`). -/
theorem u_add_a_lt : u + a < 1 / 2 := by
  have hu := h.u_le
  have hk := kL_lt h.L_pos h.L_le
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  have h1 : u * (1 + a) ≤ kL L := (le_div_iff₀ (by linarith)).mp hu
  have h2 : (u + a) * (1 + a) < 1 / 2 * (1 + a) := by nlinarith
  exact lt_of_mul_lt_mul_right h2 (by linarith)

/-- `Y₁' = (a Y₁ - (1 + X)/2)/s < 0` on `[0, L]`. -/
theorem dY_neg {x : ℝ} (hx : x ∈ Icc 0 L) : (a * Y₁ x - (1 + X x) / 2) / s < 0 := by
  have hs := h.s_pos
  have hav := h.two_av_lt
  have hXu := X_ge_u h hx
  have hYv : Y₁ x ≤ Y₁ 0 := by
    have := h.Y_anti.antitoneOn ⟨le_rfl, h.L_pos.le⟩ hx hx.1
    rwa [pw_eq hx.2, pw_eq h.L_pos.le] at this
  have := mul_le_mul_of_nonneg_left hYv h.a_nonneg
  exact div_neg_of_neg_of_pos (by linarith) hs

/-- **`p ≤ (v - 1) sin L`** (proof of Lemma 16.1.2): integrate
`((sin L - sin x)(Y - 1))' = -cos x (Y - 1) + (sin L - sin x) Y'`. -/
theorem p_le_sin : s * u ≤ (Y₁ 0 - 1) * sin L := by
  have hs := h.s_pos
  have hYc := h.contY₁
  have hXc := h.contX
  have hd : ∀ x ∈ uIcc 0 L, HasDerivAt (fun x => (sin L - sin x) * (Y₁ x - 1))
      (-((Y₁ x - 1) * cos x) + (sin L - sin x) * ((a * Y₁ x - (1 + X x) / 2) / s)) x := by
    intro x _
    refine (((hasDerivAt_const x (sin L)).sub (hasDerivAt_sin x)).mul
      ((h.hY₁ x).sub_const 1)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_neg] at hI
  have hcos : ∫ x in (0 : ℝ)..L, (Y₁ x - 1) * cos x = s * u := by
    rw [← h.cosine]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h.L_pos.le] at hx
    simp only [pw_eq hx.2]
  have hneg : ∫ x in (0 : ℝ)..L, (sin L - sin x) * ((a * Y₁ x - (1 + X x) / 2) / s) ≤ 0 := by
    have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h.L_pos.le
      (f := fun x => (sin L - sin x) * (-((a * Y₁ x - (1 + X x) / 2) / s))) fun x hx => by
        have h1 : sin x ≤ sin L := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, pi_pos])
          (by linarith [h.L_lt]) hx.2
        exact mul_nonneg (by linarith) (by linarith [dY_neg h hx])
    simp only [mul_neg, intervalIntegral.integral_neg] at this
    linarith
  rw [hcos] at hI
  simp only [sub_self, zero_mul, sin_zero, sub_zero] at hI
  linarith

/-- **The chord bound**: at a match `Y` is concave on `[0, L]` (`z = -Y'` increases), so
`V + (v - V)(1 - x/L) ≤ Y(x)`. -/
theorem chord_le {x : ℝ} (hx : x ∈ Icc 0 L) :
    Y₁ L + (Y₁ 0 - Y₁ L) * (1 - x / L) ≤ Y₁ x := by
  have hs := h.s_pos
  have hL := h.L_pos
  have hYc := h.contY₁
  have hXc := h.contX
  set g : ℝ → ℝ := fun x => (a * Y₁ x - (1 + X x) / 2) / s with hg
  have hgd : ∀ x, HasDerivAt g ((a * g x - (1 - a * X x) / (2 * s)) / s) x := by
    intro x
    refine ((((h.hY₁ x).const_mul a).sub (((h.hX x).const_add 1).div_const 2)).div_const
      s).congr_deriv ?_
    simp only [hg]; field_simp
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hanti : AntitoneOn g (Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) hgc.continuousOn
      (fun y _ => (hgd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    have hy' : y ∈ Icc 0 L := ⟨hy.1.le, hy.2.le⟩
    rw [(hgd y).deriv]
    have h1 := dY_neg h hy'
    have h2 := aX_lt h hy'
    have h3 : a * g y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.a_nonneg h1.le
    have h4 : 0 < (1 - a * X y) / (2 * s) := div_pos (by linarith) (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
  have hderiv : ∀ y, deriv Y₁ y = g y := fun y => (h.hY₁ y).deriv
  have hconc : ConcaveOn ℝ (Icc 0 L) Y₁ := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 L) hYc.continuousOn
      (fun y _ => (h.hY₁ y).differentiableAt.differentiableWithinAt) ?_
    intro y hy z hz hyz
    rw [hderiv, hderiv]
    exact hanti (interior_subset hy) (interior_subset hz) hyz
  have hb0 : 0 ≤ x / L := div_nonneg hx.1 hL.le
  have hb1 : x / L ≤ 1 := (div_le_one hL).mpr hx.2
  have key := hconc.2 (⟨le_rfl, hL.le⟩ : (0 : ℝ) ∈ Icc 0 L) (⟨hL.le, le_rfl⟩ : L ∈ Icc 0 L)
    (by linarith : (0 : ℝ) ≤ 1 - x / L) hb0 (by ring : 1 - x / L + x / L = 1)
  simp only [smul_eq_mul, mul_zero, zero_add] at key
  rw [div_mul_cancel₀ x hL.ne'] at key
  linarith

end SetupO

end AngledSofa.FiveSofa.L1621
