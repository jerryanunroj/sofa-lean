import Mathlib

/-!
# Lemma A.2.2: projection of the matching vector, in general form

Lemma A.2.2 states: let `L, σ > 0`, `θ = L + σ < π`, `s = sin θ` and `v > 0`. Assume
`s > |cos θ|` and
`∫_0^L (Y(x) - 1) e^{ix} dx = s u`, `Y(x) - 1 ≤ v` (on `[0, L]`). Then `u sin σ < v sin L`.

`lemmaA22` is this statement, with the complex moment written as a complex interval integral
and `u` real (as in the printed statement, where `s u` is the real right side). The printed
proof projects onto the direction at angle `L - π / 2`; we follow it. `lemmaA22_real` is the
same statement with the two real components of the moment equation.

The two instances used in the paper are `FivePhase.projection` (Step 5 of Section A.2.1, the
acute range) and `ObtuseFive.gerver_projection` (the proof of Lemma 16.4.2, the range
`[π / 2, θ₂)`). They are proved directly in those files, by the same projection. The integrable
function `Y` is only required to be interval integrable on `[0, L]`.
-/

noncomputable section

namespace AngledSofa.Paper.LA22

open MeasureTheory Real Set intervalIntegral

/-- **Lemma A.2.2** with the moment equation in real components:
`∫_0^L (Y - 1) cos x = s u` and `∫_0^L (Y - 1) sin x = 0`. -/
theorem lemmaA22_real {L σ u v : ℝ} {Y : ℝ → ℝ} (hL : 0 < L) (hσ : 0 < σ) (hθ : L + σ < π)
    (hv : 0 < v) (hs : |cos (L + σ)| < sin (L + σ)) (hY : IntervalIntegrable Y volume 0 L)
    (hRe : ∫ x in (0 : ℝ)..L, (Y x - 1) * cos x = sin (L + σ) * u)
    (hIm : ∫ x in (0 : ℝ)..L, (Y x - 1) * sin x = 0)
    (hb : ∀ x ∈ Icc 0 L, Y x - 1 ≤ v) :
    u * sin σ < v * sin L := by
  set θ := L + σ with hθdef
  set s := sin θ with hsdef
  have hLπ : L < π := by linarith
  have hsL : 0 < sin L := sin_pos_of_pos_of_lt_pi hL hLπ
  have hsσ : 0 < sin σ := sin_pos_of_pos_of_lt_pi hσ (by linarith)
  have hY1 : IntervalIntegrable (fun x => Y x - 1) volume 0 L := hY.sub intervalIntegrable_const
  -- the projection: `∫ (Y - 1) sin (L - x) = s u sin L`
  have hproj : ∫ x in (0 : ℝ)..L, (Y x - 1) * sin (L - x) = s * u * sin L := by
    have e : ∀ x, (Y x - 1) * sin (L - x) =
        sin L * ((Y x - 1) * cos x) - cos L * ((Y x - 1) * sin x) := fun x => by
      rw [sin_sub]; ring
    rw [intervalIntegral.integral_congr (fun x _ => e x),
      intervalIntegral.integral_sub
        ((hY1.mul_continuousOn continuous_cos.continuousOn).const_mul _)
        ((hY1.mul_continuousOn continuous_sin.continuousOn).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hRe, hIm]
    ring
  -- the bound `Y - 1 ≤ v` against the nonnegative weight `sin (L - x)`
  have hle : ∫ x in (0 : ℝ)..L, (Y x - 1) * sin (L - x) ≤
      ∫ x in (0 : ℝ)..L, v * sin (L - x) := by
    refine intervalIntegral.integral_mono_on hL.le
      (hY1.mul_continuousOn (by fun_prop : Continuous fun x => sin (L - x)).continuousOn)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have h0 : 0 ≤ sin (L - x) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1])
    exact mul_le_mul_of_nonneg_right (hb x hx) h0
  have hconst : ∫ x in (0 : ℝ)..L, v * sin (L - x) = v * (1 - cos L) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun x => sin x) L, sub_self, sub_zero, integral_sin, cos_zero]
  rw [hproj, hconst] at hle
  -- `s u (1 + cos L) ≤ v sin L`
  have hsq : sin L ^ 2 = (1 - cos L) * (1 + cos L) := by nlinarith [sin_sq_add_cos_sq L]
  have hc1 : 0 ≤ 1 + cos L := by linarith [neg_one_le_cos L]
  have h1 : s * u * (1 + cos L) ≤ v * sin L := by
    have := mul_le_mul_of_nonneg_right hle hc1
    have h2 : s * u * (1 + cos L) * sin L ≤ v * sin L * sin L := by nlinarith
    exact le_of_mul_le_mul_right h2 hsL
  -- `s (1 + cos L) - sin σ = s + cos θ sin L > 0`
  have hσe : sin σ = s * cos L - cos θ * sin L := by
    rw [hsdef, show σ = θ - L by rw [hθdef]; ring, sin_sub]
  have hpos : sin σ < s * (1 + cos L) := by
    have hsL1 := sin_le_one L
    have hcb := neg_abs_le (cos θ)
    have : -(cos θ * sin L) < s := by
      rcases le_total 0 (cos θ) with h | h
      · have := mul_nonneg h hsL.le
        have : 0 < s := lt_of_le_of_lt (abs_nonneg _) hs
        linarith
      · have : -(cos θ * sin L) ≤ -cos θ := by nlinarith
        have : -cos θ ≤ |cos θ| := neg_le_abs _
        linarith
    rw [hσe]; linarith
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have : u * sin σ < 0 := mul_neg_of_neg_of_pos hu hsσ
    linarith [mul_pos hv hsL]
  · rw [hu, zero_mul]; exact mul_pos hv hsL
  · have := mul_lt_mul_of_pos_left hpos hu
    nlinarith

/-- **Lemma A.2.2** (Projection of the matching vector), as printed: for `L, σ > 0`,
`θ = L + σ < π`, `s = sin θ > |cos θ|` and `v > 0`, the complex moment equation
`∫_0^L (Y(x) - 1) e^{ix} dx = s u` and the bound `Y - 1 ≤ v` on `[0, L]` imply
`u sin σ < v sin L`. -/
theorem lemmaA22 {L σ u v : ℝ} {Y : ℝ → ℝ} (hL : 0 < L) (hσ : 0 < σ) (hθ : L + σ < π)
    (hv : 0 < v) (hs : |cos (L + σ)| < sin (L + σ)) (hY : IntervalIntegrable Y volume 0 L)
    (hM : ∫ x in (0 : ℝ)..L, ((Y x - 1 : ℝ) : ℂ) * Complex.exp (x * Complex.I) =
      ((sin (L + σ) * u : ℝ) : ℂ))
    (hb : ∀ x ∈ Icc 0 L, Y x - 1 ≤ v) :
    u * sin σ < v * sin L := by
  have hY1 : IntervalIntegrable (fun x => Y x - 1) volume 0 L := hY.sub intervalIntegrable_const
  have hc := hY1.mul_continuousOn continuous_cos.continuousOn
  have hsn := hY1.mul_continuousOn continuous_sin.continuousOn
  have hcC : IntervalIntegrable (fun x => (((Y x - 1) * cos x : ℝ) : ℂ)) volume 0 L :=
    ⟨hc.1.ofReal, hc.2.ofReal⟩
  have hsC : IntervalIntegrable (fun x => (((Y x - 1) * sin x : ℝ) : ℂ)) volume 0 L :=
    ⟨hsn.1.ofReal, hsn.2.ofReal⟩
  have e : ∀ x : ℝ, ((Y x - 1 : ℝ) : ℂ) * Complex.exp (x * Complex.I) =
      (((Y x - 1) * cos x : ℝ) : ℂ) + (((Y x - 1) * sin x : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [intervalIntegral.integral_congr (fun x _ => e x),
    intervalIntegral.integral_add hcC (hsC.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal] at hM
  have hre := congrArg Complex.re hM
  have him := congrArg Complex.im hM
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hre him
  exact lemmaA22_real hL hσ hθ hv hs hY hre him hb

end AngledSofa.Paper.LA22
