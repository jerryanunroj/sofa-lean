import Mathlib

/-!
# The moment kernels of Section 16.1 ((16.1.3)–(16.1.4))

For a contact length `0 < L ≤ π` the moment equations (16.1.3) are
`v - 1 = ∫₀^L W_L z`, `𝗽 = ∫₀^L K_L z`, `1 - V = ∫₀^L (1 - W_L) z`, with the kernels
`W_L(x) = (cos x - cos L)/(1 - cos L)` and `K_L(x) = sin x - (1 - cos x) cot (L/2)`.

This file proves the following facts about the kernels:
* the product form `K_L(x) = 2 sin (x/2) sin ((L - x)/2) / sin (L/2)` and `K_L > 0` on `(0, L)`;
* `1 - W_L(x) = sin² (x/2) / sin² (L/2)` and `1 - W_L(L y) ≥ y²` ((16.1.4), by concavity
  of the sine);
* the masses `m_L = ∫₀^L (1 - W_L) = (L - sin L)/(1 - cos L)` and
  `k_L = ∫₀^L K_L = 2 - L cot (L/2)` ((16.1.5));
* the lower bound `L/3 ≤ m_L`, from the comparison `1 - W_L(x) ≥ (x/L)²`.

The file depends only on Mathlib.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace Moments

open Real Set intervalIntegral

/-- The weight `W_L(x) = (cos x - cos L)/(1 - cos L)` of the moment `v - 1`. -/
def WL (L x : ℝ) : ℝ := (cos x - cos L) / (1 - cos L)

/-- The weight `K_L(x) = sin x - (1 - cos x) cot (L/2)` of the moment `𝗽 = s u`. -/
def KL (L x : ℝ) : ℝ := sin x - (1 - cos x) * (cos (L / 2) / sin (L / 2))

/-- The mass `m_L = (L - sin L)/(1 - cos L)` of the weight `1 - W_L`. -/
def mL (L : ℝ) : ℝ := (L - sin L) / (1 - cos L)

/-- The mass `k_L = 2 - L cot (L/2)` of the weight `K_L`. -/
def kL (L : ℝ) : ℝ := 2 - L * (cos (L / 2) / sin (L / 2))

variable {L : ℝ}

theorem sin_half_pos (h0 : 0 < L) (h1 : L ≤ π) : 0 < sin (L / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])

theorem one_sub_cos_eq (x : ℝ) : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
  have h1 := cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h1
  have h := sin_sq_add_cos_sq (x / 2)
  nlinarith

theorem one_sub_cos_pos (h0 : 0 < L) (h1 : L ≤ π) : 0 < 1 - cos L := by
  rw [one_sub_cos_eq]; have := sin_half_pos h0 h1; positivity

/-- **The product form of `K_L`**: `K_L(x) = 2 sin (x/2) sin ((L - x)/2) / sin (L/2)`. -/
theorem KL_eq (h0 : 0 < L) (h1 : L ≤ π) (x : ℝ) :
    KL L x = 2 * sin (x / 2) * sin ((L - x) / 2) / sin (L / 2) := by
  have hs := (sin_half_pos h0 h1).ne'
  have e1 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← sin_two_mul]; ring_nf
  have e2 : sin ((L - x) / 2) = sin (L / 2) * cos (x / 2) - cos (L / 2) * sin (x / 2) := by
    rw [show (L - x) / 2 = L / 2 - x / 2 by ring, sin_sub]
  rw [KL, e1, one_sub_cos_eq x, e2]
  field_simp

/-- `K_L > 0` on `(0, L)`. -/
theorem KL_pos (h0 : 0 < L) (h1 : L ≤ π) {x : ℝ} (hx : x ∈ Ioo 0 L) : 0 < KL L x := by
  rw [KL_eq h0 h1]
  have a := sin_pos_of_pos_of_lt_pi (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
  have b := sin_pos_of_pos_of_lt_pi (x := (L - x) / 2) (by linarith [hx.2])
    (by linarith [hx.1, pi_pos])
  have c := sin_half_pos h0 h1
  positivity

/-- `1 - W_L(x) = sin² (x/2) / sin² (L/2)`. -/
theorem one_sub_WL (h0 : 0 < L) (h1 : L ≤ π) (x : ℝ) :
    1 - WL L x = sin (x / 2) ^ 2 / sin (L / 2) ^ 2 := by
  have hc := (one_sub_cos_pos h0 h1).ne'
  have hs := (sin_half_pos h0 h1).ne'
  have e : 1 - WL L x = (1 - cos x) / (1 - cos L) := by
    rw [WL]; field_simp; ring
  rw [e, one_sub_cos_eq x, one_sub_cos_eq L]
  field_simp

/-- **(16.1.4), the comparison for `1 - W_L`**: `1 - W_L(L y) ≥ y²` for `0 ≤ y ≤ 1`, by
concavity of the sine. -/
theorem sq_le_one_sub_WL (h0 : 0 < L) (h1 : L ≤ π) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y ^ 2 ≤ 1 - WL L (L * y) := by
  rw [one_sub_WL h0 h1]
  have hs := sin_half_pos h0 h1
  have hconc : y * sin (L / 2) ≤ sin (L * y / 2) := by
    have := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      (show L / 2 ∈ Icc 0 π from ⟨by linarith, by linarith [pi_pos]⟩)
      (show (0 : ℝ) ≤ 1 - y by linarith) hy0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at this
    rw [show L * y / 2 = y * (L / 2) by ring]
    linarith
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ y * sin (L / 2) := by positivity
  nlinarith

/-- **The mass of `1 - W_L`** ((16.1.5)): `∫₀^L (1 - W_L) = m_L`. -/
theorem integral_one_sub_WL (h0 : 0 < L) (h1 : L ≤ π) :
    ∫ x in (0 : ℝ)..L, (1 - WL L x) = mL L := by
  have hc := (one_sub_cos_pos h0 h1).ne'
  have e : (fun x => 1 - WL L x) = fun x => (1 - cos x) / (1 - cos L) := by
    funext x; rw [WL]; field_simp; ring
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegrable_cos, integral_cos, integral_const, mL]
  simp

/-- **The mass of `K_L`** ((16.1.5)): `∫₀^L K_L = k_L = 2 - L cot (L/2)`. -/
theorem integral_KL (h0 : 0 < L) (h1 : L ≤ π) : ∫ x in (0 : ℝ)..L, KL L x = kL L := by
  have hs := (sin_half_pos h0 h1).ne'
  have e : (fun x => KL L x) =
      fun x => sin x - (cos (L / 2) / sin (L / 2)) * (1 - cos x) := by
    funext x; rw [KL]; ring
  rw [e, intervalIntegral.integral_sub intervalIntegrable_sin
    ((intervalIntegrable_const.sub intervalIntegrable_cos).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegrable_cos, integral_sin, integral_cos, integral_const, kL]
  simp only [cos_zero, sin_zero, sub_zero, smul_eq_mul, mul_one]
  have e1 : sin L = 2 * sin (L / 2) * cos (L / 2) := by rw [← sin_two_mul]; ring_nf
  rw [one_sub_cos_eq L, e1]
  field_simp
  have := sin_sq_add_cos_sq (L / 2)
  linear_combination 2 * sin (L / 2) * this

/-- **`m_L ≥ L/3`** ((16.1.5)), from `1 - W_L(x) ≥ (x/L)²`. -/
theorem third_le_mL (h0 : 0 < L) (h1 : L ≤ π) : L / 3 ≤ mL L := by
  rw [← integral_one_sub_WL h0 h1]
  have hc := one_sub_cos_pos h0 h1
  have hcont : Continuous fun x => 1 - WL L x := by
    unfold WL; fun_prop
  have hmono : ∫ x in (0 : ℝ)..L, (x / L) ^ 2 ≤ ∫ x in (0 : ℝ)..L, (1 - WL L x) := by
    refine intervalIntegral.integral_mono_on h0.le
      ((by fun_prop : Continuous fun x : ℝ => (x / L) ^ 2).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) fun x hx => ?_
    have := sq_le_one_sub_WL h0 h1 (y := x / L) (div_nonneg hx.1 h0.le)
      ((div_le_one h0).2 hx.2)
    rwa [mul_div_cancel₀ _ h0.ne'] at this
  have hint : ∫ x in (0 : ℝ)..L, (x / L) ^ 2 = L / 3 := by
    have e : (fun x : ℝ => (x / L) ^ 2) = fun x => (1 / L ^ 2) * x ^ 2 := by
      funext x; field_simp
    rw [e, intervalIntegral.integral_const_mul, integral_pow]
    field_simp
    ring
  linarith

end Moments

end FiveSofa

end AngledSofa
