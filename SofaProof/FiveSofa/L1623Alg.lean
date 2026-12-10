import SofaProof.FiveSofa.L1623Deriv
import SofaProof.FiveSofa.L1623Num
import SofaProof.FiveSofa.L1623Gs

/-!
# The loss along the diagonal: the algebra (proof of Lemma 16.3.1)

At an interface root write `w = U = V` and `E = e^{-kL}` (paper's `k`). The variation of the arm gap
along the diagonal satisfies
`-s D_L = Q₀ + s E u_L - s g∗` with `Q₀ = s z(L) + s X'(L) = 2(1 - aw) - (1 - w)/2`.

* `one_add_cos_fw`: `1 - aX(x) = (1 - au) e^{-kx}` (the equation for `X`), so `Q₀ ≤ 2(1 - aw) ≤ 2E`.
* `loss_claim2`: `-s D_L ≤ 2E(1 + Φ_L)`, from `u_L ≤ r₂ g∗`, `v_L ≤ κ_B g∗` and `loss_numeric`.
* `loss_claim1`: `D_L ≤ 0`, from `Q₀ ≥ 17/15`, `u_L ≥ r₁ g∗` and the upper bound on `g∗` of
  `lin_gs_upper` (`gs_numeric`).
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1623

open Real Set AngledSofa.ObtuseFive AngledSofa.PivotNum

/-- **The equation for `X`**: `1 + cos θ · X(x) = (1 + cos θ · u) e^{kx}` (Lean's
`k = cos θ/sin θ`), where `X = (f - τ)/s`. -/
theorem one_add_cos_fw {θ : ℝ} (hs : sin θ ≠ 0) (u x : ℝ) :
    1 + cos θ * ((fw θ u x - tan (θ / 2)) / sin θ) =
      (1 + cos θ * u) * exp (cos θ / sin θ * x) := by
  have hτ := FiveSofa.tau_eq hs
  set h : ℝ → ℝ := fun y =>
    (1 + cos θ * ((fw θ u y - tan (θ / 2)) / sin θ)) * exp (-(cos θ / sin θ) * y) with hh
  have hd : ∀ y, HasDerivAt h 0 y := by
    intro y
    have h1 := (((hasDerivAt_fw θ u y).sub_const (tan (θ / 2))).div_const (sin θ)).const_mul
      (cos θ) |>.const_add 1
    have h2 := ((hasDerivAt_id y).const_mul (-(cos θ / sin θ))).exp
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    simp only [id]
    have hc := sin_sq_add_cos_sq θ
    have key : tan (θ / 2) * (1 + cos θ) = sin θ := by
      have : tan (θ / 2) * (1 + cos θ) * sin θ = sin θ * sin θ := by
        linear_combination (1 + cos θ) * hτ - hc
      exact mul_right_cancel₀ hs this
    calc _ = cos θ * exp (-(cos θ / sin θ) * y) / sin θ ^ 2 *
          (tan (θ / 2) * (1 + cos θ) - sin θ) := by field_simp; ring
      _ = 0 := by rw [key, sub_self, mul_zero]
  have hc : ∀ y, h y = h 0 := fun y =>
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y 0
  have h0 : h 0 = 1 + cos θ * u := by
    simp only [hh, mul_zero, exp_zero, mul_one]
    rw [show fw θ u 0 = tan (θ / 2) + sin θ * u from linODE_self _ _ _ _]
    field_simp
    ring
  have := hc x
  rw [h0] at this
  simp only [hh] at this
  have e : exp (-(cos θ / sin θ) * x) * exp (cos θ / sin θ * x) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  calc 1 + cos θ * ((fw θ u x - tan (θ / 2)) / sin θ)
      = (1 + cos θ * ((fw θ u x - tan (θ / 2)) / sin θ)) * exp (-(cos θ / sin θ) * x) *
          exp (cos θ / sin θ * x) := by rw [mul_assoc, e, mul_one]
    _ = (1 + cos θ * u) * exp (cos θ / sin θ * x) := by rw [this]

/-- `Q₀ = f'(L) - g'(L)` at `f = g`, in terms of `w = U`. -/
theorem loss_Q0 {s k τ f A U : ℝ} (hs0 : 0 < s) (hk : k * s = -A) (hτ : τ * s = 1 + A)
    (hsA : s ^ 2 + A ^ 2 = 1) (hU : U = (f - τ) / s) :
    (k * f + τ / s) - (-k * f + (1 / 2 - τ / (2 * s) - f / (2 * s))) =
      3 / 2 + U / 2 - 2 * A * U := by
  have hf : f = τ + s * U := by rw [hU]; field_simp; ring
  subst hf
  have key : τ * (1 - A) = s := by
    have : τ * (1 - A) * s = s * s := by linear_combination (1 - A) * hτ - hsA
    exact mul_right_cancel₀ hs0.ne' this
  have hk' : k * s + A = 0 := by linarith
  have e : (k * (τ + s * U) + τ / s) -
      (-k * (τ + s * U) + (1 / 2 - τ / (2 * s) - (τ + s * U) / (2 * s))) -
      (3 / 2 + U / 2 - 2 * A * U) = 2 / s * (τ * (k * s + 1) - s) + 2 * U * (k * s + A) := by
    field_simp; ring
  have k2 : τ * (k * s + 1) - s = 0 := by rw [hk]; linarith
  rw [k2, hk', mul_zero, mul_zero, add_zero] at e
  linarith

/-- Claim 2 of the loss estimate: `-s D_L ≤ 2E(1 + Φ_L)`. Here `Q₀ = 3/2 + U/2 - 2AU`,
`1 - AU = (1 - Au) E`, `a = u_L`, `b = v_L`, `sA = sin(θ - φ)`, `sφ = sin φ`, `lam = λ`. -/
theorem loss_claim2 {s E A U u Q0 a b gs sφ sA lam r κ : ℝ} (hs0 : 0 < s)
    (hQ : Q0 = 3 / 2 + U / 2 - 2 * A * U) (hU1 : U ≤ 1) (hE : 1 - A * U = (1 - A * u) * E)
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hE0 : 0 < E) (hE1 : E ≤ 1)
    (ha0 : 0 ≤ a) (ha : a ≤ r * gs) (hb0 : 0 ≤ b) (hb : b ≤ κ * gs) (hgs : 0 < gs)
    (hr1 : r ≤ 1) (hnum : s * r + sφ * κ ≤ s) (hsA : 0 ≤ sA * a) (hlam : 2 ≤ lam) :
    Q0 + a * s * E - s * gs ≤ 2 * E * (1 + (sA * a - sφ * b) / lam) := by
  have hlam0 : 0 < lam := by linarith
  have hQ0 : Q0 ≤ 2 * E := by
    have : Q0 = 2 * (1 - A * U) - (1 - U) / 2 := by rw [hQ]; ring
    rw [this, hE]
    nlinarith [mul_nonneg hA hu]
  have hrest : a * s * E - s * gs ≤ 2 * E * ((sA * a - sφ * b) / lam) := by
    rcases le_or_gt 0 sφ with hφ | hφ
    · have h1 : -(sφ * b) / 2 ≤ (sA * a - sφ * b) / lam := by
        rw [div_le_div_iff₀ (by norm_num) hlam0]
        nlinarith [mul_nonneg hφ hb0]
      have h2 : a * s + sφ * b ≤ s * gs := by
        nlinarith [mul_le_mul_of_nonneg_left ha hs0.le, mul_le_mul_of_nonneg_left hb hφ]
      have h3 : 0 ≤ a * s + sφ * b := by positivity
      have h4 : E * (a * s + sφ * b) ≤ s * gs := by
        nlinarith [mul_le_mul_of_nonneg_right hE1 h3]
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * E)]
    · have h1 : 0 ≤ (sA * a - sφ * b) / lam := by
        apply div_nonneg _ hlam0.le
        nlinarith [mul_nonneg (neg_nonneg.2 hφ.le) hb0]
      have h2 : a * E ≤ gs := by
        nlinarith [mul_le_mul_of_nonneg_left hE1 ha0, mul_le_mul_of_nonneg_right hr1 hgs.le]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * E) h1, mul_le_mul_of_nonneg_left h2 hs0.le]
  nlinarith

/-- The numerical upper bound on `g∗` used in claim 1. Here `β = 1 + kL` (Lean's `k`),
`c = 1 - cos L` and `m = L/2 - 5L³/96`. -/
theorem gs_numeric {L β gs c : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) (hβ0 : 1 - 3 / 8 * L ≤ β)
    (hgs : 0 < gs) (hc : L ^ 2 / 2 - 5 * L ^ 4 / 96 ≤ c) (hgc : gs * β * c ^ 2 ≤ L ^ 4 / 6) :
    gs * (1 - β ^ 2 * (L / 2 - 5 * L ^ 3 / 96)) ≤ 17 / 15 := by
  set c0 := 1 / 2 - 5 * L ^ 2 / 96 with hc0
  have hc0p : 0 < c0 := by rw [hc0]; nlinarith
  have hβp : 0 < β := by linarith
  have hm : 0 ≤ L / 2 - 5 * L ^ 3 / 96 := by nlinarith [pow_pos hL0 2, pow_pos hL0 3]
  have hcc : L ^ 2 * c0 ≤ c := by rw [hc0]; linarith
  have hcp : 0 ≤ L ^ 2 * c0 := by positivity
  have hsq : (L ^ 2 * c0) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hcp hcc 2
  have hgb : 0 ≤ gs * β := by positivity
  have h1 : gs * β * c0 ^ 2 * L ^ 4 ≤ L ^ 4 / 6 := by
    have := mul_le_mul_of_nonneg_left hsq hgb
    nlinarith
  have h2 : gs * β * c0 ^ 2 ≤ 1 / 6 := by
    have hL4 : 0 < L ^ 4 := by positivity
    nlinarith
  have hpoly : 0 ≤ 34 / 5 * (1 - 3 / 8 * L) * c0 ^ 2 +
      (1 - 3 / 8 * L) ^ 2 * (L / 2 - 5 * L ^ 3 / 96) - 1 := by
    rw [hc0]
    have h0 := hL0.le
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hL1), pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4,
      mul_nonneg (pow_nonneg h0 2) (sub_nonneg.2 hL1), mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 hL1),
      mul_nonneg (pow_nonneg h0 4) (sub_nonneg.2 hL1)]
  have hb' : 0 ≤ 1 - 3 / 8 * L := by linarith
  have hmono : 1 - β ^ 2 * (L / 2 - 5 * L ^ 3 / 96) ≤ 34 / 5 * β * c0 ^ 2 := by
    have e1 : 34 / 5 * (1 - 3 / 8 * L) * c0 ^ 2 ≤ 34 / 5 * β * c0 ^ 2 := by
      have := mul_le_mul_of_nonneg_right hβ0 (sq_nonneg c0); nlinarith
    have e2 : (1 - 3 / 8 * L) ^ 2 * (L / 2 - 5 * L ^ 3 / 96) ≤ β ^ 2 * (L / 2 - 5 * L ^ 3 / 96) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb' hβ0 2) hm
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hmono hgs.le]

/-- Claim 1 of the loss estimate: `D_L ≤ 0`, i.e. `0 ≤ Q₀ + s E u_L - s g∗`. -/
theorem loss_claim1 {s E Q0 a gs β m : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hQ : 17 / 15 ≤ Q0)
    (ha : β * m / s * gs ≤ a) (hβE : β ≤ E) (hβ : 0 ≤ β) (hm : 0 ≤ m) (hgs : 0 < gs)
    (hnum : gs * (1 - β ^ 2 * m) ≤ 17 / 15) :
    0 ≤ Q0 + a * s * E - s * gs := by
  have h1 : β * m * gs ≤ a * s := by
    have := mul_le_mul_of_nonneg_right ha hs0.le
    rwa [show β * m / s * gs * s = β * m * gs by field_simp] at this
  have h2 : 0 ≤ β * m * gs := by positivity
  have h3 : β * m * gs * β ≤ a * s * E := by
    have hE0 : 0 ≤ E := le_trans hβ hβE
    calc β * m * gs * β ≤ β * m * gs * E := mul_le_mul_of_nonneg_left hβE h2
      _ ≤ a * s * E := mul_le_mul_of_nonneg_right h1 hE0
  have h4 : s * gs ≤ gs := by nlinarith
  nlinarith

end AngledSofa.FiveSofa.L1623
