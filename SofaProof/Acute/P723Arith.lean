import SofaProof.Acute.Setup

/-!
# Proposition 7.2.3: the arithmetic of Lemma 7.2.2(ii)

From the three interval bounds of Lemma 7.2.1 and the inequality `σ ≤ τ + d⁺` we derive
`σ ≤ δ Λ(G_r) + d⁺ + C δ²` with `G_r = (g⁺ − τ)/s`, as in the proof of Lemma 7.2.2(ii): the
two `β`-walls protect at most `δ |G_r| + O(δ²)` (`posPart_le_of_wall`, `sum_beta_le`), the
two `α`-walls leave at most `(2 tan(δ/2) − σ)⁺`, and the inverse of `x ↦ x − (δ − x)⁺` takes
`δ|z|` to `δ Λ(z)` (`discrete_arith`).

Everything here is real arithmetic; the constants are explicit.
-/

noncomputable section

namespace AngledSofa.Acute

open Real

namespace P723

/-- One `β`-wall: if `X ≤ (A + sin δ · y)/m` with `0 ≤ A ≤ δ²/2`, `y ≤ Y`, `Y ≥ 0`,
`0 ≤ sin δ ≤ δ`, and `m ≥ s − δ ≥ s/2`, then `X⁺ ≤ δ Y/s + δ² (1/(2s) + 1/s² + 2Y/s²)`. -/
theorem posPart_le_of_wall {X A y Y sd m s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδs : δ ≤ s / 2) (hA : 0 ≤ A) (hA2 : A ≤ δ ^ 2 / 2) (hyY : y ≤ Y) (hY : 0 ≤ Y)
    (hsd0 : 0 ≤ sd) (hsd : sd ≤ δ) (hm : s - δ ≤ m) (hX : X ≤ (A + sd * y) / m) :
    max X 0 ≤ δ * Y * (1 / s) + δ ^ 2 * ((1 / s) / 2 + (1 / s) ^ 2 + 2 * Y * (1 / s) ^ 2) := by
  set i := 1 / s with hi
  have hi0 : 0 < i := by positivity
  have hm0 : 0 < m := by linarith
  have hnum : A + sd * y ≤ A + δ * Y := by nlinarith [mul_le_mul_of_nonneg_left hyY hsd0]
  have hX' : max X 0 ≤ (A + δ * Y) / m := by
    refine max_le (hX.trans (div_le_div_of_nonneg_right hnum hm0.le)) (by positivity)
  have hinv : 1 / m ≤ i + 2 * δ * i ^ 2 := by
    rw [hi, div_le_iff₀ hm0]
    have : s ^ 2 ≤ m * (s + 2 * δ) := by nlinarith
    have hs2 : 0 < s ^ 2 := by positivity
    field_simp
    nlinarith
  have h1 : (A + δ * Y) / m ≤ (A + δ * Y) * (i + 2 * δ * i ^ 2) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hAδ : A * δ ≤ δ ^ 2 / 2 := by nlinarith
  have h2 : (A + δ * Y) * (i + 2 * δ * i ^ 2) ≤
      δ * Y * i + δ ^ 2 * (i / 2 + i ^ 2 + 2 * Y * i ^ 2) := by
    have e : (A + δ * Y) * (i + 2 * δ * i ^ 2) =
        A * i + 2 * (A * δ) * i ^ 2 + δ * Y * i + 2 * δ ^ 2 * Y * i ^ 2 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hA2 hi0.le
    have := mul_le_mul_of_nonneg_right hAδ (sq_nonneg i)
    nlinarith
  linarith

/-- **Lemma 7.2.2(ii), the arithmetic.** With `G = (g − τ)/s` and the explicit constant
`C₁ = 1/s + 2/s² + 2(M + |τ|)/s²`, the bounds of Lemma 7.2.1 give
`σ ≤ δ Λ(G) + e + (C₁ + 1) δ²`. -/
theorem discrete_arith {σ τ' e L R S g g' T M s sd cd sm sp δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδs : δ ≤ s / 2)
    (hsd0 : 0 < sd) (hsd : sd ≤ δ) (hcd0 : 0 ≤ 1 - cd) (hcd : 1 - cd ≤ δ ^ 2 / 2)
    (hW : 2 * ((1 - cd) / sd) ≤ δ + δ ^ 2)
    (hsm : s - δ ≤ sm) (hsp : s - δ ≤ sp)
    (hgg : g' ≤ g) (hgM : |g - T| ≤ M + |T|)
    (he : 0 ≤ e) (hσ : σ ≤ τ' + e) (hτ : τ' ≤ max L 0 + max R 0 + max S 0)
    (hL : L ≤ (1 - cd + sd * (g' - T)) / sm) (hR : R ≤ (1 - cd + sd * (T - g)) / sp)
    (hS : S ≤ 2 * ((1 - cd) / sd) - σ) :
    σ ≤ Λ ((g - T) / s) * δ + e +
      ((1 / s) + 2 * (1 / s) ^ 2 + 2 * (M + |T|) * (1 / s) ^ 2 + 1) * δ ^ 2 := by
  set i := 1 / s with hi
  have hi0 : 0 < i := by positivity
  set YL := max (g' - T) 0
  set YR := max (T - g) 0
  have hYL := posPart_le_of_wall hs hδ hδ1 hδs hcd0 hcd (le_max_left (g' - T) 0)
    (le_max_right _ _) hsd0.le hsd hsm hL
  have hYR := posPart_le_of_wall hs hδ hδ1 hδs hcd0 hcd (le_max_left (T - g) 0)
    (le_max_right _ _) hsd0.le hsd hsp hR
  have hsplit : YL + YR ≤ |g - T| := by
    rcases le_total g T with hg | hg
    · rw [abs_of_nonpos (by linarith)]
      have : YL = 0 := max_eq_right (by linarith)
      have : YR = T - g := max_eq_left (by linarith)
      linarith
    · rw [abs_of_nonneg (by linarith)]
      have : YR = 0 := max_eq_right (by linarith)
      have : YL ≤ g - T := max_le (by linarith) (by linarith)
      linarith
  have hYsum : YL + YR ≤ M + |T| := hsplit.trans hgM
  have hG : |(g - T) / s| = |g - T| * i := by
    rw [abs_div, abs_of_pos hs, hi, div_eq_mul_one_div]
  -- the two `β`-walls
  have hLR : max L 0 + max R 0 ≤ δ * |(g - T) / s| +
      ((1 / s) + 2 * (1 / s) ^ 2 + 2 * (M + |T|) * (1 / s) ^ 2) * δ ^ 2 := by
    rw [hG]
    have h1 : δ * YL * i + δ * YR * i ≤ δ * |g - T| * i := by
      have := mul_le_mul_of_nonneg_left hsplit (mul_nonneg hδ.le hi0.le)
      nlinarith
    have h2 : δ ^ 2 * (2 * YL * i ^ 2) + δ ^ 2 * (2 * YR * i ^ 2) ≤
        δ ^ 2 * (2 * (M + |T|) * i ^ 2) := by
      have := mul_le_mul_of_nonneg_left hYsum (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2 * i ^ 2)
      nlinarith
    nlinarith
  have hΛ1 := abs_le_Λ ((g - T) / s)
  have hΛ2 := half_le_Λ ((g - T) / s)
  have hC : 0 ≤ (1 / s) + 2 * (1 / s) ^ 2 + 2 * (M + |T|) * (1 / s) ^ 2 := by
    have : 0 ≤ M + |T| := (abs_nonneg _).trans hgM
    positivity
  have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
  set C₁ := (1 / s) + 2 * (1 / s) ^ 2 + 2 * (M + |T|) * (1 / s) ^ 2
  have hm1 := mul_le_mul_of_nonneg_right hΛ1 hδ.le
  have hm2 := mul_le_mul_of_nonneg_right hΛ2 hδ.le
  have hm3 := mul_nonneg hC hδ2
  have e1 : (1 + |(g - T) / s|) / 2 * δ = δ / 2 + δ * |(g - T) / s| / 2 := by ring
  have e2 : |(g - T) / s| * δ = δ * |(g - T) / s| := by ring
  rcases le_or_gt σ (2 * ((1 - cd) / sd)) with hc | hc
  · have hS' : max S 0 ≤ 2 * ((1 - cd) / sd) - σ := max_le hS (by linarith)
    have : (C₁ + 1) * δ ^ 2 = C₁ * δ ^ 2 + δ ^ 2 := by ring
    linarith
  · have hS' : max S 0 = 0 := max_eq_right (by linarith)
    have : (C₁ + 1) * δ ^ 2 = C₁ * δ ^ 2 + δ ^ 2 := by ring
    linarith

end P723

end AngledSofa.Acute
