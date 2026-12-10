import SofaStatement.GerverCalculus

/-!
# Horizontal normalization of Gerver's path

The second and fourth parameter equations fix the translation of the reflected
contact curve. Evaluating the four polynomial moments gives 3(1 − x(0)) = λ.
-/

noncomputable section
namespace AngledSofa.Bridge
open Real MeasureTheory Set GerverFormula
local notation "L" => (Real.pi / 2)

theorem cosine_moment {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (d e k : ℝ)
    (he : ∀ t ∈ Ioo a b, f t = d + e * t + k * t ^ 2) :
    ∫ t in a..b, f t * cos t =
      ((d + e * b + k * b ^ 2) * sin b + (e + 2 * k * b) * cos b - 2 * k * sin b) -
      ((d + e * a + k * a ^ 2) * sin a + (e + 2 * k * a) * cos a - 2 * k * sin a) := by
  have h := integral_quad_trig 0 0 0 d e k a b
  simp only [zero_mul, mul_zero, add_zero, zero_add, neg_zero] at h
  refine Eq.trans (integral_congr_open hab (g := fun t => (d + e * t + k * t ^ 2) * cos t)
    (fun t ht => by rw [he t ht])) h

theorem radius_moment {A B φ ψ : ℝ} (h : ABφθSpec A B φ ψ) :
    3 * (1 - x A B φ ψ 0) = B * cos φ + A * sin φ + sin φ / 2 + cos φ := by
  obtain ⟨hφ, hp, hψ, -, -, -, e₂, -, e₄⟩ := h
  let ρ := r A B φ ψ
  have hi : ∀ a b, IntervalIntegrable (fun t => ρ t * cos t) volume a b :=
    fun a b => (radius_integrable A B φ ψ a b).mul_continuousOn continuous_cos.continuousOn
  have m₁ := cosine_moment hφ ρ (1/2) 0 0 (by
    intro t ht
    simp [ρ, r, ht.2.le])
  have m₂ := cosine_moment hp ρ ((1 + A - φ) / 2) (1/2) 0 (by
    intro t ht
    simp only [ρ, r, if_neg (not_le.mpr ht.1), if_pos ht.2.le]
    ring)
  have m₃ := cosine_moment (show ψ ≤ L - ψ by linarith) ρ (A - φ) 1 0 (by
    intro t ht
    simp only [ρ, r, if_neg (not_le.mpr (hp.trans_lt ht.1)), if_neg (not_le.mpr ht.1),
      if_pos ht.2.le]
    ring)
  have m₄ := cosine_moment (show L - ψ ≤ L - φ by linarith) ρ
    (B - (L - φ) * (1 + A) / 2 - (L - φ) ^ 2 / 4) ((1 + A + L - φ) / 2) (-1/4) (by
    intro t ht
    have hlt : ψ < t := by linarith [ht.1]
    simp only [ρ, r, if_neg (not_le.mpr (hp.trans_lt hlt)), if_neg (not_le.mpr hlt),
      if_neg (not_le.mpr ht.1), if_pos ht.2.le]
    ring)
  unfold x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ (L - φ)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi φ ψ) (hi ψ (L - φ)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi ψ (L - ψ)) (hi (L - ψ) (L - φ)),
    m₁, m₂, m₃, m₄, sin_zero, cos_zero, sin_pi_div_two_sub, cos_pi_div_two_sub,
    sin_pi_div_two_sub, cos_pi_div_two_sub]
  linear_combination 3 * cos ψ * e₄ - e₂

theorem gerver_width {φ ψ lam : ℝ} (h : FivePhaseSpec L φ ψ lam) :
    3 * (1 - x (fI L lam φ - 1) (gI L lam φ - 1) φ ψ 0) = lam := by
  rw [radius_moment (abφθSpec_of_fivePhaseSpec h), fI_pi_div_two, gI_pi_div_two]
  linear_combination lam * sin_sq_add_cos_sq φ

end AngledSofa.Bridge
