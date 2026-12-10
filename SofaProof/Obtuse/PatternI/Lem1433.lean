import SofaProof.Obtuse.PatternI.Lem1433Alg
import SofaProof.Obtuse.PatternI.Lem1433Sturm
import SofaProof.Obtuse.PatternI.Lem1433Integral
import SofaProof.Obtuse.PatternI.Thm1982

/-!
# Lemma 14.3.3: `(sin θ · T(θ))′ > 0` on `(π/2, π)`

We prove `Obtuse.PatternI.Lem1433` (stated in `PatternI/Thm1982.lean`).

Fix `π/2 < θ < π` and write `γ = π - θ`, `a = -cos θ ∈ (0, 1)`, `s = sin θ`. By
`lem1433_sinT_deriv_eq` (contact relations of Lemma 14.1.7 and Lemma 14.3.2),
`(sT)′ = c T + s T′ = ∫₀^γ J` with
`J = s² ϱA ϱC (sin²(θ+t) + sin² t) - a (ϱA sin²(θ+t) + ϱC sin² t)`.
The integrand is symmetric under `t ↦ γ - t`. For `t ∈ [γ/2, γ]` write `φ = ν (t - γ/2) ∈ [0, X]`
and `y = 2t - γ ∈ [0, γ]`. Then `ϱA = P + Q`, `ϱC = P - Q` with `P = r₀ + m cos φ`,
`Q = m χ sin φ`, `sin²(θ+t) + sin² t = 1 - a cos y` and `sin² t - sin²(θ+t) = s sin y`.
The Sturm comparison (`sturm_comparison`, with frequency `ν/2`) gives
`sin φ (1 - a cos y) ≤ s sin y sin X`, and `one_sub_cos_sin_X_ge` gives
`a ≤ 2 s² m χ sin X`. The algebraic lemma `lem1433_alg` then shows `J > 0`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set MeasureTheory AngledSofa.Teardrop

/-- The integrand of `(sin θ · T)′` is symmetric under `t ↦ γ - t`. -/
theorem sinTIntegrand_symm (θ t : ℝ) : sinTIntegrand θ (π - θ - t) = sinTIntegrand θ t := by
  have e1 : ρA θ (π - θ - t) = ρC θ t := rfl
  have e2 : ρC θ (π - θ - t) = ρA θ t := by rw [ρC]; congr 1; ring
  have e3 : sin (θ + (π - θ - t)) = sin t := by
    rw [show θ + (π - θ - t) = π - t by ring, sin_pi_sub]
  have e4 : sin (π - θ - t) = sin (θ + t) := by
    rw [show π - θ - t = π - (θ + t) by ring, sin_pi_sub]
  unfold sinTIntegrand
  rw [e1, e2, e3, e4]
  ring

/-- The two trigonometric identities used in the proof of Lemma 14.3.3, with
`y = 2t - (π - θ)`. -/
theorem lem1433_trig (θ t : ℝ) :
    sin (θ + t) ^ 2 + sin t ^ 2 = 1 - (-cos θ) * cos (2 * t - (π - θ)) ∧
    sin t ^ 2 - sin (θ + t) ^ 2 = sin θ * sin (2 * t - (π - θ)) := by
  have hs : sin (2 * t - (π - θ)) =
      -(2 * sin t * cos t * cos θ + (2 * cos t ^ 2 - 1) * sin θ) := by
    rw [show 2 * t - (π - θ) = (2 * t + θ) - π by ring, sin_sub_pi, sin_add, sin_two_mul,
      cos_two_mul]
  have hc : cos (2 * t - (π - θ)) =
      -((2 * cos t ^ 2 - 1) * cos θ - 2 * sin t * cos t * sin θ) := by
    rw [show 2 * t - (π - θ) = (2 * t + θ) - π by ring, cos_sub_pi, cos_add, sin_two_mul,
      cos_two_mul]
  have hθ := sin_sq_add_cos_sq θ
  have ht := sin_sq_add_cos_sq t
  rw [hs, hc, sin_add]
  constructor
  · linear_combination (cos t ^ 2) * hθ + (cos θ ^ 2 + 1) * ht
  · linear_combination (cos t ^ 2 - 1) * hθ + (1 - cos θ ^ 2) * ht

/-- `J > 0` on the half `[γ/2, γ]`. -/
theorem sinTIntegrand_pos_half {θ : ℝ} (h : Angle θ) (hc : cos θ < 0) {t : ℝ}
    (ht0 : (π - θ) / 2 ≤ t) (ht1 : t ≤ π - θ) : 0 < sinTIntegrand θ t := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ν θ * (t - (π - θ) / 2) := ⟨_, rfl⟩
  have hν := h.ν_pos
  have hs := h.sin_pos
  have h2c := two_add_cos_pos θ
  have hΦ := h.Φ_pos
  have hX := h.ν_mul_half_gamma
  have hφ0 : 0 ≤ φ := by rw [hφ]; exact mul_nonneg hν.le (by linarith)
  have hφX : φ ≤ X θ := by
    rw [hφ, ← hX]; exact mul_le_mul_of_nonneg_left (by linarith) hν.le
  have hXπ := h.X_le_pi_div_two
  -- the Sturm comparison with frequency `ν/2`
  have hst : sin φ * (1 - (-cos θ) * cos (2 * t - (π - θ))) ≤
      sin θ * sin (2 * t - (π - θ)) * sin (X θ) := by
    have hl2 : (ν θ / 2) ^ 2 * sin (π - θ) ^ 2 ≤ 1 := by
      rw [h.sin_gamma, ν, div_pow, div_pow, div_mul_eq_mul_div, div_mul_cancel₀ _
        (pow_ne_zero 2 h.sin_ne), h.sigmaHat_sq]
      nlinarith [sq_nonneg (cos θ)]
    have hlγ : ν θ / 2 * (π - θ) = X θ := by rw [← hX]; ring
    have := sturm_comparison h.gamma_pos h.gamma_le (half_pos hν) hl2 (by rw [hlγ]; exact hXπ)
      (y := 2 * t - (π - θ)) (by linarith) (by linarith)
    rw [hlγ, h.sin_gamma, h.cos_gamma, show ν θ / 2 * (2 * t - (π - θ)) = φ by rw [hφ]; ring]
      at this
    exact this
  -- `a ≤ 2 r*`
  have hσχ := sigmaHat_mul_χ θ
  have hχ := h.χ_pos
  have hK : -cos θ ≤ 2 * (sin θ ^ 2 * m θ * χ θ * sin (X θ)) := by
    have hmeq : 2 * (sin θ ^ 2 * m θ * χ θ * sin (X θ)) =
        -3 * cos θ * χ θ * sin (X θ) / ((2 + cos θ) * (cos (X θ) + χ θ * sin (X θ))) := by
      rw [m]; field_simp
    rw [hmeq, le_div_iff₀ (by positivity)]
    have h1 := one_sub_cos_sin_X_ge h
    have h2 : (2 + cos θ) * cos (X θ) ≤ χ θ * ((1 - cos θ) * sin (X θ)) := by
      rw [← hσχ, mul_comm (sigmaHat θ), mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hχ.le
    have h3 : (2 + cos θ) * (cos (X θ) + χ θ * sin (X θ)) ≤ 3 * χ θ * sin (X θ) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ -cos θ)]
  have hm : 0 < m θ := by
    rw [m]; apply div_pos (by linarith); positivity
  have hχ2 : χ θ ^ 2 * (2 + -cos θ) = 2 - -cos θ := by
    have h2c' : 0 < 2 - cos θ := by linarith [h.neg_one_lt_cos]
    rw [χ, sq_sqrt (div_nonneg h2c.le h2c'.le)]
    field_simp
    ring
  have hr₀ : 1 / (2 + cos θ) * (2 - -cos θ) = 1 := by field_simp; ring
  have hs2 : sin θ ^ 2 = 1 - (-cos θ) ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  have huv : cos (X θ) ≤ cos φ :=
    cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [pi_pos]) hφX
  have hρ0 : 0 < 1 / (2 + cos θ) + m θ * (cos (X θ) - χ θ * sin (X θ)) := by
    rw [← h.ρA_zero_eq]; exact h.ρA_zero_pos
  have hend : sin θ ^ 2 * (1 / (2 + cos θ) + m θ * (cos (X θ) + χ θ * sin (X θ))) =
      (1 + 2 * -cos θ) / 2 := by
    have e : ρA θ (π - θ) = 1 / (2 + cos θ) + m θ * (cos (X θ) + χ θ * sin (X θ)) := by
      rw [ρA_eq, show ν θ * (π - θ - (π - θ) / 2) = X θ by rw [← hX]; ring]
    rw [← e, h.ρA_end]
    field_simp
    ring
  have hw := one_sub_a_cos_pos (by linarith : (0 : ℝ) ≤ -cos θ)
    (by linarith [h.neg_one_lt_cos]) (2 * t - (π - θ))
  have key := lem1433_alg (by linarith) (by linarith [h.neg_one_lt_cos]) hs hs2 hr₀ hχ hχ2 hm
    h.cos_X_nonneg huv (by linarith [sin_sq_add_cos_sq (X θ)])
    (by linarith [sin_sq_add_cos_sq φ])
    (sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [pi_pos])) hρ0 hend hK hw hst
  obtain ⟨hw_eq, hd⟩ := lem1433_trig θ t
  have e : sinTIntegrand θ t = sin θ ^ 2 * ((1 / (2 + cos θ) + m θ * cos φ) ^ 2 -
      (m θ * χ θ * sin φ) ^ 2) * (1 - (-cos θ) * cos (2 * t - (π - θ))) -
      (-cos θ) * (1 / (2 + cos θ) + m θ * cos φ) * (1 - (-cos θ) * cos (2 * t - (π - θ))) +
      (-cos θ) * (m θ * χ θ * sin φ) * (sin θ * sin (2 * t - (π - θ))) := by
    unfold sinTIntegrand
    rw [ρA_eq, ρC_eq, ← hφ]
    linear_combination (sin θ ^ 2 * ((1 / (2 + cos θ) + m θ * cos φ) ^ 2 -
      (m θ * χ θ * sin φ) ^ 2) + cos θ * (1 / (2 + cos θ) + m θ * cos φ)) * hw_eq -
      cos θ * (m θ * χ θ * sin φ) * hd
  rw [e]
  exact key

/-- `J > 0` on `[0, γ]`. -/
theorem sinTIntegrand_pos {θ : ℝ} (h : Angle θ) (hc : cos θ < 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ π - θ) : 0 < sinTIntegrand θ t := by
  rcases le_total ((π - θ) / 2) t with ht | ht
  · exact sinTIntegrand_pos_half h hc ht ht1
  · rw [← sinTIntegrand_symm]
    exact sinTIntegrand_pos_half h hc (by linarith) (by linarith)

/-- **Lemma 14.3.3**: `(sin θ · T(θ))′ > 0` for every `π/2 < θ < π`. -/
theorem lem1433 : Lem1433 := by
  intro θ h0 h1
  have h : Angle θ := ⟨h0.le, h1⟩
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [pi_pos])
  rw [(hasDerivAt_sinT h0 h1).deriv, lem1433_sinT_deriv_eq h]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_sinTIntegrand θ).intervalIntegrable _ _)
    (fun t ht => sinTIntegrand_pos h hc ht.1.le ht.2.le) h.gamma_pos

end AngledSofa.Obtuse.PatternI
