import SofaProof.ObtuseFive.SignsGerver

/-!
# A crude a priori bound on the phase-I constant (for Section 16.4.3)

The compactness argument of Section 16.4.3 ("The Gerver solutions over `[π/2, θ₂]` form a compact
set by the preceding bounds") only needs `λ` to be bounded at every root.  The sharp bound
`2 ≤ λ < 11/4` of Theorem 13.6.3(a) (Lemma 16.1.2) uses `a < 1/√8`, i.e. `θ₂ < 110.7°`, which is
not yet available.  Here we prove `-2 ≤ λ ≤ 3000` from the crude bounds `0 < g(φ) - τ ≤ 1300`
of `gerver_signs_bounds` and `obtuse_signs_bounds` and the phase-I formula
`g(φ) = -sin φ / 2 - c (1 + cos φ) / (2 s) + λ sin (θ - φ)`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set

/-- `sin x > 1/2` on `(π/6, 5π/6)`. -/
theorem half_lt_sin {x : ℝ} (h1 : π / 6 < x) (h2 : x < 5 * π / 6) : 1 / 2 < sin x := by
  rw [← sin_pi_div_six]
  rcases le_total x (π / 2) with h | h
  · exact strictMonoOn_sin ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], h⟩ h1
  · rw [← sin_pi_sub x]
    exact strictMonoOn_sin ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith)

/-- The phase-I constant from the offset of the other arm. -/
theorem lam_bounds_of {θ φ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) (hφ : 0 < φ)
    (hφθ : φ < θ / 2) (hg : tan (θ / 2) < gI θ lam φ)
    (hg2 : gI θ lam φ - tan (θ / 2) ≤ 1300) : -2 ≤ lam ∧ lam ≤ 3000 := by
  obtain ⟨hs, hs1, hc1, hc0, -, -, hq⟩ := obtuse_trig hθ₀ hθ₁
  have hS : 1 / 2 < sin (θ - φ) := half_lt_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  have hS1 := sin_le_one (θ - φ)
  have hτ0 : 0 < tan (θ / 2) :=
    tan_pos_of_pos_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
  have hτ1 : tan (θ / 2) < 1.75 := by
    have : tan (θ / 2) < √3 := by
      rw [← tan_pi_div_three]
      exact strictMonoOn_tan ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith [pi_pos])
    have h3 : √3 < 1.75 := by rw [sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsφ0 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.le (by linarith [pi_pos])
  have hsφ1 := sin_le_one φ
  have hcφ0 := neg_one_le_cos φ
  have hcφ1 := cos_le_one φ
  have hX : cos θ * (1 + cos φ) / (2 * sin θ) = cos θ * (1 + cos φ) * (1 / 2) * (1 / sin θ) := by
    ring
  have hX0 : cos θ * (1 + cos φ) / (2 * sin θ) ≤ 0 := by
    rw [hX]
    have : cos θ * (1 + cos φ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 (by linarith)
    have hqp : 0 < 1 / sin θ := by positivity
    nlinarith
  have hX1 : -(1 / 2 * 1.17) ≤ cos θ * (1 + cos φ) / (2 * sin θ) := by
    rw [hX]
    have h1 : -1 ≤ cos θ * (1 + cos φ) := by nlinarith
    have hqp : 0 < 1 / sin θ := by positivity
    nlinarith
  have hgI : gI θ lam φ = -sin φ / 2 - cos θ * (1 + cos φ) / (2 * sin θ) +
      lam * sin (θ - φ) := rfl
  have hup : lam * sin (θ - φ) ≤ 1302.5 := by linarith
  have hlo : -0.6 ≤ lam * sin (θ - φ) := by linarith
  constructor
  · by_contra hn
    push Not at hn
    nlinarith
  · by_contra hn
    push Not at hn
    nlinarith

theorem lamBoundsWeak : LamBoundsWeak := by
  intro θ hθ c hc
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans θ₂_lt_two_pi_div_three
  rcases hc with hG | hO
  · obtain ⟨-, h2, -, h4⟩ := gerver_signs_bounds hθ.1 hθ₁ hG
    obtain ⟨hφ, hφψ, hψ, -⟩ := hG
    exact lam_bounds_of hθ.1 hθ₁ hφ (by linarith) h2 h4
  · obtain ⟨-, h2, -, h4⟩ := obtuse_signs_bounds hθ.1 hθ₁ hO
    obtain ⟨hφ, h1, h3, -⟩ := hO
    exact lam_bounds_of hθ.1 hθ₁ hφ (by linarith) h2 h4

end AngledSofa.ObtuseFive
