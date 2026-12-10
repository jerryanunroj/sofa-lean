import SofaProof.Paper.Ch17_R1774
import SofaProof.Paper.Ch17_L1771

/-!
# Remark 17.7.4(ii): a uniform gap on curves with zero endpoints

Remark 17.7.4(ii) states: "On the subspace of curves with zero endpoints, Lemma 17.7.1 gives a
uniform gap of `½‖η‖²` all the way to `γ = π/2`. Only the closed-curve expression is used at
this endpoint, where the displacement coefficient in (17.16) is singular."

The quadratic form `Ψ` of (17.16) is `Obtuse.Concavity.Psi`; the closed-curve expression is
`Ψ` without the displacement (tip) term `−(s/(4|c|)) (y₁(γ) − y₁(0))²`, which is
`AngledSofa.Paper.R1774.PsiNoTip` (`Paper/Ch17_R1774.lean`). Curves are pairs of functions that
are Lipschitz on `[0, γ]` (`LipI`), as in Lemma 17.7.1 (`Paper/Ch17_L1771.lean`); `η'` is
`deriv`. We prove the three precise statements of the remark:

* `closed_curve_gap`: for every `θ ∈ [π/2, π)` (that is, `0 < γ ≤ π/2`, the endpoint
  `γ = π/2` included) and every curve `η` vanishing at both ends,
  `Ψ_closed(η) ≤ −½ ∫₀^γ |η|²`. The constant `½` does not depend on `θ`: this is the
  uniform gap.
* `remark1774_ii`: for `π/2 < θ < π` the displacement term vanishes on such curves, so
  `Ψ(η) = Ψ_closed(η) ≤ −½ ∫₀^γ |η|²`.
* `tendsto_tip_coefficient`: the displacement coefficient `s/(4|c|)` of (17.16) tends to `+∞`
  as `θ ↓ π/2`, so it is singular at `γ = π/2`; there only `Ψ_closed` is used (in Lean, `Ψ`
  at `θ = π/2` would divide by `|cos(π/2)| = 0`, and we never evaluate it there).
-/

noncomputable section

namespace AngledSofa.Paper.R1774B

open Real Set Filter Topology Teardrop Obtuse.Concavity AngledSofa.Paper.R1774

/-- **Remark 17.7.4(ii), the uniform gap** (from Lemma 17.7.1): for `π/2 ≤ θ < π` and every
Lipschitz curve `η = (η₁, η₂)` on `[0, γ]`, `γ = π − θ`, with `η(0) = η(γ) = 0`, the closed-curve
expression satisfies `Ψ_closed(η) ≤ −½ ∫₀^γ |η|²`. -/
theorem closed_curve_gap {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ < π) {η1 η2 : ℝ → ℝ}
    (hη1 : LipI (π - θ) η1) (hη2 : LipI (π - θ) η2) (a1 : η1 0 = 0) (a2 : η2 0 = 0)
    (b1 : η1 (π - θ) = 0) (b2 : η2 (π - θ) = 0) :
    PsiNoTip θ η1 η2 ≤ -(1 / 2) * ∫ t in (0 : ℝ)..(π - θ), (η1 t ^ 2 + η2 t ^ 2) := by
  have h := Obtuse.Concavity.L1771.lemma1771 (γ := π - θ) (by linarith) (by linarith)
    hη1 hη2 a1 a2 b1 b2
  have e : (∫ t in (0 : ℝ)..(π - θ), ((deriv η1 t * sin (θ + t) - deriv η2 t * cos (θ + t)) ^ 2 +
      (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2)) =
      ∫ t in (0 : ℝ)..(π - θ), ((deriv η1 t * sin (π - θ - t) + deriv η2 t * cos (π - θ - t)) ^ 2 +
      (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hs : sin (θ + t) = sin (π - θ - t) := by
      rw [← sin_pi_sub]; ring_nf
    have hc : cos (θ + t) = -cos (π - θ - t) := by
      rw [← cos_pi_sub]; ring_nf
    simp only [hs, hc]; ring
  rw [PsiNoTip, e]
  linarith

/-- **Remark 17.7.4(ii)** for `π/2 < θ < π`: on curves with zero endpoints the displacement term
of (17.16) vanishes, `Ψ(η) = Ψ_closed(η)`, and `Ψ(η) ≤ −½ ∫₀^γ |η|²`. -/
theorem remark1774_ii {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {η1 η2 : ℝ → ℝ}
    (hη1 : LipI (π - θ) η1) (hη2 : LipI (π - θ) η2) (a1 : η1 0 = 0) (a2 : η2 0 = 0)
    (b1 : η1 (π - θ) = 0) (b2 : η2 (π - θ) = 0) :
    Psi θ η1 η2 = PsiNoTip θ η1 η2 ∧
      Psi θ η1 η2 ≤ -(1 / 2) * ∫ t in (0 : ℝ)..(π - θ), (η1 t ^ 2 + η2 t ^ 2) := by
  have e : Psi θ η1 η2 = PsiNoTip θ η1 η2 := by
    rw [psiNoTip_eq, a1, b1]; ring
  exact ⟨e, e ▸ closed_curve_gap h0.le h1 hη1 hη2 a1 a2 b1 b2⟩

/-- **Remark 17.7.4(ii), the singular coefficient**: the displacement coefficient `s/(4|c|)` of
(17.16) tends to `+∞` as `θ ↓ π/2` (`γ ↑ π/2`). -/
theorem tendsto_tip_coefficient :
    Tendsto (fun θ => sin θ / (4 * |cos θ|)) (𝓝[>] (π / 2)) atTop := by
  have hc : Tendsto (fun θ => 4 * |cos θ|) (𝓝[>] (π / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun θ => 4 * |cos θ|) (𝓝 (π / 2)) (𝓝 (4 * |cos (π / 2)|)) :=
        ((continuous_const.mul continuous_cos.abs).tendsto _)
      rw [cos_pi_div_two, abs_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show π / 2 < π by linarith [pi_pos])] with θ hθ
      have : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, pi_pos])
      show 0 < 4 * |cos θ|
      have := abs_pos.2 this.ne
      linarith
  have hs : Tendsto sin (𝓝[>] (π / 2)) (𝓝 1) := by
    have := continuous_sin.tendsto (π / 2)
    rw [sin_pi_div_two] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := hs.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp hc)
  refine this.congr fun θ => ?_
  simp [div_eq_mul_inv]

end AngledSofa.Paper.R1774B
