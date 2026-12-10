import SofaStatement.Challenge

/-!
# Remark 8.1.4: the limit of the one-phase bound at the right angle

Remark 8.1.4 states: as `θ → π/2⁻`, `A₁(θ) → 1 + π²/8`. Here `A₁` is the function of the
specification (`AngledSofa.A₁`), `A₁(θ) = (e^{θ cot θ} − s²)/(s c²) − θ/c`.

Proof. Put `x = θ c/s` and `R = e^x − 1 − x − x²/2`. Since `1 − s² = c²`,
`A₁(θ) = R/(s c²) + 1/s + θ c/s² + θ²/(2 s³)` (`A₁_eq_main_add`). The main part is continuous at
`π/2` with value `1 + π²/8`, and `|R| ≤ (2/9)|x|³` for `|x| ≤ 1` (`Real.exp_bound`), so the
remainder is at most `(2/9) θ³ c/s⁴ → 0`.
-/

noncomputable section

namespace AngledSofa.Paper.R814

open Real Filter Topology Finset

/-- The main part `1/s + θ c/s² + θ²/(2 s³)` of `A₁(θ)` near the right angle. -/
def mainPart (θ : ℝ) : ℝ :=
  1 / sin θ + θ * cos θ / sin θ ^ 2 + θ ^ 2 / (2 * sin θ ^ 3)

/-- The remainder bound `(2/9) θ³ c/s⁴`. -/
def errBound (θ : ℝ) : ℝ := 2 / 9 * θ ^ 3 * cos θ / sin θ ^ 4

/-- `A₁(θ) = R/(s c²) + main part`, with `R = e^x − 1 − x − x²/2`, `x = θ c/s`. -/
theorem A₁_eq_main_add {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) :
    A₁ θ = (exp (θ * (cos θ / sin θ)) - (1 + θ * (cos θ / sin θ) +
        (θ * (cos θ / sin θ)) ^ 2 / 2)) / (sin θ * cos θ ^ 2) + mainPart θ := by
  rw [A₁, mainPart]
  have h := sin_sq_add_cos_sq θ
  field_simp
  linear_combination (-(2 * sin θ * θ * cos θ + 2 * sin θ ^ 2)) * h

theorem tendsto_mainPart : Tendsto mainPart (𝓝[<] (π / 2)) (𝓝 (1 + π ^ 2 / 8)) := by
  have hc : ContinuousAt mainPart (π / 2) := by
    unfold mainPart
    have h1 : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; norm_num
    fun_prop (disch := simp [sin_pi_div_two])
  have hv : mainPart (π / 2) = 1 + π ^ 2 / 8 := by
    rw [mainPart, sin_pi_div_two, cos_pi_div_two]; ring
  rw [← hv]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_errBound : Tendsto errBound (𝓝[<] (π / 2)) (𝓝 0) := by
  have hc : ContinuousAt errBound (π / 2) := by
    unfold errBound
    fun_prop (disch := simp [sin_pi_div_two])
  have hv : errBound (π / 2) = 0 := by rw [errBound, cos_pi_div_two]; ring
  rw [← hv]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **Remark 8.1.4**: `A₁(θ) → 1 + π²/8` as `θ → π/2⁻`. -/
theorem remark814 : Tendsto A₁ (𝓝[<] (π / 2)) (𝓝 (1 + π ^ 2 / 8)) := by
  -- `x = θ c/s → 0`
  have hx : Tendsto (fun θ => θ * (cos θ / sin θ)) (𝓝[<] (π / 2)) (𝓝 0) := by
    have hc : ContinuousAt (fun θ => θ * (cos θ / sin θ)) (π / 2) := by
      fun_prop (disch := simp [sin_pi_div_two])
    have hv : (fun θ => θ * (cos θ / sin θ)) (π / 2) = 0 := by
      simp [cos_pi_div_two]
    rw [← hv]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ θ in 𝓝[<] (π / 2), |θ * (cos θ / sin θ)| ≤ 1 := by
    have := hx.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    filter_upwards [this] with θ hθ
    rwa [Real.dist_eq, sub_zero] at hθ
  have hrange : ∀ᶠ θ in 𝓝[<] (π / 2), θ ∈ Set.Ioo 0 (π / 2) :=
    Ioo_mem_nhdsLT (by linarith [pi_pos])
  have herr : Tendsto (fun θ => A₁ θ - mainPart θ) (𝓝[<] (π / 2)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_errBound
    filter_upwards [hsmall, hrange] with θ h1 h2
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h2.1 (by linarith [h2.2, pi_pos])
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [h2.1, pi_pos], h2.2⟩
    rw [A₁_eq_main_add hs.ne' hc.ne', add_sub_cancel_right, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < sin θ * cos θ ^ 2), div_le_iff₀ (by positivity)]
    have hx0 : 0 ≤ θ * (cos θ / sin θ) := mul_nonneg h2.1.le (div_nonneg hc.le hs.le)
    have hb := Real.exp_bound h1 (n := 3) (by norm_num)
    have hsum : ∑ m ∈ range 3, (θ * (cos θ / sin θ)) ^ m / (m.factorial : ℝ) =
        1 + θ * (cos θ / sin θ) + (θ * (cos θ / sin θ)) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum, abs_of_nonneg hx0] at hb
    norm_num at hb
    have he : (θ * (cos θ / sin θ)) ^ 3 * (2 / 9) = errBound θ * (sin θ * cos θ ^ 2) := by
      rw [errBound]; field_simp
    linarith
  have := tendsto_mainPart.add herr
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards with θ
  ring

end AngledSofa.Paper.R814
