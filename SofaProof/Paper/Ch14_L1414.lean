import SofaProof.Teardrop.Basic

/-!
# Lemma 14.1.4 (`√3/2 < X ≤ π/2`)

**Lemma 14.1.4.** `X` is increasing in `γ`, with `X → √3/2` as `γ → 0` and `X = π/2` at
`γ = π/2`. Hence `√3/2 < X ≤ π/2`.

Here `X = X θ = (π − θ) σ̂ / (2 sin θ)` (Definition 14.1.2, the specification's
`Teardrop.X`) with `γ = π − θ`, so `X` as a function of `γ` is `γ ↦ X (π − γ)`, on the range
`0 < γ ≤ π/2` of Section 14.1 (`π/2 ≤ θ < π`).

The proof is the printed one: `X(π − γ) = (γ / sin γ) · √(4 − cos² γ) / 2`, and both factors
increase, from `1` and `√3` (as `γ → 0`) to `π/2` and `2` (at `γ = π/2`). The first factor is
strictly increasing by the strict concavity of `sin`.

## Main statements

* `div_sin_strictMonoOn`: `x ↦ x / sin x` is strictly increasing on `(0, π)`.
* `X_pi_sub_eq`: `X(π − γ) = (γ / sin γ) · √(4 − cos² γ) / 2`.
* `X_strictMonoOn_gamma`: `γ ↦ X(π − γ)` is strictly increasing on `(0, π/2]`;
  `X_strictAntiOn`: equivalently `θ ↦ X θ` is strictly decreasing on `[π/2, π)`.
* `tendsto_X_gamma_zero`: `X(π − γ) → √3/2` as `γ → 0⁺`; `tendsto_X_pi`: `X θ → √3/2` as
  `θ → π⁻`.
* `X_pi_div_two`: `X(π/2) = π/2`.
* `lemma_14_1_4`: the full statement, including `√3/2 < X θ ≤ π/2` for `π/2 ≤ θ < π`.
-/

noncomputable section

namespace AngledSofa.Paper.L1414

open Real Set Filter Topology Teardrop

/-- `x ↦ x / sin x` is strictly increasing on `(0, π)`: by strict concavity of `sin`,
`sin x > (x / y) sin y` for `0 < x < y < π`. -/
theorem div_sin_strictMonoOn : StrictMonoOn (fun x : ℝ => x / sin x) (Ioo 0 π) := by
  intro x hx y hy hxy
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hy0 : 0 < y := hy.1
  -- `sin x = sin ((x/y) y + (1 - x/y) 0) > (x/y) sin y`
  have hconc := strictConcaveOn_sin_Icc.2 (⟨hy.1.le, hy.2.le⟩ : y ∈ Icc 0 π)
    (⟨le_rfl, pi_pos.le⟩ : (0 : ℝ) ∈ Icc 0 π) (by intro h; linarith) (div_pos hx.1 hy0)
    (by rw [sub_pos, div_lt_one hy0]; exact hxy : (0 : ℝ) < 1 - x / y)
    (by ring : x / y + (1 - x / y) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero] at hconc
  rw [div_mul_cancel₀ _ hy0.ne'] at hconc
  -- `x / sin x < y / sin y ↔ x sin y < y sin x`
  show x / sin x < y / sin y
  rw [div_lt_div_iff₀ hsx hsy]
  have : x / y * sin y * y = x * sin y := by field_simp
  nlinarith

/-- `X(π − γ) = (γ / sin γ) · √(4 − cos² γ) / 2`. -/
theorem X_pi_sub_eq (γ : ℝ) : X (π - γ) = γ / sin γ * (√(4 - cos γ ^ 2) / 2) := by
  rw [X, sigmaHat, sin_pi_sub, cos_pi_sub, neg_sq, sub_sub_cancel]
  rcases eq_or_ne (sin γ) 0 with h | h
  · simp [h]
  · field_simp

/-- `γ ↦ √(4 − cos² γ)` is monotone on `[0, π/2]`. -/
theorem sqrt_four_sub_cos_sq_monotoneOn :
    MonotoneOn (fun γ : ℝ => √(4 - cos γ ^ 2)) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  apply Real.sqrt_le_sqrt
  have hcy : 0 ≤ cos y := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hy.1, pi_pos]) hy.2
  have hc : cos y ≤ cos x :=
    cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2, pi_pos]) hxy
  nlinarith

/-- **Lemma 14.1.4, monotonicity.** `X` is (strictly) increasing in `γ ∈ (0, π/2]`. -/
theorem X_strictMonoOn_gamma : StrictMonoOn (fun γ => X (π - γ)) (Ioc 0 (π / 2)) := by
  intro x hx y hy hxy
  simp only [X_pi_sub_eq]
  have hx' : x ∈ Ioo 0 π := ⟨hx.1, by linarith [hx.2, pi_pos]⟩
  have hy' : y ∈ Ioo 0 π := ⟨hy.1, by linarith [hy.2, pi_pos]⟩
  have h1 : x / sin x < y / sin y := div_sin_strictMonoOn hx' hy' hxy
  have h2 : √(4 - cos x ^ 2) ≤ √(4 - cos y ^ 2) :=
    sqrt_four_sub_cos_sq_monotoneOn ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy.le
  have h3 : 0 < √(4 - cos x ^ 2) := Real.sqrt_pos.2 (by nlinarith [cos_sq_le_one x])
  have h4 : 0 < x / sin x := div_pos hx.1 (sin_pos_of_pos_of_lt_pi hx'.1 hx'.2)
  have : x / sin x * √(4 - cos x ^ 2) < y / sin y * √(4 - cos y ^ 2) :=
    calc x / sin x * √(4 - cos x ^ 2) < y / sin y * √(4 - cos x ^ 2) :=
          mul_lt_mul_of_pos_right h1 h3
      _ ≤ y / sin y * √(4 - cos y ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (h4.trans h1).le
  linarith

/-- Lemma 14.1.4, monotonicity, in terms of `θ = π − γ`: `X` is strictly decreasing on
`[π/2, π)`. -/
theorem X_strictAntiOn : StrictAntiOn X (Ico (π / 2) π) := by
  intro x hx y hy hxy
  have := X_strictMonoOn_gamma (a := π - y) (b := π - x)
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (by linarith)
  simpa using this

/-- `sin γ / γ → 1` as `γ → 0`, `γ ≠ 0`. -/
theorem tendsto_sin_div_self : Tendsto (fun γ : ℝ => sin γ / γ) (𝓝[≠] 0) (𝓝 1) := by
  have := (hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add, sin_zero, cos_zero, smul_eq_mul] at this
  refine this.congr' (Eventually.of_forall fun γ => ?_)
  simp only [sub_zero]
  rw [inv_mul_eq_div]

/-- **Lemma 14.1.4, the limit.** `X → √3/2` as `γ → 0⁺`. -/
theorem tendsto_X_gamma_zero : Tendsto (fun γ => X (π - γ)) (𝓝[>] 0) (𝓝 (√3 / 2)) := by
  have h1 : Tendsto (fun γ : ℝ => γ / sin γ) (𝓝[>] 0) (𝓝 1) := by
    have := (tendsto_sin_div_self.inv₀ one_ne_zero).mono_left
      (nhdsWithin_mono _ (fun x (hx : 0 < x) => (ne_of_gt hx : x ≠ 0)))
    simp only [inv_div, inv_one] at this
    exact this
  have h2 : Tendsto (fun γ : ℝ => √(4 - cos γ ^ 2) / 2) (𝓝[>] 0) (𝓝 (√3 / 2)) := by
    have hc : Continuous (fun γ : ℝ => √(4 - cos γ ^ 2) / 2) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [cos_zero] at this
    norm_num at this
    exact this
  have := h1.mul h2
  rw [one_mul] at this
  exact this.congr (fun γ => (X_pi_sub_eq γ).symm)

/-- The limit `X → √3/2` in terms of `θ = π − γ`: `X θ → √3/2` as `θ → π⁻`. -/
theorem tendsto_X_pi : Tendsto X (𝓝[<] π) (𝓝 (√3 / 2)) := by
  have hmap : Tendsto (fun θ : ℝ => π - θ) (𝓝[<] π) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun θ : ℝ => π - θ) (𝓝 π) (𝓝 (π - π)) :=
        (continuous_const.sub continuous_id).tendsto π
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < π)
      exact sub_pos.2 hθ
  have := tendsto_X_gamma_zero.comp hmap
  refine this.congr (fun θ => ?_)
  simp

/-- **Lemma 14.1.4, the right end.** `X = π/2` at `γ = π/2`, i.e. at `θ = π/2`. -/
theorem X_pi_div_two : X (π / 2) = π / 2 := by
  rw [X, sigmaHat, sin_pi_div_two, cos_pi_div_two]
  norm_num
  ring

/-- `√3/2 < X(π − γ)` for `0 < γ ≤ π/2`: strict monotonicity and the limit at `0`. -/
theorem sqrt_three_div_two_lt_X_gamma {γ : ℝ} (hγ : γ ∈ Ioc 0 (π / 2)) :
    √3 / 2 < X (π - γ) := by
  have hγ2 : γ / 2 ∈ Ioc 0 (π / 2) := ⟨by linarith [hγ.1], by linarith [hγ.1, hγ.2]⟩
  have hlt := X_strictMonoOn_gamma hγ2 hγ (by linarith [hγ.1])
  have hle : √3 / 2 ≤ X (π - γ / 2) := by
    refine le_of_tendsto tendsto_X_gamma_zero ?_
    have : Ioo 0 (γ / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith [hγ.1])
    filter_upwards [this] with x hx
    exact (X_strictMonoOn_gamma ⟨hx.1, by linarith [hx.2, hγ2.2]⟩ hγ2 hx.2).le
  exact hle.trans_lt hlt

/-- **Lemma 14.1.4** (`X√ ≤ π/2`), in full. With `γ = π − θ`:
`X` is increasing in `γ ∈ (0, π/2]`, `X → √3/2` as `γ → 0`, `X = π/2` at `γ = π/2`, and
hence `√3/2 < X ≤ π/2` for every `θ ∈ [π/2, π)`. -/
theorem lemma_14_1_4 :
    StrictMonoOn (fun γ => X (π - γ)) (Ioc 0 (π / 2)) ∧
    Tendsto (fun γ => X (π - γ)) (𝓝[>] 0) (𝓝 (√3 / 2)) ∧
    X (π - π / 2) = π / 2 ∧
    ∀ θ ∈ Ico (π / 2) π, √3 / 2 < X θ ∧ X θ ≤ π / 2 := by
  refine ⟨X_strictMonoOn_gamma, tendsto_X_gamma_zero, ?_, fun θ hθ => ⟨?_, ?_⟩⟩
  · rw [show π - π / 2 = π / 2 by ring, X_pi_div_two]
  · have := sqrt_three_div_two_lt_X_gamma (γ := π - θ)
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    simpa using this
  · have hle := X_strictMonoOn_gamma.monotoneOn (a := π - θ) (b := π / 2)
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ ⟨by linarith [pi_pos], le_rfl⟩
      (by linarith [hθ.1])
    simp only [sub_sub_cancel] at hle
    rw [show π - π / 2 = π / 2 by ring, X_pi_div_two] at hle
    exact hle

end AngledSofa.Paper.L1414
