import Mathlib

/-!
# Lemma 9.6.7 for one piece of a boundary curve

Lemma 9.6.7 ("Area variation at balanced contacts") differentiates `½ ∮ z × dz` along a family
of piecewise smooth closed curves. Its proof rescales each piece, integrates by parts, and
cancels the junction terms in pairs. This file proves the one-dimensional statement for one
piece, in the generality that the five-phase sofa needs. The area terms of
`FiveSofa.fivePhaseArea` have the form `∫_{a(θ)}^{b(θ)} x(θ, t) ∂_t y(θ, t) dt`
(`x = c_α(t)₁`, `y = c_α(t)₂` on the cap; `x = E(t)₂`, `y = E(t)₁` on the tails and the core).
For a piece with moving ends `a(θ)`, `b(θ)`, write `w = ∂_t y`, `ẋ = ∂_θ x` and `ẇ = ∂_θ w` at
`θ₀`, and let `ẏ` be a primitive of `ẇ` in `t` (the variation of `y` at fixed `t`). Then

`d/dθ ∫_{a}^{b} x w dt = ∫_{a}^{b} (ẋ w - x_t ẏ) dt + x(b) (w(b) b' + ẏ(b)) - x(a) (w(a) a' + ẏ(a))`

(`hasDerivAt_greenPiece`). The bracket `w(b) b' + ẏ(b)` is the derivative of `θ ↦ y(θ, b(θ))`.
At an end on a fixed line (a floor end, or the top of the cap) it vanishes. At a junction it
cancels against the same term of the next piece.

The analytic inputs are the derivative of an integral with a moving end
(`hasDerivAt_integral_moving_end`, for an integrand continuous at the end), Mathlib's
differentiation under the integral sign with a Lipschitz bound, and integration by parts off a
countable set.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory intervalIntegral Asymptotics
open scoped Interval

/-- **The derivative of an integral with a moving end**: if `H` is jointly continuous at
`(θ₀, b(θ₀))` and `b` is differentiable at `θ₀`, then
`d/dθ ∫_{b(θ₀)}^{b(θ)} H(θ, t) dt = H(θ₀, b(θ₀)) b'(θ₀)`. -/
theorem hasDerivAt_integral_moving_end {H : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {θ₀ b' : ℝ}
    (hb : HasDerivAt b b' θ₀) (hH : ContinuousAt (fun z : ℝ × ℝ => H z.1 z.2) (θ₀, b θ₀))
    (hi : ∀ᶠ θ in 𝓝 θ₀, IntervalIntegrable (H θ) volume (b θ₀) (b θ)) :
    HasDerivAt (fun θ => ∫ t in b θ₀..b θ, H θ t) (H θ₀ (b θ₀) * b') θ₀ := by
  set L := H θ₀ (b θ₀)
  -- the remainder `∫_{b₀}^{b(θ)} (H(θ,t) - L) dt` is `o(θ - θ₀)`
  have hO : (fun θ => b θ - b θ₀) =O[𝓝 θ₀] fun θ => θ - θ₀ := hb.hasFDerivAt.isBigO_sub
  obtain ⟨C, hC0, hC⟩ := hO.exists_pos
  rw [IsBigOWith] at hC
  have hR : (fun θ => (∫ t in b θ₀..b θ, H θ t) - (b θ - b θ₀) * L) =o[𝓝 θ₀]
      fun θ => θ - θ₀ := by
    rw [isLittleO_iff]
    intro c hc
    have hε : 0 < c / C := div_pos hc hC0
    obtain ⟨δ, hδ, hδH⟩ := Metric.continuousAt_iff.1 hH (c / C) hε
    have hbc : ∀ᶠ θ in 𝓝 θ₀, dist (b θ) (b θ₀) < δ :=
      (Metric.tendsto_nhds.1 hb.continuousAt.tendsto) δ hδ
    filter_upwards [hC, hbc, Metric.ball_mem_nhds θ₀ hδ, hi] with θ hθC hθb hθ hθi
    have hbound : ∀ t ∈ Ι (b θ₀) (b θ), ‖H θ t - L‖ ≤ c / C := by
      intro t ht
      have ht' : dist t (b θ₀) < δ := by
        rw [Real.dist_eq] at hθb ⊢
        rcases le_total (b θ₀) (b θ) with h | h
        · rw [uIoc_of_le h] at ht
          rw [abs_lt] at hθb ⊢; constructor <;> linarith [ht.1, ht.2]
        · rw [uIoc_of_ge h] at ht
          rw [abs_lt] at hθb ⊢; constructor <;> linarith [ht.1, ht.2]
      have hz : dist ((θ, t) : ℝ × ℝ) (θ₀, b θ₀) < δ := by
        rw [Prod.dist_eq]; exact max_lt hθ ht'
      exact (hδH hz).le
    have hint : (∫ t in b θ₀..b θ, H θ t) - (b θ - b θ₀) * L =
        ∫ t in b θ₀..b θ, (H θ t - L) := by
      rw [intervalIntegral.integral_sub hθi intervalIntegrable_const, intervalIntegral.integral_const,
        smul_eq_mul]
    rw [hint]
    calc ‖∫ t in b θ₀..b θ, (H θ t - L)‖ ≤ c / C * |b θ - b θ₀| :=
          norm_integral_le_of_norm_le_const hbound
      _ ≤ c / C * (C * ‖θ - θ₀‖) := by
          gcongr; simpa [Real.norm_eq_abs] using hθC
      _ = c * ‖θ - θ₀‖ := by field_simp
  have hlin : HasDerivAt (fun θ => (b θ - b θ₀) * L) (b' * L) θ₀ :=
    (hb.sub_const _).mul_const L
  have hR' : HasDerivAt (fun θ => (∫ t in b θ₀..b θ, H θ t) - (b θ - b θ₀) * L) 0 θ₀ := by
    rw [hasDerivAt_iff_isLittleO]
    simpa using hR
  have := hR'.add hlin
  rw [zero_add, mul_comm] at this
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun θ => by simp)

/-- **Differentiation of an integral with two moving ends**: the derivative over the fixed
interval `[a(θ₀), b(θ₀)]` plus the two end terms `H(b) b' - H(a) a'`. -/
theorem hasDerivAt_integral_moving {H : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {θ₀ a' b' D : ℝ}
    (ha : HasDerivAt a a' θ₀) (hb : HasDerivAt b b' θ₀)
    (hHa : ContinuousAt (fun z : ℝ × ℝ => H z.1 z.2) (θ₀, a θ₀))
    (hHb : ContinuousAt (fun z : ℝ × ℝ => H z.1 z.2) (θ₀, b θ₀))
    (hi : ∀ᶠ θ in 𝓝 θ₀, ∀ u v, IntervalIntegrable (H θ) volume u v)
    (hfix : HasDerivAt (fun θ => ∫ t in a θ₀..b θ₀, H θ t) D θ₀) :
    HasDerivAt (fun θ => ∫ t in a θ..b θ, H θ t)
      (D + H θ₀ (b θ₀) * b' - H θ₀ (a θ₀) * a') θ₀ := by
  have hA := hasDerivAt_integral_moving_end ha hHa (hi.mono fun θ h => h _ _)
  have hB := hasDerivAt_integral_moving_end hb hHb (hi.mono fun θ h => h _ _)
  refine ((hfix.add hB).sub hA).congr_of_eventuallyEq ?_
  filter_upwards [hi] with θ hθ
  have e1 := integral_add_adjacent_intervals (hθ (a θ₀) (a θ)) (hθ (a θ) (b θ))
  have e2 := integral_add_adjacent_intervals (hθ (a θ₀) (b θ₀)) (hθ (b θ₀) (b θ))
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith

/-- **Lemma 9.6.7 for one piece.** For `I(θ) = ∫_{a(θ)}^{b(θ)} x(θ, t) w(θ, t) dt`, with
`ẋ = ∂_θ x`, `ẇ = ∂_θ w` at `θ₀` (so that `I' = ∫ (ẋ w + x ẇ)` over the fixed interval plus
the end terms), `x_t = ∂_t x(θ₀, ·)` and `ẏ` a primitive of `ẇ` in `t`, off a countable set:

`I'(θ₀) = ∫_a^b (ẋ w - x_t ẏ) dt + x(b) (w(b) b' + ẏ(b)) - x(a) (w(a) a' + ẏ(a))`. -/
theorem hasDerivAt_greenPiece {X W : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {θ₀ a' b' : ℝ}
    {Xd Wd Xt Yd : ℝ → ℝ} {S : Set ℝ}
    (ha : HasDerivAt a a' θ₀) (hb : HasDerivAt b b' θ₀)
    (hHa : ContinuousAt (fun z : ℝ × ℝ => X z.1 z.2 * W z.1 z.2) (θ₀, a θ₀))
    (hHb : ContinuousAt (fun z : ℝ × ℝ => X z.1 z.2 * W z.1 z.2) (θ₀, b θ₀))
    (hi : ∀ᶠ θ in 𝓝 θ₀, ∀ u v, IntervalIntegrable (fun t => X θ t * W θ t) volume u v)
    (hfix : HasDerivAt (fun θ => ∫ t in a θ₀..b θ₀, X θ t * W θ t)
      (∫ t in a θ₀..b θ₀, (Xd t * W θ₀ t + X θ₀ t * Wd t)) θ₀)
    (hS : S.Countable) (hXc : ContinuousOn (X θ₀) [[a θ₀, b θ₀]])
    (hXt : ∀ t ∈ Ioo (min (a θ₀) (b θ₀)) (max (a θ₀) (b θ₀)) \ S, HasDerivAt (X θ₀) (Xt t) t)
    (hYc : ContinuousOn Yd [[a θ₀, b θ₀]])
    (hYt : ∀ t ∈ Ioo (min (a θ₀) (b θ₀)) (max (a θ₀) (b θ₀)) \ S, HasDerivAt Yd (Wd t) t)
    (i1 : IntervalIntegrable (fun t => Xd t * W θ₀ t) volume (a θ₀) (b θ₀))
    (i2 : IntervalIntegrable (fun t => X θ₀ t * Wd t) volume (a θ₀) (b θ₀))
    (i3 : IntervalIntegrable (fun t => Xt t * Yd t) volume (a θ₀) (b θ₀)) :
    HasDerivAt (fun θ => ∫ t in a θ..b θ, X θ t * W θ t)
      ((∫ t in a θ₀..b θ₀, (Xd t * W θ₀ t - Xt t * Yd t)) +
        X θ₀ (b θ₀) * (W θ₀ (b θ₀) * b' + Yd (b θ₀)) -
        X θ₀ (a θ₀) * (W θ₀ (a θ₀) * a' + Yd (a θ₀))) θ₀ := by
  have hM := hasDerivAt_integral_moving (H := fun θ t => X θ t * W θ t) ha hb hHa hHb hi hfix
  -- integration by parts: `∫ (x_t ẏ + x ẇ) = [x ẏ]`
  have hibp := integral_eq_of_hasDerivAt_off_countable (fun t => X θ₀ t * Yd t)
    (fun t => Xt t * Yd t + X θ₀ t * Wd t) hS (hXc.mul hYc)
    (fun t ht => (hXt t ht).mul (hYt t ht)) (i3.add i2)
  rw [intervalIntegral.integral_add i3 i2] at hibp
  refine hM.congr_deriv ?_
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub i1 i3]
  linarith

end AngledSofa.AcuteMono
