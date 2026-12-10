import SofaProof.AcuteMono.GreenBalance
import SofaProof.AcuteMono.Variation

/-!
# `FiveAreaEnvelope` from the Green-form variation (Lemma 9.6.7)

The named obligation `FiveGreenVariation` is the analytic half of Lemma 9.6.7 ("Area variation
at balanced contacts") for the five-phase family. Along `c(θ)`, the outer corner
`y(θ, t) = outerCorner θ (arm5 θ) t` is differentiable jointly in `(θ, t)`, with continuous
variation `Ẏ(t) = ∂_θ y(θ₀, t)` at fixed time, and the area has the derivative `greenRHS` of
Lemma 9.6.7. That derivative comes from differentiating the four integrals of `fivePhaseArea`
under the integral sign and integrating by parts in `t`. The endpoint terms cancel: the heights
`c_α(φ)₂ = 0`, `c_α(θ)₂ = 1`, `E_D(0)₂ = E_B(θ)₂ = 0` are fixed, and the junctions
`q(φ) = E_B(θ - ψ)`, `E_D(ψ) = q(θ - φ)` hold along the family.

The balance half is proved in `GreenBalance.lean` (`greenRHS_eq`). This file derives the
reflection relations for `Ẏ` from the symmetry of the outer corner
(`FiveSofa.Y1_sub`, `FiveSofa.Y2_sub`) and concludes `FiveAreaEnvelope`
(`fiveAreaEnvelope_of_green`).

Numerically (θ = 80°), with `Ẏ` computed by finite differences along the family, the four
Green terms (with their junction terms) match the finite-difference derivatives of the four
integrals of `fivePhaseArea` and of `M` to about `1e-9`. The total is `-1.025295734`, and
`-s ∫_I F G = -1.025295734`.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa

/-- `∂_t y₁(θ, t)` for the arm `f`. -/
def Y1t (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := -(f (θ - t) * cos (θ - t) + f t * cos t) / sin θ

/-- `∂_t y₂(θ, t)` for the arm `f`. -/
def Y2t (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := (f (θ - t) * sin (θ - t) - f t * sin t) / sin θ

/-- The variation of `M = y₁(0) + y₁(θ)` along the family, given the variation `Ẏ₁` of `y₁` at
fixed time: `M' = τ'(θ) + Ẏ₁(θ) + ∂_t y₁(θ, θ)`, with `τ' = 1 / (2 cos² (θ/2))`. -/
def midDot (θ : ℝ) (Y₁ : ℝ → ℝ) : ℝ :=
  1 / cos (θ / 2) ^ 2 / 2 + Y₁ θ + Y1t θ (arm5 θ) θ

/-- **The Green-form variation of the five-phase area** (Lemma 9.6.7, the differentiation of
`½ ∮ z × dz` under the integral sign with the junction terms canceling in pairs), for the
five-phase family (open obligation). At `θ₀ ∈ (φ*, π/2)`, where `c` is differentiable, the outer
corner of the family has a continuous variation `(Ẏ₁, Ẏ₂)` at fixed time. It is differentiable
jointly in `(θ, t)` at `(θ₀, t)` for `t ∈ [0, θ₀]`, and `μ'(θ₀)` is given by `greenRHS`. -/
def FiveGreenVariation : Prop :=
  ∀ θ₀ : ℝ, φStar < θ₀ → θ₀ < π / 2 → DifferentiableAt ℝ fivePhaseConstants θ₀ →
    ∃ Y₁ Y₂ : ℝ → ℝ, Continuous Y₁ ∧ Continuous Y₂ ∧
      (∀ t ∈ Icc 0 θ₀, HasFDerivAt (fun z : ℝ × ℝ => Y1 z.1 (arm5 z.1) z.2)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Y₁ t) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Y1t θ₀ (arm5 θ₀) t)) (θ₀, t)) ∧
      (∀ t ∈ Icc 0 θ₀, HasFDerivAt (fun z : ℝ × ℝ => Y2 z.1 (arm5 z.1) z.2)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Y₂ t) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Y2t θ₀ (arm5 θ₀) t)) (θ₀, t)) ∧
      HasDerivAt area5
        (greenRHS θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1
          (fivePhaseConstants θ₀).2.2 Y₁ Y₂ (midDot θ₀ Y₁)) θ₀

/-- Along the curve `θ ↦ (θ, θ - t)`. -/
theorem hasDerivAt_along_sub {F : ℝ × ℝ → ℝ} {a b θ₀ t : ℝ}
    (h : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b) (θ₀, θ₀ - t)) :
    HasDerivAt (fun θ => F (θ, θ - t)) (a + b) θ₀ := by
  have hc : HasDerivAt (fun θ : ℝ => ((θ, θ - t) : ℝ × ℝ)) ((1 : ℝ), (1 : ℝ)) θ₀ :=
    (hasDerivAt_id θ₀).prodMk ((hasDerivAt_id θ₀).sub_const t)
  have := h.comp_hasDerivAt θ₀ hc
  simpa [Function.comp_def] using this

/-- Along the curve `θ ↦ (θ, t)`. -/
theorem hasDerivAt_along_const {F : ℝ × ℝ → ℝ} {a b θ₀ t : ℝ}
    (h : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b) (θ₀, t)) :
    HasDerivAt (fun θ => F (θ, t)) a θ₀ := by
  have hc : HasDerivAt (fun θ : ℝ => ((θ, t) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) θ₀ :=
    (hasDerivAt_id θ₀).prodMk (hasDerivAt_const θ₀ t)
  have := h.comp_hasDerivAt θ₀ hc
  simpa [Function.comp_def] using this

/-- **`FiveAreaEnvelope` from the Green-form variation**: the balance (`greenRHS_eq`) turns
the derivative of Lemma 9.6.7 into `-s ∫_I F G`. -/
theorem fiveAreaEnvelope_of_green (pa : AcuteParameters) (hG : FiveGreenVariation) :
    FiveAreaEnvelope := by
  intro θ₀ h₀ h₁ hd
  obtain ⟨Y₁, Y₂, hc₁, hc₂, hF₁, hF₂, hA⟩ := hG θ₀ h₀ h₁ hd
  have S := setup_of pa h₀ h₁
  have hθpos : 0 < θ₀ := S.h0
  -- continuity of the arm near `θ₀`
  have hnear : ∀ᶠ θ in 𝓝 θ₀, Continuous (arm5 θ) := by
    filter_upwards [Ioo_mem_nhds h₀ h₁] with θ hθ
    exact (setup_of pa hθ.1 hθ.2).continuous_arm
  -- the variation of `M`
  have hM : HasDerivAt (fun θ => Mid θ (arm5 θ)) (midDot θ₀ Y₁) θ₀ := by
    have hcos : cos (θ₀ / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],
      by linarith [pi_pos]⟩).ne'
    have ht : HasDerivAt (fun θ => tan (θ / 2)) (1 / cos (θ₀ / 2) ^ 2 / 2) θ₀ := by
      have := (hasDerivAt_tan hcos).comp θ₀ ((hasDerivAt_id θ₀).div_const 2)
      exact this.congr_deriv (by ring)
    have hy := hasDerivAt_along_sub (t := 0) (by simpa using hF₁ θ₀ ⟨hθpos.le, le_rfl⟩)
    simp only [sub_zero] at hy
    have := ht.add hy
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_) |>.congr_deriv ?_
    · show Mid θ (arm5 θ) = tan (θ / 2) + Y1 θ (arm5 θ) θ
      rw [Mid, Y1_zero]
    · simp only [midDot]; ring
  -- the reflection relations
  have hsym₁ : ∀ t ∈ Icc 0 θ₀, Y₁ (θ₀ - t) + Y1t θ₀ (arm5 θ₀) (θ₀ - t) =
      midDot θ₀ Y₁ - Y₁ t := by
    intro t ht
    have ht' : θ₀ - t ∈ Icc 0 θ₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hL := hasDerivAt_along_sub (hF₁ (θ₀ - t) ht')
    have hR := hM.sub (hasDerivAt_along_const (hF₁ t ht))
    have heq : (fun θ => Y1 θ (arm5 θ) (θ - t)) =ᶠ[𝓝 θ₀]
        fun θ => Mid θ (arm5 θ) - Y1 θ (arm5 θ) t := by
      filter_upwards [hnear] with θ hθ using Y1_sub hθ t
    exact (hL.congr_of_eventuallyEq heq.symm).unique hR
  have hsym₂ : ∀ t ∈ Icc 0 θ₀, Y₂ (θ₀ - t) + Y2t θ₀ (arm5 θ₀) (θ₀ - t) = Y₂ t := by
    intro t ht
    have ht' : θ₀ - t ∈ Icc 0 θ₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hL := hasDerivAt_along_sub (hF₂ (θ₀ - t) ht')
    have hR := hasDerivAt_along_const (hF₂ t ht)
    have heq : (fun θ => Y2 θ (arm5 θ) (θ - t)) =ᶠ[𝓝 θ₀] fun θ => Y2 θ (arm5 θ) t := by
      filter_upwards [hnear] with θ hθ using Y2_sub hθ t
    exact (hL.congr_of_eventuallyEq heq.symm).unique hR
  have key := greenRHS_eq S hc₁ hc₂ hsym₁ hsym₂
  rw [key] at hA
  exact hA

/-- The variation formula `FiveAreaVariation` from the Green-form variation. -/
theorem fiveAreaVariation_of_green (pa : AcuteParameters) (hG : FiveGreenVariation) :
    FiveAreaVariation :=
  fiveAreaVariation_of_envelope pa (fiveAreaEnvelope_of_green pa hG)

end AngledSofa.AcuteMono
