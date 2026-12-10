import SofaProof.AcuteMono.CornerVar

/-!
# The variation of the outer corner as a function of time

Any variation `(Y₁, Y₂)` of the outer corner at `θ₀` (`IsCornerVariation`) equals the explicit
one `(Ẏ₁, Ẏ₂) = (Ydot1 θ₀, Ydot2 θ₀)` of `CornerVar.lean` on `[0, θ₀]` (`ydot_eq`). Off the
breakpoints, `Ẏ_i` is differentiable in `t`, with derivative `∂_θ ∂_t y_i(θ₀, t)`
(`hasDerivAt_Ydot1`, `hasDerivAt_Ydot2`): the mixed partial derivatives of the outer corner
agree.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa
open scoped NNReal Interval

section

variable (pa : AcuteParameters)
include pa

/-- **Uniqueness of the variation.** -/
theorem ydot_eq {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsCornerVariation θ₀ Y₁ Y₂) {t : ℝ} (ht : t ∈ Icc 0 θ₀) :
    Y₁ t = Ydot1 θ₀ t ∧ Y₂ t = Ydot2 θ₀ t := by
  have hZ := isCornerVariation pa h₀ h₁
  have e1 := (hY.2.2.1 t ht).unique (hZ.2.2.1 t ht)
  have e2 := (hY.2.2.2 t ht).unique (hZ.2.2.2 t ht)
  have f1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L ((1 : ℝ), (0 : ℝ))) e1
  have f2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L ((1 : ℝ), (0 : ℝ))) e2
  simp at f1 f2
  exact ⟨f1, f2⟩

omit pa in
/-- Off the breakpoints, the phase at `θ₀` is locally constant in time. -/
theorem phaseIdx_eventually_time {θ₀ : ℝ} {u : ℝ → ℝ} {t : ℝ} (hu : ContinuousAt u t)
    (h1 : u t ≠ (fivePhaseConstants θ₀).1) (h2 : u t ≠ θ₀ - (fivePhaseConstants θ₀).2.1)
    (h3 : u t ≠ θ₀ - (fivePhaseConstants θ₀).1) :
    ∀ᶠ x in 𝓝 t, phaseIdx θ₀ (u x) = phaseIdx θ₀ (u t) := by
  have e1 := eventually_le_iff hu continuousAt_const h1
  have e2 := eventually_le_iff hu continuousAt_const h2
  have e3 := eventually_le_iff hu continuousAt_const h3
  filter_upwards [e1, e2, e3] with x k1 k2 k3
  simp only [phaseIdx, k1, k2, k3]

theorem continuousAt_armD {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {t : ℝ}
    (h1 : t ≠ (fivePhaseConstants θ₀).1) (h2 : t ≠ θ₀ - (fivePhaseConstants θ₀).2.1)
    (h3 : t ≠ θ₀ - (fivePhaseConstants θ₀).1) : ContinuousAt (armD θ₀) t := by
  have S := setup_of pa h₀ h₁
  obtain ⟨hs, hc, hc2⟩ := trig_ne S.h0 S.h1
  have hj := phaseIdx_eventually_time (θ₀ := θ₀) (u := id) continuousAt_id h1 h2 h3
  have hG := (contDiffAt_armP (phaseIdx θ₀ t) (z := (gam θ₀, t)) hs hc hc2).continuousAt_fderiv
    (by simp)
  have hm : ContinuousAt (fun x : ℝ => ((gam θ₀, x) : ParA × ℝ)) t :=
    continuousAt_const.prodMk continuousAt_id
  have : ContinuousAt (fun x => fderiv ℝ (armP (phaseIdx θ₀ t)) (gam θ₀, x) (gamD θ₀, 0)) t :=
    (ContinuousAt.comp (g := fderiv ℝ (armP (phaseIdx θ₀ t))) hG hm).clm_apply
      continuousAt_const
  refine this.congr ?_
  filter_upwards [hj] with x hx
  simp only [id] at hx
  simp only [armD, hx]

theorem continuousAt_armDR {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {t : ℝ}
    (h1 : θ₀ - t ≠ (fivePhaseConstants θ₀).1) (h2 : θ₀ - t ≠ θ₀ - (fivePhaseConstants θ₀).2.1)
    (h3 : θ₀ - t ≠ θ₀ - (fivePhaseConstants θ₀).1) : ContinuousAt (armDR θ₀) t := by
  have S := setup_of pa h₀ h₁
  obtain ⟨hs, hc, hc2⟩ := trig_ne S.h0 S.h1
  have hj := phaseIdx_eventually_time (θ₀ := θ₀) (u := fun x => θ₀ - x)
    (continuousAt_const.sub continuousAt_id) h1 h2 h3
  have hG := (contDiffAt_armR (phaseIdx θ₀ (θ₀ - t)) (z := (gam θ₀, t)) hs hc
    hc2).continuousAt_fderiv (by simp)
  have hm : ContinuousAt (fun x : ℝ => ((gam θ₀, x) : ParA × ℝ)) t :=
    continuousAt_const.prodMk continuousAt_id
  have : ContinuousAt
      (fun x => fderiv ℝ (armR (phaseIdx θ₀ (θ₀ - t))) (gam θ₀, x) (gamD θ₀, 0)) t :=
    (ContinuousAt.comp (g := fderiv ℝ (armR (phaseIdx θ₀ (θ₀ - t)))) hG hm).clm_apply
      continuousAt_const
  refine this.congr ?_
  filter_upwards [hj] with x hx
  simp only [armDR, hx]

theorem continuousAt_hYd {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {t : ℝ}
    (ht : t ∉ brk θ₀) : ContinuousAt (hY1d θ₀) t ∧ ContinuousAt (hY2d θ₀) t := by
  obtain ⟨a, b, c, d, e, f⟩ := not_brk ht
  have hA := continuousAt_armD pa h₀ h₁ a b c
  have hR := continuousAt_armDR pa h₀ h₁ d e f
  have hf := (continuous_arm5 pa h₀ h₁).continuousAt (x := θ₀ - t)
  have hf' : ContinuousAt (fun x => arm5 θ₀ (θ₀ - x)) t :=
    ContinuousAt.comp (g := arm5 θ₀) hf (continuousAt_const.sub continuousAt_id)
  constructor
  · unfold hY1d
    exact ((hR.mul (by fun_prop)).add (hf'.mul (by fun_prop))).add (hA.mul (by fun_prop))
  · unfold hY2d
    exact ((hR.mul (by fun_prop)).add (hf'.mul (by fun_prop))).sub (hA.mul (by fun_prop))

omit pa in
theorem hasDerivAt_primD {θ₀ : ℝ} {k : ℝ → ℝ} (hk : IntegrableOn k (Icc (-1) (θ₀ + 1)))
    {t : ℝ} (ht : t ∈ Ioo (-1) (θ₀ + 1)) (hkt : ContinuousAt k t) :
    HasDerivAt (primD θ₀ k) (k t) t := by
  have hi : Integrable ((Icc (-1) (θ₀ + 1)).indicator k) :=
    (integrable_indicator_iff measurableSet_Icc).2 hk
  have hev : (Icc (-1) (θ₀ + 1)).indicator k =ᶠ[𝓝 t] k := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx using indicator_of_mem hx k
  have hc : ContinuousAt ((Icc (-1) (θ₀ + 1)).indicator k) t := hkt.congr hev.symm
  have := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable (a := 0) (b := t))
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hc
  rw [indicator_of_mem (Ioo_subset_Icc_self ht)] at this
  exact this

/-- **`Ẏ₁` is a primitive of `∂_θ ∂_t y₁`** off the breakpoints. -/
theorem hasDerivAt_Ydot1 {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {t : ℝ}
    (ht : t ∈ Ioo (-1) (θ₀ + 1)) (hb : t ∉ brk θ₀) :
    HasDerivAt (Ydot1 θ₀)
      (-(hY1d θ₀ t * (sin θ₀)⁻¹ + hY1 θ₀ t * (-cos θ₀ / sin θ₀ ^ 2))) t := by
  obtain ⟨s, hs, -, C, -, -, hcs1, -⟩ := corner_data pa h₀ h₁
  have hc : Continuous (hY1 θ₀) := hcs1 θ₀ (mem_of_mem_nhds hs)
  have hP := hasDerivAt_primD (integrableOn_hYd pa h₀ h₁).1 ht (continuousAt_hYd pa h₀ h₁ hb).1
  have hQ := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have := (hasDerivAt_const t (1 / cos (θ₀ / 2) ^ 2 / 2)).sub
    ((hP.mul_const (sin θ₀)⁻¹).add (hQ.mul_const (-cos θ₀ / sin θ₀ ^ 2)))
  exact this.congr_deriv (by ring)

/-- **`Ẏ₂` is a primitive of `∂_θ ∂_t y₂`** off the breakpoints. -/
theorem hasDerivAt_Ydot2 {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {t : ℝ}
    (ht : t ∈ Ioo (-1) (θ₀ + 1)) (hb : t ∉ brk θ₀) :
    HasDerivAt (Ydot2 θ₀)
      (hY2d θ₀ t * (sin θ₀)⁻¹ + hY2 θ₀ t * (-cos θ₀ / sin θ₀ ^ 2)) t := by
  obtain ⟨s, hs, -, C, -, -, -, hcs2⟩ := corner_data pa h₀ h₁
  have hc : Continuous (hY2 θ₀) := hcs2 θ₀ (mem_of_mem_nhds hs)
  have hP := hasDerivAt_primD (integrableOn_hYd pa h₀ h₁).2 ht (continuousAt_hYd pa h₀ h₁ hb).2
  have hQ := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  exact (hP.mul_const (sin θ₀)⁻¹).add (hQ.mul_const (-cos θ₀ / sin θ₀ ^ 2))

end

end AngledSofa.AcuteMono
