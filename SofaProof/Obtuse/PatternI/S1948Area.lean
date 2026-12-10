import SofaProof.Obtuse.PatternI.S1948Fan
import SofaProof.Acute.NicheArea

/-!
# Theorem 19.4.8: areas swept by the fans

The parametrizations `Φ(t, μ) = q(t) + μ v_α(t)` and `Ψ(t, λ) = q(t) + λ v_β(t)` of (19.10)
have Jacobians `∂_tΦ × ∂_μΦ = −(sF + μ)` and `∂_tΨ × ∂_λΨ = sG − λ` (`det_fanA`, `det_fanB`).
Mathlib's change of variables then gives the following.

* `volume_image_le_slices`: the area of the image of a region `{t ∈ I, lo(t) < μ < hi(t)}` is
  at most the integral of the absolute Jacobian. No injectivity is needed; this is how the
  area formula enters Lemma 19.4.5 (the bound `∫ n_B ≤ ½ ∫ (sF⁻)²`, used only through the
  measure of `{n_B ≥ 1}`).
* `volume_image_eq_slices`: equality for an injective parametrization.

We also prove the nullity of the images of graphs (`volume_image_graph_eq_zero`). We use it
for the corner path (`μ = 0`) and the envelopes (`μ = −sF`, `λ = sG`), which the paper
excludes as null sets.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## The derivative of a fan -/

/-- The linear map `x ↦ x₀ a + x₁ b`. -/
def fanL (a b : ℝ²) : ℝ² →L[ℝ] ℝ² :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight a +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight b

theorem fanL_apply (a b x : ℝ²) : fanL a b x = x 0 • a + x 1 • b := by
  simp [fanL]

theorem det_fanL (a b : ℝ²) : (fanL a b).det = Acute.cross a b := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, fanL, Acute.cross]
  ring

/-- The fan `p ↦ q(p₀) + p₁ w(p₀)`. -/
def fanMap (q w : ℝ → ℝ²) (p : ℝ²) : ℝ² := q (p 0) + p 1 • w (p 0)

theorem hasFDerivAt_fanMap {q w : ℝ → ℝ²} {dq dw : ℝ²} {p : ℝ²} (hq : HasDerivAt q dq (p 0))
    (hw : HasDerivAt w dw (p 0)) :
    HasFDerivAt (fanMap q w) (fanL (dq + p 1 • dw) (w (p 0))) p := by
  have h0 : HasFDerivAt (fun p : ℝ² => p 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun p : ℝ² => p 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hq' := hq.hasFDerivAt.comp p h0
  have hw' := hw.hasFDerivAt.comp p h0
  have h := hq'.add (h1.smul hw')
  unfold fanMap
  refine h.congr_fderiv ?_
  ext x i
  simp [fanL, ContinuousLinearMap.smulRight_apply]
  ring

theorem fanA_eq_fanMap (θ : ℝ) (K : Set ℝ²) :
    fanA θ K = fanMap (innerC θ K) (fun t => v (al θ t)) := rfl

theorem fanB_eq_fanMap (θ : ℝ) (K : Set ℝ²) :
    fanB θ K = fanMap (innerC θ K) (fun t => v (be t)) := rfl

/-- The derivative of `Φ` (19.10). -/
def dFanA (θ : ℝ) (K : Set ℝ²) (p : ℝ²) : ℝ² →L[ℝ] ℝ² :=
  fanL (armG θ K (p 0) • v (al θ (p 0)) + armF θ K (p 0) • v (be (p 0)) + p 1 • -u (al θ (p 0)))
    (v (al θ (p 0)))

/-- The derivative of `Ψ`. -/
def dFanB (θ : ℝ) (K : Set ℝ²) (p : ℝ²) : ℝ² →L[ℝ] ℝ² :=
  fanL (armG θ K (p 0) • v (al θ (p 0)) + armF θ K (p 0) • v (be (p 0)) + p 1 • -u (be (p 0)))
    (v (be (p 0)))

variable {θ : ℝ} {K : Set ℝ²}

theorem hasFDerivAt_fanA (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {p : ℝ²}
    (hp : p 0 ∈ Ioo 0 θ) : HasFDerivAt (fanA θ K) (dFanA θ K p) p :=
  hasFDerivAt_fanMap (hasDerivAt_innerC_reg hθ1 hθπ hK hp) (hasDerivAt_v_al θ (p 0))

theorem hasFDerivAt_fanB (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {p : ℝ²}
    (hp : p 0 ∈ Ioo 0 θ) : HasFDerivAt (fanB θ K) (dFanB θ K p) p :=
  hasFDerivAt_fanMap (hasDerivAt_innerC_reg hθ1 hθπ hK hp) (hasDerivAt_v_be (p 0))

theorem cross_u_v_self (ψ : ℝ) : Acute.cross (u ψ) (v ψ) = 1 := by
  simp [Acute.cross, u, v]; nlinarith [sin_sq_add_cos_sq ψ]

/-- **(19.10)**: `∂_tΦ × ∂_μΦ = −(sF + μ)`. -/
theorem det_fanA (θ : ℝ) (K : Set ℝ²) (p : ℝ²) :
    (dFanA θ K p).det = -(sin θ * armF θ K (p 0) + p 1) := by
  rw [dFanA, det_fanL]
  have e : ∀ a b : ℝ², Acute.cross (a + b) (v (al θ (p 0))) =
      Acute.cross a (v (al θ (p 0))) + Acute.cross b (v (al θ (p 0))) := by
    intro a b; simp [Acute.cross]; ring
  rw [e, Acute.cross_v, inner_deriv_u_al]
  have : Acute.cross (p 1 • -u (al θ (p 0))) (v (al θ (p 0))) = -p 1 := by
    have h := cross_u_v_self (al θ (p 0))
    simp only [Acute.cross, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h ⊢
    linear_combination (-p 1) * h
  rw [this]; ring

/-- The mirror of (19.10): `∂_tΨ × ∂_λΨ = sG − λ`. -/
theorem det_fanB (θ : ℝ) (K : Set ℝ²) (p : ℝ²) :
    (dFanB θ K p).det = sin θ * armG θ K (p 0) - p 1 := by
  rw [dFanB, det_fanL]
  have e : ∀ a b : ℝ², Acute.cross (a + b) (v (be (p 0))) =
      Acute.cross a (v (be (p 0))) + Acute.cross b (v (be (p 0))) := by
    intro a b; simp [Acute.cross]; ring
  rw [e, Acute.cross_v, inner_deriv_u_be]
  have : Acute.cross (p 1 • -u (be (p 0))) (v (be (p 0))) = -p 1 := by
    have h := cross_u_v_self (be (p 0))
    simp only [Acute.cross, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h ⊢
    linear_combination (-p 1) * h
  rw [this]; ring

/-! ## Slices of the parameter plane -/

theorem lintegral_eq_slices {g : ℝ² → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p = ∫⁻ x, ∫⁻ y, g !₂[x, y] := by
  rw [← toProdN_measurePreserving.symm.lintegral_comp hg, Measure.volume_eq_prod,
    lintegral_prod (fun a => g (toProdN.symm a)) (hg.comp toProdN.symm.measurable).aemeasurable]
  rfl

/-- A region between two graphs over `I`. -/
def slab (I : Set ℝ) (lo hi : ℝ → ℝ) : Set ℝ² := {p | p 0 ∈ I ∧ lo (p 0) < p 1 ∧ p 1 < hi (p 0)}

theorem measurableSet_slab {I : Set ℝ} (hI : MeasurableSet I) {lo hi : ℝ → ℝ}
    (hlo : Measurable lo) (hhi : Measurable hi) : MeasurableSet (slab I lo hi) := by
  have h0 : Measurable fun p : ℝ² => p 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have h1 : Measurable fun p : ℝ² => p 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  exact (h0 hI).inter ((measurableSet_lt (hlo.comp h0) h1).inter (measurableSet_lt h1 (hhi.comp h0)))

theorem setLIntegral_slab {I : Set ℝ} (hI : MeasurableSet I) {lo hi : ℝ → ℝ}
    (hlo : Measurable lo) (hhi : Measurable hi) {g : ℝ² → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in slab I lo hi, g p = ∫⁻ x in I, ∫⁻ y in Ioo (lo x) (hi x), g !₂[x, y] := by
  rw [← lintegral_indicator (measurableSet_slab hI hlo hhi),
    lintegral_eq_slices (hg.indicator (measurableSet_slab hI hlo hhi)),
    ← lintegral_indicator hI]
  congr 1; funext x
  by_cases hx : x ∈ I
  · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
    congr 1; funext y
    simp only [indicator, slab, mem_ofPred_eq, mem_Ioo]
    simp [hx]
  · rw [indicator_of_notMem hx]
    have : ∀ y, (slab I lo hi).indicator g !₂[x, y] = 0 := by
      intro y; apply indicator_of_notMem; simp [slab, hx]
    simp [this]

/-- The area formula without injectivity (an upper bound). -/
theorem volume_image_le_slab {f : ℝ² → ℝ²} {f' : ℝ² → ℝ² →L[ℝ] ℝ²} {I : Set ℝ}
    (hI : MeasurableSet I) {lo hi : ℝ → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (hf : ∀ p ∈ slab I lo hi, HasFDerivAt f (f' p) p) {J : ℝ² → ℝ} (hJ : Measurable J)
    (hJe : ∀ p ∈ slab I lo hi, (f' p).det = J p) :
    volume (f '' slab I lo hi) ≤ ∫⁻ x in I, ∫⁻ y in Ioo (lo x) (hi x), ENNReal.ofReal |J !₂[x, y]| := by
  have hs := measurableSet_slab hI hlo hhi
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume hs
    fun p hp => (hf p hp).hasFDerivWithinAt).trans (le_of_eq ?_)
  rw [setLIntegral_congr_fun hs (fun p hp => by rw [hJe p hp]),
    setLIntegral_slab hI hlo hhi hJ.abs.ennreal_ofReal]

/-- The area formula for an injective parametrization. -/
theorem volume_image_eq_slab {f : ℝ² → ℝ²} {f' : ℝ² → ℝ² →L[ℝ] ℝ²} {I : Set ℝ}
    (hI : MeasurableSet I) {lo hi : ℝ → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (hf : ∀ p ∈ slab I lo hi, HasFDerivAt f (f' p) p) (hinj : InjOn f (slab I lo hi))
    {J : ℝ² → ℝ} (hJ : Measurable J) (hJe : ∀ p ∈ slab I lo hi, (f' p).det = J p) :
    volume (f '' slab I lo hi) = ∫⁻ x in I, ∫⁻ y in Ioo (lo x) (hi x), ENNReal.ofReal |J !₂[x, y]| := by
  have hs := measurableSet_slab hI hlo hhi
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun p hp => (hf p hp).hasFDerivWithinAt) hinj 1
  simp only [Pi.one_apply, mul_one, setLIntegral_const, one_mul] at h
  rw [h, setLIntegral_congr_fun hs (fun p hp => by rw [hJe p hp]),
    setLIntegral_slab hI hlo hhi hJ.abs.ennreal_ofReal]

/-! ## One-dimensional integrals -/

theorem lintegral_Ioo_ofReal {lo hi : ℝ} (h : lo ≤ hi) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ y ∈ Ioo lo hi, 0 ≤ g y) :
    ∫⁻ y in Ioo lo hi, ENNReal.ofReal (g y) = ENNReal.ofReal (∫ y in lo..hi, g y) := by
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hg.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hg0)

/-- `∫_lo^hi |k + y| dy = k (hi − lo) + (hi² − lo²)/2` when `k + lo ≥ 0`. -/
theorem lintegral_abs_add_pos {lo hi k : ℝ} (h : lo ≤ hi) (hk : 0 ≤ k + lo) :
    ∫⁻ y in Ioo lo hi, ENNReal.ofReal |k + y| =
      ENNReal.ofReal (k * (hi - lo) + (hi ^ 2 - lo ^ 2) / 2) := by
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (fun y (hy : y ∈ Ioo lo hi) => by rw [abs_of_nonneg (by linarith [hy.1])]),
    lintegral_Ioo_ofReal h (by fun_prop) (fun y hy => by linarith [hy.1])]
  congr 1
  rw [intervalIntegral.integral_add intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `∫_lo^hi |k + y| dy = −k (hi − lo) − (hi² − lo²)/2` when `k + hi ≤ 0`. -/
theorem lintegral_abs_add_neg {lo hi k : ℝ} (h : lo ≤ hi) (hk : k + hi ≤ 0) :
    ∫⁻ y in Ioo lo hi, ENNReal.ofReal |k + y| =
      ENNReal.ofReal (-(k * (hi - lo) + (hi ^ 2 - lo ^ 2) / 2)) := by
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (fun y (hy : y ∈ Ioo lo hi) => by rw [abs_of_nonpos (by linarith [hy.2])]),
    lintegral_Ioo_ofReal h (by fun_prop) (fun y hy => by linarith [hy.2])]
  congr 1
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem setLIntegral_ofReal_eq {I : Set ℝ} (hI : MeasurableSet I) {G : ℝ → ℝ}
    (hG : IntegrableOn G I) (hG0 : ∀ x ∈ I, 0 ≤ G x) :
    ∫⁻ x in I, ENNReal.ofReal (G x) = ENNReal.ofReal (∫ x in I, G x) :=
  (ofReal_integral_eq_lintegral_ofReal hG ((ae_restrict_iff' hI).2 (ae_of_all _ hG0))).symm

/-! ## Null images -/

/-- The graph of a measurable function over a measurable set is null. -/
theorem volume_graph_eq_zero {I : Set ℝ} (hI : MeasurableSet I) {g : ℝ → ℝ} (hg : Measurable g) :
    volume {p : ℝ² | p 0 ∈ I ∧ p 1 = g (p 0)} = 0 := by
  have h0 : Measurable fun p : ℝ² => p 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have h1 : Measurable fun p : ℝ² => p 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hm : MeasurableSet {p : ℝ² | p 0 ∈ I ∧ p 1 = g (p 0)} :=
    (h0 hI).inter (measurableSet_eq_fun h1 (hg.comp h0))
  rw [← lintegral_indicator_one hm, lintegral_eq_slices
    ((measurable_one.indicator hm))]
  refine (lintegral_congr fun x => ?_).trans lintegral_zero
  have : (fun y => ({p : ℝ² | p 0 ∈ I ∧ p 1 = g (p 0)}.indicator 1 !₂[x, y] : ℝ≥0∞)) ≤
      ({g x} : Set ℝ).indicator 1 := by
    intro y
    by_cases hy : y = g x
    · subst hy; simp only [indicator_of_mem (mem_singleton (g x)), Pi.one_apply]
      exact indicator_le_self' (fun _ _ => zero_le_one) _
    · have hn : (!₂[x, y] : ℝ²) ∉ {p : ℝ² | p 0 ∈ I ∧ p 1 = g (p 0)} := by simp [hy]
      simp only [indicator_of_notMem hn]
      exact zero_le'
  refine le_antisymm ((lintegral_mono this).trans ?_) bot_le
  rw [lintegral_indicator_one (measurableSet_singleton _), volume_singleton]

/-- The image of the graph of a measurable function under a map differentiable there is null. -/
theorem volume_image_graph_eq_zero {I : Set ℝ} (hI : MeasurableSet I) {g : ℝ → ℝ}
    (hg : Measurable g) {f : ℝ² → ℝ²} (hf : ∀ p : ℝ², p 0 ∈ I → DifferentiableAt ℝ f p) :
    volume (f '' {p : ℝ² | p 0 ∈ I ∧ p 1 = g (p 0)}) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun p hp => (hf p hp.1).differentiableWithinAt) (volume_graph_eq_zero hI hg)

end AngledSofa.Obtuse.PatternI
