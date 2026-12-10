import SofaProof.Paper.Ch07_L711

/-!
# Proposition 7.3.2: the corner paths are `C¹`

**Proposition 7.3.2** (the sentence used here). "Use `f(ω) = f⁻(ω)` and `g(0) = g⁺(0)` at those
endpoints. Then `y_K`, `q_K` are `C¹` with the derivatives of Lemma 7.1.1."

The other conclusions of Proposition 7.3.2 are the fields of `Acute.DensityBounds`
(`Acute/Arms.lean`), proved for every defect limit by `Acute.prop732_of Acute.prop732Sigma`.
This file states the `C¹` sentence explicitly, from those fields:

* `prop732_contDiffOn_outerC`: `y_K` is `C¹` on `[0, ω]`, and its derivative (within `[0, ω]`)
  is `(g v_α + f v_β)/s` there;
* `prop732_contDiffOn_innerC`: `q_K` is `C¹` on `[0, ω]`, and its derivative is
  `((g − τ) v_α + (f − τ) v_β)/s` there.

Here `f = f⁻ = armFm` and `g = g⁺ = armGp`, the paper's convention (see `Acute/Arms.lean`), and
`τ = tan(θ/2)`, `s = sin θ`. The standing range is `Setup θ ω`, i.e. `0 < ω ≤ θ ≤ π/2`, the
range of Proposition 7.3.2.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-- **Proposition 7.3.2**: the outer corner `y_K` is `C¹` on `[0, ω]`, with the derivative
`(g v_α + f v_β)/s` of Lemma 7.1.1 (`f = f⁻`, `g = g⁺`). -/
theorem prop732_contDiffOn_outerC (hs : Setup θ ω) (h : DensityBounds θ ω K) :
    ContDiffOn ℝ 1 (outerC θ K) (Icc 0 ω) ∧
      ∀ t ∈ Icc 0 ω, derivWithin (outerC θ K) (Icc 0 ω) t =
        (sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFm θ K t • v (be t)) := by
  have hu : UniqueDiffOn ℝ (Icc 0 ω) := uniqueDiffOn_Icc hs.ω_pos
  have hd : ∀ t ∈ Icc 0 ω, derivWithin (outerC θ K) (Icc 0 ω) t =
      (sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFm θ K t • v (be t)) :=
    fun t ht => (h.hasDerivWithinAt_outerC t ht).derivWithin (hu t ht)
  refine ⟨(contDiffOn_one_iff_derivWithin hu).2 ⟨fun t ht =>
    (h.hasDerivWithinAt_outerC t ht).differentiableWithinAt, ?_⟩, hd⟩
  have hf := h.continuousOn_f hs.ω_pos.le
  have hg := h.continuousOn_g hs.ω_pos.le
  have hva : Continuous fun t => v (al θ t) := continuous_v.comp (by unfold al; fun_prop)
  have hvb : Continuous fun t => v (be t) := continuous_v.comp (by unfold be; fun_prop)
  refine ContinuousOn.congr ?_ hd
  exact ((hg.smul hva.continuousOn).add (hf.smul hvb.continuousOn)).const_smul (sin θ)⁻¹

/-- **Proposition 7.3.2**: the inner corner `q_K = y_K − w` is `C¹` on `[0, ω]`, with the
derivative `((g − τ) v_α + (f − τ) v_β)/s` of Lemma 7.1.1 (`f = f⁻`, `g = g⁺`, `τ = tan(θ/2)`). -/
theorem prop732_contDiffOn_innerC (hs : Setup θ ω) (h : DensityBounds θ ω K) :
    ContDiffOn ℝ 1 (innerC θ K) (Icc 0 ω) ∧
      ∀ t ∈ Icc 0 ω, derivWithin (innerC θ K) (Icc 0 ω) t =
        (sin θ)⁻¹ • ((armGp θ K t - tan (θ / 2)) • v (al θ t) +
          (armFm θ K t - tan (θ / 2)) • v (be t)) := by
  have hu : UniqueDiffOn ℝ (Icc 0 ω) := uniqueDiffOn_Icc hs.ω_pos
  obtain ⟨hy, hyd⟩ := prop732_contDiffOn_outerC hs h
  have hw : ContDiffOn ℝ 1 (wθ θ) (Icc 0 ω) := by
    have : ContDiff ℝ 1 (wθ θ) := by
      unfold wθ
      have hu' : ContDiff ℝ 1 u := by
        rw [show u = fun t => !₂[cos t, sin t] from funext fun t => rfl]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
          (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
      exact ((hu'.comp (by unfold al; fun_prop)).add (hu'.comp (by unfold be; fun_prop))).const_smul _
    exact this.contDiffOn
  have hsn := hs.sin_pos
  have hc : 0 < 1 + cos θ := by
    have := cos_nonneg_of_mem_Icc ⟨by linarith [hs.θ_pos, pi_pos], hs.θ_le⟩; linarith
  refine ⟨hy.sub hw, fun t ht => ?_⟩
  have h1 : HasDerivWithinAt (innerC θ K)
      ((sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFm θ K t • v (be t)) -
        (1 + cos θ)⁻¹ • (v (al θ t) + v (be t))) (Icc 0 ω) t :=
    (h.hasDerivWithinAt_outerC t ht).sub (lem711_hasDerivAt_wθ θ t).hasDerivWithinAt
  rw [h1.derivWithin (hu t ht), lem711_inv_one_add_cos hsn hc]
  rw [div_eq_mul_inv, mul_comm, mul_smul]
  simp only [smul_add, sub_smul, smul_sub]
  abel
