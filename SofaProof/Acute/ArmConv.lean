import SofaProof.Acute.DensityConsequences
import Sofa.ArmLimit
import Sofa.SigmaLimit
import Sofa.CurveArea

/-!
# Convergence of the arm integrals (Lemma 7.1.3)

For compact sets `K_i → K` in the Hausdorff distance, the arms converge where the limiting face
is a point: `g⁺_{K_i}(t) → g⁺_K(t)` when `e_K(β(t))` is a point and `f⁻_{K_i}(t) → f⁻_K(t)`
when `e_K(α(t))` is a point (Lemma 7.1.3). Both hold for almost every `t`, and the arms are
uniformly bounded, so the integrals `∫ k_θ(g⁺_{K_i})` and `∫ k_θ(f⁻_{K_i})` converge.

* `continuous_outerC'`, `tendsto_outerC`: the outer corner is continuous and converges.
* `aestronglyMeasurable_armGp`, `aestronglyMeasurable_armFm`: measurability of the arms.
* `integrableOn_kθ_armGp`, `integrableOn_kθ_armFm`: integrability of `k_θ` of the arms.
* `tendsto_armGp`, `tendsto_armFm`: Lemma 7.1.3 at a fixed time.
* `tendsto_integral_kθ_armGp`, `tendsto_integral_kθ_armFm`: convergence of the integrals.
-/

noncomputable section

namespace AngledSofa.Acute.SideLimit

open Real Set Sofa MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- The outer corner `y_K` is continuous. -/
theorem continuous_outerC' (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    Continuous (outerC θ K) := by
  have hh := continuous_supportFn hK hne
  have h1 : Continuous fun t => supportFn K (be t) := hh.comp (by unfold be; fun_prop)
  have h2 : Continuous fun t => supportFn K (al θ t) := hh.comp (by unfold al; fun_prop)
  have h3 : Continuous fun t => v (al θ t) := continuous_v.comp (by unfold al; fun_prop)
  have h4 : Continuous fun t => v (be t) := continuous_v.comp (by unfold be; fun_prop)
  unfold outerC
  exact ((h1.smul h3).sub (h2.smul h4)).const_smul (sin θ)⁻¹

/-- `armGp = edgeMax ∘ β − ⟪y, v_β⟫`. -/
theorem armGp_eq_sub (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    armGp θ K t = edgeMax K (be t) - ⟪outerC θ K t, v (be t)⟫ := by
  rw [armGp, inner_sub_left, inner_vtxP_v]

/-- `armFm = ⟪y, v_α⟫ − edgeMax ∘ α + edgeLength ∘ α`. -/
theorem armFm_eq_add (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    armFm θ K t = ⟪outerC θ K t, v (al θ t)⟫ - edgeMax K (al θ t) + edgeLength K (al θ t) := by
  rw [armFm, inner_sub_left, inner_vtxM_v, edgeLength]; ring

theorem measurable_armGp (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    Measurable (armGp θ K) := by
  have he : armGp θ K = fun t => edgeMax K (be t) - ⟪outerC θ K t, v (be t)⟫ :=
    funext (armGp_eq_sub θ K)
  rw [he]
  refine ((measurable_edgeMax hK hne).comp (by unfold be; fun_prop)).sub ?_
  exact ((continuous_outerC' hK hne θ).inner
    (continuous_v.comp (by unfold be; fun_prop))).measurable

theorem aestronglyMeasurable_armGp (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    AEStronglyMeasurable (armGp θ K) volume :=
  (measurable_armGp hK hne θ).aestronglyMeasurable

/-- The faces of `K` at `α(t)` are points for almost every `t`. -/
theorem ae_edgeLength_al_eq_zero (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), edgeLength K (al θ t) = 0 := by
  have hc : ((al θ) ⁻¹' {s : ℝ | edgeLength K s ≠ 0}).Countable :=
    (countable_edgeLength_ne_zero hK hne).preimage
      (fun a b h => by simpa [al] using h)
  filter_upwards [hc.ae_notMem volume] with t ht
  by_contra h; exact ht h

/-- The faces of `K` at `β(t)` are points for almost every `t`. -/
theorem ae_edgeLength_be_eq_zero (hK : IsCompact K) (hne : K.Nonempty) :
    ∀ᵐ t ∂(volume : Measure ℝ), edgeLength K (be t) = 0 := by
  have hc : (be ⁻¹' {s : ℝ | edgeLength K s ≠ 0}).Countable :=
    (countable_edgeLength_ne_zero hK hne).preimage
      (fun a b h => by simpa [be] using h)
  filter_upwards [hc.ae_notMem volume] with t ht
  by_contra h; exact ht h

theorem aestronglyMeasurable_armFm (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    AEStronglyMeasurable (armFm θ K) volume := by
  have hm : Measurable fun t => ⟪outerC θ K t, v (al θ t)⟫ - edgeMax K (al θ t) :=
    ((continuous_outerC' hK hne θ).inner
      (continuous_v.comp (by unfold al; fun_prop))).measurable.sub
      ((measurable_edgeMax hK hne).comp (by unfold al; fun_prop))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_edgeLength_al_eq_zero hK hne θ] with t ht
  rw [armFm_eq_add, ht, add_zero]

/-- A uniform bound for `k_θ` of an arm. -/
def kBound (θ R : ℝ) : ℝ := (2 * R / sin θ + R + |tan (θ / 2)|) / sin θ + 1

theorem kθ_armGp_le (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) : kθ θ (armGp θ K t) ≤ kBound θ R :=
  kθ_le_of_abs_le hθ (abs_armGp_le hθ hK hne hR t)

theorem kθ_armFm_le (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) : kθ θ (armFm θ K t) ≤ kBound θ R :=
  kθ_le_of_abs_le hθ (abs_armFm_le hθ hK hne hR t)

theorem integrableOn_kθ_armGp (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty)
    {s : Set ℝ} (hs : volume s ≠ ∞) : IntegrableOn (fun t => kθ θ (armGp θ K t)) s := by
  obtain ⟨R, -, hR⟩ := exists_radius hK hne
  refine Measure.integrableOn_of_bounded hs
    (((continuous_kθ θ).comp_aestronglyMeasurable
      (aestronglyMeasurable_armGp hK hne θ))) (M := kBound θ R)
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kθ_nonneg _ _)]
  exact kθ_armGp_le hθ hK hne hR t

theorem integrableOn_kθ_armFm (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty)
    {s : Set ℝ} (hs : volume s ≠ ∞) : IntegrableOn (fun t => kθ θ (armFm θ K t)) s := by
  obtain ⟨R, -, hR⟩ := exists_radius hK hne
  refine Measure.integrableOn_of_bounded hs
    (((continuous_kθ θ).comp_aestronglyMeasurable
      (aestronglyMeasurable_armFm hK hne θ))) (M := kBound θ R)
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kθ_nonneg _ _)]
  exact kθ_armFm_le hθ hK hne hR t

theorem intervalIntegrable_kθ_armGp (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty)
    (a b : ℝ) : IntervalIntegrable (fun t => kθ θ (armGp θ K t)) volume a b :=
  ⟨integrableOn_kθ_armGp hθ hK hne (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top),
    integrableOn_kθ_armGp hθ hK hne (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)⟩

theorem intervalIntegrable_kθ_armFm (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty)
    (a b : ℝ) : IntervalIntegrable (fun t => kθ θ (armFm θ K t)) volume a b :=
  ⟨integrableOn_kθ_armFm hθ hK hne (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top),
    integrableOn_kθ_armFm hθ hK hne (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)⟩

/-! ## Lemma 7.1.3 -/

section Limit

variable {ι : Type*} {l : Filter ι} {Ks : ι → Set ℝ²}
  (hKs : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty) (hK : IsCompact K)
  (hne : K.Nonempty) (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) l (𝓝 0))
include hKs hKsne hK hne hlim

theorem tendsto_outerC (t : ℝ) :
    Tendsto (fun i => outerC θ (Ks i) t) l (𝓝 (outerC θ K t)) := by
  have hb := tendsto_supportFn_of_tendsto_hausdorffDist hKs hKsne hK hne hlim (be t)
  have ha := tendsto_supportFn_of_tendsto_hausdorffDist hKs hKsne hK hne hlim (al θ t)
  exact ((hb.smul_const (v (al θ t))).sub (ha.smul_const (v (be t)))).const_smul (sin θ)⁻¹

/-- `v⁻_{K_i}(t) → v⁻_K(t)` when `e_K(t)` is a point. -/
theorem tendsto_vtxM {t : ℝ} (hdeg : edgeLength K t = 0) :
    Tendsto (fun i => vtxM (Ks i) t) l (𝓝 (vtxM K t)) := by
  have heq : vtxM K t = vtxP K t := by
    have := vtxP_sub_vtxM K t
    rw [hdeg, zero_smul, sub_eq_zero] at this
    exact this.symm
  rw [heq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hsub⟩ := exists_hausdorffDist_edge_subset_ball hK hne hdeg hε
  filter_upwards [(tendsto_order.1 hlim).2 η hη] with i hi
  exact hsub (Ks i) (hKs i) (hKsne i) hi _ (vtxM_mem_edge (hKs i) (hKsne i) t)

/-- **Lemma 7.1.3** for `g⁺`: `g⁺_{K_i}(t) → g⁺_K(t)` when `e_K(β(t))` is a point. -/
theorem tendsto_armGp {t : ℝ} (hdeg : edgeLength K (be t) = 0) :
    Tendsto (fun i => armGp θ (Ks i) t) l (𝓝 (armGp θ K t)) := by
  have h1 := tendsto_vtxP_of_tendsto_hausdorffDist hKs hKsne hK hne hlim hdeg
  have h2 := tendsto_outerC (θ := θ) hKs hKsne hK hne hlim t
  exact ((continuous_id.inner continuous_const).tendsto _).comp (h1.sub h2)

/-- **Lemma 7.1.3** for `f⁻`: `f⁻_{K_i}(t) → f⁻_K(t)` when `e_K(α(t))` is a point. -/
theorem tendsto_armFm {t : ℝ} (hdeg : edgeLength K (al θ t) = 0) :
    Tendsto (fun i => armFm θ (Ks i) t) l (𝓝 (armFm θ K t)) := by
  have h1 := tendsto_vtxM hKs hKsne hK hne hlim hdeg
  have h2 := tendsto_outerC (θ := θ) hKs hKsne hK hne hlim t
  exact ((continuous_id.inner continuous_const).tendsto _).comp (h2.sub h1)

end Limit

section Integral

variable {Ks : ℕ → Set ℝ²}
  (hKs : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty) (hK : IsCompact K)
  (hne : K.Nonempty) (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) atTop (𝓝 0))
  {R : ℝ} (hRs : ∀ᶠ i in atTop, ∀ p ∈ Ks i, ‖p‖ ≤ R) (hθ : 0 < sin θ)
include hKs hKsne hK hne hlim hRs hθ

/-- `∫_a^b k_θ(g⁺_{K_i}) → ∫_a^b k_θ(g⁺_K)` (Lemma 7.1.3 with dominated convergence). -/
theorem tendsto_integral_kθ_armGp {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => ∫ t in a..b, kθ θ (armGp θ (Ks i) t)) atTop
      (𝓝 (∫ t in a..b, kθ θ (armGp θ K t))) := by
  have hmeas : ∀ᶠ i in atTop, AEStronglyMeasurable (fun t => kθ θ (armGp θ (Ks i) t))
      (volume.restrict (Ioc a b)) :=
    Eventually.of_forall fun i => ((continuous_kθ θ).comp_aestronglyMeasurable
      (aestronglyMeasurable_armGp (hKs i) (hKsne i) θ)).restrict
  have hbound : ∀ᶠ i in atTop, ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      ‖kθ θ (armGp θ (Ks i) t)‖ ≤ kBound θ R := by
    filter_upwards [hRs] with i hRi
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (kθ_nonneg _ _)]
    exact kθ_armGp_le hθ (hKs i) (hKsne i) hRi t
  have hlimae : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      Tendsto (fun i => kθ θ (armGp θ (Ks i) t)) atTop (𝓝 (kθ θ (armGp θ K t))) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_edgeLength_be_eq_zero hK hne] with t ht
    exact ((continuous_kθ θ).tendsto _).comp (tendsto_armGp hKs hKsne hK hne hlim ht)
  have hmain := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => kBound θ R) hmeas hbound (integrable_const _) hlimae
  simp only [intervalIntegral.integral_of_le hab]
  exact hmain

/-- `∫_a^b k_θ(f⁻_{K_i}) → ∫_a^b k_θ(f⁻_K)` (Lemma 7.1.3 with dominated convergence). -/
theorem tendsto_integral_kθ_armFm {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => ∫ t in a..b, kθ θ (armFm θ (Ks i) t)) atTop
      (𝓝 (∫ t in a..b, kθ θ (armFm θ K t))) := by
  have hmeas : ∀ᶠ i in atTop, AEStronglyMeasurable (fun t => kθ θ (armFm θ (Ks i) t))
      (volume.restrict (Ioc a b)) :=
    Eventually.of_forall fun i => ((continuous_kθ θ).comp_aestronglyMeasurable
      (aestronglyMeasurable_armFm (hKs i) (hKsne i) θ)).restrict
  have hbound : ∀ᶠ i in atTop, ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      ‖kθ θ (armFm θ (Ks i) t)‖ ≤ kBound θ R := by
    filter_upwards [hRs] with i hRi
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (kθ_nonneg _ _)]
    exact kθ_armFm_le hθ (hKs i) (hKsne i) hRi t
  have hlimae : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      Tendsto (fun i => kθ θ (armFm θ (Ks i) t)) atTop (𝓝 (kθ θ (armFm θ K t))) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_edgeLength_al_eq_zero hK hne θ] with t ht
    exact ((continuous_kθ θ).tendsto _).comp (tendsto_armFm hKs hKsne hK hne hlim ht)
  have hmain := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => kBound θ R) hmeas hbound (integrable_const _) hlimae
  simp only [intervalIntegral.integral_of_le hab]
  exact hmain

end Integral

end AngledSofa.Acute.SideLimit
