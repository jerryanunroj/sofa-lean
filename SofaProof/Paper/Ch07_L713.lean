import SofaProof.Acute.ArmConv
import SofaProof.Obtuse.PatternI.C2076Exp2023Conv

/-!
# Lemma 7.1.3 (Contacts at moving mesh points), as printed

**Lemma 7.1.3.** If `K_i → K` and `t_i → t`, then `f^±_{K_i}(t_i) → f_K(t)` whenever the
limiting `α(t)`-face is a point. The analogous statement holds for `g^±` at a singleton
`β(t)`-face. Both conclusions hold for almost every `t`.

Here `K_i → K` is Hausdorff convergence of compact nonempty sets, indexed by any filter. When the
`α(t)`-face `e_K(α(t))` is a point (`edgeLength K (α(t)) = 0`), the two contacts agree and
`f_K(t) = f⁺_K(t) = f⁻_K(t)`; similarly for `g`. The statements hold for every real `θ` and
`t` (the contact formulas need no range).

* `lem713_f_eq`, `lem713_g_eq`: at a singleton face `f⁺_K = f⁻_K`, `g⁺_K = g⁻_K`.
* `lem713_armFp`, `lem713_armFm`, `lem713_armGp`, `lem713_armGm`: the four arms converge at
  moving times.
* `lem713_ae`: for almost every `t` both faces are points, so all four arms converge along every
  `t_i → t`.

The fixed-time forms are `Acute.SideLimit.tendsto_armGp`, `tendsto_armFm` (`ArmConv.lean`); the
moving contacts are `Obtuse.PatternI.C2076.E2023.tendsto_vtxP_moving`, `tendsto_vtxM_moving`.

## Proof (as printed)

The corners converge (Lemma 2.4.2: `y = (b v_α − a v_β)/s`, and the support functions converge
uniformly) and the contacts converge at a singleton face (Lemma 2.2.1). The exceptional
directions are atoms of the finite measure `σ_K` on bounded arcs, hence countable.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-- At a singleton face the two choices of contact agree: `f⁺_K(t) = f⁻_K(t)`. -/
theorem lem713_f_eq {t : ℝ} (hdeg : edgeLength K (al θ t) = 0) :
    armFp θ K t = armFm θ K t := by
  have := armFm_sub_armFp θ K t; rw [hdeg] at this; linarith

/-- At a singleton face the two choices of contact agree: `g⁺_K(t) = g⁻_K(t)`. -/
theorem lem713_g_eq {t : ℝ} (hdeg : edgeLength K (be t) = 0) :
    armGp θ K t = armGm θ K t := by
  have := armGp_sub_armGm θ K t; rw [hdeg] at this; linarith

/-- `w(t) = (u_α + u_β)/(1 + c)` is continuous. -/
theorem lem713_continuous_wθ (θ : ℝ) : Continuous (wθ θ) := by
  unfold wθ
  have ha : Continuous fun t => u (al θ t) := continuous_u.comp (by unfold al; fun_prop)
  have hb : Continuous fun t => u (be t) := continuous_u.comp (by unfold be; fun_prop)
  exact (ha.add hb).const_smul (1 + cos θ)⁻¹

section Moving

open AngledSofa.Obtuse.PatternI.C2076.E2023

variable {ι : Type*} {l : Filter ι} {Ks : ι → Set ℝ²}
  (hKs : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty) (hK : IsCompact K)
  (hne : K.Nonempty) (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) l (𝓝 0))
include hKs hKsne hK hne hlim

/-- The outer corners converge at moving times: `y_{K_i}(t_i) → y_K(t)`. -/
theorem lem713_outerC {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts l (𝓝 t)) :
    Tendsto (fun i => outerC θ (Ks i) (ts i)) l (𝓝 (outerC θ K t)) := by
  have h := (tendsto_innerC_moving (θ := θ) hKs hKsne hK hne hlim ht).add
    (((lem713_continuous_wθ θ).tendsto t).comp ht)
  simp only [innerC, sub_add_cancel, Function.comp_def] at h
  exact h

/-- **Lemma 7.1.3** for `f⁺`: `f⁺_{K_i}(t_i) → f_K(t)` when `e_K(α(t))` is a point. -/
theorem lem713_armFp {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts l (𝓝 t))
    (hdeg : edgeLength K (al θ t) = 0) :
    Tendsto (fun i => armFp θ (Ks i) (ts i)) l (𝓝 (armFp θ K t)) := by
  have hal : Tendsto (fun i => al θ (ts i)) l (𝓝 (al θ t)) := by unfold al; exact ht.add_const _
  have h1 := tendsto_vtxP_moving hKs hKsne hK hne hlim hal hdeg
  have h2 := lem713_outerC (θ := θ) hKs hKsne hK hne hlim ht
  have h3 : Tendsto (fun i => v (al θ (ts i))) l (𝓝 (v (al θ t))) :=
    (continuous_v.tendsto _).comp hal
  exact (h2.sub h1).inner h3

/-- **Lemma 7.1.3** for `f⁻`: `f⁻_{K_i}(t_i) → f_K(t)` when `e_K(α(t))` is a point. -/
theorem lem713_armFm {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts l (𝓝 t))
    (hdeg : edgeLength K (al θ t) = 0) :
    Tendsto (fun i => armFm θ (Ks i) (ts i)) l (𝓝 (armFm θ K t)) := by
  have hal : Tendsto (fun i => al θ (ts i)) l (𝓝 (al θ t)) := by unfold al; exact ht.add_const _
  have h1 := tendsto_vtxM_moving hKs hKsne hK hne hlim hal hdeg
  have h2 := lem713_outerC (θ := θ) hKs hKsne hK hne hlim ht
  have h3 : Tendsto (fun i => v (al θ (ts i))) l (𝓝 (v (al θ t))) :=
    (continuous_v.tendsto _).comp hal
  rw [← lem713_f_eq hdeg]
  exact (h2.sub h1).inner h3

/-- **Lemma 7.1.3** for `g⁺`: `g⁺_{K_i}(t_i) → g_K(t)` when `e_K(β(t))` is a point. -/
theorem lem713_armGp {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts l (𝓝 t))
    (hdeg : edgeLength K (be t) = 0) :
    Tendsto (fun i => armGp θ (Ks i) (ts i)) l (𝓝 (armGp θ K t)) := by
  have hbe : Tendsto (fun i => be (ts i)) l (𝓝 (be t)) := by unfold be; exact ht.add_const _
  have h1 := tendsto_vtxP_moving hKs hKsne hK hne hlim hbe hdeg
  have h2 := lem713_outerC (θ := θ) hKs hKsne hK hne hlim ht
  have h3 : Tendsto (fun i => v (be (ts i))) l (𝓝 (v (be t))) :=
    (continuous_v.tendsto _).comp hbe
  exact (h1.sub h2).inner h3

/-- **Lemma 7.1.3** for `g⁻`: `g⁻_{K_i}(t_i) → g_K(t)` when `e_K(β(t))` is a point. -/
theorem lem713_armGm {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts l (𝓝 t))
    (hdeg : edgeLength K (be t) = 0) :
    Tendsto (fun i => armGm θ (Ks i) (ts i)) l (𝓝 (armGm θ K t)) := by
  have hbe : Tendsto (fun i => be (ts i)) l (𝓝 (be t)) := by unfold be; exact ht.add_const _
  have h1 := tendsto_vtxM_moving hKs hKsne hK hne hlim hbe hdeg
  have h2 := lem713_outerC (θ := θ) hKs hKsne hK hne hlim ht
  have h3 : Tendsto (fun i => v (be (ts i))) l (𝓝 (v (be t))) :=
    (continuous_v.tendsto _).comp hbe
  rw [← lem713_g_eq hdeg]
  exact (h1.sub h2).inner h3

/-- **Lemma 7.1.3**, "both conclusions hold for almost every `t`": for almost every `t` both
faces `e_K(α(t))`, `e_K(β(t))` are points, and then along every `t_i → t` the four arms
converge, `f^±_{K_i}(t_i) → f_K(t)` and `g^±_{K_i}(t_i) → g_K(t)`. -/
theorem lem713_ae :
    ∀ᵐ t ∂(volume : Measure ℝ), edgeLength K (al θ t) = 0 ∧ edgeLength K (be t) = 0 ∧
      ∀ ts : ι → ℝ, Tendsto ts l (𝓝 t) →
        Tendsto (fun i => armFp θ (Ks i) (ts i)) l (𝓝 (armFm θ K t)) ∧
        Tendsto (fun i => armFm θ (Ks i) (ts i)) l (𝓝 (armFm θ K t)) ∧
        Tendsto (fun i => armGp θ (Ks i) (ts i)) l (𝓝 (armGp θ K t)) ∧
        Tendsto (fun i => armGm θ (Ks i) (ts i)) l (𝓝 (armGp θ K t)) := by
  filter_upwards [SideLimit.ae_edgeLength_al_eq_zero hK hne θ,
    SideLimit.ae_edgeLength_be_eq_zero hK hne] with t ha hb
  refine ⟨ha, hb, fun ts ht => ⟨?_, lem713_armFm hKs hKsne hK hne hlim ht ha,
    lem713_armGp hKs hKsne hK hne hlim ht hb, ?_⟩⟩
  · rw [← lem713_f_eq ha]; exact lem713_armFp hKs hKsne hK hne hlim ht ha
  · rw [lem713_g_eq hb]; exact lem713_armGm hKs hKsne hK hne hlim ht hb

end Moving

end AngledSofa.Paper
