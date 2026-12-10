import Mathlib

/-!
# Regularity of functions along a strictly differentiable family of parameters

Along the five-phase family the area integrands have the form `G(γ(θ), t)`. Here
`γ(θ) = (θ, c(θ))` is strictly differentiable (`ConstStrict.lean`) and `G` is smooth in
`(parameters, t)` (`ArmSmooth.lean`). This file collects what differentiating under the
integral sign and integrating by parts in Lemma 9.6.7 need about such functions:

* `lipschitzOnWith_family`: Lipschitz bounds in `θ` near `θ₀`, uniform for `t` in a compact
  set;
* `hasDerivAt_family`: the derivative in `θ` at fixed `t` (the chain rule);
* `hasDerivAt_family_mixed`: for `G` of class `C²`, the variation at fixed time
  `t ↦ ∂_p G(p₀, t)·v` has `t`-derivative `∂_p (∂_t G)(p₀, t)·v` (symmetry of the second
  derivative);
* `hasDerivAt_integral_family`: differentiation under the integral sign over a fixed interval,
  with a uniform Lipschitz bound.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory intervalIntegral Metric
open scoped Interval NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Uniform Lipschitz bounds along a family.** If `G` is `C¹` near `{γ(θ₀)} × K` with `K`
compact, and `γ` is strictly differentiable at `θ₀`, then `θ ↦ G(γ(θ), t)` is Lipschitz on a
fixed neighborhood of `θ₀`, with a constant independent of `t ∈ K`. -/
theorem lipschitzOnWith_family [FiniteDimensional ℝ E] {G : E × ℝ → ℝ} {γ : ℝ → E} {γ' : E}
    {θ₀ : ℝ} {K : Set ℝ} (hK : IsCompact K) (hγ : HasStrictDerivAt γ γ' θ₀)
    (hG : ∀ t ∈ K, ContDiffAt ℝ 1 G (γ θ₀, t)) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝 θ₀, ∀ t ∈ K, LipschitzOnWith C (fun θ => G (γ θ, t)) s := by
  set U := {z : E × ℝ | ContDiffAt ℝ 1 G z}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz => (ContDiffAt.eventually hz (by simp))
  have hS : IsCompact (({γ θ₀} : Set E) ×ˢ K) := isCompact_singleton.prod hK
  have hSU : ({γ θ₀} : Set E) ×ˢ K ⊆ U := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    rw [mem_singleton_iff] at hp; subst hp; exact hG t ht
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  set B := closedBall (γ θ₀) δ
  have hBK : B ×ˢ K ⊆ U := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    apply hδU
    refine mem_cthickening_of_dist_le _ (γ θ₀, t) _ _ ⟨rfl, ht⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hp
  -- a bound on the derivative over the compact set `B × K`
  have hcpt : IsCompact (B ×ˢ K) := (isCompact_closedBall _ _).prod hK
  have hcont : ContinuousOn (fun z => fderiv ℝ G z) (B ×ˢ K) := fun z hz =>
    ((show ContDiffAt ℝ 1 G z from hBK hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hcont
  -- `p ↦ G(p, t)` is Lipschitz on `B`
  have hGB : ∀ t ∈ K, LipschitzOnWith (Real.toNNReal M) (fun p => G (p, t)) B := by
    intro t ht
    refine (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun p => (fderiv ℝ G (p, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) ?_ ?_
    · intro p hp
      have hd : DifferentiableAt ℝ G (p, t) :=
        (show ContDiffAt ℝ 1 G (p, t) from hBK ⟨hp, ht⟩).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp p (hasFDerivAt_prodMk_left p t)).hasFDerivWithinAt
    · intro p hp
      have h1 := hM (p, t) ⟨hp, ht⟩
      have h2 : ‖(fderiv ℝ G (p, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ M :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul h1 (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ) (norm_nonneg _)
            ((norm_nonneg _).trans h1)).trans (by rw [mul_one]))
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact h2.trans (Real.le_coe_toNNReal M)
  -- `γ` is Lipschitz near `θ₀` and stays in `B`
  obtain ⟨Kγ, s₁, hs₁, hγL⟩ := hγ.hasStrictFDerivAt.exists_lipschitzOnWith
  have hs₂ : γ ⁻¹' B ∈ 𝓝 θ₀ :=
    hγ.hasStrictFDerivAt.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hδ)
  refine ⟨Real.toNNReal M * Kγ, s₁ ∩ γ ⁻¹' B, inter_mem hs₁ hs₂, fun t ht => ?_⟩
  exact (hGB t ht).comp (hγL.mono inter_subset_left) fun θ hθ => hθ.2

/-- **The derivative along a family at fixed time** (the chain rule). -/
theorem hasDerivAt_family {G : E × ℝ → ℝ} {γ : ℝ → E} {γ' : E} {θ₀ t : ℝ}
    (hγ : HasDerivAt γ γ' θ₀) (hG : DifferentiableAt ℝ G (γ θ₀, t)) :
    HasDerivAt (fun θ => G (γ θ, t)) (fderiv ℝ G (γ θ₀, t) (γ', 0)) θ₀ := by
  have hc : HasDerivAt (fun θ => ((γ θ, t) : E × ℝ)) (γ', (0 : ℝ)) θ₀ :=
    hγ.prodMk (hasDerivAt_const θ₀ t)
  exact hG.hasFDerivAt.comp_hasDerivAt θ₀ hc

/-- **Mixed partial derivatives.** For `G` of class `C²` at `(p₀, t)`, the variation at fixed
time `t' ↦ ∂_p G(p₀, t')·v` has `t`-derivative `∂_p(∂_t G)(p₀, t)·v`. -/
theorem hasDerivAt_family_mixed {G : E × ℝ → ℝ} {p₀ v : E} {t : ℝ}
    (hG : ContDiffAt ℝ 2 G (p₀, t)) :
    HasDerivAt (fun t' => fderiv ℝ G (p₀, t') (v, 0))
      (fderiv ℝ (fun z => fderiv ℝ G z (0, 1)) (p₀, t) (v, 0)) t := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ G) (p₀, t) := hG.fderiv_right (by norm_num)
  have hDd : DifferentiableAt ℝ (fderiv ℝ G) (p₀, t) := hD.differentiableAt (by simp)
  have hsymm := hG.isSymmSndFDerivAt (by simp)
  -- the derivative of `t' ↦ fderiv G (p₀, t')` along `(0, 1)`
  have h1 : HasDerivAt (fun t' => fderiv ℝ G (p₀, t')) (fderiv ℝ (fderiv ℝ G) (p₀, t) (0, 1)) t :=
    hDd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t p₀).prodMk (hasDerivAt_id t))
  have h2 := h1.clm_apply (hasDerivAt_const t ((v, 0) : E × ℝ))
  refine h2.congr_deriv ?_
  rw [fderiv_clm_apply hDd (differentiableAt_const _), hsymm (0, 1) (v, 0)]
  simp

/-- **Differentiation under the integral sign over a fixed interval**, with a Lipschitz bound in
`θ` that is uniform in `t`. -/
theorem hasDerivAt_integral_family {F : ℝ → ℝ → ℝ} {F' : ℝ → ℝ} {a b θ₀ : ℝ} {C : ℝ≥0}
    {s : Set ℝ} (hs : s ∈ 𝓝 θ₀)
    (hint : ∀ᶠ θ in 𝓝 θ₀, IntervalIntegrable (F θ) volume a b)
    (hlip : ∀ t ∈ Ι a b, LipschitzOnWith C (fun θ => F θ t) s)
    (hF' : IntervalIntegrable F' volume a b)
    (hd : ∀ᵐ t ∂volume, t ∈ Ι a b → HasDerivAt (fun θ => F θ t) (F' t) θ₀) :
    HasDerivAt (fun θ => ∫ t in a..b, F θ t) (∫ t in a..b, F' t) θ₀ := by
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => (C : ℝ))
    hs (hint.mono fun θ h => (intervalIntegrable_iff.1 h).aestronglyMeasurable)
    (hint.self_of_nhds) (intervalIntegrable_iff.1 hF').aestronglyMeasurable
    (Eventually.of_forall fun t ht => by simpa using hlip t ht) intervalIntegrable_const hd
  exact this.2

end AngledSofa.AcuteMono
