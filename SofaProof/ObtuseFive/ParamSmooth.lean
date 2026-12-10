import Mathlib

/-!
# Smooth dependence of integrals on parameters, and local branches from the implicit function
theorem

* `contDiffOn_integral_unit`: if `G (q, s)` is `C¹` on `U × ℝ` (`U` open, finite-dimensional),
  then `q ↦ ∫ s in 0..1, G (q, s)` is `C¹` on `U`.
* `contDiffOn_integral_param`: the same for `q ↦ ∫ x in a q..b q, F (q, x)` with `C¹` limits.
* `local_branch_of_strict`: zeros of a strictly differentiable map with invertible partial
  derivative form a local branch (the implicit function theorem).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Differentiation under the integral sign** over `[0, 1]`, in `C¹` form. -/
theorem contDiffOn_integral_unit {U : Set X} (hU : IsOpen U) {G : X × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (U ×ˢ univ)) :
    ContDiffOn ℝ 1 (fun q => ∫ s in (0 : ℝ)..1, G (q, s)) U := by
  have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hdiff : ∀ z ∈ U ×ˢ (univ : Set ℝ), HasFDerivAt G (fderiv ℝ G z) z := fun z hz =>
    (((hG.differentiableOn one_ne_zero) z hz).differentiableAt (hO.mem_nhds hz)).hasFDerivAt
  have hcont : ContinuousOn (fderiv ℝ G) (U ×ˢ univ) := hG.continuousOn_fderiv_of_isOpen hO le_rfl
  set G' : X → ℝ → X →L[ℝ] ℝ := fun q s =>
    (fderiv ℝ G (q, s)).comp (ContinuousLinearMap.inl ℝ X ℝ) with hG'
  have hpart : ∀ q ∈ U, ∀ s, HasFDerivAt (fun q => G (q, s)) (G' q s) q := fun q hq s =>
    (hdiff (q, s) ⟨hq, trivial⟩).comp q (hasFDerivAt_prodMk_left q s)
  have hG'c : ContinuousOn (fun z : X × ℝ => G' z.1 z.2) (U ×ˢ univ) :=
    ((ContinuousLinearMap.compL ℝ X (X × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ X ℝ)).continuous.comp_continuousOn hcont
  have hGc : ContinuousOn G (U ×ˢ univ) := hG.continuousOn
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
  refine ⟨by simp, fun q => ∫ s in (0 : ℝ)..1, G' q s, ?_, fun q hq => ?_⟩
  · rw [contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun z : U × ℝ => G' z.1 z.2) :=
      hG'c.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun z => ⟨z.1.2, trivial⟩
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : U) s => G' q s) hc 0 1
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU q hq
    have hcb : Metric.closedBall q (δ / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hK : IsCompact (Metric.closedBall q (δ / 2) ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall q (δ / 2)).prod isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hG'c.mono (prod_mono hcb (subset_univ _)))
    have hs : Metric.closedBall q (δ / 2) ∈ 𝓝 q := Metric.closedBall_mem_nhds q (by linarith)
    have hmeas : ∀ x ∈ U, AEStronglyMeasurable (fun s => G (x, s))
        (volume.restrict (Set.uIoc (0 : ℝ) 1)) := fun x hx =>
      (hGc.comp_continuous (continuous_const.prodMk continuous_id)
        fun s => ⟨hx, trivial⟩).aestronglyMeasurable
    have hd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x s => G (x, s)) (F' := G') (bound := fun _ => C) (a := 0) (b := 1)
      (μ := volume) hs
      (Filter.mem_of_superset hs fun x hx => hmeas x (hcb hx))
      ((hGc.comp_continuous (continuous_const.prodMk continuous_id)
        fun s => ⟨hq, trivial⟩).intervalIntegrable 0 1)
      ((hG'c.comp_continuous (continuous_const.prodMk continuous_id)
        fun s => ⟨hq, trivial⟩).aestronglyMeasurable)
      (Eventually.of_forall fun t ht x hx => by
        have := hC (x, t) ⟨hx, Ioc_subset_Icc_self (by simpa using ht)⟩
        simpa using this)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ x hx => hpart x (hcb hx) t)
    exact hd.hasFDerivWithinAt

/-- The primitive `∫ x in 0..y, F (q, x)` is `C¹` in `(q, y)`. -/
theorem contDiffOn_primitive {U : Set X} (hU : IsOpen U) {F : X × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) :
    ContDiffOn ℝ 1 (fun z : X × ℝ => ∫ x in (0 : ℝ)..z.2, F (z.1, x)) (U ×ˢ univ) := by
  have e : (fun z : X × ℝ => ∫ x in (0 : ℝ)..z.2, F (z.1, x)) =
      fun z => z.2 * ∫ s in (0 : ℝ)..1, F (z.1, s * z.2) := by
    funext z
    have := intervalIntegral.smul_integral_comp_mul_right (fun x => F (z.1, x)) z.2
      (a := 0) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at this
    exact this.symm
  rw [e]
  have hG : ContDiffOn ℝ 1 (fun w : (X × ℝ) × ℝ => F (w.1.1, w.2 * w.1.2))
      ((U ×ˢ univ) ×ˢ univ) :=
    hF.comp (by fun_prop) fun w hw => ⟨hw.1.1, trivial⟩
  exact contDiffOn_snd.mul (contDiffOn_integral_unit (hU.prod isOpen_univ) hG)

/-- **Integrals with `C¹` integrand and `C¹` limits are `C¹`.** -/
theorem contDiffOn_integral_param {U : Set X} (hU : IsOpen U) {F : X × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) {a b : X → ℝ} (ha : ContDiffOn ℝ 1 a U)
    (hb : ContDiffOn ℝ 1 b U) :
    ContDiffOn ℝ 1 (fun q => ∫ x in a q..b q, F (q, x)) U := by
  have hP := contDiffOn_primitive hU hF
  have hPb : ContDiffOn ℝ 1 (fun q => ∫ x in (0 : ℝ)..b q, F (q, x)) U :=
    hP.comp (contDiffOn_id.prodMk hb) fun q hq => ⟨hq, trivial⟩
  have hPa : ContDiffOn ℝ 1 (fun q => ∫ x in (0 : ℝ)..a q, F (q, x)) U :=
    hP.comp (contDiffOn_id.prodMk ha) fun q hq => ⟨hq, trivial⟩
  refine (hPb.sub hPa).congr fun q hq => ?_
  have hi : Continuous fun x => F (q, x) :=
    hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun x => ⟨hq, trivial⟩
  exact (intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable _ _)
    (hi.intervalIntegrable _ _)).symm

/-- **A local branch of zeros** (the implicit function theorem): if `Φ (θ₀, c₀) = 0` and `Φ` is
strictly differentiable at `(θ₀, c₀)` with invertible partial derivative in `c`, then near
`(θ₀, c₀)` the zeros are unique for each `θ`, and every `θ` near `θ₀` has a zero near `c₀`. -/
theorem local_branch_of_strict {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Φ : ℝ × E → F} {Φ' : ℝ × E →L[ℝ] F} {θ₀ : ℝ} {c₀ : E}
    (hd : HasStrictFDerivAt Φ Φ' (θ₀, c₀))
    (hinv : (Φ' ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible) (h0 : Φ (θ₀, c₀) = 0) :
    ∃ r > 0, (∀ θ c c', |θ - θ₀| < r → dist c c₀ < r → dist c' c₀ < r →
        Φ (θ, c) = 0 → Φ (θ, c') = 0 → c = c') ∧
      ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∃ c, Φ (θ, c) = 0 ∧ dist c c₀ < ε := by
  have H := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨r, hr, fun θ c c' hθ hc hc' e e' => ?_, fun ε hε => ?_⟩
  · have m : ∀ c, dist c c₀ < r → Φ (θ, c) = 0 →
        hd.implicitFunctionOfProdDomain hinv θ = c := by
      intro c hc e
      have hv : dist ((θ, c) : ℝ × E) (θ₀, c₀) < r := by
        rw [Prod.dist_eq, Real.dist_eq]; exact max_lt hθ hc
      exact (hball hv).mp (by rw [e, h0])
    rw [← m c hc e, ← m c' hc' e']
  · have ht := hd.tendsto_implicitFunctionOfProdDomain hinv
    have he := hd.eventually_apply_implicitFunctionOfProdDomain hinv
    filter_upwards [he, ht (Metric.ball_mem_nhds _ hε)] with θ h1 h2
    exact ⟨_, by rw [h1, h0], h2⟩

end AngledSofa.ObtuseFive
