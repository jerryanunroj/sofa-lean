import SofaProof.Obtuse.PatternII.CrossingsXi

/-!
# Pattern II: the completed corner path for width `1 + ξ` (proof of Theorem 17.4.2)

For `ξ ≥ 0` the corner path `Q = q^ξ` runs from height `1/2 + ξ` down to `−1/2 − ξ`. The proof
of Theorem 17.4.2 completes it by two wall segments: before time `0`, the segment of the inner
wall 1 at time `0` from height `1/2` up to `Q(0)`, and after time `γ`, the segment of the inner
wall 2 at time `γ` from `Q(γ)` up to height `−1/2`. Both segments have slope `tan γ`, so with
`κ = cot γ = −c/s` we parametrize the completed path on `[−1, γ + 1]` by
`P(t) = Q(clamp t) + (min(t, 0) + max(t − γ, 0)) ξ (∓κ, 1)`:

* `pathX`, `pathP`: the two coordinates of the completed path;
* `pathX_of_mem`, `pathX_of_nonpos`, `pathX_of_ge` (and the same for `pathP`): the three pieces;
* `lip_pathX`, `lip_pathP`: both coordinates are Lipschitz;
* `integral_path`: `∫_{−1}^{γ+1} P₁ P₂′ = ∫₀^γ Q₁ Q₂′ + ξ (Q₁(0) + Q₁(γ)) + ξ² κ`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace CrossingsXi

open Concavity

/-- The clamp of `t` to `[0, γ]`. -/
def clampG (θ t : ℝ) : ℝ := max 0 (min t (π - θ))

/-- `κ = cot γ = −c/s`, the inverse slope of the inner walls at the ends. -/
def cotG (θ : ℝ) : ℝ := -cos θ / sin θ

/-- The first coordinate of the completed path. -/
def pathX (K : Set ℝ²) (θ ξ t : ℝ) : ℝ :=
  qXi K θ ξ (clampG θ t) 0 + ξ * cotG θ * (max (t - (π - θ)) 0 - min t 0)

/-- The second coordinate of the completed path. -/
def pathP (K : Set ℝ²) (θ ξ t : ℝ) : ℝ :=
  qXi K θ ξ (clampG θ t) 1 + ξ * (min t 0 + max (t - (π - θ)) 0)

variable {θ : ℝ} {K : Set ℝ²} {ξ : ℝ}

/-! ## The pieces -/

theorem clampG_of_mem {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : clampG θ t = t := by
  rw [clampG, min_eq_left ht.2, max_eq_right ht.1]

theorem clampG_of_nonpos (hγ : 0 ≤ π - θ) {t : ℝ} (ht : t ≤ 0) : clampG θ t = 0 := by
  rw [clampG, min_eq_left (ht.trans hγ), max_eq_left ht]

theorem clampG_of_ge (hγ : 0 ≤ π - θ) {t : ℝ} (ht : π - θ ≤ t) : clampG θ t = π - θ := by
  rw [clampG, min_eq_right ht, max_eq_right hγ]

theorem clampG_mem (hγ : 0 ≤ π - θ) (t : ℝ) : clampG θ t ∈ Icc 0 (π - θ) :=
  ⟨le_max_left _ _, max_le hγ (min_le_right _ _)⟩

theorem pathX_of_mem {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : pathX K θ ξ t = qXi K θ ξ t 0 := by
  rw [pathX, clampG_of_mem ht, max_eq_right (by linarith [ht.2]), min_eq_right ht.1]; ring

theorem pathP_of_mem {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : pathP K θ ξ t = qXi K θ ξ t 1 := by
  rw [pathP, clampG_of_mem ht, max_eq_right (by linarith [ht.2]), min_eq_right ht.1]; ring

theorem pathX_of_nonpos (hγ : 0 ≤ π - θ) {t : ℝ} (ht : t ≤ 0) :
    pathX K θ ξ t = qXi K θ ξ 0 0 - ξ * cotG θ * t := by
  rw [pathX, clampG_of_nonpos hγ ht, max_eq_right (by linarith), min_eq_left ht]; ring

theorem pathP_of_nonpos (hγ : 0 ≤ π - θ) {t : ℝ} (ht : t ≤ 0) :
    pathP K θ ξ t = qXi K θ ξ 0 1 + ξ * t := by
  rw [pathP, clampG_of_nonpos hγ ht, max_eq_right (by linarith), min_eq_left ht]; ring

theorem pathX_of_ge (hγ : 0 ≤ π - θ) {t : ℝ} (ht : π - θ ≤ t) :
    pathX K θ ξ t = qXi K θ ξ (π - θ) 0 + ξ * cotG θ * (t - (π - θ)) := by
  rw [pathX, clampG_of_ge hγ ht, max_eq_left (by linarith), min_eq_right (by linarith)]; ring

theorem pathP_of_ge (hγ : 0 ≤ π - θ) {t : ℝ} (ht : π - θ ≤ t) :
    pathP K θ ξ t = qXi K θ ξ (π - θ) 1 + ξ * (t - (π - θ)) := by
  rw [pathP, clampG_of_ge hγ ht, max_eq_left (by linarith), min_eq_right (by linarith)]; ring

/-! ## Lipschitz bounds -/

theorem lip_clampG (θ : ℝ) : LipschitzWith 1 (clampG θ) :=
  (LipschitzWith.id.min_const (π - θ)).const_max 0

theorem lip_maxSub (c : ℝ) : LipschitzWith 1 fun t : ℝ => max (t - c) 0 := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  have := abs_max_sub_max_le_abs (x - c) (y - c) 0
  rwa [show x - c - (y - c) = x - y by ring] at this

theorem lip_cmul {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (c : ℝ) :
    LipschitzWith (‖c‖₊ * L) fun t => c * f t :=
  (lipschitzWith_smul c).comp hf

theorem lip_comp_clampG (hγ : 0 ≤ π - θ) {f : ℝ → ℝ} (hf : LipI (π - θ) f) :
    ∃ L, LipschitzWith L fun t => f (clampG θ t) := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨L * 1, ?_⟩
  have := hL.comp ((lip_clampG θ).lipschitzOnWith (s := univ)) fun t _ => clampG_mem hγ t
  rwa [lipschitzOnWith_univ] at this

theorem lip_pathX (hγ : 0 ≤ π - θ) (hq : LipI (π - θ) fun t => qXi K θ ξ t 0) :
    ∃ L, LipschitzWith L (pathX K θ ξ) := by
  obtain ⟨L, hL⟩ := lip_comp_clampG hγ hq
  exact ⟨_, hL.add (lip_cmul ((lip_maxSub (π - θ)).sub (LipschitzWith.id.min_const 0))
    (ξ * cotG θ))⟩

theorem lip_pathP (hγ : 0 ≤ π - θ) (hq : LipI (π - θ) fun t => qXi K θ ξ t 1) :
    ∃ L, LipschitzWith L (pathP K θ ξ) := by
  obtain ⟨L, hL⟩ := lip_comp_clampG hγ hq
  exact ⟨_, hL.add (lip_cmul ((LipschitzWith.id.min_const 0).add (lip_maxSub (π - θ))) ξ)⟩

/-! ## Derivatives -/

theorem pathX_eventuallyEq {t : ℝ} (ht : t ∈ Ioo 0 (π - θ)) :
    pathX K θ ξ =ᶠ[𝓝 t] fun s => qXi K θ ξ s 0 := by
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using pathX_of_mem hs

theorem pathP_eventuallyEq {t : ℝ} (ht : t ∈ Ioo 0 (π - θ)) :
    pathP K θ ξ =ᶠ[𝓝 t] fun s => qXi K θ ξ s 1 := by
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using pathP_of_mem hs

theorem hasDerivAt_pathP_neg (hγ : 0 ≤ π - θ) {t : ℝ} (ht : t < 0) :
    HasDerivAt (pathP K θ ξ) ξ t := by
  have h : HasDerivAt (fun s => qXi K θ ξ 0 1 + ξ * s) ξ t := by
    simpa using ((hasDerivAt_id t).const_mul ξ).const_add (qXi K θ ξ 0 1)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs using pathP_of_nonpos hγ (le_of_lt hs)

theorem hasDerivAt_pathP_gt (hγ : 0 ≤ π - θ) {t : ℝ} (ht : π - θ < t) :
    HasDerivAt (pathP K θ ξ) ξ t := by
  have h : HasDerivAt (fun s => qXi K θ ξ (π - θ) 1 + ξ * (s - (π - θ))) ξ t := by
    simpa using (((hasDerivAt_id t).sub_const (π - θ)).const_mul ξ).const_add
      (qXi K θ ξ (π - θ) 1)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using pathP_of_ge hγ (le_of_lt hs)

/-! ## The integral -/

/-- A Lipschitz function times the derivative of a Lipschitz function is interval integrable. -/
theorem ii_mul_deriv {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) :
    IntervalIntegrable (fun t => f t * deriv g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn (s := Icc a b))
  have hm : AEStronglyMeasurable (fun t => f t * deriv g t) (volume.restrict (Ioo a b)) :=
    (hf.continuous.aestronglyMeasurable).mul (measurable_deriv g).aestronglyMeasurable
  refine IntegrableOn.of_bound measure_Ioo_lt_top hm (M * Lg) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine ae_of_all _ fun t ht => ?_
  rw [norm_mul]
  exact mul_le_mul (hM t (Ioo_subset_Icc_self ht)) (norm_deriv_le_of_lipschitz hg)
    (norm_nonneg _) ((norm_nonneg _).trans (hM t (Ioo_subset_Icc_self ht)))

/-- `∫_{−1}^{γ+1} P₁ P₂′ = ∫₀^γ Q₁ Q₂′ + ξ (Q₁(0) + Q₁(γ)) + ξ² κ`: the two wall segments add
`ξ Q₁(0) + ξ² κ/2` and `ξ Q₁(γ) + ξ² κ/2`. -/
theorem integral_path (hγ : 0 < π - θ) (hq0 : LipI (π - θ) fun t => qXi K θ ξ t 0)
    (hq1 : LipI (π - θ) fun t => qXi K θ ξ t 1) :
    ∫ t in (-1 : ℝ)..(π - θ + 1), pathX K θ ξ t * deriv (pathP K θ ξ) t =
      (∫ t in (0 : ℝ)..(π - θ), qXi K θ ξ t 0 * deriv (fun t => qXi K θ ξ t 1) t) +
        ξ * (qXi K θ ξ 0 0 + qXi K θ ξ (π - θ) 0) + ξ ^ 2 * cotG θ := by
  obtain ⟨LX, hLX⟩ := lip_pathX hγ.le hq0
  obtain ⟨LP, hLP⟩ := lip_pathP hγ.le hq1
  have hii : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (fun t => pathX K θ ξ t * deriv (pathP K θ ξ) t) volume a b :=
    fun a b hab => ii_mul_deriv hab hLX hLP
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii (-1) 0 (by norm_num))
      (hii 0 (π - θ + 1) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (hii 0 (π - θ) hγ.le)
      (hii (π - θ) (π - θ + 1) (by linarith))]
  set x0 := qXi K θ ξ 0 0
  set xg := qXi K θ ξ (π - θ) 0
  set κ := cotG θ
  -- the first wall segment
  have e1 : ∫ t in (-1 : ℝ)..0, pathX K θ ξ t * deriv (pathP K θ ξ) t =
      ∫ t in (-1 : ℝ)..0, (x0 - ξ * κ * t) * ξ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with t htn ht
    rw [uIoc_of_le (by norm_num)] at ht
    have ht' : t < 0 := lt_of_le_of_ne ht.2 htn
    rw [pathX_of_nonpos hγ.le ht'.le, (hasDerivAt_pathP_neg hγ.le ht').deriv]
  have f1 : ∫ t in (-1 : ℝ)..0, (x0 - ξ * κ * t) * ξ = ξ * x0 + ξ ^ 2 * κ / 2 := by
    have hF : ∀ t ∈ uIcc (-1 : ℝ) 0, HasDerivAt (fun t => ξ * (x0 * t - ξ * κ * t ^ 2 / 2))
        ((x0 - ξ * κ * t) * ξ) t := by
      intro t _
      have := (((hasDerivAt_id t).const_mul x0).sub
        (((hasDerivAt_id t).pow 2).const_mul (ξ * κ) |>.div_const 2)).const_mul ξ
      refine this.congr_deriv ?_
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
      apply Continuous.intervalIntegrable; fun_prop)]
    ring
  -- the middle piece
  have e2 : ∫ t in (0 : ℝ)..(π - θ), pathX K θ ξ t * deriv (pathP K θ ξ) t =
      ∫ t in (0 : ℝ)..(π - θ), qXi K θ ξ t 0 * deriv (fun t => qXi K θ ξ t 1) t := by
    refine integral_congr_ioo hγ.le (Eventually.of_forall fun t ht => ?_)
    rw [pathX_of_mem (Ioo_subset_Icc_self ht), (pathP_eventuallyEq ht).deriv_eq]
  -- the second wall segment
  have e3 : ∫ t in (π - θ)..(π - θ + 1), pathX K θ ξ t * deriv (pathP K θ ξ) t =
      ∫ t in (π - θ)..(π - θ + 1), (xg + ξ * κ * (t - (π - θ))) * ξ := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le (by linarith)] at ht
    rw [pathX_of_ge hγ.le ht.1.le, (hasDerivAt_pathP_gt hγ.le ht.1).deriv]
  have f3 : ∫ t in (π - θ)..(π - θ + 1), (xg + ξ * κ * (t - (π - θ))) * ξ =
      ξ * xg + ξ ^ 2 * κ / 2 := by
    have hF : ∀ t ∈ uIcc (π - θ) (π - θ + 1),
        HasDerivAt (fun t => ξ * (xg * t + ξ * κ * (t - (π - θ)) ^ 2 / 2))
          ((xg + ξ * κ * (t - (π - θ))) * ξ) t := by
      intro t _
      have := (((hasDerivAt_id t).const_mul xg).add
        ((((hasDerivAt_id t).sub_const (π - θ)).pow 2).const_mul (ξ * κ) |>.div_const 2)).const_mul ξ
      refine this.congr_deriv ?_
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
      apply Continuous.intervalIntegrable; fun_prop)]
    ring
  rw [e1, f1, e2, e3, f3]
  ring

end CrossingsXi

end AngledSofa.Obtuse
