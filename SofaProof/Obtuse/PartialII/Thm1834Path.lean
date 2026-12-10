import SofaProof.Obtuse.PartialII.Thm1834Tools

/-!
# Chapter 18: the extended corner path (Definition 18.3.1)

The extended corner path `q̃` is `q_K` on `[0, ϰ]` followed by the slide from `q_K(ϰ)` to `P⁻`.
We parametrize the slide by `[ϰ, ϰ + 1]`:
`q̃(t) = q(min(t, ϰ)) + max(t − ϰ, 0) (P⁻ − q(ϰ))`.

## Main results

* `qExt_of_le`, `qExt_of_ge`, `qExt_zero`, `qExt_end`: the two pieces and the endpoints.
* `lipI_qExt`: the coordinates of `q̃` are Lipschitz on `[0, ϰ + 1]`.
* `integral_qExt`: `∫₀^{ϰ+1} q̃₁ q̃₂′ = ∫₀^ϰ q₁ q₂′ + ½(q₁(ϰ) + P⁻₁)(−½ − q₂(ϰ))`, the last two
  terms of `Q_ϰ` ((18.2)).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

variable {θ κ : ℝ}

/-- The direction `P⁻ − q(ϰ)` of the slide. -/
def slideD (K : Set ℝ²) (θ κ : ℝ) : ℝ² := PminusK K θ κ - qII K θ κ

/-- The extended corner path `q̃` (Definition 18.3.1), with the slide parametrized by
`[ϰ, ϰ + 1]`. -/
def qExt (K : Set ℝ²) (θ κ t : ℝ) : ℝ² :=
  qII K θ (min t κ) + max (t - κ) 0 • slideD K θ κ

theorem qExt_of_le {K : Set ℝ²} {t : ℝ} (ht : t ≤ κ) : qExt K θ κ t = qII K θ t := by
  rw [qExt, min_eq_left ht, max_eq_right (by linarith), zero_smul, add_zero]

theorem qExt_of_ge {K : Set ℝ²} {t : ℝ} (ht : κ ≤ t) :
    qExt K θ κ t = qII K θ κ + (t - κ) • slideD K θ κ := by
  rw [qExt, min_eq_right ht, max_eq_left (by linarith)]

theorem qExt_end (K : Set ℝ²) : qExt K θ κ (κ + 1) = PminusK K θ κ := by
  rw [qExt_of_ge (by linarith), show κ + 1 - κ = 1 by ring, one_smul, slideD]
  abel

theorem qExt_zero (K : Set ℝ²) (hκ : 0 ≤ κ) : qExt K θ κ 0 = qII K θ 0 := qExt_of_le hκ

/-- The coordinates of `q̃` are Lipschitz on `[0, ϰ + 1]`. -/
theorem lipI_qExt (hκ : 0 ≤ κ) {K : Set ℝ²} (i : Fin 2)
    (hL : Concavity.LipI κ fun t => qII K θ t i) :
    Concavity.LipI (κ + 1) fun t => qExt K θ κ t i := by
  obtain ⟨L, hL⟩ := hL
  have h1 : Concavity.LipI (κ + 1) fun t => qII K θ (min t κ) i := by
    refine ⟨L * 1, hL.comp (LipschitzWith.id.min_const κ).lipschitzOnWith ?_⟩
    intro t ht
    exact ⟨le_min ht.1 hκ, min_le_right _ _⟩
  have h2 : Concavity.LipI (κ + 1) fun t => max (t - κ) 0 := by
    refine ⟨1, (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith⟩
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have := abs_max_sub_max_le_abs (x - κ) (y - κ) 0
    rwa [show x - κ - (y - κ) = x - y by ring] at this
  have := h1.add (h2.const_mul (slideD K θ κ i))
  have e : (fun t => qExt K θ κ t i) =
      fun t => qII K θ (min t κ) i + slideD K θ κ i * max (t - κ) 0 := by
    funext t
    simp only [qExt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact this

theorem qExt_eventuallyEq_left {K : Set ℝ²} {t : ℝ} (ht : t < κ) (i : Fin 2) :
    (fun s => qExt K θ κ s i) =ᶠ[𝓝 t] fun s => qII K θ s i := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  rw [qExt_of_le (le_of_lt hs)]

theorem qExt_eventuallyEq_right {K : Set ℝ²} {t : ℝ} (ht : κ < t) (i : Fin 2) :
    (fun s => qExt K θ κ s i) =ᶠ[𝓝 t] fun s => qII K θ κ i + (s - κ) * slideD K θ κ i := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [qExt_of_ge (le_of_lt hs)]
  simp

/-- On the slide, `q̃` moves with constant velocity `P⁻ − q(ϰ)`. -/
theorem hasDerivAt_qExt_right {K : Set ℝ²} {t : ℝ} (ht : κ < t) (i : Fin 2) :
    HasDerivAt (fun s => qExt K θ κ s i) (slideD K θ κ i) t := by
  have h : HasDerivAt (fun s => qII K θ κ i + (s - κ) * slideD K θ κ i) (slideD K θ κ i) t := by
    simpa using (((hasDerivAt_id t).sub_const κ).mul_const (slideD K θ κ i)).const_add
      (qII K θ κ i)
  exact h.congr_of_eventuallyEq (qExt_eventuallyEq_right ht i)

/-- **The integral along the extended path**:
`∫₀^{ϰ+1} q̃₁ q̃₂′ = ∫₀^ϰ q₁ q₂′ + ½(q₁(ϰ) + P⁻₁)(−½ − q₂(ϰ))`. -/
theorem integral_qExt (hκ : 0 < κ) {K : Set ℝ²}
    (hL0 : Concavity.LipI κ fun t => qII K θ t 0) (hL1 : Concavity.LipI κ fun t => qII K θ t 1) :
    ∫ t in (0 : ℝ)..(κ + 1), qExt K θ κ t 0 * deriv (fun s => qExt K θ κ s 1) t =
      (∫ t in (0 : ℝ)..κ, qII K θ t 0 * deriv (fun t => qII K θ t 1) t) +
        1 / 2 * (qII K θ κ 0 + PminusK K θ κ 0) * (-(1 / 2) - qII K θ κ 1) := by
  have hE0 := lipI_qExt hκ.le 0 hL0
  have hE1 := lipI_qExt hκ.le 1 hL1
  have hii : IntervalIntegrable (fun t => qExt K θ κ t 0 * deriv (fun s => qExt K θ κ s 1) t)
      volume 0 (κ + 1) :=
    Concavity.BM.ii (by linarith) ((Concavity.BM.of_lip hE0).mul (Concavity.BM.deriv hE1))
  have s1 : uIcc 0 κ ⊆ uIcc 0 (κ + 1) := by
    rw [uIcc_of_le hκ.le, uIcc_of_le (show (0 : ℝ) ≤ κ + 1 by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have s2 : uIcc κ (κ + 1) ⊆ uIcc 0 (κ + 1) := by
    rw [uIcc_of_le (show κ ≤ κ + 1 by linarith), uIcc_of_le (show (0 : ℝ) ≤ κ + 1 by linarith)]
    exact Icc_subset_Icc hκ.le le_rfl
  have hi1 := hii.mono_set s1
  have hi2 := hii.mono_set s2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  congr 1
  · refine Concavity.integral_congr_ioo hκ.le (Eventually.of_forall fun t ht => ?_)
    rw [qExt_of_le ht.2.le, (qExt_eventuallyEq_left ht.2 1).deriv_eq]
  · set a := qII K θ κ 0
    set b := slideD K θ κ 0
    set c := slideD K θ κ 1
    have hc : c = -(1 / 2) - qII K θ κ 1 := by
      simp only [c, slideD, PiLp.sub_apply, PminusK_one]
    have hb : b = PminusK K θ κ 0 - a := by simp only [b, a, slideD, PiLp.sub_apply]
    have e : ∫ t in κ..(κ + 1), qExt K θ κ t 0 * deriv (fun s => qExt K θ κ s 1) t =
        ∫ t in κ..(κ + 1), (a + (t - κ) * b) * c := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (κ + 1)] with t htn ht
      rw [uIoc_of_le (by linarith)] at ht
      have ht' : t < κ + 1 := lt_of_le_of_ne ht.2 htn
      rw [qExt_of_ge ht.1.le, (hasDerivAt_qExt_right ht.1 1).deriv]
      simp [a, b, c]
    rw [e]
    have hF : ∀ t ∈ uIcc κ (κ + 1), HasDerivAt (fun t => c * (a * t + b * (t - κ) ^ 2 / 2))
        ((a + (t - κ) * b) * c) t := by
      intro t _
      have := ((((hasDerivAt_id t).const_mul a).add
        ((((hasDerivAt_id t).sub_const κ).pow 2).const_mul b |>.div_const 2))).const_mul c
      refine this.congr_deriv ?_
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
      apply Continuous.intervalIntegrable; fun_prop), hc, hb]
    ring

end AngledSofa.Obtuse
