import Mathlib

/-!
# Joint differentiability of a primitive along a family

The outer corner is `y(θ, t) = y(θ, 0) + ∫_0^t h(θ, x) dx`, where `h(θ, ·)` is built from the
arm of the sofa at angle `θ`. Along the family, `θ ↦ h(θ, x)` is Lipschitz with a constant
independent of `x`, and differentiable at `θ₀` except at the finitely many breakpoints of the
arm. `hasFDerivAt_primitive_family` shows that then `(θ, t) ↦ ∫_0^t h(θ, x) dx` is jointly
differentiable at `(θ₀, t₀)`, with partial derivatives `∫_0^{t₀} ∂_θ h(θ₀, x) dx` and
`h(θ₀, t₀)`. The first is the variation of the outer corner at fixed time.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Set Filter Topology MeasureTheory intervalIntegral Asymptotics
open scoped Interval NNReal

section

variable {h : ℝ → ℝ → ℝ} {hd : ℝ → ℝ} {θ₀ α β : ℝ} {C : ℝ≥0} {s S : Set ℝ}

/-- The derivative at fixed time is measurable and bounded by the Lipschitz constant. -/
theorem family_deriv_props (hs : s ∈ 𝓝 θ₀) (hcont : ∀ θ ∈ s, Continuous (h θ))
    (hlip : ∀ x ∈ Icc α β, LipschitzOnWith C (fun θ => h θ x) s) (hS : S.Countable)
    (hdiff : ∀ x ∈ Icc α β, x ∉ S → HasDerivAt (fun θ => h θ x) (hd x) θ₀) :
    AEStronglyMeasurable hd (volume.restrict (Icc α β)) ∧
      ∀ᵐ x ∂(volume.restrict (Icc α β)), ‖hd x‖ ≤ C := by
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  have hae : ∀ᵐ x ∂(volume.restrict (Icc α β)), x ∈ Icc α β ∧ x ∉ S := by
    have h1 : ∀ᵐ x ∂(volume.restrict (Icc α β)), x ∈ Icc α β :=
      ae_restrict_mem measurableSet_Icc
    have h2 : ∀ᵐ x ∂(volume.restrict (Icc α β)), x ∉ S := ae_restrict_of_ae (hS.ae_notMem _)
    filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩
  set θn : ℕ → ℝ := fun n => θ₀ + ε / ((n : ℝ) + 2)
  have hpos : ∀ n : ℕ, 0 < ε / ((n : ℝ) + 2) := fun n => by positivity
  have hθn_mem : ∀ n, θn n ∈ s := fun n => hεs (by
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [θn, add_sub_cancel_left]
    rw [abs_of_pos (hpos n), div_lt_iff₀ (by positivity)]
    nlinarith [n.cast_nonneg (α := ℝ)])
  have hθn_tend : Tendsto θn atTop (𝓝[≠] θ₀) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => ε / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1
      simpa [θn] using (tendsto_const_nhds (x := θ₀)).add h2
    · exact Eventually.of_forall fun n => by
        simp only [θn, mem_compl_iff, mem_singleton_iff]
        linarith [hpos n]
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x => slope (fun θ => h θ x) θ₀ (θn n)) (fun n => ?_) ?_, ?_⟩
  · simp only [slope_def_field]
    exact (((hcont _ (hθn_mem n)).sub (hcont _ (mem_of_mem_nhds hs))).div_const
      _).aestronglyMeasurable
  · filter_upwards [hae] with x hx
    exact (hasDerivAt_iff_tendsto_slope.1 (hdiff x hx.1 hx.2)).comp hθn_tend
  · filter_upwards [hae] with x hx
    exact (hdiff x hx.1 hx.2).le_of_lipschitzOn hs (hlip x hx.1)

/-- **Joint differentiability of a primitive along a family.** -/
theorem hasFDerivAt_primitive_family {t₀ : ℝ} (hs : s ∈ 𝓝 θ₀) (h0 : (0 : ℝ) ∈ Icc α β)
    (ht₀ : t₀ ∈ Ioo α β) (hcont : ∀ θ ∈ s, Continuous (h θ))
    (hlip : ∀ x ∈ Icc α β, LipschitzOnWith C (fun θ => h θ x) s) (hS : S.Countable)
    (hdiff : ∀ x ∈ Icc α β, x ∉ S → HasDerivAt (fun θ => h θ x) (hd x) θ₀) :
    HasFDerivAt (fun z : ℝ × ℝ => ∫ x in (0 : ℝ)..z.2, h z.1 x)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (∫ x in (0 : ℝ)..t₀, hd x) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (h θ₀ t₀)) (θ₀, t₀) := by
  obtain ⟨hmeas, hbd⟩ := family_deriv_props hs hcont hlip hS hdiff
  have hθ₀s : θ₀ ∈ s := mem_of_mem_nhds hs
  have hαβ : α ≤ β := (ht₀.1.trans ht₀.2).le
  have hdI : IntegrableOn hd (Icc α β) :=
    IntegrableOn.of_bound (by simp [Real.volume_Icc]) hmeas C hbd
  have hdii : ∀ u ∈ Icc α β, ∀ v ∈ Icc α β, IntervalIntegrable hd volume u v :=
    fun u hu v hv => (hdI.mono_set (uIcc_subset_Icc hu hv)).intervalIntegrable
  set D : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, hd x with hDdef
  -- `D` is continuous at `t₀`
  have hDc : ContinuousAt D t₀ := by
    have h1 : ContinuousOn (fun t => ∫ x in α..t, hd x) (Icc α β) := by
      have := continuousOn_primitive_interval (μ := volume) (a := α) (b := β)
        (hdI.mono_set (by rw [uIcc_of_le hαβ]))
      rwa [uIcc_of_le hαβ] at this
    have h2 : ∀ t ∈ Icc α β, D t = (∫ x in α..t, hd x) - ∫ x in α..(0 : ℝ), hd x := by
      intro t ht
      simp only [hDdef]
      rw [integral_interval_sub_left (hdii α ⟨le_rfl, hαβ⟩ t ht)
        (hdii α ⟨le_rfl, hαβ⟩ 0 h0)]
    have h3 : ContinuousOn D (Icc α β) :=
      (h1.sub continuousOn_const).congr fun t ht => h2 t ht
    exact h3.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
  -- the term `∫_0^t h(θ₀, x) dx`
  have hQ : HasFDerivAt (fun z : ℝ × ℝ => ∫ x in (0 : ℝ)..z.2, h θ₀ x)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (h θ₀ t₀)) (θ₀, t₀) := by
    have := ((hcont θ₀ hθ₀s).integral_hasStrictDerivAt 0 t₀).hasDerivAt.hasFDerivAt.comp
      (θ₀, t₀) (hasFDerivAt_snd (𝕜 := ℝ) (p := (θ₀, t₀)))
    exact this.congr_fderiv (by ext <;> simp)
  -- the term `(θ - θ₀) D(t)`
  have hL : HasFDerivAt (fun z : ℝ × ℝ => (z.1 - θ₀) * D z.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (D t₀)) (θ₀, t₀) := by
    rw [hasFDerivAt_iff_isLittleO]
    have e : (fun z : ℝ × ℝ => (z.1 - θ₀) * D z.2 - ((θ₀, t₀).1 - θ₀) * D (θ₀, t₀).2 -
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (D t₀)) (z - (θ₀, t₀))) =
        fun z => (z.1 - θ₀) * (D z.2 - D t₀) := by
      ext z; simp; ring
    rw [e]
    have h1 : (fun z : ℝ × ℝ => z.1 - θ₀) =O[𝓝 (θ₀, t₀)] fun z => ‖z - (θ₀, t₀)‖ :=
      IsBigO.of_bound 1 (Eventually.of_forall fun z => by
        rw [one_mul, norm_norm]; exact norm_fst_le (z - (θ₀, t₀)))
    have h2 : (fun z : ℝ × ℝ => D z.2 - D t₀) =o[𝓝 (θ₀, t₀)] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      have := (hDc.tendsto.comp (continuous_snd.tendsto (θ₀, t₀))).sub_const (D t₀)
      simpa using this
    have := h1.mul_isLittleO h2
    simp only [mul_one] at this
    exact isLittleO_norm_right.1 this
  -- the remainder
  set k : ℝ → ℝ → ℝ := fun θ x => h θ x - h θ₀ x - (θ - θ₀) * hd x with hkdef
  set F : ℝ → ℝ → ℝ := fun θ x => |k θ x / (θ - θ₀)| with hFdef
  have hkF : ∀ θ x, |k θ x| = |θ - θ₀| * F θ x := by
    intro θ x
    by_cases hθ : θ = θ₀
    · subst hθ; simp [hkdef, hFdef]
    · rw [hFdef]; dsimp only
      rw [abs_div, mul_div_cancel₀ _ (abs_ne_zero.2 (sub_ne_zero.2 hθ))]
  have hFlim : Tendsto (fun θ => ∫ x in α..β, F θ x) (𝓝 θ₀) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := α) (b := β)
      (l := 𝓝 θ₀) (F := F) (f := fun _ => (0 : ℝ)) (fun _ => 2 * (C : ℝ)) ?_ ?_
      intervalIntegrable_const ?_
    · simpa using this
    · filter_upwards [hs] with θ hθ
      have hm : AEStronglyMeasurable hd (volume.restrict (Ι α β)) :=
        hmeas.mono_measure (Measure.restrict_mono (by
          rw [uIoc_of_le hαβ]; exact Ioc_subset_Icc_self) le_rfl)
      have hk : AEStronglyMeasurable (k θ) (volume.restrict (Ι α β)) :=
        ((hcont θ hθ).sub (hcont θ₀ hθ₀s)).aestronglyMeasurable.sub (hm.const_mul _)
      exact (continuous_abs.comp (continuous_id.div_const (θ - θ₀))).comp_aestronglyMeasurable hk
    · filter_upwards [hs] with θ hθ
      have hbd' : ∀ᵐ x ∂volume, x ∈ Ι α β → ‖hd x‖ ≤ C := by
        rw [← ae_restrict_iff' measurableSet_uIoc]
        exact ae_restrict_of_ae_restrict_of_subset (by
          rw [uIoc_of_le hαβ]; exact Ioc_subset_Icc_self) hbd
      filter_upwards [hbd'] with x hx hxI
      have hxI' : x ∈ Icc α β := by
        rw [uIoc_of_le hαβ] at hxI; exact Ioc_subset_Icc_self hxI
      have h1 := hx hxI
      by_cases hθ' : θ = θ₀
      · subst hθ'; simp [hFdef, hkdef]
      have hne : 0 < |θ - θ₀| := abs_pos.2 (sub_ne_zero.2 hθ')
      have hl := (hlip x hxI').dist_le_mul θ hθ θ₀ hθ₀s
      rw [Real.dist_eq, Real.dist_eq] at hl
      simp only [Real.norm_eq_abs, hFdef, hkdef, abs_abs] at h1 ⊢
      rw [abs_div, div_le_iff₀ hne]
      calc |h θ x - h θ₀ x - (θ - θ₀) * hd x|
          ≤ |h θ x - h θ₀ x| + |(θ - θ₀) * hd x| := abs_sub _ _
        _ ≤ C * |θ - θ₀| + |θ - θ₀| * C := by
            rw [abs_mul]; gcongr
        _ = 2 * C * |θ - θ₀| := by ring
    · have hae : ∀ᵐ x ∂volume, x ∉ S := hS.ae_notMem _
      filter_upwards [hae] with x hxS hxI
      have hxI' : x ∈ Icc α β := by
        rw [uIoc_of_le hαβ] at hxI; exact Ioc_subset_Icc_self hxI
      have ho := hasDerivAt_iff_isLittleO.1 (hdiff x hxI' hxS)
      have := ho.tendsto_div_nhds_zero.abs
      simpa [hFdef, hkdef, smul_eq_mul] using this
  set R : ℝ × ℝ → ℝ := fun z => (∫ x in (0 : ℝ)..z.2, h z.1 x) -
    (∫ x in (0 : ℝ)..z.2, h θ₀ x) - (z.1 - θ₀) * D z.2 with hRdef
  have hRbound : ∀ θ ∈ s, ∀ t ∈ Icc α β, |R (θ, t)| ≤ |θ - θ₀| * ∫ x in α..β, F θ x := by
    intro θ hθ t ht
    have hkI : IntegrableOn (k θ) (Icc α β) :=
      (((hcont θ hθ).integrableOn_Icc).sub (hcont θ₀ hθ₀s).integrableOn_Icc).sub
        (hdI.const_mul _)
    have e : R (θ, t) = ∫ x in (0 : ℝ)..t, k θ x := by
      simp only [hRdef, hkdef, hDdef]
      have i1 : IntervalIntegrable (h θ) volume 0 t := (hcont θ hθ).intervalIntegrable _ _
      have i2 : IntervalIntegrable (h θ₀) volume 0 t := (hcont θ₀ hθ₀s).intervalIntegrable _ _
      have i3 : IntervalIntegrable hd volume 0 t := hdii 0 h0 t ht
      rw [intervalIntegral.integral_sub (i1.sub i2) (i3.const_mul _),
        intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul]
    rw [e]
    calc |∫ x in (0 : ℝ)..t, k θ x| = ‖∫ x in (0 : ℝ)..t, k θ x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Ι 0 t, ‖k θ x‖ := norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ x in Ioc α β, ‖k θ x‖ := by
          apply setIntegral_mono_set (hkI.mono_set Ioc_subset_Icc_self).norm
          · exact Eventually.of_forall fun x => norm_nonneg _
          · refine Eventually.of_forall ?_
            rw [uIoc]
            exact Ioc_subset_Ioc (le_min h0.1 ht.1) (max_le h0.2 ht.2)
      _ = ∫ x in α..β, |θ - θ₀| * F θ x := by
          rw [intervalIntegral.integral_of_le hαβ]
          exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by
            simp only [Real.norm_eq_abs, hkF]
      _ = |θ - θ₀| * ∫ x in α..β, F θ x := intervalIntegral.integral_const_mul _ _
  have hR : HasFDerivAt R (0 : ℝ × ℝ →L[ℝ] ℝ) (θ₀, t₀) := by
    rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
    intro c hc
    have hR0 : R (θ₀, t₀) = 0 := by simp [hRdef]
    have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (θ₀, t₀), ∫ x in α..β, F z.1 x ≤ c := by
      have := (hFlim.comp (continuous_fst.tendsto (θ₀, t₀))).eventually (ge_mem_nhds hc)
      exact this
    have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (θ₀, t₀), z.1 ∈ s :=
      (continuous_fst.tendsto (θ₀, t₀)).eventually hs
    have h3 : ∀ᶠ z : ℝ × ℝ in 𝓝 (θ₀, t₀), z.2 ∈ Icc α β :=
      (continuous_snd.tendsto (θ₀, t₀)).eventually (Icc_mem_nhds ht₀.1 ht₀.2)
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    rw [hR0, sub_zero, ContinuousLinearMap.zero_apply, sub_zero, Real.norm_eq_abs]
    have hb := hRbound z.1 hz2 z.2 hz3
    have hnn : 0 ≤ ∫ x in α..β, F z.1 x :=
      intervalIntegral.integral_nonneg hαβ fun x _ => abs_nonneg _
    have hfst : |z.1 - θ₀| ≤ ‖z - (θ₀, t₀)‖ := by
      have := norm_fst_le (z - (θ₀, t₀)); simpa using this
    calc |R z| = |R (z.1, z.2)| := rfl
      _ ≤ |z.1 - θ₀| * ∫ x in α..β, F z.1 x := hb
      _ ≤ ‖z - (θ₀, t₀)‖ * c := mul_le_mul hfst hz1 hnn (norm_nonneg _)
      _ = c * ‖z - (θ₀, t₀)‖ := mul_comm _ _
  have := ((hR.add hQ).add hL).congr_fderiv
    (g' := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (∫ x in (0 : ℝ)..t₀, hd x) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (h θ₀ t₀)) (by ext <;> simp [hDdef])
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [hRdef, Pi.add_apply]; ring

end

end AngledSofa.AcuteMono
