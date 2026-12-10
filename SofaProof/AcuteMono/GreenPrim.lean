import SofaProof.AcuteMono.ULip
import SofaProof.AcuteMono.GreenPiece

/-!
# Green's formula for one piece, through a primitive

This is a variant of `hasDerivAt_greenPiece`. On the piece `a(θ) ≤ t ≤ b(θ)`, the weight `W` is
the time derivative of a curve `E`. The variation `ẏ` of the integration by parts is then the
variation `Ed` of `E` at fixed time. The end terms become `x · d/dθ E(θ, e(θ))` at the two
ends `e = a, b`. This identification (`ẏ = ∂_θ E`) uses only the regularity of `W` in `θ`, not
the mixed partial of `E`.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory
open scoped NNReal Interval

theorem hasDerivAt_greenPrim {X W E : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {θ₀ a' b' : ℝ}
    {Xd Wd Xt Ed : ℝ → ℝ} {S s : Set ℝ}
    (hab : a θ₀ < b θ₀) (ha : HasDerivAt a a' θ₀) (hb : HasDerivAt b b' θ₀) (hs : s ∈ 𝓝 θ₀)
    (hUX : ULip s (Icc (a θ₀) (b θ₀)) X) (hUW : ULip s (Icc (a θ₀) (b θ₀)) W)
    (hXc : ∀ θ ∈ s, Continuous (X θ)) (hWc : ∀ θ ∈ s, Continuous (W θ))
    (hXj : ∀ t ∈ Icc (a θ₀) (b θ₀), ContinuousAt (fun z : ℝ × ℝ => X z.1 z.2) (θ₀, t))
    (hWj : ∀ t ∈ Icc (a θ₀) (b θ₀), ContinuousAt (fun z : ℝ × ℝ => W z.1 z.2) (θ₀, t))
    (hS : S.Countable)
    (hXd : ∀ t ∈ Icc (a θ₀) (b θ₀), t ∉ S → HasDerivAt (fun θ => X θ t) (Xd t) θ₀)
    (hWd : ∀ t ∈ Icc (a θ₀) (b θ₀), t ∉ S → HasDerivAt (fun θ => W θ t) (Wd t) θ₀)
    (hWdc : ∀ t ∈ Ioo (a θ₀) (b θ₀), t ∉ S → ContinuousAt Wd t)
    (hXt : ∀ t ∈ Ioo (a θ₀) (b θ₀), t ∉ S → HasDerivAt (X θ₀) (Xt t) t)
    (hXti : IntervalIntegrable Xt volume (a θ₀) (b θ₀))
    (hE : ∀ᶠ θ in 𝓝 θ₀, ∀ u ∈ Icc (a θ) (b θ), ∀ v ∈ Icc (a θ) (b θ),
      E θ v - E θ u = ∫ t in u..v, W θ t)
    (hEd : ∀ t ∈ Ioo (a θ₀) (b θ₀), t ∉ S → HasDerivAt (fun θ => E θ t) (Ed t) θ₀) :
    HasDerivAt (fun θ => ∫ t in a θ..b θ, X θ t * W θ t)
      ((∫ t in a θ₀..b θ₀, (Xd t * W θ₀ t - Xt t * Ed t)) +
        X θ₀ (b θ₀) * deriv (fun θ => E θ (b θ)) θ₀ -
        X θ₀ (a θ₀) * deriv (fun θ => E θ (a θ)) θ₀) θ₀ := by
  set A := a θ₀ with hA
  set B := b θ₀ with hB
  have hAB := hab.le
  have hθ₀s : θ₀ ∈ s := mem_of_mem_nhds hs
  -- integrals of `W` over subintervals
  have hWint : ∀ u v, A ≤ u → u ≤ v → v ≤ B → IntervalIntegrable Wd volume u v ∧
      HasDerivAt (fun θ => ∫ t in u..v, W θ t) (∫ t in u..v, Wd t) θ₀ := by
    intro u v hu huv hv
    exact hasDerivAt_integral_ULip huv hs (hUW.mono subset_rfl (Icc_subset_Icc hu hv))
      (fun θ hθ => (hWc θ hθ).continuousOn) hS
      (fun t ht htS => hWd t ⟨hu.trans ht.1, ht.2.trans hv⟩ htS)
  have hWdi : IntervalIntegrable Wd volume A B := (hWint A B le_rfl hAB le_rfl).1
  have hWdi' : ∀ u v, u ∈ Icc A B → v ∈ Icc A B → IntervalIntegrable Wd volume u v :=
    fun u v hu hv => hWdi.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hAB])
      (by rwa [uIcc_of_le hAB]))
  have hXdi : IntervalIntegrable Xd volume A B :=
    (hasDerivAt_integral_ULip hAB hs hUX (fun θ hθ => (hXc θ hθ).continuousOn) hS hXd).1
  obtain ⟨hF'i, hfix⟩ := hasDerivAt_integral_ULip hAB hs (hUX.mul hUW)
    (fun θ hθ => ((hXc θ hθ).mul (hWc θ hθ)).continuousOn) hS
    (fun t ht htS => (hXd t ht htS).mul (hWd t ht htS))
  -- a point of the open piece off `S`
  obtain ⟨t₁, ht₁, ht₁S⟩ : (Ioo A B \ S).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    have h0 := measure_mono_null hne (hS.measure_zero volume)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  have ht₁I : t₁ ∈ Icc A B := Ioo_subset_Icc_self ht₁
  have hiW : ∀ᶠ θ in 𝓝 θ₀, ∀ u v, IntervalIntegrable (W θ) volume u v := by
    filter_upwards [hs] with θ hθ u v
    exact (hWc θ hθ).intervalIntegrable u v
  have hev_a : ∀ᶠ θ in 𝓝 θ₀, a θ < t₁ := ha.continuousAt.eventually (gt_mem_nhds ht₁.1)
  have hev_b : ∀ᶠ θ in 𝓝 θ₀, t₁ < b θ := hb.continuousAt.eventually (lt_mem_nhds ht₁.2)
  -- the primitive `ẏ`
  set Yd : ℝ → ℝ := fun t => Ed t₁ + ∫ t' in t₁..t, Wd t' with hYd
  have hEd₁ := hEd t₁ ht₁ ht₁S
  -- the variation along the lower end
  have hEa : HasDerivAt (fun θ => E θ (a θ)) (Yd A + W θ₀ A * a') θ₀ := by
    have hM := hasDerivAt_integral_moving (H := W) (b := fun _ => t₁) ha (hasDerivAt_const θ₀ t₁)
      (hWj A ⟨le_rfl, hAB⟩) (hWj t₁ ht₁I) hiW (hWint A t₁ le_rfl ht₁.1.le ht₁.2.le).2
    have := hEd₁.sub hM
    refine (this.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hE, hev_a, hev_b] with θ hθ h1 h2
      have := hθ (a θ) ⟨le_rfl, (h1.trans h2).le⟩ t₁ ⟨h1.le, h2.le⟩
      show E θ (a θ) = E θ t₁ - ∫ t in a θ..t₁, W θ t
      linarith
    · simp only [hYd]
      rw [intervalIntegral.integral_symm t₁ A]
      ring
  -- the variation along the upper end
  have hEb : HasDerivAt (fun θ => E θ (b θ)) (Yd B + W θ₀ B * b') θ₀ := by
    have hM := hasDerivAt_integral_moving (H := W) (a := fun _ => t₁) (hasDerivAt_const θ₀ t₁) hb
      (hWj t₁ ht₁I) (hWj B ⟨hAB, le_rfl⟩) hiW (hWint t₁ B ht₁.1.le ht₁.2.le le_rfl).2
    have := hEd₁.add hM
    refine (this.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hE, hev_a, hev_b] with θ hθ h1 h2
      have := hθ t₁ ⟨h1.le, h2.le⟩ (b θ) ⟨(h1.trans h2).le, le_rfl⟩
      show E θ (b θ) = E θ t₁ + ∫ t in t₁..b θ, W θ t
      linarith
    · simp only [hYd]
      ring
  -- `ẏ = Ed` on the open piece off `S`
  have hYE : ∀ t ∈ Ioo A B, t ∉ S → Yd t = Ed t := by
    intro t ht htS
    have hd1 := (hWint A t le_rfl ht.1.le ht.2.le).2
    have hd2 := (hWint A t₁ le_rfl ht₁.1.le ht₁.2.le).2
    have hD := (hEd t ht htS).sub hEd₁
    have hD' : HasDerivAt (fun θ => E θ t - E θ t₁)
        ((∫ x in A..t, Wd x) - ∫ x in A..t₁, Wd x) θ₀ := by
      refine (hd1.sub hd2).congr_of_eventuallyEq ?_
      have hev1 : ∀ᶠ θ in 𝓝 θ₀, a θ < t := ha.continuousAt.eventually (gt_mem_nhds ht.1)
      have hev2 : ∀ᶠ θ in 𝓝 θ₀, t < b θ := hb.continuousAt.eventually (lt_mem_nhds ht.2)
      filter_upwards [hE, hev1, hev2, hev_a, hev_b, hs] with θ hθ e1 e2 e3 e4 e5
      have := hθ t₁ ⟨e3.le, e4.le⟩ t ⟨e1.le, e2.le⟩
      rw [Pi.sub_apply, this]
      exact (intervalIntegral.integral_interval_sub_left (a := A)
        ((hWc θ e5).intervalIntegrable _ _) ((hWc θ e5).intervalIntegrable _ _)).symm
    have hu := hD.unique hD'
    simp only [hYd]
    rw [← intervalIntegral.integral_interval_sub_left (hWdi' A t ⟨le_rfl, hAB⟩
      (Ioo_subset_Icc_self ht)) (hWdi' A t₁ ⟨le_rfl, hAB⟩ ht₁I)]
    linarith
  -- integration by parts
  have hYc : ContinuousOn Yd [[A, B]] :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hWdi
      (by rw [uIcc_of_le hAB]; exact ht₁I))
  have hYt : ∀ t ∈ Ioo (min A B) (max A B) \ S, HasDerivAt Yd (Wd t) t := by
    rintro t ⟨ht, htS⟩
    rw [min_eq_left hAB, max_eq_right hAB] at ht
    have hmeas : StronglyMeasurableAtFilter Wd (𝓝 t) volume :=
      ⟨Ioo A B, Ioo_mem_nhds ht.1 ht.2,
        (hWdi.1.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable⟩
    have := intervalIntegral.integral_hasDerivAt_right (hWdi' t₁ t ht₁I (Ioo_subset_Icc_self ht))
      hmeas (hWdc t ht htS)
    exact (this.const_add (Ed t₁)).congr_deriv rfl
  have hXt' : ∀ t ∈ Ioo (min A B) (max A B) \ S, HasDerivAt (X θ₀) (Xt t) t := by
    rintro t ⟨ht, htS⟩
    rw [min_eq_left hAB, max_eq_right hAB] at ht
    exact hXt t ht htS
  have hWc0 : ContinuousOn (W θ₀) [[A, B]] := (hWc θ₀ hθ₀s).continuousOn
  have hXc0 : ContinuousOn (X θ₀) [[A, B]] := (hXc θ₀ hθ₀s).continuousOn
  have hi : ∀ᶠ θ in 𝓝 θ₀, ∀ u v,
      IntervalIntegrable (fun t => X θ t * W θ t) volume u v := by
    filter_upwards [hs] with θ hθ u v
    exact ((hXc θ hθ).mul (hWc θ hθ)).intervalIntegrable u v
  have hG := hasDerivAt_greenPiece (Yd := Yd) ha hb
    ((hXj A ⟨le_rfl, hAB⟩).mul (hWj A ⟨le_rfl, hAB⟩))
    ((hXj B ⟨hAB, le_rfl⟩).mul (hWj B ⟨hAB, le_rfl⟩)) hi hfix hS hXc0 hXt' hYc hYt
    (hXdi.mul_continuousOn hWc0) (hWdi.continuousOn_mul hXc0) (hXti.mul_continuousOn hYc)
  refine hG.congr_deriv ?_
  rw [hEa.deriv, hEb.deriv]
  have hint : (∫ t in A..B, (Xd t * W θ₀ t - Xt t * Yd t)) =
      ∫ t in A..B, (Xd t * W θ₀ t - Xt t * Ed t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(hS.insert B).ae_notMem volume] with t ht htI
    rw [uIoc_of_le hAB] at htI
    have htB : t ≠ B := fun h => ht (h ▸ mem_insert _ _)
    have htS : t ∉ S := fun h => ht (mem_insert_of_mem _ h)
    rw [hYE t ⟨htI.1, lt_of_le_of_ne htI.2 htB⟩ htS]
  rw [hint]
  ring

end AngledSofa.AcuteMono
