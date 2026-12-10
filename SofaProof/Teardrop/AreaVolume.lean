import SofaProof.Teardrop.AreaSlice
import SofaProof.Teardrop.AreaFormula

/-!
# The area of the teardrop (Theorem 14.1.3)

We prove `TeardropAreaIdentity θ`: the area of the teardrop is the boundary integral
`∮ x dy`, and hence (with `Angle.integral_xdy`) the field `tearArea` of `ObtuseBounds`.

By Tonelli, the area is the integral over `y` of the lengths of the horizontal slices, which are
`xR(y) - xL(y)` for `|y| < 1/2` (`Angle.slice_eq`).  The substitutions `y = A_y(u)`,
`y = C_y(u)` and `y = q_y(u)` turn the integrals of `xR` and `xL` into the integrals of
`Aₓ A_y'`, `Cₓ C_y'` and `-qₓ q_y'` over `[0, γ]`.
-/

noncomputable section

namespace AngledSofa.Teardrop

open Real Set MeasureTheory

set_option linter.unusedSectionVars false

/-- Tonelli in the plane, slicing horizontally. -/
theorem volume_eq_lintegral_slices {S : Set ℝ²} (hS : MeasurableSet S) :
    volume S = ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ S} := by
  let g : ℝ × ℝ → ℝ² := fun p => !₂[p.2, p.1]
  have hg : MeasurePreserving g volume volume := by
    have h1 := (volume_preserving_finTwoArrow ℝ).symm
    have h2 := PiLp.volume_preserving_toLp (ι := Fin 2)
    have h3 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    have := h2.comp (h1.comp h3)
    convert this using 1
    · exact (MeasurableSpace.ext fun s => Iff.rfl)
    · funext p
      ext i
      fin_cases i <;> rfl
  rw [← hg.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (hg.measurable hS)]
  rfl

theorem isClosed_teardrop (θ : ℝ) : IsClosed (teardrop θ) := (isCompact_teardrop θ).isClosed

theorem setIntegral_Icc_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Icc a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

namespace Angle

variable {θ : ℝ} (h : Angle θ)
include h

theorem image_Ay : Ay θ '' Icc 0 (π - θ) = Icc 0 (1 / 2) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; exact h.Ay_mem hu
  · have := intermediate_value_Icc h.gamma_pos.le h.continuous_Ay.continuousOn
    rwa [Ay_zero, h.Ay_end] at this

theorem image_Cy : Cy θ '' Icc 0 (π - θ) = Icc (-1 / 2) 0 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; exact h.Cy_mem hu
  · have := intermediate_value_Icc h.gamma_pos.le h.continuous_Cy.continuousOn
    rwa [h.Cy_zero, Cy_end] at this

theorem image_qy : qy θ '' Icc 0 (π - θ) = Icc (-1 / 2) (1 / 2) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; exact h.qy_mem hu
  · have := intermediate_value_Icc' h.gamma_pos.le h.continuous_qy.continuousOn
    rwa [qy_zero, h.qy_end] at this

theorem continuous_Ax' : Continuous (Ax θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Ax θ t).continuousAt
theorem continuous_Cx' : Continuous (Cx θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Cx θ t).continuousAt
theorem continuous_qx' : Continuous (qx θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_qx θ t).continuousAt

/-- The substitution `y = A_y(u)`. -/
theorem xR_upper :
    IntegrableOn (xR θ) (Icc 0 (1 / 2)) ∧
      ∫ y in Icc 0 (1 / 2), xR θ y =
        ∫ u in Icc 0 (π - θ), Ax θ u * (ρA θ u * sin (θ + u)) := by
  have hd : ∀ x ∈ Icc 0 (π - θ), HasDerivWithinAt (Ay θ) (ρA θ x * sin (θ + x))
      (Icc 0 (π - θ)) x := fun x _ => (hasDerivAt_Ay θ x).hasDerivWithinAt
  have heq : EqOn (fun u => |ρA θ u * sin (θ + u)| • xR θ (Ay θ u))
      (fun u => Ax θ u * (ρA θ u * sin (θ + u))) (Icc 0 (π - θ)) := fun u hu => by
    simp only [smul_eq_mul]
    rw [h.xR_Ay hu, abs_of_nonneg (mul_nonneg (h.ρA_pos hu.1 hu.2).le
      (h.sin_theta_add_nonneg (by linarith [hu.1, h.gamma_pos]) hu.2))]
    ring
  have hcont : Continuous fun u => Ax θ u * (ρA θ u * sin (θ + u)) := by
    have := h.continuous_Ax'; have := continuous_ρA θ; fun_prop
  rw [← h.image_Ay]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd
      h.strictMonoOn_Ay.injOn]
    exact (hcont.integrableOn_Icc).congr_fun heq.symm measurableSet_Icc
  · rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd h.strictMonoOn_Ay.injOn]
    exact setIntegral_congr_fun measurableSet_Icc heq

/-- The substitution `y = C_y(u)`. -/
theorem xR_lower :
    IntegrableOn (xR θ) (Icc (-1 / 2) 0) ∧
      ∫ y in Icc (-1 / 2) 0, xR θ y = ∫ u in Icc 0 (π - θ), Cx θ u * (ρC θ u * sin u) := by
  have hd : ∀ x ∈ Icc 0 (π - θ), HasDerivWithinAt (Cy θ) (ρC θ x * sin x)
      (Icc 0 (π - θ)) x := fun x _ => (hasDerivAt_Cy θ x).hasDerivWithinAt
  have heq : EqOn (fun u => |ρC θ u * sin u| • xR θ (Cy θ u))
      (fun u => Cx θ u * (ρC θ u * sin u)) (Icc 0 (π - θ)) := fun u hu => by
    simp only [smul_eq_mul]
    rw [h.xR_Cy hu, abs_of_nonneg (mul_nonneg (h.ρC_pos hu.1 hu.2).le (h.sin_nonneg' hu))]
    ring
  have hcont : Continuous fun u => Cx θ u * (ρC θ u * sin u) := by
    have := h.continuous_Cx'; have := continuous_ρC θ; fun_prop
  rw [← h.image_Cy]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd
      h.strictMonoOn_Cy.injOn]
    exact (hcont.integrableOn_Icc).congr_fun heq.symm measurableSet_Icc
  · rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd h.strictMonoOn_Cy.injOn]
    exact setIntegral_congr_fun measurableSet_Icc heq

/-- The substitution `y = q_y(u)`. -/
theorem xL_int :
    IntegrableOn (xL θ) (Icc (-1 / 2) (1 / 2)) ∧
      ∫ y in Icc (-1 / 2) (1 / 2), xL θ y =
        ∫ u in Icc 0 (π - θ), -(qx θ u * (-(ρA θ u * sin (θ + u)) - ρC θ u * sin u)) := by
  have hd : ∀ x ∈ Icc 0 (π - θ), HasDerivWithinAt (qy θ)
      (-(ρA θ x * sin (θ + x)) - ρC θ x * sin x) (Icc 0 (π - θ)) x := fun x _ =>
    (hasDerivAt_qy θ x).hasDerivWithinAt
  have heq : EqOn (fun u => |-(ρA θ u * sin (θ + u)) - ρC θ u * sin u| • xL θ (qy θ u))
      (fun u => -(qx θ u * (-(ρA θ u * sin (θ + u)) - ρC θ u * sin u))) (Icc 0 (π - θ)) :=
    fun u hu => by
      simp only [smul_eq_mul]
      have := h.Qy_neg hu
      unfold Qy at this
      rw [h.xL_qy hu, abs_of_neg this]
      ring
  have hcont : Continuous fun u => -(qx θ u * (-(ρA θ u * sin (θ + u)) - ρC θ u * sin u)) := by
    have := h.continuous_qx'; have := continuous_ρA θ; have := continuous_ρC θ; fun_prop
  rw [← h.image_qy]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd
      h.strictAntiOn_qy.injOn]
    exact (hcont.integrableOn_Icc).congr_fun heq.symm measurableSet_Icc
  · rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd h.strictAntiOn_qy.injOn]
    exact setIntegral_congr_fun measurableSet_Icc heq

/-- **The slice integral is the boundary integral**: `∫ (xR - xL) dy = ∮ x dy`. -/
theorem integral_slices :
    ∫ y in Ioo (-1 / 2) (1 / 2), (xR θ y - xL θ y) = ∫ u in (0 : ℝ)..(π - θ), xdy θ u := by
  obtain ⟨hR1, eR1⟩ := h.xR_lower
  obtain ⟨hR2, eR2⟩ := h.xR_upper
  obtain ⟨hL, eL⟩ := h.xL_int
  have hR : IntegrableOn (xR θ) (Icc (-1 / 2) (1 / 2)) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact hR1.union hR2
  rw [integral_sub (hR.mono_set Ioo_subset_Icc_self) (hL.mono_set Ioo_subset_Icc_self),
    ← integral_Icc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo, eL,
    setIntegral_Icc_eq (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2 hR1)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2 hR2),
    ← setIntegral_Icc_eq (by norm_num : (-1 / 2 : ℝ) ≤ 0),
    ← setIntegral_Icc_eq (by norm_num : (0 : ℝ) ≤ 1 / 2), eR1, eR2,
    ← setIntegral_Icc_eq h.gamma_pos.le]
  have c1 : Continuous fun u => Ax θ u * (ρA θ u * sin (θ + u)) := by
    have := h.continuous_Ax'; have := continuous_ρA θ; fun_prop
  have c2 : Continuous fun u => Cx θ u * (ρC θ u * sin u) := by
    have := h.continuous_Cx'; have := continuous_ρC θ; fun_prop
  have c3 : Continuous fun u => -(qx θ u * (-(ρA θ u * sin (θ + u)) - ρC θ u * sin u)) := by
    have := h.continuous_qx'; have := continuous_ρA θ; have := continuous_ρC θ; fun_prop
  rw [← integral_add c2.integrableOn_Icc c1.integrableOn_Icc,
    ← integral_sub ?h1 c3.integrableOn_Icc]
  · congr 1
    funext u
    unfold xdy
    ring
  · exact (c2.add c1).integrableOn_Icc

/-- **The area identity** (equation (14.9) of Theorem 14.1.3): the area of the teardrop is the
boundary integral `∮ x dy`. -/
theorem teardropAreaIdentity : TeardropAreaIdentity θ := by
  unfold TeardropAreaIdentity
  rw [volume_eq_lintegral_slices (isClosed_teardrop θ).measurableSet]
  have hfin : volume ({-1 / 2, 1 / 2} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  have hae : (fun y => volume {x : ℝ | !₂[x, y] ∈ teardrop θ}) =ᵐ[volume]
      (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator fun y => ENNReal.ofReal (xR θ y - xL θ y) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfin] with y hy
    by_cases hy' : y ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
    · rw [h.slice_eq hy', Real.volume_Icc, indicator_of_mem hy']
    · have : y ∉ Icc (-1 / 2 : ℝ) (1 / 2) := by
        intro hc
        rcases eq_or_lt_of_le hc.1 with h1 | h1
        · exact hy (Or.inl h1.symm)
        rcases eq_or_lt_of_le hc.2 with h2 | h2
        · exact hy (Or.inr h2)
        exact hy' ⟨h1, h2⟩
      rw [h.slice_empty this, measure_empty, indicator_of_notMem hy']
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo, ← h.integral_slices]
  obtain ⟨hR1, -⟩ := h.xR_lower
  obtain ⟨hR2, -⟩ := h.xR_upper
  obtain ⟨hL, -⟩ := h.xL_int
  have hR : IntegrableOn (xR θ) (Icc (-1 / 2) (1 / 2)) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact hR1.union hR2
  refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
  · exact (hR.sub hL).mono_set Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => sub_nonneg.2 (h.xL_le_xR hy)

end Angle

/-- **`TeardropAreaIdentity` holds** for every `π / 2 ≤ θ < π`. -/
theorem teardropAreaIdentity_all :
    ∀ θ : ℝ, π / 2 ≤ θ → θ < π → TeardropAreaIdentity θ :=
  fun _ h₀ h₁ => (⟨h₀, h₁⟩ : Angle _).teardropAreaIdentity

/-- **The field `tearArea` of `ObtuseBounds`** (Theorem 14.1.3, area formula). -/
theorem tearArea :
    ∀ θ : ℝ, π / 2 ≤ θ → θ < π → volume (teardrop θ) = ENNReal.ofReal (Tarea θ) :=
  tearArea_of_identity teardropAreaIdentity_all

end AngledSofa.Teardrop
