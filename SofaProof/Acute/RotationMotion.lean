import SofaProof.Acute.Reduction
import SofaProof.Obtuse.Relaxed
import Sofa.SupportLipschitz
import Sofa.Motion

/-!
# Sofas in standard position move through the hallway (Theorem 5.2.5 for a full turn)

A sofa `S` rotating by `θ` in standard position (Definition 5.2.1) fits the supporting hallway
`L_S(t)` with outer corner `y_S(t)` at every `t ∈ [0, θ]` (Lemma 2.4.3). The corner depends
continuously on `t`, so moving the hallway along `y_S` moves a translate of `S` through the
specification's hallway. Hence `|S| ≤ µ(θ)`.

## Main statements

* `continuous_outerC`: `t ↦ y_S(t)` is continuous.
* `IsStdSofa.subset_hallAt_outerC`: `S ⊆ L_t(y_S(t))` for `t ∈ [0, ω]`.
* `IsStdSofa.exists_isMovingSofa`: a translate of a standard sofa rotating by `θ` is a moving
  sofa in the sense of the specification.
* `IsStdSofa.volume_le_sofaConstant`: `|S| ≤ µ(θ)`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace ENNReal unitInterval

variable {θ ω : ℝ} {S : Set ℝ²}

theorem continuous_outerC (hS : IsCompact S) (hne : S.Nonempty) (θ : ℝ) :
    Continuous (outerC θ S) := by
  have hh := continuous_supportFn hS hne
  have h1 : Continuous fun t => supportFn S (be t) := hh.comp (by unfold be; fun_prop)
  have h2 : Continuous fun t => supportFn S (al θ t) := hh.comp (by unfold al; fun_prop)
  have h3 : Continuous fun t => v (al θ t) := continuous_v.comp (by unfold al; fun_prop)
  have h4 : Continuous fun t => v (be t) := continuous_v.comp (by unfold be; fun_prop)
  unfold outerC
  exact ((h1.smul h3).sub (h2.smul h4)).const_smul (sin θ)⁻¹

theorem IsStdSofa.subset_hallAt_outerC (hθ : sin θ ≠ 0) (h : IsStdSofa θ ω S) {t : ℝ}
    (ht : t ∈ Icc 0 ω) : S ⊆ hallAt θ t (outerC θ S t) := by
  obtain ⟨y, hy⟩ := h.fits t ht
  rw [← suppHall_eq_hallAt hθ]
  exact _root_.AngledSofa.Acute.subset_suppHall h.isCompact hy

/-- Rotating back by `t` and translating by `−(tan(θ/2), 1)` takes the specification's hallway
to `hallAt θ t y`. -/
theorem rotateTranslate_rotation_image_hallway (hθ : sin θ ≠ 0) (t : ℝ) (y : ℝ²) :
    rotateTranslate (t : Real.Angle)
        (EuclideanGeometry.o.rotation (-(t : Real.Angle)) y - y0 θ) '' hallway θ =
      hallAt θ t y := by
  rw [rotateTranslate_image_hallway hθ]
  congr 1
  rw [rotateTranslate_apply, add_sub_cancel, ← Orientation.rotation_symm,
    LinearIsometryEquiv.apply_symm_apply]

theorem rotateTranslate_rotation_y0 (θ t : ℝ) (y : ℝ²) :
    rotateTranslate (t : Real.Angle)
        (EuclideanGeometry.o.rotation (-(t : Real.Angle)) y - y0 θ) (y0 θ) = y := by
  rw [rotateTranslate_apply, add_sub_cancel, ← Orientation.rotation_symm,
    LinearIsometryEquiv.apply_symm_apply]

/-- **Theorem 5.2.5** (full turn): a translate of a sofa rotating by `θ` in standard position
is a moving sofa. -/
theorem IsStdSofa.exists_isMovingSofa (hs : Setup θ θ) (h : IsStdSofa θ θ S) :
    ∃ v : ℝ², ∃ m, IsMovingSofa θ ((· + v) '' S) m := by
  have hsθ : sin θ ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hs.θ_pos (by linarith [hs.θ_le, pi_pos])).ne'
  have hne : S.Nonempty := h.isConnected.nonempty
  set y := outerC θ S with hy
  set v := y0 θ - y 0 with hv
  set w : ℝ → ℝ² := fun t => y t + v with hw
  set p : ℝ → ℝ² := fun t =>
    EuclideanGeometry.o.rotation (-(t : Real.Angle)) (w t) - y0 θ with hp
  have hwc : Continuous w := (continuous_outerC h.isCompact hne θ).add continuous_const
  have himg : ∀ t : ℝ, rotateTranslate (t : Real.Angle) (p t) '' hallway θ = hallAt θ t (w t) :=
    fun t : ℝ => rotateTranslate_rotation_image_hallway hsθ t (w t)
  have hp0 : p 0 = 0 := by
    simp only [hp, hw, hv, Real.Angle.coe_zero, neg_zero, Orientation.rotation_zero]
    simp
  have hfit : ∀ t ∈ Icc 0 θ, (· + v) '' S ⊆ hallAt θ t (w t) := fun t ht =>
    Obtuse.translate_mem_hallAt (h.subset_hallAt_outerC hsθ ht) v
  have hmem : ∀ t : I, (t : ℝ) * θ ∈ Icc 0 θ := fun t =>
    ⟨mul_nonneg t.2.1 hs.θ_pos.le, mul_le_of_le_one_left hs.θ_pos.le t.2.2⟩
  have hqv : ∀ q t, q + v - w t = q - y t := fun q t => by simp only [hw]; abel
  have hstrip : ∀ q ∈ S, 0 ≤ q 1 ∧ q 1 ≤ 1 := fun q hq => (h.subset hq).1
  have htop : supportFn S (π / 2) = 1 := h.supp_top
  have hfin : (· + v) '' S ⊆ rotateTranslate (θ : Real.Angle) (p θ) '' secondArm θ := by
    rw [rotateTranslate_image_secondArm hsθ, hp, rotateTranslate_rotation_y0]
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_secondArmAt_iff_sub, hqv, inner_sub_left, inner_sub_left, hy,
      inner_outerC_u_al hsθ, inner_outerC_u_be hsθ, al_self, htop, inner_u_pi_div_two]
    have h1 := hstrip q hq
    have h2 := le_supportFn h.isCompact hq (be θ)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hinit : (· + v) '' S ⊆ firstArm θ := by
    rw [firstArm_eq hsθ]
    rintro _ ⟨q, hq, rfl⟩
    have e : q + v - y0 θ = q - y 0 := by simp only [hv]; abel
    rw [mem_firstArmAt_iff_sub, e, inner_sub_left, inner_sub_left, hy,
      inner_outerC_u_al hsθ, inner_outerC_u_be hsθ, be_zero, htop, inner_u_pi_div_two]
    have h1 := hstrip q hq
    have h2 := le_supportFn h.isCompact hq (al θ 0)
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨v, fun t => (rotateTranslate ((t : ℝ) * θ : ℝ) (p ((t : ℝ) * θ))).symm,
    ⟨?_, ?_, ?_, ?_, hinit, ?_, ?_⟩⟩
  · exact h.isConnected.image _ (continuous_add_const v).continuousOn
  · exact (h.isCompact.image (continuous_add_const v)).isClosed
  · refine continuous_E2 fun x => ?_
    simp only [rotateTranslate_symm_apply, hp, ← Real.Angle.coe_neg, Orientation.rotation_apply,
      Real.Angle.cos_coe, Real.Angle.sin_coe]
    have hwc' : Continuous fun t : I => w ((t : ℝ) * θ) := hwc.comp (by fun_prop)
    fun_prop
  · simp only [Set.Icc.coe_zero, zero_mul, Real.Angle.coe_zero, hp0, rotateTranslate_zero_zero]
    rfl
  · rintro t _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [← mem_image_iff, himg]
    exact hfit _ (hmem t) ⟨q, hq, rfl⟩
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    simp only [Set.Icc.coe_one, one_mul]
    rw [← mem_image_iff]
    exact hfin ⟨q, hq, rfl⟩

/-- A sofa rotating by `θ` in standard position has area at most `µ(θ)`. -/
theorem IsStdSofa.volume_le_sofaConstant (hs : Setup θ θ) (h : IsStdSofa θ θ S) :
    volume S ≤ sofaConstant θ := by
  obtain ⟨v, m, hm⟩ := h.exists_isMovingSofa hs
  rw [← volume_translate S v]
  exact hm.volume_le_sofaConstant

end AngledSofa.Acute
