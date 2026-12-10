import SofaProof.Acute.RotationMotion
import SofaProof.Paper.Ch19_C1976

/-!
# Lemma 16.6.1(a): pattern-I moving sofas are moving sofas

Definition 13.2.1: a nonempty compact connected set `S ⊂ P` (the horizontal unit strip, here
`Hstrip`) is a *pattern-I moving sofa* for the hallway turning by `θ` if there is a continuous
`y : [0, θ] → ℝ²` with `y₂(0) = y₂(θ) = 1` and `S ⊂ L_t(y(t))` (here `hallAt θ t (y t)`) for all
`t ∈ [0, θ]`.

**Lemma 16.6.1(a).** Such a set is a moving sofa with a motion of net rotation `θ`, and it lies
in `S_I`.

The specification's `IsMovingSofa` fixes the initial position (`m 0 = id`, `s ⊆ firstArm θ`),
whereas the paper's moving sofas (Definition 3.1.1) are taken up to a rigid placement. So the
moving-sofa clause is proved for the translate `S + v` with `v = y0 θ − y(0)`; the translate has
the same area. The net rotation is the one of `Obtuse.PatternI.HasNetRotation` (Chapter 19). The
motion at time `r ∈ [0, 1]` is `z ↦ R_{−t} z − p(t)` with `t = rθ` and
`p(t) = R_{−t}(y(t) + v) − y0 θ`, i.e. `z ↦ R_{−t}(z − (y(t) + v)) + y0 θ`. This is the paper's
motion `z ↦ R_{−t}(z − y(t))` with the outer corner moved to the specification's corner `y0 θ`.
Its rotation angle is `ϑ(r) = −rθ`, so the net rotation is `θ`. The nonemptiness hypothesis of
Definition 13.2.1 is kept in the statement but is not needed.
-/

noncomputable section

namespace AngledSofa.Ch16

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal unitInterval

/-- **Lemma 16.6.1(a).** A pattern-I moving sofa (Definition 13.2.1) is, after a translation, a
moving sofa whose motion has net rotation `θ`, and it lies in `S_I`. -/
theorem lemma_16_6_1_a {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) {S : Set ℝ²} (_hne : S.Nonempty)
    (hc : IsCompact S) (hconn : IsConnected S) (hP : S ⊆ Hstrip) {y : ℝ → ℝ²}
    (hy : ContinuousOn y (Icc 0 θ)) (hy0 : y 0 1 = 1) (hyθ : y θ 1 = 1)
    (hfit : ∀ t ∈ Icc 0 θ, S ⊆ hallAt θ t (y t)) :
    (∃ v : ℝ², ∃ m, PatternI.HasNetRotation θ ((· + v) '' S) m θ) ∧ S ∈ classI θ := by
  refine ⟨?_, hc, hP, fun t ht => ⟨y t, hfit t ht⟩⟩
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h₀ h₁).ne'
  set v := y0 θ - y 0 with hv
  set w : ℝ → ℝ² := fun t => y t + v with hw
  set p : ℝ → ℝ² := fun t =>
    EuclideanGeometry.o.rotation (-(t : Real.Angle)) (w t) - y0 θ with hp
  have himg : ∀ t : ℝ, rotateTranslate (t : Real.Angle) (p t) '' hallway θ = hallAt θ t (w t) :=
    fun t : ℝ => rotateTranslate_rotation_image_hallway hsθ t (w t)
  have hp0 : p 0 = 0 := by
    simp only [hp, hw, hv, Real.Angle.coe_zero, neg_zero, Orientation.rotation_zero]
    simp
  have hfitv : ∀ t ∈ Icc 0 θ, (· + v) '' S ⊆ hallAt θ t (w t) := fun t ht =>
    Obtuse.translate_mem_hallAt (hfit t ht) v
  have hmem : ∀ t : I, (t : ℝ) * θ ∈ Icc 0 θ := fun t =>
    ⟨mul_nonneg t.2.1 h₀.le, mul_le_of_le_one_left h₀.le t.2.2⟩
  have hqv : ∀ q t, q + v - w t = q - y t := fun q t => by simp only [hw]; abel
  have hθmem : θ ∈ Icc 0 θ := ⟨h₀.le, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, h₀.le⟩
  have hfin : (· + v) '' S ⊆ rotateTranslate (θ : Real.Angle) (p θ) '' secondArm θ := by
    rw [rotateTranslate_image_secondArm hsθ, hp, rotateTranslate_rotation_y0]
    rintro _ ⟨q, hq, rfl⟩
    have hH := (mem_hallAt_iff_sub).1 (hfit θ hθmem hq)
    rw [mem_secondArmAt_iff_sub, hqv]
    rw [al_self, inner_u_pi_div_two] at hH ⊢
    have h1 := hP hq
    simp only [PiLp.sub_apply, hyθ] at hH ⊢
    exact ⟨by linarith [h1.1], by linarith [h1.2], hH.2.1⟩
  have hinit : (· + v) '' S ⊆ firstArm θ := by
    rw [firstArm_eq hsθ]
    rintro _ ⟨q, hq, rfl⟩
    have e : q + v - y0 θ = q - y 0 := by simp only [hv]; abel
    have hH := (mem_hallAt_iff_sub).1 (hfit 0 h0mem hq)
    rw [mem_firstArmAt_iff_sub, e]
    rw [be_zero, inner_u_pi_div_two] at hH ⊢
    have h1 := hP hq
    simp only [PiLp.sub_apply, hy0] at hH ⊢
    exact ⟨by linarith [h1.1], by linarith [h1.2], hH.1⟩
  have hwc : Continuous fun t : I => w ((t : ℝ) * θ) :=
    (hy.comp_continuous (by fun_prop) hmem).add continuous_const
  refine ⟨v, fun t => (rotateTranslate ((t : ℝ) * θ : ℝ) (p ((t : ℝ) * θ))).symm,
    ⟨⟨?_, ?_, ?_, ?_, hinit, ?_, ?_⟩, fun t => -((t : ℝ) * θ), by fun_prop, by simp, ?_, ?_⟩⟩
  · exact hconn.image _ (continuous_add_const v).continuousOn
  · exact (hc.image (continuous_add_const v)).isClosed
  · refine continuous_E2 fun x => ?_
    simp only [rotateTranslate_symm_apply, hp, ← Real.Angle.coe_neg, Orientation.rotation_apply,
      Real.Angle.cos_coe, Real.Angle.sin_coe]
    generalize hW : (fun t : I => w ((t : ℝ) * θ)) = W at hwc
    have hW' : ∀ t : I, w ((t : ℝ) * θ) = W t := fun t => by rw [← hW]
    simp only [hW']
    fun_prop
  · simp only [Set.Icc.coe_zero, zero_mul, Real.Angle.coe_zero, hp0, rotateTranslate_zero_zero]
    rfl
  · rintro t _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [← mem_image_iff, himg]
    exact hfitv _ (hmem t) ⟨q, hq, rfl⟩
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    simp only [Set.Icc.coe_one, one_mul]
    rw [← mem_image_iff]
    exact hfin ⟨q, hq, rfl⟩
  · intro r z
    simp only [rotateTranslate_symm_apply, map_zero, zero_sub, ← Real.Angle.coe_neg,
      rot_eq_rotation]
    abel
  · simp
