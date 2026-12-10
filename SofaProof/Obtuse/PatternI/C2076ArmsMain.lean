import SofaProof.Obtuse.PatternI.C2076ArmsCore
import SofaProof.Obtuse.PatternI.C2076Props

/-!
# The kinematic equations (19.5) (Lemmas 7.1.1 and 7.1.4)

We prove the two named statements `C2076.Kin195` and `C2076.Kin195Open` of
`C2076Props.lean`: for a regular cap (Section 19.1), and for a cap whose surface area measure is
absolutely continuous on `α((0, θ)) ∪ β((0, θ))`, the arm-length functions `F`, `G` of (19.4)
are continuous, `ρ_α`, `ρ_β` are integrable, and (19.5),
`sF' = 1 + G + cF − ρ_α`, `sG' = −1 − F − cG + ρ_β`, holds in integrated form.

The general identities are in `C2076ArmsCore.lean`. Here we check the absolute continuity
hypotheses: for a regular cap, `σ_K` is absolutely continuous on `J ∖ {π/2}`, which contains
`α([0, t))` and `β((0, t])` for `t ≤ θ` (the normal `π/2 = α(θ) = β(0)` is excluded, and the
definitions of `F` with `e⁻_K ∘ α` and of `G` with `e⁺_K ∘ β` are the ones for which only these
half-open arcs are needed).

## Main statements

* `C2076.kin195 : C2076.Kin195`.
* `C2076.kin195Open : C2076.Kin195Open`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Arms
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

theorem sin_ne_zero_of_obtuse (h1 : π / 2 < θ) (h2 : θ < π) : sin θ ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h2).ne'

theorem one_add_cos_ne_zero_of_obtuse (h1 : π / 2 < θ) (h2 : θ < π) : 1 + cos θ ≠ 0 := by
  have h := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl h2
  rw [cos_pi] at h
  linarith

/-- The density identity for `ρ_α` on `[y, x]` gives it on `[x, y]`. -/
theorem rhoAl_identity_symm {x y : ℝ}
    (h : ∫ s in y..x, rhoAl θ K s =
      edgeMin K (al θ x) - edgeMin K (al θ y) + ∫ s in y..x, supportFn K (al θ s)) :
    ∫ s in x..y, rhoAl θ K s =
      edgeMin K (al θ y) - edgeMin K (al θ x) + ∫ s in x..y, supportFn K (al θ s) := by
  rw [intervalIntegral.integral_symm, h,
    intervalIntegral.integral_symm (f := fun s => supportFn K (al θ s))]
  ring

/-- The density identity for `ρ_β` on `[y, x]` gives it on `[x, y]`. -/
theorem rhoBe_identity_symm {x y : ℝ}
    (h : ∫ s in y..x, rhoBe K s =
      edgeMax K (be x) - edgeMax K (be y) + ∫ s in y..x, supportFn K (be s)) :
    ∫ s in x..y, rhoBe K s =
      edgeMax K (be y) - edgeMax K (be x) + ∫ s in x..y, supportFn K (be s) := by
  rw [intervalIntegral.integral_symm, h,
    intervalIntegral.integral_symm (f := fun s => supportFn K (be s))]
  ring

/-- **The kinematic equations (19.5)** for a regular cap (Section 19.1, Lemmas 7.1.1 and
7.1.4), in integrated form on `[0, θ]`. -/
theorem kin195 : Kin195 := by
  intro θ h1 h2 K hK
  have hs := sin_ne_zero_of_obtuse h1 h2
  have hc := one_add_cos_ne_zero_of_obtuse h1 h2
  have hKc := hK.isCap.isCompact
  have hne := hK.isCap.nonempty
  have hT : MeasurableSet (Jθ θ \ {π / 2}) := measurableSet_Icc.diff (measurableSet_singleton _)
  have hF : ∀ t ∈ Icc 0 θ, armF θ K t = armF θ K 0 + ∫ x in (0 : ℝ)..t, intF θ K x := by
    intro t ht
    refine armF_eq_add_integral hKc hne hs hc
      (integral_rhoAl_eq hKc hne hT hK.ac ht.1 fun z hz => ?_)
    simp only [al, zero_add, mem_Ico] at hz
    refine ⟨⟨hz.1, by linarith [ht.2, pi_pos]⟩, fun he => ?_⟩
    rw [mem_singleton_iff] at he
    linarith [ht.2]
  have hG : ∀ t ∈ Icc 0 θ, armG θ K t = armG θ K 0 + ∫ x in (0 : ℝ)..t, intG θ K x := by
    intro t ht
    refine armG_eq_add_integral hKc hne hs hc
      (integral_rhoBe_eq hKc hne hT hK.ac ht.1 fun z hz => ?_)
    simp only [be, zero_add, mem_Ioc] at hz
    refine ⟨⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩, fun he => ?_⟩
    rw [mem_singleton_iff] at he
    linarith
  exact ⟨continuousOn_armF_of hKc hne hs hc hF, continuousOn_armG_of hKc hne hs hc hG,
    intervalIntegrable_rhoAl θ hKc hne 0 θ, intervalIntegrable_rhoBe hKc hne 0 θ, hF, hG⟩

/-- `α((0, θ))` is the open interval `(α(0), α(θ))`. -/
theorem al_image_Ioo (θ : ℝ) : al θ '' Ioo 0 θ = Ioo (al θ 0) (al θ θ) := by
  have e : al θ = fun x => x + (π / 2 - θ) := rfl
  rw [e, image_add_const_Ioo]

/-- `β((0, θ))` is the open interval `(β(0), β(θ))`. -/
theorem be_image_Ioo (θ : ℝ) : be '' Ioo 0 θ = Ioo (be 0) (be θ) := by
  have e : be = fun x => x + π / 2 := rfl
  rw [e, image_add_const_Ioo]

/-- **The kinematic equations (19.5) on the open interval** (Lemmas 7.1.1 and 7.1.4): for a cap
whose surface area measure is absolutely continuous on `α((0, θ)) ∪ β((0, θ))`, (19.5) holds in
integrated form on every `[a, b] ⊂ (0, θ)`. -/
theorem kin195Open : Kin195Open := by
  intro θ h1 h2 K hK hac
  have hs := sin_ne_zero_of_obtuse h1 h2
  have hc := one_add_cos_ne_zero_of_obtuse h1 h2
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hT : MeasurableSet (al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ) := by
    rw [al_image_Ioo, be_image_Ioo]; exact measurableSet_Ioo.union measurableSet_Ioo
  have hρF : ∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, a ≤ b → ∫ s in a..b, rhoAl θ K s =
      edgeMin K (al θ b) - edgeMin K (al θ a) + ∫ s in a..b, supportFn K (al θ s) := by
    intro a ha b hb hab
    refine integral_rhoAl_eq hKc hne hT hac hab fun z hz => Or.inl ?_
    rw [al_image_Ioo]
    simp only [al, mem_Ico, mem_Ioo] at hz ⊢
    constructor <;> linarith [ha.1, hb.2]
  have hρG : ∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, a ≤ b → ∫ s in a..b, rhoBe K s =
      edgeMax K (be b) - edgeMax K (be a) + ∫ s in a..b, supportFn K (be s) := by
    intro a ha b hb hab
    refine integral_rhoBe_eq hKc hne hT hac hab fun z hz => Or.inr ?_
    rw [be_image_Ioo]
    simp only [be, mem_Ioc, mem_Ioo] at hz ⊢
    constructor <;> linarith [ha.1, hb.2]
  have hF : ∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ,
      armF θ K b = armF θ K a + ∫ x in a..b, intF θ K x := by
    intro a ha b hb
    refine armF_eq_add_integral hKc hne hs hc ?_
    rcases le_total a b with hab | hab
    · exact hρF a ha b hb hab
    · exact rhoAl_identity_symm (hρF b hb a ha hab)
  have hG : ∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ,
      armG θ K b = armG θ K a + ∫ x in a..b, intG θ K x := by
    intro a ha b hb
    refine armG_eq_add_integral hKc hne hs hc ?_
    rcases le_total a b with hab | hab
    · exact hρG a ha b hb hab
    · exact rhoBe_identity_symm (hρG b hb a ha hab)
  have hmid : θ / 2 ∈ Ioo 0 θ := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  exact ⟨continuousOn_armF_of hKc hne hs hc (hF _ hmid),
    continuousOn_armG_of hKc hne hs hc (hG _ hmid),
    fun a _ b _ => intervalIntegrable_rhoAl θ hKc hne a b,
    fun a _ b _ => intervalIntegrable_rhoBe hKc hne a b, hF, hG⟩

end AngledSofa.Obtuse.PatternI.C2076
