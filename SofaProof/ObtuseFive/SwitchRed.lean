import SofaProof.ObtuseFive.Assembly

/-!
# `SwitchCrossing` from transversality at the switch (Section 16.4.3)

Section 16.4.3, "Regularity at the switch": the Gerver residual and the obtuse residual have the
same first variation on the interface, and "the implicit solutions have the same tangent and
cross the interface transversally". We state the transversality for the branch
`obtuseFivePhaseConstants` as `SwitchTransversal`: the interface gap `ψ(θ) - θ / 2` has a
positive derivative at each of its zeros. Given the uniqueness of the root (`FiveUnique`), this
implies `SwitchCrossing`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology

/-- **Transversality at the switch** (Section 16.4.3, "Regularity at the switch",
`d(L - M)/dk < 0`): along the branch, the interface gap `ψ(θ) - θ / 2` has a positive
derivative wherever it vanishes in `(π/2, θ₂)`. -/
def SwitchTransversal : Prop :=
  ∀ θ₀ ∈ Ioo (π / 2) θ₂, gap θ₀ = 0 → ∃ d > 0, HasDerivAt gap d θ₀

/-- **`SwitchCrossing` from `FiveUnique` and `SwitchTransversal`.** -/
theorem switchCrossing_of (hU : FiveUnique) (hT : SwitchTransversal) : SwitchCrossing := by
  intro θ₀ hθ₀ c₀ h₀ he
  have hθ₀I : θ₀ ∈ Ico (π / 2) θ₂ := Ioo_subset_Ico_self hθ₀
  have hc₀ := eq_constants hU hθ₀I h₀
  have hg₀ : gap θ₀ = 0 := by unfold gap; rw [← hc₀, he]; ring
  obtain ⟨d, hd, hD⟩ := hT θ₀ hθ₀ hg₀
  have hev : ∀ᶠ y in 𝓝[≠] θ₀, 0 < slope gap θ₀ y :=
    (hasDerivAt_iff_tendsto_slope.mp hD).eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun θ hθ c hc hθd _ => ?_⟩
  have hcθ := eq_constants hU (Ioo_subset_Ico_self hθ) hc
  have hgθ : gap θ = c.2.1 - θ / 2 := by unfold gap; rw [← hcθ]
  have hs : ∀ hne : θ ≠ θ₀, 0 < gap θ / (θ - θ₀) := by
    intro hne
    have := hball (by rw [Real.dist_eq]; exact hθd) hne
    rwa [slope_def_field, hg₀, sub_zero] at this
  constructor
  · intro hlt
    have h1 := hs hlt.ne
    have h2 : θ - θ₀ < 0 := by linarith
    have h3 : gap θ < 0 := by
      by_contra h
      push Not at h
      have : gap θ / (θ - θ₀) ≤ 0 := div_nonpos_of_nonneg_of_nonpos h h2.le
      linarith
    linarith
  · intro hlt
    have h1 := hs hlt.ne'
    have h2 : 0 < θ - θ₀ := by linarith
    have h3 : 0 < gap θ := (div_pos_iff_of_pos_right h2).mp h1
    linarith

end AngledSofa.ObtuseFive
