import SofaProof.Acute.PolyCap

/-!
# Definition 6.2.1 (polygon caps) in its printed form

**Definition 6.2.1.** A *polygon cap* with angle set `Θ` is an ω-cap of the form
`K = P ∩ ⋂_{φ ∈ Θ⋄} H_K(φ)`; their set is `K_Θ`.

The repository encodes `K_Θ` in Baek's form (sofa-formal's `IsPolyCap`):
`AngledSofa.Acute.IsPolyCapθ θ ω Θ K` says that `K` is an ω-cap (`IsCapθ`) and
`K = ⋂_{φ ∈ Θ⋄ ∪ {α(ω) + π, 3π/2}} H_K(φ)` (`polyCapAnglesθ`). Here we prove that this is the
printed definition: for an ω-cap the two extra half-planes, together with the two fixed normals
`Φ = {α(ω), π/2} ⊆ Θ⋄`, cut out exactly `P = {0 ≤ p₂ ≤ 1} ∩ {0 ≤ p · n_ε ≤ 1}`, because
`h_K(π/2) = h_K(α(ω)) = 1` and `h_K(3π/2) = h_K(α(ω) + π) = 0`.

The paper does not prove this; it is a rewriting of the encoding, and no hypothesis on `θ`, `ω`
or `Θ` is needed. (The angle-set condition on `Θ` is a separate hypothesis in the repository,
`Sofa.IsAngleSet`, and is not part of the definition of `K_Θ`.)

## Main statements

* `AngledSofa.Paper.iInter_polyCapAnglesθ_eq`: for an ω-cap,
  `⋂_{Θ⋄ ∪ {α(ω)+π, 3π/2}} H_K = P ∩ ⋂_{Θ⋄} H_K`.
* `AngledSofa.Paper.isPolyCapθ_iff_printed`: **Definition 6.2.1** as printed.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {Θ : Finset ℝ} {K : Set ℝ²}

/-- For an ω-cap `K`, the half-planes with normals in `Θ⋄ ∪ {α(ω) + π, 3π/2}` cut out
`P ∩ ⋂_{φ ∈ Θ⋄} H_K(φ)`. -/
theorem iInter_polyCapAnglesθ_eq (hK : IsCapθ θ ω K) :
    (⋂ φ ∈ polyCapAnglesθ θ ω Θ, hpLe φ (supportFn K φ)) =
      Pθ θ ω ∩ ⋂ φ ∈ diamondθ θ ω Θ, hpLe φ (supportFn K φ) := by
  have hend : al θ ω ∈ diamondθ θ ω Θ := Or.inr (Or.inl rfl)
  have htop : π / 2 ∈ diamondθ θ ω Θ := Or.inr (Or.inr rfl)
  ext z
  simp only [mem_iInter₂, mem_inter_iff, hpLe, mem_ofPred_eq, polyCapAnglesθ, mem_union,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hz
    have h1 := hz _ (Or.inl hend)
    have h2 := hz _ (Or.inl htop)
    have h3 := hz _ (Or.inr (Or.inl rfl))
    have h4 := hz _ (Or.inr (Or.inr rfl))
    rw [hK.supp_end] at h1
    rw [hK.supp_top, inner_u_pi_div_two] at h2
    rw [hK.supp_end_pi, AngledSofa.Acute.inner_u_add_pi] at h3
    rw [hK.supp_floor, AngledSofa.Acute.inner_u_three_pi_div_two] at h4
    exact ⟨⟨⟨by linarith, h2⟩, by linarith, h1⟩, fun φ hφ => hz φ (Or.inl hφ)⟩
  · rintro ⟨⟨⟨hz1, hz2⟩, hz3, hz4⟩, hz⟩ φ (hφ | rfl | rfl)
    · exact hz φ hφ
    · rw [hK.supp_end_pi, AngledSofa.Acute.inner_u_add_pi]; linarith
    · rw [hK.supp_floor, AngledSofa.Acute.inner_u_three_pi_div_two]; linarith

/-- **Definition 6.2.1** as printed. `K ∈ K_Θ` (the repository's `IsPolyCapθ θ ω Θ K`) if and
only if `K` is an ω-cap of the form `K = P ∩ ⋂_{φ ∈ Θ⋄} H_K(φ)`. -/
theorem isPolyCapθ_iff_printed :
    IsPolyCapθ θ ω Θ K ↔
      IsCapθ θ ω K ∧ K = Pθ θ ω ∩ ⋂ φ ∈ diamondθ θ ω Θ, hpLe φ (supportFn K φ) := by
  constructor
  · rintro ⟨hK, heq⟩
    exact ⟨hK, heq.trans (iInter_polyCapAnglesθ_eq hK)⟩
  · rintro ⟨hK, heq⟩
    exact ⟨hK, heq.trans (iInter_polyCapAnglesθ_eq hK).symm⟩

end AngledSofa.Paper
