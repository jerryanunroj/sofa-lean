import SofaProof.Obtuse.PatternII.Caps

/-!
# Lemma 17.2.1 (Height between the contacts)

For a pattern II cap `K` (Definition 17.1.2) at an interior time `0 < t < γ`, `γ = π − θ`, let
`A = y + f v₁` and `C = y − g v₂` be any contacts of `K` with its two walls, where
`y = yII K θ t` is the outer corner. Then `f, g ≥ 0` and
`f sin(γ − t) + g sin t = A₂ − C₂ ≤ 1`.

## Main results

* `AngledSofa.Obtuse.lem1721`: **Lemma 17.2.1**.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa
open scoped RealInnerProductSpace

/-- **Lemma 17.2.1 (Height between the contacts).** At each interior time `t ∈ (0, γ)`,
`γ = π − θ`, choose any contacts `A = y + f v₁` and `C = y − g v₂` of the cap `K` with its
walls. Then `f, g ≥ 0` and `f sin(γ − t) + g sin t = A₂ − C₂ ≤ 1`. -/
theorem lem1721 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) {K : Set ℝ²} (hK : IsCapII θ K)
    {t : ℝ} (ht : t ∈ Ioo 0 (π - θ)) {A C : ℝ²} {f g : ℝ} (hA : A ∈ K)
    (hAf : A = yII K θ t + f • v1 θ t) (hC : C ∈ K) (hCg : C = yII K θ t - g • v2 t) :
    0 ≤ f ∧ 0 ≤ g ∧ f * sin (π - θ - t) + g * sin t = A 1 - C 1 ∧ A 1 - C 1 ≤ 1 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have ht' : t ∈ Icc 0 (π - θ) := Ioo_subset_Icc_self ht
  -- every point of the cap satisfies the defining inequalities at time `t`
  have hdef : ∀ z ∈ K, ⟪z, e1 θ t⟫ ≤ dataA K θ t ∧ ⟪z, e2 t⟫ ≤ dataB K t := by
    intro z hz
    have hz' : z ∈ capII θ K := hK.eq_capII ▸ hz
    exact mem_iInter₂.1 hz'.2 t ht'
  -- `e₂ · A = b − s f ≤ b`
  have hA2 : ⟪A, e2 t⟫ = dataB K t - f * sin θ := by
    rw [hAf, inner_add_left, real_inner_smul_left, inner_yII_e2 hs.ne', inner_v1_e2]; ring
  -- `e₁ · C = a − s g ≤ a`
  have hC1 : ⟪C, e1 θ t⟫ = dataA K θ t - g * sin θ := by
    rw [hCg, inner_sub_left, real_inner_smul_left, inner_yII_e1 hs.ne', inner_v2_e1]
  have hf : 0 ≤ f := by
    have := (hdef A hA).2
    rw [hA2] at this
    by_contra h
    push Not at h
    nlinarith
  have hg : 0 ≤ g := by
    have := (hdef C hC).1
    rw [hC1] at this
    by_contra h
    push Not at h
    nlinarith
  have hAC : A 1 - C 1 = f * sin (θ + t) + g * sin t := by
    rw [hAf, hCg]
    simp [v1, v2, u]
  refine ⟨hf, hg, ?_, ?_⟩
  · rw [hAC, show π - θ - t = π - (θ + t) by ring, sin_pi_sub]
  · have h1 := hK.subset hA
    have h2 := hK.subset hC
    simp only [Hc, mem_ofPred_eq] at h1 h2
    linarith [h1.2, h2.1]

end AngledSofa.Obtuse
