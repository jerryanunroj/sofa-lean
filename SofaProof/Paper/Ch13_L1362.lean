import SofaProof.Paper.Ch13_T1345

/-!
# Lemma 13.6.2 (The arm-length function `G` on phase I)

Let `θ₂ ≤ θ ≤ θ₃` and let `G` be the arm-length function of the three-phase sofa `G_θ`
(`ThreeSofa.GG θ t₁`, with `t₁` the matching root).  Then `G` is concave on `[0, t₁]` and `G ≥ 0`
there.

The proof is the paper's.  `G₁ > 0` holds by (T1) (Theorem 13.6.1(d), `ThreeSofa.theorem_13_6_1_d`).
On phase I, `G = (g_I - τ)/s` (`ThreeSofa.Hyp.GG_I`), and `g_I` is concave there
(`ThreeSofa.Hyp.gI_concave`, Lemma 13.4.1).  The endpoint values are nonnegative:
`G(0) = λ - 1/s² ≥ 0` up to `θ₃` (`ThreeSofa.G0_nonneg_of_le_θ₃`), and `G(t₁) = G₁ > 0`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set

/-- **Lemma 13.6.2**: for `θ₂ ≤ θ ≤ θ₃`, the function `G` of the three-phase sofa is concave on
`[0, t₁]` and nonnegative there. -/
theorem lemma_13_6_2 {θ t₁ : ℝ} (h2 : θ₂ ≤ θ) (h3 : θ ≤ Theta3.θ₃) (hs : ThreePhaseSpec θ t₁) :
    ConcaveOn ℝ (Icc 0 t₁) (GG θ t₁) ∧ ∀ t ∈ Icc 0 t₁, 0 ≤ GG θ t₁ t := by
  have hθ := mem_range_of_le_θ₃ h2 h3
  obtain ⟨hgt, hlt, -⟩ := mem_threePhaseRange_bounds hθ
  have H : Hyp θ t₁ := ⟨hgt, hlt, hs⟩
  have hT1 := (theorem_13_6_1_d θ t₁ h2 h3 hs).1
  have hG0 := G0_nonneg_of_le_θ₃ h2 h3 hs
  have hsin : 0 < sin θ := H.sin_pos
  have hc : ConcaveOn ℝ (Icc 0 t₁) (GG θ t₁) := by
    have := ((H.gI_concave hT1.1).add_const (-tan (θ / 2))).smul (inv_pos.2 hsin).le
    refine this.congr fun t ht => ?_
    simp only [smul_eq_mul, Pi.add_apply]
    rw [H.GG_I ht.2]
    ring
  refine ⟨hc, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with e | hpos
  · rw [← e]; exact hG0
  · exact (H.GG_I_pos_nn hT1.1 hG0 hpos ht.2).le

end AngledSofa.ThreeSofa
