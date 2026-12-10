import SofaProof.Paper.Ch09Lem913

/-!
# Lemma 9.4.2: the injective caps form a convex domain

**Lemma 9.4.2.** `K^i_θ` is a convex domain.

Here `0 < θ ≤ π/2`, the cut `φ` is fixed, and `K^i_θ` is the set of θ-caps satisfying the
injectivity condition (I1), (I2) of Definition 9.4.1 and the width condition (W)
(`Acute.IsInjCapθ θ φ K`). A convex domain is a family closed under Minkowski combinations
`(1 − λ)K + λL`, `λ ∈ [0, 1]` (`Sofa.mix`, Section 9.1). No restriction on `φ` is needed.

## Proof (as printed)

By Lemmas 9.1.2 and 9.1.3, taking Minkowski combinations preserves the cap conditions
(`Acute.isCapθ_mix`) and the absence of atoms in (I1) (`Sofa.sigmaK_mix`). The strict affine
inequalities in (I2) (`Acute.Conc96.armFp_mix`, `armGp_mix`) and (W) (`Sofa.supportFn_mix`) are
preserved as well.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory AngledSofa.Acute

/-- A convex combination of two numbers above `c` is above `c`. -/
theorem lemma942_comb {a b c l : ℝ} (ha : c < a) (hb : c < b) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    c < (1 - l) * a + l * b := by
  rcases hl0.eq_or_lt with h | h
  · subst h; linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 ha.le), mul_pos h (sub_pos.2 hb)]

/-- **Lemma 9.4.2.** `K^i_θ` is a convex domain: Minkowski combinations of members of `K^i_θ`
are members of `K^i_θ`. -/
theorem lemma942 {θ φ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) {K L : Set ℝ²}
    (hK : IsInjCapθ θ φ K) (hL : IsInjCapθ θ φ L) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    IsInjCapθ θ φ (mix l K L) := by
  have hKc := hK.isCap.isCompact
  have hLc := hL.isCap.isCompact
  have hKn := hK.isCap.nonempty
  have hLn := hL.isCap.nonempty
  refine ⟨isCapθ_mix hθ0 hθ1 hK.isCap hL.isCap hl0 hl1, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- (I1): no atoms
    intro ψ hψ
    rw [sigmaK_mix hKc hKn hLc hLn hl0 hl1, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, hK.inj.noAtoms ψ hψ, hL.inj.noAtoms ψ hψ]
    simp
  · -- (I2) for `f⁺`
    intro t ht
    rw [Conc96.armFp_mix hKc hKn hLc hLn hl0 hl1]
    exact lemma942_comb (hK.inj.f_gt t ht) (hL.inj.f_gt t ht) hl0 hl1
  · -- (I2) for `g⁺`
    intro t ht
    rw [Conc96.armGp_mix hKc hKn hLc hLn hl0 hl1]
    exact lemma942_comb (hK.inj.g_gt t ht) (hL.inj.g_gt t ht) hl0 hl1
  · -- (W)
    have hWK := hK.width
    have hWL := hL.width
    unfold WidthCond at hWK hWL ⊢
    rw [supportFn_mix hKc hKn hLc hLn hl0 hl1, supportFn_mix hKc hKn hLc hLn hl0 hl1]
    have := lemma942_comb hWK hWL hl0 hl1
    linarith

/-- **Lemma 9.4.2**, as a convexity statement in the sense of Section 9.1: the family
`K^i_θ` is closed under every Minkowski combination `(1 − λ)K + λL`, `λ ∈ [0, 1]`. -/
theorem lemma942_domain {θ φ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    ∀ K ∈ {K : Set ℝ² | IsInjCapθ θ φ K}, ∀ L ∈ {K : Set ℝ² | IsInjCapθ θ φ K},
      ∀ l ∈ Icc (0 : ℝ) 1, mix l K L ∈ {K : Set ℝ² | IsInjCapθ θ φ K} :=
  fun _ hK _ hL l hl => lemma942 hθ0 hθ1 hK hL hl.1 hl.2

end AngledSofa.Paper
