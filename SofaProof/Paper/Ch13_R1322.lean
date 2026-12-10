import SofaProof.Paper.Ch16_L1661

/-!
# Remark 13.2.2: a pattern-I moving sofa has area at most `μ(θ)`

Remark 13.2.2 states: the endpoint heights put `S` in the first arm at `t = 0` and in the second
arm at `t = θ`, since `S ⊂ P`. Sliding the first hallway far enough to the right and the last far
enough to the left puts `S` beyond the corresponding inner corner. Reversing the initial slide
and appending the final one gives a motion in the sense of Definition 3.1.1 after returning to
the fixed hallway frame (Lemma 16.6.1(a)). Hence `|S| ≤ μ(θ)`.

The motion is `Ch16.lemma_16_6_1_a` (`SofaProof/Paper/Ch16_L1661.lean`): a translate `S + v` of
a pattern-I moving sofa (Definition 13.2.1) is a moving sofa in the sense of the specification,
with net rotation `θ`. Here we draw the conclusion of the remark (`remark1322`): for
`0 < θ < π`, every pattern-I moving sofa `S` has `|S| ≤ μ(θ)` (`sofaConstant θ`).
-/

noncomputable section

namespace AngledSofa.Paper.R1322

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse

/-- **Remark 13.2.2**: a pattern-I moving sofa (Definition 13.2.1) for `0 < θ < π` has area at
most `μ(θ)`. -/
theorem remark1322 {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) {S : Set ℝ²} (hne : S.Nonempty)
    (hc : IsCompact S) (hconn : IsConnected S) (hP : S ⊆ Hstrip) {y : ℝ → ℝ²}
    (hy : ContinuousOn y (Icc 0 θ)) (hy0 : y 0 1 = 1) (hyθ : y θ 1 = 1)
    (hfit : ∀ t ∈ Icc 0 θ, S ⊆ hallAt θ t (y t)) :
    volume S ≤ sofaConstant θ := by
  obtain ⟨⟨v, m, hm, -⟩, -⟩ := Ch16.lemma_16_6_1_a h₀ h₁ hne hc hconn hP hy hy0 hyθ hfit
  have hvol : volume ((· + v) '' S) = volume S := by
    rw [image_add_right, measure_preimage_add_right]
  rw [← hvol]
  exact le_iSup₂ (f := fun (s : Set ℝ²) (_ : ∃ m, IsMovingSofa θ s m) => volume s)
    ((· + v) '' S) ⟨m, hm⟩

end AngledSofa.Paper.R1322
