import SofaProof.Obtuse.PartialII.Extend

/-!
# Lemma 3.3.2 (Extending at both ends), as printed

**Lemma 3.3.2 (Extending at both ends).** Let a nonempty compact set fit a translate of a
rotating hallway at every time in `[0, l]`, where `0 < l < L`. Let `w₀(t)`, `w₁(t)` be its widths
in the two rotating wall normals, and assume they can be numbered so that `w₀(0), w₁(l) ≤ 1`.
There are `d₀, d₁ ≥ 0` with `l′ = l + d₀ + d₁ ≤ L` such that `w₀ ≤ 1` on `[−d₀, 0]`,
`w₁ ≤ 1` on `[l, l + d₁]`. The set fits a translate at every time of the extended interval.
Either `l′ = L` or both widths at the new ends equal one.

## Conventions

* The hallway turned by `t` with outer corner `y` is `hallAt θ t y`; its two rotating wall
  normals are `u_α(t)` and `u_β(t)`, and the widths are `width S (α(t))`, `width S (β(t))`.
* "Numbered so that": the pair of normal-angle functions `(n₀, n₁)` is `(α, β)` or `(β, α)`,
  and `w_i(t) = width S (n_i t)`.
* The time interval is `[a, a + l]` for any `a`; the printed case is `a = 0` (`lem332_full`
  with `a = 0`). The printed hypotheses `0 < l < L` are relaxed to `l ≤ L`. The hallway
  angle only needs `sin θ ≠ 0`.

The proof is the printed one: `Obtuse.lem332_widths` maximizes the two extensions, and the
strip lemma (`Obtuse.subset_hallAt_of_width_be`, `subset_hallAt_of_width_al`, Lemma 3.3.1)
gives the hallway positions on the two new pieces.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

/-- Lemma 3.3.1 for a numbered wall normal: width at most one in the direction `u (n t)`, with
`n = α` or `n = β`, fits the hallway at time `t`. -/
theorem exists_subset_hallAt_of_width_normal {θ : ℝ} (hθ : sin θ ≠ 0) {S : Set ℝ²}
    (hS : IsCompact S) (hne : S.Nonempty) {n : ℝ → ℝ} (hn : n = al θ ∨ n = be) {t : ℝ}
    (hw : width S (n t) ≤ 1) : ∃ y, S ⊆ hallAt θ t y := by
  rcases hn with rfl | rfl
  · exact ⟨_, subset_hallAt_of_width_al hθ hS hne hw⟩
  · exact ⟨_, subset_hallAt_of_width_be hθ hS hne hw⟩

/-- **Lemma 3.3.2 (Extending at both ends)**, as printed, on the time interval `[a, a + l]`
(the printed one is `a = 0`). Let `S` be nonempty and compact with `S` in some translate
`hallAt θ t y` of the hallway for every `t ∈ [a, a + l]`, `l ≤ L`. Number the two rotating
wall normals as `(n₀, n₁) = (α, β)` or `(β, α)`, with widths `w_i(t) = w_{n_i(t)}(S)`, so that
`w₀(a) ≤ 1` and `w₁(a + l) ≤ 1`. Then there are `d₀, d₁ ≥ 0` with `l + d₀ + d₁ ≤ L`, `w₀ ≤ 1` on
`[a − d₀, a]`, `w₁ ≤ 1` on `[a + l, a + l + d₁]`, `S` fits a translate of the hallway at every
time of `[a − d₀, a + l + d₁]`, and either `l + d₀ + d₁ = L` or `w₀(a − d₀) = w₁(a + l + d₁) = 1`. -/
theorem lem332_full {θ : ℝ} (hθ : sin θ ≠ 0) {S : Set ℝ²} (hS : IsCompact S)
    (hne : S.Nonempty) {a l L : ℝ} (hlL : l ≤ L)
    (hfit : ∀ t ∈ Icc a (a + l), ∃ y, S ⊆ hallAt θ t y) {n₀ n₁ : ℝ → ℝ}
    (hn : (n₀ = al θ ∧ n₁ = be) ∨ (n₀ = be ∧ n₁ = al θ))
    (hw₀ : width S (n₀ a) ≤ 1) (hw₁ : width S (n₁ (a + l)) ≤ 1) :
    ∃ d₀ d₁ : ℝ, 0 ≤ d₀ ∧ 0 ≤ d₁ ∧ l + d₀ + d₁ ≤ L ∧
      (∀ t ∈ Icc (a - d₀) a, width S (n₀ t) ≤ 1) ∧
      (∀ t ∈ Icc (a + l) (a + l + d₁), width S (n₁ t) ≤ 1) ∧
      (∀ t ∈ Icc (a - d₀) (a + l + d₁), ∃ y, S ⊆ hallAt θ t y) ∧
      (l + d₀ + d₁ = L ∨ (width S (n₀ (a - d₀)) = 1 ∧ width S (n₁ (a + l + d₁)) = 1)) := by
  have hn₀ : n₀ = al θ ∨ n₀ = be := by rcases hn with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hn₁ : n₁ = al θ ∨ n₁ = be := by rcases hn with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hc : ∀ n : ℝ → ℝ, (n = al θ ∨ n = be) → Continuous fun t => width S (n t) := by
    intro n hn'
    have : Continuous n := by
      rcases hn' with rfl | rfl
      · exact continuous_id.add continuous_const
      · exact continuous_id.add continuous_const
    exact (continuous_width hS hne).comp this
  obtain ⟨e₁, e₀, he₁, he₀, hlen, hext₁, hext₀, hend⟩ :=
    lem332_widths (w₀ := fun t => width S (n₁ t)) (w₁ := fun t => width S (n₀ t))
      (hc n₁ hn₁) (hc n₀ hn₀) (a := a) (b := a + l) (L := L) (by linarith) hw₁ hw₀
  refine ⟨e₀, e₁, he₀, he₁, by linarith, hext₀, hext₁, fun t ht => ?_, ?_⟩
  · rcases lt_or_ge t a with h1 | h1
    · exact exists_subset_hallAt_of_width_normal hθ hS hne hn₀ (hext₀ t ⟨ht.1, h1.le⟩)
    rcases le_or_gt t (a + l) with h2 | h2
    · exact hfit t ⟨h1, h2⟩
    · exact exists_subset_hallAt_of_width_normal hθ hS hne hn₁ (hext₁ t ⟨h2.le, ht.2⟩)
  · rcases hend with h | ⟨h1, h0⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨h0, h1⟩

end AngledSofa.Obtuse
