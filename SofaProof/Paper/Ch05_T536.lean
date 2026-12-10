import SofaProof.Acute.Monotone

/-!
# Theorem 5.3.6 (structure), as printed

**Theorem 5.3.6.** For `S` as in Definition 5.2.1 with cap `K = C(S)`, `I(S) = K \ N(K)`. If
`S` is itself a monotone sofa, then `S = K \ N(K)` and `I(S) = S`.

The first sentence is `IsStdSofa.monoHull_eq` (`thm536`). For the second, a monotone sofa is
`S = I(S')` for some `S'` as in Definition 5.2.1 (`IsMonotoneSofaθ`, Definition 5.2.2); then
`I(S) = I(I(S')) = I(S') = S` by `IsStdSofa.monoHull_monoHull`, and the first sentence gives
`S = K \ N(K)`. Range: `Setup θ ω` (`0 < ω ≤ θ ≤ π/2`).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa

/-- **Theorem 5.3.6** (structure), as printed: for `S` as in Definition 5.2.1 with cap
`K = C(S)`, `I(S) = K \ N(K)`; if moreover `S` is a monotone sofa (Definition 5.2.2), then
`S = K \ N(K)` and `I(S) = S`. -/
theorem thm536_full {θ ω : ℝ} {S : Set ℝ²} (hs : Setup θ ω) (h : IsStdSofa θ ω S) :
    monoHull θ ω S = capOf θ ω S \ nicheθ θ ω (capOf θ ω S) ∧
    (IsMonotoneSofaθ θ ω S →
      S = capOf θ ω S \ nicheθ θ ω (capOf θ ω S) ∧ monoHull θ ω S = S) := by
  have hI := h.monoHull_eq hs
  refine ⟨hI, ?_⟩
  rintro ⟨S', hS', rfl⟩
  have hII : monoHull θ ω (monoHull θ ω S') = monoHull θ ω S' := hS'.monoHull_monoHull hs
  exact ⟨hII.symm.trans hI, hII⟩

end AngledSofa.Acute
