import SofaProof.Obtuse.PatternI.S2088Defs

/-!
# Tightness of a maximizing cap with a generating set (Section 20.6.2)

The first paragraph of Section 20.6.2: if `S ⊆ K ∖ N(K)` is compact and nonempty and
`h_S = h_K` on `J`, then every supporting line of `K` with normal in `J` meets `S`, hence meets
`K ∖ N(K)`. So `K` is tight (Definition 4.1.2). This is the tightness part of
Corollary 20.7.6(a).

## Main statements

* `C2076.isTight_of_generating`: tightness from a generating set.
* `C2076.tight2062`: `UnsepMax θ K S → IsTight θ K`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa AngledSofa.Obtuse
open scoped RealInnerProductSpace

/-- **Tightness from a generating set** (Section 20.6.2). -/
theorem isTight_of_generating {θ : ℝ} {K S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty)
    (hsub : S ⊆ K \ nicheI θ K) (hsupp : ∀ ψ ∈ Jθ θ, supportFn S ψ = supportFn K ψ) :
    IsTight θ K := by
  intro ψ hψ
  obtain ⟨p, hp, hpe⟩ := exists_supportFn_eq hS hne ψ
  exact ⟨p, hsub hp, by rw [hpe, hsupp ψ hψ]⟩

/-- **Tightness** (Section 20.6.2; part of Corollary 20.7.6(a)). -/
theorem tight2062 {θ : ℝ} {K S : Set ℝ²} (h : UnsepMax θ K S) : IsTight θ K :=
  isTight_of_generating h.compact h.nonempty h.sub h.supp

end AngledSofa.Obtuse.PatternI.C2076
