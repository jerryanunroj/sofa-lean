import SofaProof.Acute.MaxCap
import SofaProof.Acute.Reduction

/-!
# Theorem 6.6.3 (Balanced maximum caps): the closing sentence

**Theorem 6.6.3** (Balanced maximum caps). For every `0 < ω ≤ θ ≤ π/2`:
(a) balanced maximum ω-caps exist, and the mirror image of one is one;
(b) every balanced maximum ω-cap `K` satisfies `N(K) ⊆ K`;
(c) every balanced maximum ω-cap maximizes `A` over all ω-caps, and `A_{Θ_{n_i}}(K_i) → A(K)`.
Hence (Theorem 5.5.5) `K ∖ N(K)` is a monotone sofa of maximum area among sofas rotating by `ω`.

Parts (a), (b), (c) are `Acute.thm663a`, `thm663aMirror`, `thm663b`, `thm663c`, `thm663cLim`
(`Acute/MaxCap.lean`), over the printed range `0 < ω ≤ θ ≤ π/2` (`Acute.Setup θ ω`). This file
adds the closing sentence (`thm663_monotoneSofa`) and the combined statement (`thm663`).

"Sofas rotating by `ω`" are the sofas rotating by `ω` in standard position
(`Acute.IsStdSofa θ ω`, Definition 5.2.1), the class of Theorem 5.5.5. A monotone sofa is a set
of the form `I(S)` (`Acute.IsMonotoneSofaθ`, Definition 5.2.2).

## Proof (as printed)

By (b) and Theorem 5.5.5(a), `T = K ∖ N(K)` is a sofa rotating by `ω` in standard position with
`I(T) = T` and `|T| = A(K)`. For any sofa `S` rotating by `ω` in standard position, Theorem
5.5.5(b) gives `|S| ≤ A(C(S))`, and `C(S)` is an ω-cap (Theorem 5.3.4), so `A(C(S)) ≤ A(K)` by
(c).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

variable {θ ω : ℝ} {K : Set ℝ²}

/-! `IsBalancedMaxCapθ θ ω K` (`Acute/PolyCap.lean`) includes `IsCapθ θ ω K`: a balanced maximum
cap is a cap by definition. -/

/-- **Theorem 6.6.3**, closing sentence: for a balanced maximum ω-cap `K`, `K ∖ N(K)` is a
monotone sofa rotating by `ω` in standard position, of area `A(K)`, and of maximum area among
the sofas rotating by `ω` in standard position. -/
theorem thm663_monotoneSofa (hs : Setup θ ω) (hK : IsBalancedMaxCapθ θ ω K) :
    IsStdSofa θ ω (K \ nicheθ θ ω K) ∧ IsMonotoneSofaθ θ ω (K \ nicheθ θ ω K) ∧
      (volume (K \ nicheθ θ ω K)).toReal = areaθ θ ω K ∧
      ∀ S, IsStdSofa θ ω S → (volume S).toReal ≤ (volume (K \ nicheθ θ ω K)).toReal := by
  have hN := thm663b θ ω K hs hK
  obtain ⟨hstd, -, hmono, harea⟩ := thm555a θ ω K hs hK.1 hN
  refine ⟨hstd, ⟨_, hstd, hmono.symm⟩, harea, fun S hS => ?_⟩
  obtain ⟨-, -, hle⟩ := thm555b θ ω S hs hS
  rw [harea]
  exact hle.trans (thm663c θ ω K _ hs hK (hS.isCapθ_capOf hs))

/-- **Theorem 6.6.3**, all parts, for `0 < ω ≤ θ ≤ π/2`. -/
theorem thm663 (hs : Setup θ ω) :
    (∃ K, IsBalancedMaxCapθ θ ω K) ∧
    (∀ K, IsBalancedMaxCapθ θ ω K → IsBalancedMaxCapθ θ ω (mirrorθ θ ω '' K)) ∧
    (∀ K, IsBalancedMaxCapθ θ ω K → nicheθ θ ω K ⊆ K) ∧
    (∀ K K', IsBalancedMaxCapθ θ ω K → IsCapθ θ ω K' → areaθ θ ω K' ≤ areaθ θ ω K) ∧
    (∀ K (n : ℕ → ℕ) (Ks : ℕ → Set ℝ²), IsCapθ θ ω K →
      StrictMono n → (∀ i, 1 < n i ∧ ∃ k : ℕ, n i = 2 ^ k) →
      (∀ i, IsMaxPolyCapθ θ ω (uniformAngles ω (n i)) (Ks i)) →
      Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) →
      Tendsto (fun i => polyAreaθ θ ω (uniformAngles ω (n i)) (Ks i)) atTop
        (𝓝 (areaθ θ ω K))) ∧
    (∀ K, IsBalancedMaxCapθ θ ω K →
      IsMonotoneSofaθ θ ω (K \ nicheθ θ ω K) ∧
      ∀ S, IsStdSofa θ ω S → (volume S).toReal ≤ (volume (K \ nicheθ θ ω K)).toReal) :=
  ⟨thm663a θ ω hs, fun K hK => thm663aMirror θ ω K hs hK, fun K hK => thm663b θ ω K hs hK,
    fun K K' hK hK' => thm663c θ ω K K' hs hK hK',
    fun K n Ks hK hn hn2 hmax hlim => thm663cLim θ ω K n Ks hs hK hn hn2 hmax hlim,
    fun _ hK => ⟨(thm663_monotoneSofa hs hK).2.1, (thm663_monotoneSofa hs hK).2.2.2⟩⟩

end AngledSofa.Paper
