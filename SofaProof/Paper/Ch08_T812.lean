import SofaProof.Paper.Ch08_T845
import SofaProof.Paper.Ch05_T525
import SofaProof.Acute.NicheArea
import SofaProof.Acute.Reduction

/-!
# Theorem 8.1.2 (Conditional upper bound), as printed

**Theorem 8.1.2.** Let `θ ∈ (0, π/2)`.
(a) For every θ-cap `K`, `Q(K) ≤ A₁(θ)`, with equality for an explicit cap `K_θ` (Section 8.4).
(b) Every θ-cap `K` satisfying (WI) has `A(K) ≤ Q(K)`.
Hence every monotone sofa rotating by θ whose cap satisfies (WI) has area `≤ A₁(θ)`.

## Main statements

* `thm812a_full`: part (a), the inequality `Acute.thm812a` together with the equality
  `Q(K_θ) = A₁(θ)` for the cap `K_θ = cap841K θ θ` of Proposition 8.4.1, which is a θ-cap;
* `thm812b_full`: part (b), `Acute.thm812b`;
* `thm812_hence`: the "Hence" sentence: a monotone sofa `T = I(S)` rotating by θ
  (Definition 5.2.2, `Acute.IsMonotoneSofaθ θ θ T`) whose cap `C(T)` satisfies (WI) has
  `|T| ≤ A₁(θ)` (and `|T| < ∞`);
* `thm812_hence_std`: the same for every sofa rotating by θ in standard position
  (Definition 5.2.1), through Theorem 5.5.5(b).

The chain is the printed one: `|T| ≤ A(C(T))` (Theorem 5.5.5(b)) `≤ Q(C(T))` (b) `≤ A₁(θ)` (a).
For a monotone sofa `T = I(S)`, `T` is itself in standard position (Theorem 5.2.5,
`thm525_isStdSofa_monoHull`) and `C(T) = C(S)` (Lemma 5.2.3, `IsStdSofa.capOf_monoHull`), so "its
cap" is unambiguous.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory
open AngledSofa.Acute

variable {θ : ℝ}

/-- **Theorem 8.1.2(a)** as printed: for `θ ∈ (0, π/2)`, every θ-cap has `Q(K) ≤ A₁(θ)`, with
equality for the explicit θ-cap `K_θ` of Proposition 8.4.1. -/
theorem thm812a_full (h0 : 0 < θ) (h1 : θ < π / 2) :
    (∀ K : Set ℝ², IsCapθ θ θ K → Qone θ θ K ≤ A₁ θ) ∧
      IsCapθ θ θ (cap841K θ θ) ∧ Qone θ θ (cap841K θ θ) = A₁ θ :=
  ⟨fun K hK => thm812a θ K h0 h1 hK, cap841_isCapθ h1 h0 le_rfl, t845_qone_cap_full h0 h1⟩

/-- **Theorem 8.1.2(b)**: for `θ ∈ (0, π/2)`, every θ-cap satisfying (WI) has `A(K) ≤ Q(K)`. -/
theorem thm812b_full (h0 : 0 < θ) (h1 : θ < π / 2) :
    ∀ K : Set ℝ², IsCapθ θ θ K → WIθ θ θ K → areaθ θ θ K ≤ Qone θ θ K :=
  fun K hK hWI => thm812b θ K h0 h1 hK hWI

/-- **Theorem 8.1.2**, "Hence", for every sofa rotating by θ in standard position: if its cap
`C(S)` satisfies (WI), then `|S| ≤ A₁(θ)`. -/
theorem thm812_hence_std (h0 : 0 < θ) (h1 : θ < π / 2) {S : Set ℝ²} (hS : IsStdSofa θ θ S)
    (hWI : WIθ θ θ (capOf θ θ S)) :
    volume S ≠ ⊤ ∧ (volume S).toReal ≤ A₁ θ := by
  have hs := setup_self h0 h1.le
  have hK := hS.isCapθ_capOf hs
  obtain ⟨-, -, hA⟩ := thm555b θ θ S hs hS
  exact ⟨hS.isCompact.measure_lt_top.ne,
    hA.trans ((thm812b θ _ h0 h1 hK hWI).trans (thm812a θ _ h0 h1 hK))⟩

/-- **Theorem 8.1.2**, "Hence" sentence as printed: for `θ ∈ (0, π/2)`, every monotone sofa `T`
rotating by θ (`T = I(S)` for a sofa `S` rotating by θ in standard position) whose cap `C(T)`
satisfies (WI) has area `|T| ≤ A₁(θ)`. -/
theorem thm812_hence (h0 : 0 < θ) (h1 : θ < π / 2) {T : Set ℝ²} (hT : IsMonotoneSofaθ θ θ T)
    (hWI : WIθ θ θ (capOf θ θ T)) :
    volume T ≠ ⊤ ∧ (volume T).toReal ≤ A₁ θ := by
  obtain ⟨S, hS, rfl⟩ := hT
  exact thm812_hence_std h0 h1 (thm525_isStdSofa_monoHull (setup_self h0 h1.le) hS) hWI

/-- For a monotone sofa `T = I(S)`, the cap of `T` is the cap of `S` (Lemma 5.2.3), so the
hypothesis of `thm812_hence` may equally be stated for `C(S)`. -/
theorem thm812_hence_capOf (h0 : 0 < θ) (h1 : θ < π / 2) {S : Set ℝ²} (hS : IsStdSofa θ θ S) :
    capOf θ θ (monoHull θ θ S) = capOf θ θ S :=
  hS.capOf_monoHull (setup_self h0 h1.le)

end AngledSofa.Paper
