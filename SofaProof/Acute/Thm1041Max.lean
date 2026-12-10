import SofaProof.Acute.Thm1041Value

/-!
# Theorem 10.4.1 (maximality): reduction to the Chapter 9 criterion and Section 10.6

The proof of maximality in Theorem 10.4.1 has two parts:

1. **The general criterion of Chapter 9.** Concavity (Theorem 9.6.4), the first variation
   (Proposition 9.6.5) and the balance of contact lengths (Corollary 9.6.6) give nonpositive
   first variation at a balanced triple, and Lemma 9.1.1 turns this into maximality. This is
   stated as `Ch9BalanceCriterion`.
2. **The five-phase data** ("Contact lengths" and "Balance" in the proof of Theorem 10.4.1,
   with (S1)–(S4) verified in Section 10.6): the five-phase cap lies in `K^i_θ`, and
   `(K, B_K, D_K)` satisfies the contact hypotheses of Corollary 9.6.6. These are stated as
   `FiveInjCap` and `FiveContactBalance`.

`N(K) ⊆ K` (the first sentence of (S3)) is proved in `Thm1041Value.lean`. With Theorem 9.4.7
(`Thm947`) it gives `(K, B_K, D_K) ∈ L_θ`, so `thm1041Max_of` derives `Thm1041Max` from
`Ch9BalanceCriterion`, `Thm947`, `FiveInjCap` and `FiveContactBalance`.

## The measures of Corollary 9.6.6

* `sigAl θ K`, `sigBe θ K`: `σ^α_K(A) = σ_K(α(A))`, `σ^β_K(A) = σ_K(β(A))` (Lemma 7.1.4), restricted to `(0, θ)`;
* `brSigB θ φ B`, `brSigD θ φ D`: `σ̆_B(A) = σ_B(α(A) + π)` on `(φ, θ)` and
  `σ̆_D(A) = σ_D(β(A) + π)` on `(0, χ)` (before Proposition 9.6.5);
* `coreDens θ φ g`: the measure `g⁺ 𝟙_I dt` with `I = [φ, θ − φ]`.

The signed identity `σ^α_K = G 𝟙_I dt + σ̆_B` of (9.5) is stated with the negative part of `G`
moved to the left, `σ^α_K + G⁻ 𝟙_I dt = G⁺ 𝟙_I dt + σ̆_B`, which is equivalent for these
locally finite measures and does not presuppose the sign of `G`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-- `σ^α_K(A) = σ_K(α(A))` on `(0, θ)`. -/
def sigAl (θ : ℝ) (K : Set ℝ²) : Measure ℝ :=
  ((sigmaK K).map (fun ψ => ψ - (π / 2 - θ))).restrict (Ioo 0 θ)

/-- `σ^β_K(A) = σ_K(β(A))` on `(0, θ)`. -/
def sigBe (θ : ℝ) (K : Set ℝ²) : Measure ℝ :=
  ((sigmaK K).map (fun ψ => ψ - π / 2)).restrict (Ioo 0 θ)

/-- `σ̆_B(A) = σ_B(α(A) + π)` on `(φ, θ)`, extended by zero. -/
def brSigB (θ φ : ℝ) (B : Set ℝ²) : Measure ℝ :=
  ((sigmaK B).map (fun ψ => ψ - π - (π / 2 - θ))).restrict (Ioo φ θ)

/-- `σ̆_D(A) = σ_D(β(A) + π)` on `(0, θ − φ)`, extended by zero. -/
def brSigD (θ φ : ℝ) (D : Set ℝ²) : Measure ℝ :=
  ((sigmaK D).map (fun ψ => ψ - π - π / 2)).restrict (Ioo 0 (θ - φ))

/-- `g⁺ 𝟙_I dt`, `I = [φ, θ − φ]`. -/
def coreDens (θ φ : ℝ) (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc φ (θ - φ))).withDensity (fun t => ENNReal.ofReal (g t))

/-- `F = (f − τ)/s` with `f = f⁺` (Corollary 9.6.6). -/
def capArmF (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := (armFp θ K t - tan (θ / 2)) / sin θ

/-- `G = (g − τ)/s` with `g = g⁺` (Corollary 9.6.6). -/
def capArmG (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := (armGp θ K t - tan (θ / 2)) / sin θ

/-- **The hypotheses of Corollary 9.6.6** (with those of Proposition 9.6.5) for a triple
`(K, B, D)`: the tails join the core, `X_B = q^R` and `Y_D = q^L`; `σ_K` has no atoms at
`α(0)`, `β(θ)`; the contact balance `σ^α_K = G 𝟙_I dt + σ̆_B`, `σ^β_K = F 𝟙_I dt + σ̆_D` on
`(0, θ)`; and `a + p = 1` `σ̆_B`-a.e., `b + r = 1` `σ̆_D`-a.e. -/
structure ContactBalance (θ φ : ℝ) (K B D : Set ℝ²) : Prop where
  joinB : vtxP B (al θ φ + π) = innerC θ K φ
  joinD : vtxM D (be (θ - φ) + π) = innerC θ K (θ - φ)
  noAtom_left : sigmaK K {al θ 0} = 0
  noAtom_right : sigmaK K {be θ} = 0
  balance_al : sigAl θ K + coreDens θ φ (fun t => -capArmG θ K t) =
    coreDens θ φ (capArmG θ K) + brSigB θ φ B
  balance_be : sigBe θ K + coreDens θ φ (fun t => -capArmF θ K t) =
    coreDens θ φ (capArmF θ K) + brSigD θ φ D
  contactB : ∀ᵐ t ∂(brSigB θ φ B), supportFn K (al θ t) + supportFn B (al θ t + π) = 1
  contactD : ∀ᵐ t ∂(brSigD θ φ D), supportFn K (be t) + supportFn D (be t + π) = 1

/-- **The optimality criterion of Chapter 9**: Theorem 9.6.4 (concavity of `Q_θ` on `L_θ`),
Proposition 9.6.5 (first variation) and Corollary 9.6.6 (balance of contact lengths) give
`D Q_θ ≤ 0` at a balanced triple in every feasible direction, and Lemma 9.1.1 turns this into
maximality of `Q_θ` on `L_θ`. -/
def Ch9BalanceCriterion : Prop :=
  ∀ θ φ (K B D : Set ℝ²), 0 < θ → θ ≤ π / 2 → 0 < φ → φ < θ / 2 →
    InTriples θ φ K B D → ContactBalance θ φ K B D →
      ∀ K' B' D' : Set ℝ², InTriples θ φ K' B' D' → Qθ θ φ K' B' D' ≤ Qθ θ φ K B D

/-- **(S1) and (S4) of Theorem 10.4.1** (Section 10.6 and Proposition A.4.3): the five-phase cap
is a cap satisfying the injectivity condition and the width condition, `K ∈ K^i_θ`. -/
def FiveInjCap : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
    IsInjCapθ θ φ (fiveCap θ φ ψ lam)

/-- **"Contact lengths" and "Balance"** in the proof of Theorem 10.4.1 (using (S2), (S3) and the
matching equation): `(K, B_K, D_K)` satisfies the hypotheses of Corollary 9.6.6. -/
def FiveContactBalance : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
    ContactBalance θ φ (fiveCap θ φ ψ lam) (Bcut θ φ (fiveCap θ φ ψ lam))
      (Dcut θ φ (fiveCap θ φ ψ lam))

/-- `(K, B_K, D_K) ∈ L_θ` for the five-phase cap, from Theorem 9.4.7 and `N(K) ⊆ K`. -/
theorem fiveCap_inTriples (h947 : Thm947) (hinj : FiveInjCap) {θ φ ψ lam : ℝ}
    (hθ : φStar < θ) (h1 : θ ≤ π / 2) (hs : FivePhaseSpec θ φ ψ lam) :
    InTriples θ φ (fiveCap θ φ ψ lam) (Bcut θ φ (fiveCap θ φ ψ lam))
      (Dcut θ φ (fiveCap θ φ ψ lam)) :=
  h947 θ φ _ (φStar_pos'.trans hθ) h1 hs.1 (by linarith [hs.2.1, hs.2.2.1])
    (hinj θ hθ h1 φ ψ lam hs) (fiveCap_niche_subset hθ h1 hs)

/-- **Theorem 10.4.1** (maximality), from the Chapter 9 criterion, Theorem 9.4.7 and the
five-phase data (S1)–(S4). -/
theorem thm1041Max_of (hcrit : Ch9BalanceCriterion) (h947 : Thm947) (hinj : FiveInjCap)
    (hbal : FiveContactBalance) : Thm1041Max := by
  intro θ hθ h1 φ ψ lam hs K B D hT
  exact hcrit θ φ _ _ _ (φStar_pos'.trans hθ) h1 hs.1 (by linarith [hs.2.1, hs.2.2.1])
    (fiveCap_inTriples h947 hinj hθ h1 hs) (hbal θ hθ h1 φ ψ lam hs) K B D hT

end AngledSofa.Acute
