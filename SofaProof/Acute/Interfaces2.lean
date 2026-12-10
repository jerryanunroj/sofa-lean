import SofaProof.Acute.Interfaces
import SofaProof.FiveSofa.Frame

/-!
# Interfaces for Chapters 9 and 10 and Appendix A (the five-phase upper bound)

This file states, as named `Prop`s, the results of Chapters 9 and 10 and of Appendix A that the
five-phase half of Section 12.1 uses. `Interfaces.lean` leaves these to "track T6" (see its
header). Each statement was checked against the printed text (`paper/src/ch/ch07_qtheta.tex`,
`ch08_fivephase.tex`, `appA_fivephase.tex`).

Standing conventions of Chapter 9: `0 < ω = θ ≤ π/2`, a fixed cut `φ ∈ (0, θ/2)`, `χ = θ − φ`,
`τ = tan(θ/2)`, `P = {0 ≤ y ≤ 1}`. The paper normalizes `y(0) = (0, 1)`, while the spec frame of
`fivePhaseSofa` is translated by `(τ, 0)`. Every quantity below (caps, niches, `A`, the width
condition, `L_θ` and `Q_θ`) is invariant under horizontal translations. For `Q_θ` this holds
because the path in Definition 9.5.1, closed along the floor, is a closed curve.

## Definitions

* `WidthCond θ φ K`: the width condition (W) of Definition 9.4.1.
* `InjCond θ K`: the injectivity condition (I1), (I2) of Definition 9.4.1.
* `IsInjCapθ θ φ K`: `K ∈ K^i_θ` (Definition 9.4.1).
* `hpB`, `hpD`, `Bcut`, `Dcut`: the half-planes `H^b_K(t)`, `H^d_K(t)` of Section 9.4 and the
  bodies `B_K`, `D_K` of Definition 9.4.6.
* `InTriples θ φ K B D`: `(K, B, D) ∈ L_θ` (Definition 9.4.6).
* `segJ`, `arcJ`, `Qθ`: `J(p, q)` (Section 9.2), `J(u^{a,b}_B)` (Theorem 9.3.1) and
  `Q_θ(K, B, D)` (Definition 9.5.1).
* `fiveCap θ φ ψ lam`: the five-phase cap of Definitions 10.2.1 and 10.2.3 (spec frame), whose
  sofa `K ∖ N(K)` is `fivePhaseSofa θ φ ψ lam`.

## Statements

* `Thm947` (Theorem 9.4.7), `Thm954` (Theorem 9.5.4).
* `Prop1031a` (Proposition 10.3.1(a)), `PropA43` (the (W-bal) half of Proposition A.4.3).
* `Thm1041Max`, `Thm1041Value` (Theorem 10.4.1, with (S1)–(S4) verified in Section 10.6).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-! ## Definition 9.4.1: the class `K^i_θ` -/

/-- **The width condition (W)** of Definition 9.4.1: `a(φ) + b(θ − φ) > 2 + 2 cos χ`, with
`χ = θ − φ`. -/
def WidthCond (θ φ : ℝ) (K : Set ℝ²) : Prop :=
  2 + 2 * cos (θ - φ) < supportFn K (al θ φ) + supportFn K (be (θ - φ))

/-- **The injectivity condition** of Definition 9.4.1:
(I1) `σ_K` has no atoms in `[α(0), π/2) ∪ (π/2, β(θ)]`;
(I2) `f⁺(t) > τ` and `g⁺(t) > τ` for `t ∈ (0, θ)`. -/
structure InjCond (θ : ℝ) (K : Set ℝ²) : Prop where
  noAtoms : ∀ ψ ∈ Ico (al θ 0) (π / 2) ∪ Ioc (π / 2) (be θ), sigmaK K {ψ} = 0
  f_gt : ∀ t ∈ Ioo 0 θ, tan (θ / 2) < armFp θ K t
  g_gt : ∀ t ∈ Ioo 0 θ, tan (θ / 2) < armGp θ K t

/-- **Definition 9.4.1.** `K ∈ K^i_θ` (for the cut `φ`): a θ-cap satisfying the injectivity
condition and the width condition (W). -/
structure IsInjCapθ (θ φ : ℝ) (K : Set ℝ²) : Prop where
  isCap : IsCapθ θ θ K
  inj : InjCond θ K
  width : WidthCond θ φ K

/-! ## Definition 9.4.6: the bodies `B_K`, `D_K` and the triple class `L_θ` -/

/-- `H^b_K(t) = {p · u_{α(t)} ≥ a(t) − 1}` (Section 9.4). -/
def hpB (θ : ℝ) (K : Set ℝ²) (t : ℝ) : Set ℝ² :=
  {p | supportFn K (al θ t) - 1 ≤ ⟪p, u (al θ t)⟫}

/-- `H^d_K(t) = {p · u_{β(t)} ≥ b(t) − 1}` (Section 9.4). -/
def hpD (K : Set ℝ²) (t : ℝ) : Set ℝ² :=
  {p | supportFn K (be t) - 1 ≤ ⟪p, u (be t)⟫}

/-- **Definition 9.4.6.** `B_K = K ∩ ⋂_{t ∈ [φ, θ]} H^b_K(t)`. -/
def Bcut (θ φ : ℝ) (K : Set ℝ²) : Set ℝ² := K ∩ ⋂ t ∈ Icc φ θ, hpB θ K t

/-- **Definition 9.4.6.** `D_K = K ∩ ⋂_{t ∈ [0, θ − φ]} H^d_K(t)`. -/
def Dcut (θ φ : ℝ) (K : Set ℝ²) : Set ℝ² := K ∩ ⋂ t ∈ Icc 0 (θ - φ), hpD K t

/-- A convex body: a nonempty compact convex set, possibly with empty interior (Section 2.1). -/
structure IsConvexBody (B : Set ℝ²) : Prop where
  convex : Convex ℝ B
  isCompact : IsCompact B
  nonempty : B.Nonempty

/-- **Definition 9.4.6.** `(K, B, D) ∈ L_θ`: convex bodies with `K ∈ K^i_θ`, `B, D ⊆ K`,
`h_K(α(t)) + h_B(α(t) + π) ≤ 1` on `[φ, θ]` with equality at `t = φ, θ`, and
`h_K(β(t)) + h_D(β(t) + π) ≤ 1` on `[0, θ − φ]` with equality at `t = 0, θ − φ`. -/
structure InTriples (θ φ : ℝ) (K B D : Set ℝ²) : Prop where
  injCap : IsInjCapθ θ φ K
  body_B : IsConvexBody B
  body_D : IsConvexBody D
  B_sub : B ⊆ K
  D_sub : D ⊆ K
  wallB : ∀ t ∈ Icc φ θ, supportFn K (al θ t) + supportFn B (al θ t + π) ≤ 1
  wallB_left : supportFn K (al θ φ) + supportFn B (al θ φ + π) = 1
  wallB_right : supportFn K (al θ θ) + supportFn B (al θ θ + π) = 1
  wallD : ∀ t ∈ Icc 0 (θ - φ), supportFn K (be t) + supportFn D (be t + π) ≤ 1
  wallD_left : supportFn K (be 0) + supportFn D (be 0 + π) = 1
  wallD_right : supportFn K (be (θ - φ)) + supportFn D (be (θ - φ) + π) = 1

/-! ## Definition 9.5.1: the functional `Q_θ` -/

/-- `J(p, q) = ½ p × q`, the signed area of the oriented segment from `p` to `q`
(Section 9.2, Lemma 9.2.1(a)). -/
def segJ (p q : ℝ²) : ℝ := (1 / 2) * Acute.cross p q

/-- `J(u^{a,b}_B) = ½ ∫_{(a,b)} h_B dσ_B`, the signed area of the convex arc of `B` from
`v⁺_B(a)` to `v⁻_B(b)` (Theorem 9.3.1; `a < b < a + π`). -/
def arcJ (B : Set ℝ²) (a b : ℝ) : ℝ := (1 / 2) * ∫ ψ in Ioo a b, supportFn B ψ ∂(sigmaK B)

/-- **Definition 9.5.1.** With `I = [φ, θ − φ]`, `q^R = q_K(φ)`, `q^L = q_K(θ − φ)`,
`X_B = v⁺_B(α(φ) + π)`, `Y_D = v⁻_D(β(θ − φ) + π)`, the arcs `b_B = u_B^{α(φ)+π, 3π/2}` and
`d_D = u_D^{3π/2, β(θ−φ)+π}`:
`Q_θ(K, B, D) = |K| + J(d_D) + J(Y_D, q^L) − J(q_K|_I) + J(q^R, X_B) + J(b_B)`. -/
def Qθ (θ φ : ℝ) (K B D : Set ℝ²) : ℝ :=
  (volume K).toReal + arcJ D (3 * π / 2) (be (θ - φ) + π) +
    segJ (vtxM D (be (θ - φ) + π)) (innerC θ K (θ - φ)) -
    curveJ (innerC θ K) φ (θ - φ) +
    segJ (innerC θ K φ) (vtxP B (al θ φ + π)) +
    arcJ B (al θ φ + π) (3 * π / 2)

/-! ## Chapter 9: the upper bound `A ≤ Q_θ` -/

/-- **Theorem 9.4.7.** If `K ∈ K^i_θ` and `N(K) ⊆ K`, then `(K, B_K, D_K) ∈ L_θ`. -/
def Thm947 : Prop :=
  ∀ θ φ (K : Set ℝ²), 0 < θ → θ ≤ π / 2 → 0 < φ → φ < θ / 2 →
    IsInjCapθ θ φ K → nicheθ θ θ K ⊆ K → InTriples θ φ K (Bcut θ φ K) (Dcut θ φ K)

/-- **Theorem 9.5.4.** If `K ∈ K^i_θ` and `N(K) ⊆ K`, then `A(K) ≤ Q_θ(K, B_K, D_K)`. -/
def Thm954 : Prop :=
  ∀ θ φ (K : Set ℝ²), 0 < θ → θ ≤ π / 2 → 0 < φ → φ < θ / 2 →
    IsInjCapθ θ φ K → nicheθ θ θ K ⊆ K → areaθ θ θ K ≤ Qθ θ φ K (Bcut θ φ K) (Dcut θ φ K)

/-! ## Chapter 10 and Appendix A: the width condition and the five-phase maximizer -/

/-- **Proposition 10.3.1(a).** If a θ-cap `K` violates (W), then `|K| ≤ (2 + cos χ)/sin χ`. -/
def Prop1031a : Prop :=
  ∀ θ φ (K : Set ℝ²), 0 < θ → θ ≤ π / 2 → 0 < φ → φ < θ / 2 → IsCapθ θ θ K →
    ¬ WidthCond θ φ K → (volume K).toReal ≤ (2 + cos (θ - φ)) / sin (θ - φ)

/-- **Proposition A.4.3**, the (W-bal) half: at the solution of Theorem 10.5.1,
`H(θ) > (2 + cos χ)/sin χ`. By Proposition 10.5.2 every `FivePhaseSpec` tuple is that solution. -/
def PropA43 : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
    (2 + cos (θ - φ)) / sin (θ - φ) < hammersleyH θ

/-- The **five-phase cap** `K` with parameters `(φ, ψ)` (Definitions 10.2.1 and 10.2.3), in the
spec frame: the strip cut by every outer wall of the hallway moving along the five-phase arm.
Its sofa `K ∖ N(K)` is `fivePhaseSofa θ φ ψ lam` (`FiveSofa.Frame`). -/
def fiveCap (θ φ ψ lam : ℝ) : Set ℝ² := FiveSofa.cap θ (fivePhaseArm θ φ ψ lam)

/-- **Theorem 10.4.1** (maximality), with (S1)–(S4) verified in Section 10.6: at the solution
of the matching equation, `(K, B_K, D_K)` maximizes `Q_θ` on `L_θ`. -/
def Thm1041Max : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
    ∀ K B D : Set ℝ², InTriples θ φ K B D →
      Qθ θ φ K B D ≤ Qθ θ φ (fiveCap θ φ ψ lam) (Bcut θ φ (fiveCap θ φ ψ lam))
        (Dcut θ φ (fiveCap θ φ ψ lam))

/-- **Theorem 10.4.1** (value), with (S1)–(S4) verified in Section 10.6:
`Q_θ(K, B_K, D_K) = |G_θ|`. -/
def Thm1041Value : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
    Qθ θ φ (fiveCap θ φ ψ lam) (Bcut θ φ (fiveCap θ φ ψ lam)) (Dcut θ φ (fiveCap θ φ ψ lam)) =
      (volume (fivePhaseSofa θ φ ψ lam)).toReal

end AngledSofa.Acute
