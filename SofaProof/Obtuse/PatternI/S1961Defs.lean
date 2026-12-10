import SofaProof.Obtuse.PatternI.W2092Struct
import SofaProof.Acute.Interfaces2

/-!
# Chapter 19: regular caps, triples and structured maximizers

The definitions of Sections 19.1, 19.2 and 19.5 used by Theorems 19.6.1 and 19.6.2, and the
named steps of their proofs.

## Main definitions

* `IsRegularCapI θ K` (Section 19.1): `K` is a grounded cap and `σ_K` is absolutely continuous
  on `J ∖ {π/2}`.
* `rhoAl θ K t = ρ_α(t)` and `rhoBe θ K t = ρ_β(t)`: the densities of `σ_K` at `α(t)` and
  `β(t)`, with respect to Lebesgue measure.
* `armF θ K t = F(t)` and `armG θ K t = G(t)`: the arm-length functions (19.4),
  `sF = q · v_α − a'` and `sG = b' − q · v_β`. Here `a' = e⁻_K ∘ α` (the left derivative, which is
  the derivative on `[0, θ]` for a regular cap) and `b' = e⁺_K ∘ β` (the right derivative).
* `cornerH θ K t = q₂(t)`: the height of the inner corner `q = q_K(t)`.
* `lawAbs = Λ`, `lawPlus = Λ⁺` (Theorem 20.4.2, Definition 19.5.1).
* `IsStructuredMax θ K`: **Definition 19.5.1**, conditions (K1)–(K6).
* `InTriplesI θ φ χ K B D`: the triples `L_θ(φ, χ)` of **Definition 19.2.1**.
* `QθI θ φ χ K B D`: the triple functional `Q_θ` of Definition 19.2.1.
* `Qpen θ φ χ m K B D`: the penalized functional `Q^pen_m` of Section 19.3.
* `Gval θ = G(θ) = |G_θ|`.

## Named steps

* `Thm1961`: **Theorem 19.6.1** (the pattern-I bound).
* `Thm1962`: **Theorem 19.6.2** (equality for a structured maximizer).
* `Prop1959 θ φ`: **Proposition 19.5.9** with **Theorem 19.4.8**, at the reference cuts.
* `Cor1935 θ φ`: **Corollary 19.3.5**.
* `Cor963Ref θ φ`: the rigidity step in the proof of Theorem 19.6.2 (Lemma 19.3.4,
  Corollary 19.3.1 and Corollary 9.6.3 at the reference triple).
* `RefCut θ φ`: `φ` is the reference cut `φ_G` of Proposition 19.3.2, in the sense that the three
  steps above hold at `φ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-! ## Section 19.1: regular caps and the arms -/

/-- A **regular cap** (Section 19.1): a grounded cap whose surface area measure `σ_K` is
absolutely continuous on `J ∖ {π/2}`. -/
structure IsRegularCapI (θ : ℝ) (K : Set ℝ²) : Prop where
  isCap : IsCapI θ K
  grounded : IsGrounded K
  ac : (sigmaK K).restrict (Jθ θ \ {π / 2}) ≪ volume

/-- `ρ_α(t)`: the density of `σ_K` with respect to Lebesgue measure at the normal `α(t)`. -/
def rhoAl (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := ((sigmaK K).rnDeriv volume (al θ t)).toReal

/-- `ρ_β(t)`: the density of `σ_K` with respect to Lebesgue measure at the normal `β(t)`. -/
def rhoBe (K : Set ℝ²) (t : ℝ) : ℝ := ((sigmaK K).rnDeriv volume (be t)).toReal

/-- The arm-length function `F` of (19.4): `sF = q · v_α − a'`, with `a' = e⁻_K ∘ α`. -/
def armF (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ :=
  (⟪innerC θ K t, v (al θ t)⟫ - edgeMin K (al θ t)) / sin θ

/-- The arm-length function `G` of (19.4): `sG = b' − q · v_β`, with `b' = e⁺_K ∘ β`. -/
def armG (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ :=
  (edgeMax K (be t) - ⟪innerC θ K t, v (be t)⟫) / sin θ

/-- The height `q₂(t)` of the inner corner `q = q_K(t)`. -/
def cornerH (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := innerC θ K t 1

/-- `Λ(x) = max{|x|, (1 + |x|)/2}`. -/
def lawAbs (x : ℝ) : ℝ := max |x| ((1 + |x|) / 2)

/-- `Λ⁺(x) = max{x⁺, (1 + x⁺)/2}`. -/
def lawPlus (x : ℝ) : ℝ := max (max x 0) ((1 + max x 0) / 2)

/-! ## Definition 19.5.1 -/

/-- **Definition 19.5.1** (structured maximizer). For `π/2 < θ ≤ θc`, a cap `K` with:

* (K1) `K` is tight and regular, and `A(K) = µ*_I(θ)`;
* (K2) the refined law holds a.e. on `[0, θ]`: `ρ_α ≤ G⁻` where `F < 0`, `ρ_α ≤ Λ⁺(G)` where
  `F > 0`, and `G ≤ −1/3` where `F = 0`; and the mirror statements for `ρ_β`;
* (K3) (P0): there is no `t` with `F(t) < 0` and `G(t) < 0`;
* (K4) `{F < 0} = [0, φ_F)` and `{G < 0} = (χ_G, θ]` with `φ_F ≤ θ/2 ≤ χ_G`, `ρ_α = 0` a.e. on
  `[0, φ_F)` and `ρ_β = 0` a.e. on `(χ_G, θ]`;
* (K5) `q₂ ≤ 1` on `[θ − π/2, π/2]`;
* (K6) `q₂ ≥ 0` on `[0, θ]`. -/
structure IsStructuredMax (θ : ℝ) (K : Set ℝ²) : Prop where
  tight : IsTight θ K
  regular : IsRegularCapI θ K
  area : areaI θ K = muI θ
  law_al : ∀ᵐ t, t ∈ Icc 0 θ →
    (armF θ K t < 0 → rhoAl θ K t ≤ max (-armG θ K t) 0) ∧
    (0 < armF θ K t → rhoAl θ K t ≤ lawPlus (armG θ K t)) ∧
    (armF θ K t = 0 → armG θ K t ≤ -(1 / 3))
  law_be : ∀ᵐ t, t ∈ Icc 0 θ →
    (armG θ K t < 0 → rhoBe K t ≤ max (-armF θ K t) 0) ∧
    (0 < armG θ K t → rhoBe K t ≤ lawPlus (armF θ K t)) ∧
    (armG θ K t = 0 → armF θ K t ≤ -(1 / 3))
  p0 : ∀ t ∈ Icc 0 θ, ¬ (armF θ K t < 0 ∧ armG θ K t < 0)
  zeros : ∃ φF χG : ℝ, φF ≤ θ / 2 ∧ θ / 2 ≤ χG ∧
    {t | t ∈ Icc 0 θ ∧ armF θ K t < 0} = Ico 0 φF ∧
    {t | t ∈ Icc 0 θ ∧ armG θ K t < 0} = Ioc χG θ ∧
    (∀ᵐ t, t ∈ Ico 0 φF → rhoAl θ K t = 0) ∧ (∀ᵐ t, t ∈ Ioc χG θ → rhoBe K t = 0)
  top : ∀ t ∈ Icc (θ - π / 2) (π / 2), cornerH θ K t ≤ 1
  floor : ∀ t ∈ Icc 0 θ, 0 ≤ cornerH θ K t

/-! ## Definition 19.2.1 and Section 19.3 -/

/-- **Definition 19.2.1** (triples): `L_θ(φ, χ)` is the set of triples `(K, B, D)` where `K` is
a grounded cap and `B, D ⊂ K` are compact convex sets with
`h_K(α(t)) + h_B(α(t) + π) ≤ 1` (`φ ≤ t ≤ θ`), with equality at `t = φ, θ`, and
`h_K(β(t)) + h_D(β(t) + π) ≤ 1` (`0 ≤ t ≤ χ`), with equality at `t = 0, χ`. -/
structure InTriplesI (θ φ χ : ℝ) (K B D : Set ℝ²) : Prop where
  cap : IsCapI θ K
  grounded : IsGrounded K
  body_B : IsConvexBody B
  body_D : IsConvexBody D
  B_sub : B ⊆ K
  D_sub : D ⊆ K
  wallB : ∀ t ∈ Icc φ θ, supportFn K (al θ t) + supportFn B (al θ t + π) ≤ 1
  wallB_left : supportFn K (al θ φ) + supportFn B (al θ φ + π) = 1
  wallB_right : supportFn K (al θ θ) + supportFn B (al θ θ + π) = 1
  wallD : ∀ t ∈ Icc 0 χ, supportFn K (be t) + supportFn D (be t + π) ≤ 1
  wallD_left : supportFn K (be 0) + supportFn D (be 0 + π) = 1
  wallD_right : supportFn K (be χ) + supportFn D (be χ + π) = 1

/-- **Definition 19.2.1** (the triple functional):
`Q_θ(K, B, D) = |K| + J(d_D) + J(Y_D, q(χ)) − J(q|_I) + J(q(φ), Y_B) + J(b_B)`, with
`I = [φ, χ]`, `Y_B = v⁺_B(α(φ) + π)`, `Y_D = v⁻_D(β(χ) + π)`, and the arcs `b_B` (normals in
`(α(φ) + π, 3π/2)`) and `d_D` (normals in `(3π/2, β(χ) + π)`). For `χ = θ − φ` this is
`Acute.Qθ θ φ`. -/
def QθI (θ φ χ : ℝ) (K B D : Set ℝ²) : ℝ :=
  (volume K).toReal + Acute.arcJ D (3 * π / 2) (be χ + π) +
    Acute.segJ (vtxM D (be χ + π)) (innerC θ K χ) -
    Acute.curveJ (innerC θ K) φ χ +
    Acute.segJ (innerC θ K φ) (vtxP B (al θ φ + π)) +
    Acute.arcJ B (al θ φ + π) (3 * π / 2)

/-- The penalized functional of Section 19.3:
`Q^pen_m = Q_θ + (s²/2) ∫_φ^m (F⁻)² dt + (s²/2) ∫_m^χ (G⁻)² dt`. -/
def Qpen (θ φ χ m : ℝ) (K B D : Set ℝ²) : ℝ :=
  QθI θ φ χ K B D + sin θ ^ 2 / 2 * (∫ t in φ..m, max (-armF θ K t) 0 ^ 2) +
    sin θ ^ 2 / 2 * ∫ t in m..χ, max (-armG θ K t) 0 ^ 2

/-- `G(θ) = |G_θ|`. -/
def Gval (θ : ℝ) : ℝ := (volume (Gobtuse θ)).toReal

/-! ## The named steps of Theorems 19.6.1 and 19.6.2 -/

/-- **Proposition 19.5.9 with Theorem 19.4.8** at the cuts `φ = φ_G`, `χ = θ − φ_G` and
`m = θ/2`: a structured maximizer gives a triple `(K, B_K, D_K) ∈ L_θ(φ, χ)` (admissibility,
Definition 19.4.1), and the defect bound applies with `E_end = |J| = 0`, so
`A(K) ≤ Q^pen_{θ/2}(K, B_K, D_K)`. -/
def Prop1959 (θ φ : ℝ) : Prop :=
  ∀ K : Set ℝ², IsStructuredMax θ K →
    InTriplesI θ φ (θ - φ) K (Bcut θ φ K) (Dcut θ φ K) ∧
      areaI θ K ≤ ENNReal.ofReal (Qpen θ φ (θ - φ) (θ / 2) K (Bcut θ φ K) (Dcut θ φ K))

/-- **Corollary 19.3.5** (`Q^pen_m ≤ G`) at the cuts `φ = φ_G`, `χ = θ − φ_G`: for
`m ∈ [φ, χ]`, `Q_θ ≤ Q^pen_m ≤ G(θ)` on `L_θ`, and the two functionals have the same
maximizers. -/
def Cor1935 (θ φ : ℝ) : Prop :=
  ∀ m ∈ Icc φ (θ - φ), ∀ K B D : Set ℝ², InTriplesI θ φ (θ - φ) K B D →
    QθI θ φ (θ - φ) K B D ≤ Qpen θ φ (θ - φ) m K B D ∧
      Qpen θ φ (θ - φ) m K B D ≤ Gval θ ∧
      (Qpen θ φ (θ - φ) m K B D = Gval θ → QθI θ φ (θ - φ) K B D = Gval θ)

/-- **The rigidity step of Theorem 19.6.2**: at the cuts `φ = φ_G`, `χ = θ − φ_G`, a triple of
`L_θ` with `Q_θ = G(θ)` is a maximizing triple. The first variation at the reference triple is
nonpositive (Lemma 19.3.4) and `Q_θ` is concave with the second variation (19.9)
(Corollary 19.3.1), so the second variation vanishes. Corollary 9.6.3 then gives
`x = v sin(θ − t)` and `y = −v sin t` for the support differences from `K* = K_{G_θ}`. -/
def Cor963Ref (θ φ : ℝ) : Prop :=
  ∀ K B D : Set ℝ², InTriplesI θ φ (θ - φ) K B D → QθI θ φ (θ - φ) K B D = Gval θ →
    ∃ v : ℝ, ∀ t ∈ Icc 0 θ,
      supportFn K (al θ t) = supportFn (capOf θ (Gobtuse θ)) (al θ t) + v * sin (θ - t) ∧
      supportFn K (be t) = supportFn (capOf θ (Gobtuse θ)) (be t) - v * sin t

/-- `φ` is a reference cut (the cut `φ_G` of Proposition 19.3.2): `0 < φ < θ/2`, and
Proposition 19.5.9, Corollary 19.3.5 and the rigidity step hold at `φ`. -/
def RefCut (θ φ : ℝ) : Prop :=
  0 < φ ∧ φ < θ / 2 ∧ Prop1959 θ φ ∧ Cor1935 θ φ ∧ Cor963Ref θ φ

/-- **Theorem 19.6.1** (the pattern-I bound): for `π/2 < θ ≤ θc`, if a structured maximizer
exists, then `µ*_I(θ) = G(θ)`. -/
def Thm1961 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → (∃ K, IsStructuredMax θ K) → muI θ = volume (Gobtuse θ)

/-- **Theorem 19.6.2** (equality for a structured maximizer): for `π/2 < θ ≤ θc`, the cap and
the niche of every structured maximizer are horizontal translates of `K* = K_{G_θ}` and
`N(K*)` by the same vector. -/
def Thm1962 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsStructuredMax θ K →
    ∃ x : ℝ, K = (· + !₂[x, 0]) '' capOf θ (Gobtuse θ) ∧
      nicheI θ K = (· + !₂[x, 0]) '' nicheI θ (capOf θ (Gobtuse θ))

end AngledSofa.Obtuse.PatternI
