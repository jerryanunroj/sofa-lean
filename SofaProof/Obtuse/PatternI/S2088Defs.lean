import SofaProof.Obtuse.PatternI.S1961Defs

/-!
# Chapter 20: the named steps of Theorem 20.8.8

## Main definitions

* `RefinedLaw θ K`: the refined law for the full density, a.e. on `[0, θ]`, as displayed in the
  proof of Theorem 20.4.2.
* `Eq206 θ K`: (20.6), `ρ_α = ρ_β = 0` a.e. on `{q₂ < 0}`.
* `Sec208Hyp θ K`: the standing hypotheses of Section 20.8: `K` is a regular cap satisfying the
  refined law and (20.6) a.e. on `[0, θ]`, and (20.13), `F(0) = G(θ) = c/s²`.
* `UnsepMax θ K S`: the hypotheses of Theorem 20.8.8. `K` is a maximizing cap with a compact
  `S ⊆ K ∖ N(K)` with `h_S = h_K` on `J`, an interval as projection, and no separation (20.8)
  for `S` or its reflection.

## Named steps

* `Cor2076`: **Corollary 20.7.6(a)**, for a maximizing cap with an unseparated generating set.
  The approximating sequence of the section hypotheses comes from **Proposition 20.3.1**.
* `Lem2071`: **Lemma 20.7.1** (`q₂ ≤ 1` on `[0, θ]`).
* `Prop2086`: **Propositions 20.8.5 and 20.8.6** (one zero per arm).
* `Cor2087`: **Corollary 20.8.7** (lower corner height).
* `Thm2088`: **Theorem 20.8.8** (structure of maximizers).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-- **The refined law** for the full density (proof of Theorem 20.4.2), a.e. on `[0, θ]`:
`ρ_α ≤ Λ(G)`, `ρ_α ≤ G⁻` where `F < 0`, `ρ_α ≤ Λ⁺(G)` where `F > 0`, and `ρ_α = 1 + G`,
`G ≤ −1/3` where `F = 0`; and likewise with the arms exchanged. -/
def RefinedLaw (θ : ℝ) (K : Set ℝ²) : Prop :=
  (∀ᵐ t, t ∈ Icc 0 θ →
    rhoAl θ K t ≤ lawAbs (armG θ K t) ∧
    (armF θ K t < 0 → rhoAl θ K t ≤ max (-armG θ K t) 0) ∧
    (0 < armF θ K t → rhoAl θ K t ≤ lawPlus (armG θ K t)) ∧
    (armF θ K t = 0 → rhoAl θ K t = 1 + armG θ K t ∧ armG θ K t ≤ -(1 / 3))) ∧
  (∀ᵐ t, t ∈ Icc 0 θ →
    rhoBe K t ≤ lawAbs (armF θ K t) ∧
    (armG θ K t < 0 → rhoBe K t ≤ max (-armF θ K t) 0) ∧
    (0 < armG θ K t → rhoBe K t ≤ lawPlus (armF θ K t)) ∧
    (armG θ K t = 0 → rhoBe K t = 1 + armF θ K t ∧ armF θ K t ≤ -(1 / 3)))

/-- **(20.6)**: `ρ_α = ρ_β = 0` a.e. on `{q₂ < 0}`, on `[0, θ]`. -/
def Eq206 (θ : ℝ) (K : Set ℝ²) : Prop :=
  ∀ᵐ t, t ∈ Icc 0 θ → cornerH θ K t < 0 → rhoAl θ K t = 0 ∧ rhoBe K t = 0

/-- The standing hypotheses of **Section 20.8**: `K` is a regular cap that satisfies the refined
law and (20.6) a.e. on `[0, θ]`, and (20.13), `F(0) = G(θ) = c/s²`. -/
structure Sec208Hyp (θ : ℝ) (K : Set ℝ²) : Prop where
  regular : IsRegularCapI θ K
  law : RefinedLaw θ K
  eq206 : Eq206 θ K
  F0 : armF θ K 0 = cos θ / sin θ ^ 2
  Gθ : armG θ K θ = cos θ / sin θ ^ 2

/-- The hypotheses of **Theorem 20.8.8**: `K` is a maximizing cap with a compact
`S ⊆ K ∖ N(K)` satisfying `h_S = h_K` on `J` and having interval projection, and neither `S`
nor its reflection in a vertical line admits the separation (20.8). -/
structure UnsepMax (θ : ℝ) (K S : Set ℝ²) : Prop where
  cap : IsCapI θ K
  area : areaI θ K = muI θ
  compact : IsCompact S
  nonempty : S.Nonempty
  sub : S ⊆ K \ nicheI θ K
  supp : ∀ ψ ∈ Jθ θ, supportFn S ψ = supportFn K ψ
  proj : ∃ a b : ℝ, projX S = Icc a b
  nsep : ¬ Separation θ S
  nsep_refl : ¬ Separation θ (reflectX S)

/-- **Corollary 20.7.6(a)** (regularity at both ends), for `π/2 < θ ≤ θc` and a maximizing cap
with an unseparated generating set. By **Proposition 20.3.1** the cap is a limit of polygon
caps as in Theorem 20.2.3, so the hypotheses of Section 20.7 hold. Then `K` is a tight regular
cap, the refined law and (20.6) hold a.e. on `[0, θ]`, and `F(0) = G(θ) = c/s²`. -/
def Cor2076 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², UnsepMax θ K S →
    IsTight θ K ∧ Sec208Hyp θ K

/-- **Lemma 20.7.1** (corner height from interval projection): `q₂ ≤ 1` on `[0, θ]`. -/
def Lem2071 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², UnsepMax θ K S →
    ∀ t ∈ Icc 0 θ, cornerH θ K t ≤ 1

/-- **Propositions 20.8.5 and 20.8.6** (the core between the two zeros; one zero per arm), under
the hypotheses of Section 20.8. `F` increases strictly to its first zero `φ_F < θ/2`, `G`
decreases strictly from its last zero `χ_G > θ/2`, and these are the only zeros of `F` and `G`.
With the continuity step in the proof of Proposition 20.8.6 this gives the signs below. (P0)
and (S) hold, and `ρ_α = 0` a.e. on `[0, φ_F)` and `ρ_β = 0` a.e. on `(χ_G, θ]`. -/
def Prop2086 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², Sec208Hyp θ K →
    ∃ φF χG : ℝ, 0 < φF ∧ φF < θ / 2 ∧ θ / 2 < χG ∧ χG < θ ∧
      (∀ t ∈ Icc 0 θ, armF θ K t < 0 ↔ t < φF) ∧
      (∀ t ∈ Icc 0 θ, armF θ K t = 0 ↔ t = φF) ∧
      (∀ t ∈ Icc 0 θ, armG θ K t < 0 ↔ χG < t) ∧
      (∀ t ∈ Icc 0 θ, armG θ K t = 0 ↔ t = χG) ∧
      (∀ t ∈ Icc 0 θ, ¬ (armF θ K t < 0 ∧ armG θ K t < 0)) ∧
      (∀ t ∈ Icc 0 (θ / 2), 0 ≤ armG θ K t) ∧ (∀ t ∈ Icc (θ / 2) θ, 0 ≤ armF θ K t) ∧
      (∀ᵐ t, t ∈ Ico 0 φF → rhoAl θ K t = 0) ∧ (∀ᵐ t, t ∈ Ioc χG θ → rhoBe K t = 0)

/-- **Corollary 20.8.7** (lower corner height), under the hypotheses of Section 20.8 and with
the conclusions of Proposition 20.8.6 for the zeros `φ_F`, `χ_G` of `F`, `G`: the bounds
`0 < φ_F < θ/2 < χ_G < θ`, the signs and zeros of `F` and `G`, (P0), (S), and the vanishing
densities. The printed proof uses `F < 0 < G` on `(0, φ_F)` (and the mirror on `(χ_G, θ)`),
`G ≥ 0` and `F ≥ 0` on the core, and Lemma 20.8.2. Conclusion: `q₂ > 0` on
`(0, φ_F] ∪ [χ_G, θ)` and on `[φ_F, χ_G] ∖ [θ − π/2, π/2]`, and `q₂ ≥ 0` on `[0, θ]`. -/
def Cor2087 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², Sec208Hyp θ K → ∀ φF χG : ℝ,
    0 < φF → φF < θ / 2 → θ / 2 < χG → χG < θ →
    (∀ t ∈ Icc 0 θ, armF θ K t < 0 ↔ t < φF) →
    (∀ t ∈ Icc 0 θ, armF θ K t = 0 ↔ t = φF) →
    (∀ t ∈ Icc 0 θ, armG θ K t < 0 ↔ χG < t) →
    (∀ t ∈ Icc 0 θ, armG θ K t = 0 ↔ t = χG) →
    (∀ t ∈ Icc 0 θ, ¬ (armF θ K t < 0 ∧ armG θ K t < 0)) →
    (∀ t ∈ Icc 0 (θ / 2), 0 ≤ armG θ K t) → (∀ t ∈ Icc (θ / 2) θ, 0 ≤ armF θ K t) →
    (∀ᵐ t, t ∈ Ico 0 φF → rhoAl θ K t = 0) → (∀ᵐ t, t ∈ Ioc χG θ → rhoBe K t = 0) →
      (∀ t ∈ Ioc 0 φF ∪ Ico χG θ, 0 < cornerH θ K t) ∧
      (∀ t ∈ Icc φF χG \ Icc (θ - π / 2) (π / 2), 0 < cornerH θ K t) ∧
      (∀ t ∈ Icc 0 θ, 0 ≤ cornerH θ K t)

/-- **Theorem 20.8.8** (structure of maximizers): for `π/2 < θ ≤ θc`, a maximizing cap `K` with
a compact `S ⊆ K ∖ N(K)` satisfying `h_S = h_K` on `J`, with interval projection, and such
that neither `S` nor its reflection admits the separation (20.8), is a structured maximizer
(Definition 19.5.1). -/
def Thm2088 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², UnsepMax θ K S → IsStructuredMax θ K

end AngledSofa.Obtuse.PatternI
