import SofaProof.Obtuse.PatternI.P2086Defs

/-!
# Section 20.8: the remaining steps of Propositions 20.8.5 and 20.8.6, as named Props

All statements are about the abstract system `ArmSys θ F G ρ_α ρ_β q₂` of `P2086Defs` (the
hypotheses of Section 20.8, with Lemmas 20.8.1 and 20.8.2). Write `s = sin θ`, `h = |c|`,
`H = Hc θ = 1/(2 − h)`, `c̄ = cbar θ = h/s²`, `A = max {H, c̄}`, `U = F⁻`, `V = G⁻`.

* `Lem2084A`: **Lemma 20.8.4** (separation of the negative parts).
* `Prop2085A`: **Proposition 20.8.5** (the core between the two zeros), from the conclusions of
  Lemma 20.8.4.
* `Lem1956fb`: **Lemma 19.5.6** (coupled arm estimates), its reinforced form (19.13) for
  `W = Z`.
* `Prop2086A`: **Proposition 20.8.6** (one zero per arm), from the conclusions of
  Proposition 20.8.5.

Lemma 20.8.3 (comparison from opposite ends) is proved in `P2086Cmp` (`quarter_turn` for part
(a), with the quarter-turn comparison of Lemma 7.4.1, and `ratio_compare` for the comparison
principle of part (b)) and is not restated here.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory

/-- `H = 1/(2 − |c|)`, the equilibrium of the two negative parts (Section 20.8). -/
def Hc (θ : ℝ) : ℝ := 1 / (2 - -cos θ)

/-- `c̄ = |c|/s²`, the incoming height (20.13). -/
def cbar (θ : ℝ) : ℝ := -cos θ / sin θ ^ 2

/-- `A = max {H, c̄}` (Lemma 20.8.4). -/
def Asep (θ : ℝ) : ℝ := max (Hc θ) (cbar θ)

/-- The conclusions of **Lemma 20.8.4**: `sup_{[0, θ/2]} V < 1/2`, `sup_{[θ/2, θ]} U < 1/2`,
`F, G ≥ 0` on `[sA, θ − sA]`, and `sA < θ/2`. (A supremum of a continuous function over a
compact interval is attained, so the bounds on the suprema are stated pointwise.) -/
def Concl2084 (θ : ℝ) (F G : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 (θ / 2), max (-G t) 0 < 1 / 2) ∧ (∀ t ∈ Icc (θ / 2) θ, max (-F t) 0 < 1 / 2) ∧
    (∀ t ∈ Icc (sin θ * Asep θ) (θ - sin θ * Asep θ), 0 ≤ F t ∧ 0 ≤ G t) ∧
    sin θ * Asep θ < θ / 2

/-- **Lemma 20.8.4** (separation of the negative parts): "For `π/2 < θ ≤ θc`, put
`A = max{H, c̄}`. Without any hypothesis on the end signs, `sup_{[0,θ/2]} V < 1/2`,
`sup_{[θ/2,θ]} U < 1/2`, `F, G ≥ 0` on `[sA, θ − sA]`, `sA < θ/2`." Stated for the abstract
system of Section 20.8. -/
def Lem2084A : Prop :=
  ∀ θ : ℝ, ∀ F G ra rb q : ℝ → ℝ, ArmSys θ F G ra rb q → Concl2084 θ F G

/-- The conclusions of **Proposition 20.8.5** for zeros `φ_F`, `χ_G`: `F` increases strictly to
its first zero `φ_F < θ/2` and `G` decreases strictly from its last zero `χ_G > θ/2` to the right
endpoint; `sF' > |c||F|` a.e. before `φ_F`; on `[φ_F, χ_G]` both arms are nonnegative, with
`F > 0` on `(φ_F, χ_G]` and `G > 0` on `[φ_F, χ_G)` (so `g♭ = G(φ_F) > 0`, `f♭ = F(χ_G) > 0`), and
they satisfy the coupled inequalities (19.12) with `u = |c|`. -/
def Concl2085 (θ : ℝ) (F G : ℝ → ℝ) (φF χG : ℝ) : Prop :=
  0 < φF ∧ φF < θ / 2 ∧ θ / 2 < χG ∧ χG < θ ∧
    StrictMonoOn F (Icc 0 φF) ∧ (∀ t ∈ Ico 0 φF, F t < 0) ∧ F φF = 0 ∧
    StrictAntiOn G (Icc χG θ) ∧ (∀ t ∈ Ioc χG θ, G t < 0) ∧ G χG = 0 ∧
    (∀ᵐ t, t ∈ Ioo 0 φF → -cos θ * |F t| < sin θ * deriv F t) ∧
    (∀ t ∈ Ioc φF χG, 0 < F t) ∧ (∀ t ∈ Ico φF χG, 0 < G t) ∧
    (∀ᵐ t, t ∈ Ioo φF χG → (1 + min 1 (G t)) / 2 ≤ sin θ * deriv F t + -cos θ * F t) ∧
    (∀ᵐ t, t ∈ Ioo φF χG → (1 + min 1 (F t)) / 2 ≤ -(sin θ * deriv G t) + -cos θ * G t)

/-- **Proposition 20.8.5** (the core between the two zeros): "Let `π/2 < θ ≤ θc`. Then `F`
increases strictly to its first zero `φ_F < θ/2` and `G` decreases strictly from its last zero
`χ_G > θ/2` to the right endpoint. We have `sF' > |c||F|` a.e. before `φ_F`. On `[φ_F, χ_G]` both
arms are nonnegative and satisfy the coupled inequalities (19.12) with `u = |c|`, with
`g♭ := G(φ_F) > 0` and `f♭ := F(χ_G) > 0`." Stated for the abstract system of Section 20.8, with
the conclusions of Lemma 20.8.4 as input (the printed proof uses Lemma 20.8.4). -/
def Prop2085A : Prop :=
  ∀ θ : ℝ, ∀ F G ra rb q : ℝ → ℝ, ArmSys θ F G ra rb q → Concl2084 θ F G →
    ∃ φF χG : ℝ, Concl2085 θ F G φF χG

/-- `Z(x) = ∫₀ˣ e^{−λv} dv/(2s) = (1 − e^{−ux/s})/(2u)` with `λ = u/s` (Lemma 19.5.6). -/
def Zarm (s u x : ℝ) : ℝ := (1 - exp (-(u / s) * x)) / (2 * u)

/-- **Lemma 19.5.6** (coupled arm estimates), the reinforced estimate (19.13) for `W = Z`: "Let
`F, G` be nonnegative absolutely continuous functions on `[r, r + h]` with (19.12)
`sF' + uF ≥ (1 + min(1, G))/2`, `−sG' + uG ≥ (1 + min(1, F))/2` almost everywhere. ... If
`w = W(h) ≤ 2/3`, the two estimates reinforce one another, giving (19.13)
`G(r + x) ≥ W(h − x)/(1 − w/2) · (1 + W(x)/2)` and its reflection." Here the length of the
interval is `ℓ` and `u > 0`. -/
def Lem1956fb : Prop :=
  ∀ (F G : ℝ → ℝ) (r ℓ s u : ℝ), 0 < s → 0 < u → 0 ≤ ℓ →
    AbsolutelyContinuousOnInterval F r (r + ℓ) → AbsolutelyContinuousOnInterval G r (r + ℓ) →
    (∀ t ∈ Icc r (r + ℓ), 0 ≤ F t ∧ 0 ≤ G t) →
    (∀ᵐ t, t ∈ Ioo r (r + ℓ) → (1 + min 1 (G t)) / 2 ≤ s * deriv F t + u * F t) →
    (∀ᵐ t, t ∈ Ioo r (r + ℓ) → (1 + min 1 (F t)) / 2 ≤ -(s * deriv G t) + u * G t) →
    Zarm s u ℓ ≤ 2 / 3 →
    ∀ x ∈ Icc 0 ℓ,
      Zarm s u (ℓ - x) / (1 - Zarm s u ℓ / 2) * (1 + Zarm s u x / 2) ≤ G (r + x) ∧
      Zarm s u x / (1 - Zarm s u ℓ / 2) * (1 + Zarm s u (ℓ - x) / 2) ≤ F (r + x)

/-- The conclusions of **Proposition 20.8.6**, in the form of `Prop2086`. -/
def Concl2086 (θ : ℝ) (F G ra rb : ℝ → ℝ) (φF χG : ℝ) : Prop :=
  0 < φF ∧ φF < θ / 2 ∧ θ / 2 < χG ∧ χG < θ ∧
    (∀ t ∈ Icc 0 θ, F t < 0 ↔ t < φF) ∧
    (∀ t ∈ Icc 0 θ, F t = 0 ↔ t = φF) ∧
    (∀ t ∈ Icc 0 θ, G t < 0 ↔ χG < t) ∧
    (∀ t ∈ Icc 0 θ, G t = 0 ↔ t = χG) ∧
    (∀ t ∈ Icc 0 θ, ¬ (F t < 0 ∧ G t < 0)) ∧
    (∀ t ∈ Icc 0 (θ / 2), 0 ≤ G t) ∧ (∀ t ∈ Icc (θ / 2) θ, 0 ≤ F t) ∧
    (∀ᵐ t, t ∈ Ico 0 φF → ra t = 0) ∧ (∀ᵐ t, t ∈ Ioc χG θ → rb t = 0)

/-- **Proposition 20.8.6** (one zero per arm): "For `π/2 < θ ≤ θc`, the only zeros of `F, G`
are `φ_F, χ_G`, respectively. In particular `G(0) > 0`, `F(θ) > 0`, and (P0) and (S) hold. We
have `ρ_α = 0` a.e. on `[0, φ_F)` and `ρ_β = 0` a.e. on `(χ_G, θ]`." Stated for the abstract
system of Section 20.8, with the conclusions of Proposition 20.8.5 as input (the printed proof
uses Proposition 20.8.5, Lemma 20.8.4 through (20.17)–(20.18), and Lemma 19.5.6). -/
def Prop2086A : Prop :=
  ∀ θ : ℝ, ∀ F G ra rb q : ℝ → ℝ, ArmSys θ F G ra rb q → ∀ φF χG : ℝ,
    Concl2085 θ F G φF χG → Concl2086 θ F G ra rb φF χG

end AngledSofa.Obtuse.PatternI.P2086
