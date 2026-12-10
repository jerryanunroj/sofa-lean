import SofaProof.Obtuse.CapI

/-!
# Part III: named obligations (`docs/PART3_PLAN.md`, §2.2)

This module states the results of Part III that `Obtuse/Main.lean` assembles into
Theorem 21.2.1. Each statement is a `Prop` with the hypotheses and θ-ranges of the printed
result. None is assumed: the theorems of `Obtuse/Main.lean` take them as explicit
hypotheses, and each one is an outstanding obligation for the track named in its docstring.

All sets are in the frame of the specification. The strip is `P = Hstrip = {0 ≤ y ≤ 1}`, and
`Gobtuse θ` is the sofa `G_θ` itself (`ThreeSofa.mem_sofaOfArm_iff'`). The teardrop
`teardrop θ` has its horizontal edges at heights `±1/2`, as in Section 14.1, so its copies in
`P` are `teardrop θ + (x₀, 1/2)`.

## Main definitions

* `Mlb θ`: the value `M_lb(θ)` of Corollary 16.6.2, namely `|G_θ|` for `θ ≤ θc` and `|T_θ|`
  for `θ > θc`. It is an `ℝ≥0∞`, so that no closed formula for `G` is needed.
* `thetaPlus = θ₊ = arccos (−(√3 − 1))` (Lemma 19.5.8 and (15.27)).
* Inputs from other streams: `Lem321` (Lemma 3.2.1, track U1), `ObtuseLower`
  (Corollary 16.6.2, Lemma 16.6.1(a); lower-bound streams), `Bounds1527` ((15.27); ThetaC
  stream), `GobtuseFacts` (the parts of Propositions 13.3.5, 19.3.2 and 20.9.1 that can be
  stated with the cap definitions of `Obtuse/CapI.lean`).
* Part III results: `Thm1700` (Theorem 17.0.1), `Thm1811c` (Theorem 18.1.1(c)), `Cor1976`
  (Corollary 19.7.6), `Thm1982` (Theorem 19.8.2), `Thm2094` (Theorem 20.9.4), `Lem2111`
  (Lemma 21.1.1).
* `Thm2121`: Theorem 21.2.1 for moving sofas, the conclusion of `Obtuse.thm2121`.

Lemma 3.4.2 is not an obligation. It is proved in the width form `lem342_width`
(`Obtuse/Relaxed.lean`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal unitInterval

/-- `M_lb(θ)` (Corollary 16.6.2): `|G_θ|` on `(π/2, θc]` and `|T_θ|` on `(θc, π)`. -/
def Mlb (θ : ℝ) : ℝ≥0∞ := if θ ≤ θc then volume (Gobtuse θ) else volume (teardrop θ)

/-- `θ₊ = arccos (−h₊)` with `h₊ = √3 − 1` (Lemma 19.5.8, (15.27)). -/
def thetaPlus : ℝ := arccos (-(√3 - 1))

/-! ## Inputs from other tracks -/

/-- **Lemma 3.2.1** (reduction), in the frame of the specification (track U1).

A moving sofa `s` for the motion `m` lies in `P` and in the first arm. If `ω` is the net
rotation of `m`, then at every time `t` between `0` and `ω` the set `s` fits the hallway
turned by `t` (by continuity of the rotation angle), and it ends in the exit strip with
normal `u_α(ω)`. So `s` itself is the congruent copy of the printed lemma. The three cases
`ω ≥ θ`, `ω ≤ θ − π` and `θ − π < ω < θ` give the three alternatives. -/
def Lem321 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < π → ∀ (s : Set ℝ²) (m : I → E(2)), IsMovingSofa θ s m →
    s ∈ classI θ ∨ s ∈ classII θ ∨ ∃ ω ∈ Ioo (θ - π) θ, s ∈ classOmega θ ω

/-- The facts on the explicit sofas used by Part III (lower-bound streams).

* `gobtuse_mem`: `G_θ ∈ S_I` (Lemma 16.6.1(a)).
* `strictAnti`: the area of `G_θ` decreases strictly on `(π/2, θc]` (Theorem 13.6.5(a) on
  `(π/2, θ₂]`, Theorem 13.6.1(e) on `[θ₂, θc]`).
* `crossing`: `|G_θc| = |T_θc|` (the definition of `θc`, Theorem 13.6.5(b)).

With Lemma 14.3.2 these give Corollary 16.6.2 in the form `T < M_lb` below `θc`
(`Obtuse.tear_lt_Mlb`). -/
structure ObtuseLower : Prop where
  gobtuse_mem : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → Gobtuse θ ∈ classI θ
  strictAnti : StrictAntiOn (fun θ => volume (Gobtuse θ)) (Ioc (π / 2) θc)
  crossing : volume (Gobtuse θc) = volume (teardrop θc)

/-- **(15.27)**: `3π/4 < θc < θ₊`, `√(2√3) < M₀ = T(θc) < 2`, and
`sin θc > sin θ₊ = √(2√3 − 3) > 2/3` (ThetaC stream). -/
def Bounds1527 : Prop :=
  3 * π / 4 < θc ∧ θc < thetaPlus ∧ √(2 * √3) < Tarea θc ∧ Tarea θc < 2 ∧
    sin thetaPlus < sin θc ∧ sin thetaPlus = √(2 * √3 - 3) ∧ 2 / 3 < √(2 * √3 - 3)

/-- The facts on `G_θ` used by Part III, for `π/2 < θ ≤ θc` (lower-bound streams).
`K*` is `capOf θ (Gobtuse θ)`.

* `isCap`: `K*` is a cap (Proposition 19.3.2).
* `eq_sdiff`: `G_θ = K* ∖ N(K*)` (Proposition 20.9.1; the swept-niche identity (G4)).
* `regular`: `G_θ` is regularly closed (Proposition 20.9.1).
* `symm`: `G_θ` is symmetric in a vertical line (Proposition 19.3.2(G1)).
* `floor`: the two floor vertices of `K*` belong to `G_θ` (Proposition 13.3.5).
* `top`: the whole top edge of `K*` belongs to `G_θ` (Proposition 13.3.5).

The density identities (G1)–(G3) of Proposition 19.3.2 need the regular-cap definitions of
Chapter 19 and are added by track U5. -/
structure GobtuseFacts (θ : ℝ) : Prop where
  isCap : IsCapI θ (capOf θ (Gobtuse θ))
  eq_sdiff : Gobtuse θ = capOf θ (Gobtuse θ) \ nicheI θ (capOf θ (Gobtuse θ))
  regular : closure (interior (Gobtuse θ)) = Gobtuse θ
  symm : ∃ x₀ : ℝ, ∀ p : ℝ², p ∈ Gobtuse θ ↔ !₂[2 * x₀ - p 0, p 1] ∈ Gobtuse θ
  floor : ∃ VL ∈ Gobtuse θ, ∃ VR ∈ Gobtuse θ, VL 1 = 0 ∧ VR 1 = 0 ∧
    ∀ p ∈ capOf θ (Gobtuse θ), p 1 = 0 → VL 0 ≤ p 0 ∧ p 0 ≤ VR 0
  top : ∀ p ∈ capOf θ (Gobtuse θ), p 1 = 1 → p ∈ Gobtuse θ

/-! ## Part III results -/

/-- **Theorem 17.0.1** (pattern II; tracks U2a–U2c). For `π/2 < θ < π`,
`µ*_II(θ) = T(θ)`. Every `S ∈ S_II` has `|S| ≤ T(θ)`, with equality only if
`S = T_θ + (x₀, 1/2)` for some `x₀`. -/
def Thm1700 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π →
    muII θ = ENNReal.ofReal (Tarea θ) ∧
    ∀ S ∈ classII θ, volume S ≤ ENNReal.ofReal (Tarea θ) ∧
      (volume S = ENNReal.ofReal (Tarea θ) → ∃ x₀ : ℝ, S = (· + !₂[x₀, 1 / 2]) '' teardrop θ)

/-- **Theorem 18.1.1(c)** (partial rotations on the pattern-II side; track U3). For
`π/2 < θ < π` and `θ − π < ω ≤ θ − π/2`, every `S ∈ S_ω` has `|S| < T(θ)`. -/
def Thm1811c : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ω : ℝ, θ - π < ω → ω ≤ θ - π / 2 →
    ∀ S ∈ classOmega θ ω, volume S < ENNReal.ofReal (Tarea θ)

/-- **Corollary 19.7.6** (partial rotations next to pattern I; track U4). For `π/2 < θ < π`
and `0 < ε < π/2`, every `S ∈ S_{θ−ε}` satisfies `|S| < M_lb(θ)`, or `|S| ≤ µ*_I(θ)` with a
congruent copy of `S` in `S_I` in case of equality. (The printed statement splits on the
region `Ω`; outside it the bound is `1/sin ε < M_lb(θ)`.) -/
def Cor1976 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∀ S ∈ classOmega θ (θ - ε),
    volume S < Mlb θ ∨
      (volume S ≤ muI θ ∧ (volume S = muI θ → ∃ g : E(2), g '' S ∈ classI θ))

/-- **Theorem 19.8.2** (`µ*_I < T` above `θc`; track U4). If `µ*_I(θc) = G(θc)`, then
`µ*_I(θ) < T(θ)` for every `θ ∈ (θc, π)`. -/
def Thm1982 : Prop :=
  muI θc = volume (Gobtuse θc) → ∀ θ : ℝ, θc < θ → θ < π → muI θ < ENNReal.ofReal (Tarea θ)

/-- **Theorem 20.9.4** (uniqueness in the relaxed pattern-I class; tracks U5, U6). For
`π/2 < θ ≤ θc`, `µ*_I(θ) = G(θ)`, and every `S ∈ S_I` of this area is a horizontal
translate of `G_θ`. -/
def Thm2094 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc →
    muI θ = volume (Gobtuse θ) ∧
    ∀ S ∈ classI θ, volume S = volume (Gobtuse θ) → ∃ x : ℝ, S = (· + !₂[x, 0]) '' Gobtuse θ

/-- **Lemma 21.1.1** (`G_θ` has width one only vertically; track U4). For `π/2 < θ ≤ θc`,
the width of `G_θ` in every non-vertical direction `u r`, `r ∈ [0, π] ∖ {π/2}`, exceeds one.
(The printed directions `(sin d, cos d)`, `0 < d < π`, are the same lines.) -/
def Lem2111 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width (Gobtuse θ) r

/-- **Theorem 21.2.1** (obtuse angles), for moving sofas. For `π/2 < θ < π`, every moving
sofa has area at most `M_lb(θ)`. In case of equality it is congruent to `G_θ` (and then
`θ ≤ θc`) or to `T_θ` (and then `θ ≥ θc`). -/
def Thm2121 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ (s : Set ℝ²) (m : I → E(2)), IsMovingSofa θ s m →
    volume s ≤ Mlb θ ∧
    (volume s = Mlb θ →
      (θ ≤ θc ∧ ∃ g : E(2), s = g '' Gobtuse θ) ∨ (θc ≤ θ ∧ ∃ g : E(2), s = g '' teardrop θ))

end AngledSofa.Obtuse
