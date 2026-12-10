import SofaProof.Obtuse.PatternI.Cor1976
import SofaProof.Obtuse.PatternI.AngleComparison

/-!
# Theorem 19.7.4 (full sets): definitions and the named steps

Section 19.7. Let `π/2 < θ < π`, `0 < ε < π/2` and `ω = θ − ε`. A full set `S ∈ S_ω` is
translated horizontally into the rhombus `0 ≤ p₂ ≤ 1`, `0 ≤ p · n(ε) ≤ 1` (`Frame`). There
`u_α(ω) = n(ε)`, so the exit strip is `exitStrip θ ω 1`.

## Main definitions

* `Cpt ε = C = (x, 1)`, `x = tan(ε/2)`: the vertex where the two ceilings meet.
* `Rhomb ε`: the rhombus. `Rcut ε = R_ε`: the region cut off at `O` by the corner cut of
  Proposition 3.3.4(c).
* `bS S t = b(t) = h_S(u_β(t))`, `rOm = r_ω = b(ω)/s`, `oS t = o(t) = b(t) − r_ω sin(t + ε)`
  (the clearance), `Ypr = Y' = (−b(ω)/sin ω, 0)` and `Ypt = Y = r_ω e`, `e = (−cos ε, sin ε)`.
* `Uset`: the set `U` of points of `S` excluded by some new inner wedge, `ω < t ≤ θ`, for the
  outer walls through `C` and `Y'`.
* `zetaB = ζ_β = min_{0 ≤ t ≤ ω} (1 − o(t))/sin(t + ε)` and
  `zetaG = ζ = min(ζ_β, r_ω, 1 − sin ε / sin ω)` (Lemma 19.7.2).
* `Frame θ ε S`: `S` is a full set of `S_ω` in the rhombus.

## Named steps (each a `Prop`, both proved)

* `CutArea`: **Proposition 3.3.4(c)** (corner cut), the area bound `|R_ε| ≤ ∆(ε)`; proved as
  `T1974.cutArea` in `Thm1974Cut.lean`.
* `Lem1972`: **Lemma 19.7.2** (gain against loss); proved as `T1974.lem1972` in
  `Thm1974Gain.lean`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.T1974

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal

/-- `C = (tan(ε/2), 1)`, where the two ceilings of the rhombus meet. -/
def Cpt (ε : ℝ) : ℝ² := !₂[tan (ε / 2), 1]

/-- The rhombus `0 ≤ p₂ ≤ 1`, `0 ≤ p · n(ε) ≤ 1`. -/
def Rhomb (ε : ℝ) : Set ℝ² := {p | 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ ⟪p, nv ε⟫ ∧ ⟪p, nv ε⟫ ≤ 1}

/-- The region `R_ε = {p ∈ P_ε : (C − p) · n(γ) > 1 for some 0 ≤ γ ≤ ε}` discarded by the corner
cut of Proposition 3.3.4(c). -/
def Rcut (ε : ℝ) : Set ℝ² := {p | p ∈ Rhomb ε ∧ ∃ γ ∈ Icc 0 ε, 1 < ⟪Cpt ε - p, nv γ⟫}

/-- `b(t) = h_S(u_β(t))`. -/
def bS (S : Set ℝ²) (t : ℝ) : ℝ := supportFn S (be t)

/-- `r_ω = b(ω)/s`, `ω = θ − ε`, `s = sin θ`. -/
def rOm (θ ε : ℝ) (S : Set ℝ²) : ℝ := bS S (θ - ε) / sin θ

/-- The clearance `o(t) = b(t) − r_ω sin(t + ε)`. -/
def oS (θ ε : ℝ) (S : Set ℝ²) (t : ℝ) : ℝ := bS S t - rOm θ ε S * sin (t + ε)

/-- `Y = r_ω e` with `e = (−cos ε, sin ε)`: where the last outer `β`-wall meets the slanted
floor. -/
def Ypt (θ ε : ℝ) (S : Set ℝ²) : ℝ² := !₂[-(rOm θ ε S * cos ε), rOm θ ε S * sin ε]

/-- `Y' = (−b(ω)/sin ω, 0)`: where the last outer `β`-wall meets the horizontal floor. -/
def Ypr (θ ε : ℝ) (S : Set ℝ²) : ℝ² := !₂[-(bS S (θ - ε) / sin (θ - ε)), 0]

/-- The set `U` of points of `S` excluded by some new inner wedge `ω < t ≤ θ`, for the outer
walls through `C` and `Y'`. -/
def Uset (θ ε : ℝ) (S : Set ℝ²) : Set ℝ² :=
  {p | p ∈ S ∧ ∃ t ∈ Ioc (θ - ε) θ, ⟪p, u (al θ t)⟫ < ⟪Cpt ε, u (al θ t)⟫ - 1 ∧
    ⟪p, u (be t)⟫ < ⟪Ypr θ ε S, u (be t)⟫ - 1}

/-- `ζ_β = min_{0 ≤ t ≤ ω} (1 − o(t))/sin(t + ε)` (Lemma 19.7.2). -/
def zetaB (θ ε : ℝ) (S : Set ℝ²) : ℝ :=
  sInf ((fun t => (1 - oS θ ε S t) / sin (t + ε)) '' Icc 0 (θ - ε))

/-- `ζ = min(ζ_β, r_ω, 1 − sin ε / sin ω)` (Lemma 19.7.2). -/
def zetaG (θ ε : ℝ) (S : Set ℝ²) : ℝ :=
  min (min (zetaB θ ε S) (rOm θ ε S)) (1 - sin ε / sin (θ - ε))

/-- `S` is a full set of `S_ω`, `ω = θ − ε`, translated into the rhombus (its exit strip is
`0 ≤ p · u_α(ω) ≤ 1`). -/
def Frame (θ ε : ℝ) (S : Set ℝ²) : Prop :=
  S ∈ classOmega θ (θ - ε) ∧ IsFullOmega θ (θ - ε) S ∧ S ⊆ exitStrip θ (θ - ε) 1

/-! ## Named steps -/

/-- **Proposition 3.3.4(c)** (corner cut), the area computation: for `0 < ε < π/2` the region
`R_ε` cut off by the corner cut has area at most `∆(ε) = tan(ε/2) − ε/2`. (The paper computes
`|R_ε| = ∆(ε)`.) -/
def CutArea : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 → volume (Rcut ε) ≤ ENNReal.ofReal (Delta ε)

/-- **Lemma 19.7.2** (gain against loss). Suppose `θ + ε ≤ π` and let `S` be a full set of
`S_ω` in the rhombus. If `ζ ≥ 0`, then `|S| − |U| + ζ² s sin ε / (2 sin ω) ≤ µ*_I(θ)`, stated as
`|S \ U| + ζ² s sin ε / (2 sin ω) ≤ µ*_I(θ)`. -/
def Lem1972 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ε : ℝ, 0 < ε → ε < π / 2 → θ + ε ≤ π →
    ∀ S : Set ℝ², Frame θ ε S → 0 ≤ zetaG θ ε S →
      volume (S \ Uset θ ε S) +
        ENNReal.ofReal (zetaG θ ε S ^ 2 * sin θ * sin ε / (2 * sin (θ - ε))) ≤ muI θ

end AngledSofa.Obtuse.PatternI.T1974
