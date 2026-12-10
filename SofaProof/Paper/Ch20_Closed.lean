import SofaProof.Paper.Ch19_T1962
import SofaProof.Paper.Ch20_C2076

/-!
# Closed forms of the results of Sections 19.6 and 20.2–20.8

The repository proves several results of Chapters 19 and 20 as conditional `_of` theorems,
whose hypotheses are other named results (all proved). This file states each of them with no
hypotheses beyond the printed ones, as the closed composition of the proved inputs. The terms are
those used by `ObtuseRest.lem2092`, `ObtuseRest.prop2067` (`Assembly.lean`) and their
unconditional instances in `Paper/Ch20_L2092.lean`, `Paper/Ch20_C2076.lean`.

The printed hypotheses are part of each `Prop`: `π/2 < θ ≤ θc` and the hypotheses of the
section (a maximizing cap with the approximating sequence of Theorem 20.2.3, an unseparated
generating set, and so on).

## Main results

* `thm1961_closed`: **Theorem 19.6.1** (the pattern-I bound).
* `thm2023_closed`: **Theorem 20.2.3** (refined balancing law).
* `prop2052_closed`: **Proposition 20.5.2** (floor width).
* `thm2063_closed`: **Theorem 20.6.3** (no marginal contact and a balance identity).
* `prop2067_closed`: **Proposition 20.6.7** (no interior atoms).
* `prop2072_closed`: **Proposition 20.7.2** (a unit chord).
* `thm2075_closed`: **Theorem 20.7.5** (no end atoms).
* `cor2087_closed`: **Corollary 20.8.7** (lower corner height).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch20Closed

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal

open AngledSofa.Obtuse.Ch21T in
/-- **Theorem 19.6.1** (The pattern-I bound): for `π/2 < θ ≤ θc`, if a structured maximizer
exists, then `µ*_I(θ) = G(θ) = |G_θ|`. The reference cut is `φ_G` (`exists_refCut_of` with the
reference triple of Section 19.3.1 and Proposition 19.5.9). -/
theorem thm1961_closed : Thm1961 :=
  thm1961_of (exists_refCut_of (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
    (rest.refTriple Ch21.po') (sec1959Inputs.prop1959 rest.phiGFacts))

/-- Theorem 19.6.1, spelled out. -/
theorem thm1961_closed' {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc)
    (h : ∃ K, IsStructuredMax θ K) : muI θ = volume (Gobtuse θ) :=
  thm1961_closed θ h0 hc h

open AngledSofa.Obtuse.Ch21T in
/-- **Theorem 20.2.3** (Refined balancing law), unconditionally:
`C2076.thm2023_of` with the proved `Cap2023`, `Usc2023` and `Exp2023` (Lemmas 20.2.1, 20.2.2). -/
theorem thm2023_closed : C2076.Thm2023 :=
  C2076.thm2023_of Ch21.po Ch21.obtuseLower bounds1527 (C2076.cap2023 Ch21.po Ch21.obtuseLower)
    C2076.usc2023 (C2076.exp2023_of C2076.lem2021 C2076.lem2022)

/-- **Proposition 20.5.2** (Floor width), unconditionally (`C2076.prop2052_of` with the area
estimate `C2076.area2052`). -/
theorem prop2052_closed : C2076.Prop2052 :=
  C2076.prop2052_of Ch21.po Ch21.obtuseLower bounds1527 C2076.area2052

/-- **Theorem 20.6.3** (No marginal contact and a balance identity), unconditionally:
`C2076.thm2063_of` from the outer and inner bounds, which use Lemma 20.6.2 (`C2076.lem2062`)
and the two layer bounds of the printed proof. -/
theorem thm2063_closed : C2076.Thm2063 :=
  C2076.thm2063_of
    (C2076.outer2063_of (C2076.side2063_of C2076.lem2062) C2076.L2063.layerOut2063)
    (C2076.inner2063_of (C2076.side2063_of C2076.lem2062) C2076.L2063.layerIn2063)

/-- **Proposition 20.6.7** (No interior atoms), unconditionally (`C2076.prop2067_of` from
Theorems 20.2.3, 20.4.2(a), 20.6.3, Proposition 20.5.2, Lemma 20.6.6 and (15.27)). -/
theorem prop2067_closed : C2076.Prop2067 :=
  C2076.prop2067_of bounds1527 thm2023_closed prop2052_closed C2076.lem2066 thm2063_closed
    C2076.thm2042a

/-- **Proposition 20.7.2** (A unit chord), unconditionally (`C2076.prop2072_of'` from Theorem
20.2.3 and Proposition 20.5.2). -/
theorem prop2072_closed : C2076.Prop2072 :=
  C2076.prop2072_of' thm2023_closed prop2052_closed

/-- **Theorem 20.7.5** (No end atoms), unconditionally (`C2076.thm2075_of`). -/
theorem thm2075_closed : C2076.Thm2075 :=
  C2076.thm2075_of bounds1527 thm2023_closed prop2072_closed C2076.lem2073
    (C2076.floor2075_of' thm2023_closed prop2067_closed)
    (C2076.survFloor2075_of thm2023_closed prop2052_closed)
    (C2076.disp2075_of thm2023_closed prop2052_closed prop2067_closed) C2076.refl2075

/-- **Corollary 20.8.7** (Lower corner height), unconditionally (`C2087.cor2087_of` with the
kinematic equations (19.5), `C2076.kin195`). -/
theorem cor2087_closed : Cor2087 :=
  C2087.cor2087_of C2076.kin195

end AngledSofa.Obtuse.PatternI.Ch20Closed
