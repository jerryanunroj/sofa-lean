import SofaProof.FiveSofa.L1631Red

/-!
# The fixed-length gain at the interface: the open steps (Lemma 16.2.1, (16.13), (16.22), (16.23))

`L1631.GainAtInterface` is the first inequality of (16.21), `Ḋ > rE max(0, ℓ̇∗)`, at the interface.
This file splits its proof (proof of Lemma 16.3.1, "Both ends of the reflected arm" through
"The two arms move apart") into named statements. `L1621Asm.lean` derives `GainAtInterface`
from them (`gainAtInterface_of`). That derivation is the final comparison.

## Conventions

All statements sit at an interface root `(θ₀, c₀)`, where `c₀ = (φ, ψ, λ)`, `ψ = θ₀/2`,
`θ₀ ∈ [π/2, θ₂)`, and the obtuse system is used (`d = L`). They concern the direction `v` of
`GainAtInterface`, given by `GainDir θ₀ c₀ v`: `δθ = 1`, `δL = 0`, and both moments fixed to
first order. This direction is the variation of the moment solution at fixed length `L` (and
fixed cut `d = L`), parametrized by `θ`.

The paper's dots are derivatives in its `k = -cot θ`, and `dk/dθ = 1/s²`. Here every
derivative is a `θ`-derivative (`fderiv … (θ₀, c₀) v`), so a paper quantity `Ẋ` equals
`s² · fderiv X v`. With `s = sin θ₀`, `a = -cos θ₀` and `L = θ₀ - ψ - φ`, the paper's
quantities on `P = (θ, φ, ψ, λ)` are:

* `u = uP`: the initial value `X(0)` of the first arm. `p = pP = s u`, and `ξ∗ = -ṗ`.
* `v = vP`: the initial height `Y(0)` of the reflected arm.
* `U = UP = X(L)` and `V = VP = Y(L)`. The arm gap is `D = V - U = L1631.gapD`, and at the
  interface `U = V = w`.
* `Φ = φ`. The available length has `ℓ̇∗ = s² - 2Φ̇`, which is `1 - 2 δφ` in `θ`-units.
* `E = e^{-kL}` (`exp (cos θ/sin θ · L)` in Lean) and `rE = E/s` (`L1631.rE`).
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631

local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- The initial value `u = X(0)` of the first arm. -/
def uP (p : P) : ℝ := uOf p.1 p.2.1 p.2.2.2

/-- The initial height `v = Y(0)` of the reflected arm. -/
def vP (p : P) : ℝ := vOf p.1 p.2.1 p.2.2.2

/-- The initial moment `p = s u` (Section 16.1). -/
def pP (p : P) : ℝ := sin p.1 * uOf p.1 p.2.1 p.2.2.2

/-- The final value `U = X(L)` of the first arm. -/
def UP (p : P) : ℝ := (fMid p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1) - tan (p.1 / 2)) / sin p.1

/-- The final height `V = Y(L)` of the reflected arm. -/
def VP (p : P) : ℝ := (gII p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1) - tan (p.1 / 2)) / sin p.1

/-- The integral `j(L)/s = ∫₀^L e^{-k(L-x)} X(x) dx` of Lemma 16.2.1 (paper's `k`; here `X` is
the first arm started at `u`, and `j = ∫₀^x e^{-k(x-t)} P(t) dt` with `P = sX`). -/
def jI (θ u L : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, exp (cos θ / sin θ * (L - x)) * ((fw θ u x - tan (θ / 2)) / sin θ)

/-- The data of `GainAtInterface`: an interface root `(θ₀, c₀)` and the direction `v` of the
fixed-length variation (`δθ = 1`, `δL = 0`, both moments fixed to first order). -/
def GainDir (θ₀ : ℝ) (c₀ : E3) (v : P) : Prop :=
  θ₀ ∈ Ico (π / 2) θ₂ ∧ ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 ∧ c₀.2.1 = θ₀ / 2 ∧
    v.1 = 1 ∧ v.1 - v.2.2.1 - v.2.1 = 0 ∧
    fderiv ℝ momI (θ₀, c₀) v = 0 ∧ fderiv ℝ momR (θ₀, c₀) v = 0

/-- **Lemma 16.2.1** (16.12), at the interface: at fixed lengths the two initial moments decrease
with the angle and the final height increases, `ṗ < 0`, `v̇ < 0`, `V̇ > 0`. -/
def Lem1621 : Prop :=
  ∀ θ₀ c₀ v, GainDir θ₀ c₀ v →
    fderiv ℝ pP (θ₀, c₀) v < 0 ∧ fderiv ℝ vP (θ₀, c₀) v < 0 ∧ 0 < fderiv ℝ VP (θ₀, c₀) v

/-- **Step 1, the endpoint of the first arm** (proof of Lemma 16.2.1, `Ṗ = e^{-kx} ṗ - j` with
`P = sX`; proof of Lemma 16.3.1, "the moment in (16.13) already covers…"): the derivative of
`X(L)` at fixed length, apart from the contribution `rE ṗ` of the initial value,
`(-Ẋ(L) - rE ξ∗)/s = r² j(L) - a w`. In `θ`-units this reads
`s (rE ṗ - U̇) = jI/s - aU`. -/
def EndpointFormula1621 : Prop :=
  ∀ θ₀ c₀ v, GainDir θ₀ c₀ v →
    sin θ₀ * (rE (θ₀, c₀) * fderiv ℝ pP (θ₀, c₀) v - fderiv ℝ UP (θ₀, c₀) v) =
      jI θ₀ (uP (θ₀, c₀)) (θ₀ - c₀.2.1 - c₀.1) / sin θ₀ - (-cos θ₀) * UP (θ₀, c₀)

/-- **The bound (16.13)** on the integral `j`, a statement about the first arm alone:
`r² j(x) = (1 - aX(x)) ∫_u^{X(x)} t dt/(1 - at)² ≥ (X(x)² - u²)/(2(1 - au))`. By Chebyshev's
inequality for the increasing factors `t` and `(1 - at)⁻²` this is at least `(X(x)² - u²)/2`. -/
def Cheb1613 : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ u L : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ L → L ≤ 1 →
    (((fw θ u L - tan (θ / 2)) / sin θ) ^ 2 - u ^ 2) / 2 ≤ jI θ u L / sin θ

/-- **The initial response** (proof of Lemma 16.3.1, "Both ends of the reflected arm"):
`-v̇/s ≥ (1 - a)(1 - kL/2)(L - m_L) > (1 - a)/4`, from `f∗ ≥ Y - a` and the sine moment. In
`θ`-units this is `-s v̇ > (1 - a)/4`. It is an input to (16.23) (`Phase1623`), not to the final
comparison. -/
def SineMomentV : Prop :=
  ∀ θ₀ c₀ v, GainDir θ₀ c₀ v → (1 + cos θ₀) / 4 < -(sin θ₀ * fderiv ℝ vP (θ₀, c₀) v)

/-- **The chord bound (16.22)**: at a match `Y` is concave, so `f∗ ≥ w - a + (v - w)(1 - x/L)`,
and `V̇ = ∫ P^k f∗ ≥ m_L (w - a + (v - w)/4)`. Here `w = V`. In `θ`-units this is
`s² V̇ ≥ m_L (w - a + (v - w)/4)`. -/
def Chord1622 : Prop :=
  ∀ θ₀ c₀ v, GainDir θ₀ c₀ v →
    Moments.mL (θ₀ - c₀.2.1 - c₀.1) *
        (VP (θ₀, c₀) + cos θ₀ + (vP (θ₀, c₀) - VP (θ₀, c₀)) / 4) ≤
      sin θ₀ ^ 2 * fderiv ℝ VP (θ₀, c₀) v

/-- **The available length (16.23)**: `(ℓ̇∗ - ξ∗)/s² ≤ y/(1 + y)` with `y = (v - 1)/2`, from the
two projections of the phase equations (16.4), `SineMomentV` and (16.10). In `θ`-units this is
`(1 - 2Φ̇) + ṗ ≤ y/(1 + y)`. -/
def Phase1623 : Prop :=
  ∀ θ₀ c₀ v, GainDir θ₀ c₀ v →
    1 - 2 * v.2.1 + fderiv ℝ pP (θ₀, c₀) v ≤
      (vP (θ₀, c₀) - 1) / 2 / (1 + (vP (θ₀, c₀) - 1) / 2)

/-- **The kernel bound (16.8)**: `k_L ≤ L m_L/2`. -/
def KLmL1608 : Prop :=
  ∀ L : ℝ, 0 < L → L ≤ 0.966 → Moments.kL L ≤ L * Moments.mL L / 2

end AngledSofa.FiveSofa.L1621
