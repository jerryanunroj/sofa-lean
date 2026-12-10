import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The polynomial inequalities behind `GerverLengthGap` (Section 16.4.3)

`GapMain.lean` excludes a Gerver-type root with `L = θ₂/2`. It parametrizes
`𝖺 = 2r/(1 + r²)`, `s = (1 - r²)/(1 + r²)` (so `r = tan ((θ - π/2)/2)`). After the moment
bounds of Section 16.1 and Taylor bounds, the exclusion comes down to two explicit polynomial
inequalities on `0 ≤ r ≤ 113/625`:

* `M1_pos`: `M1 r t > 0` for `0 ≤ t ≤ Tq r` (the phase angle `φ` below the threshold `Tq r`);
* `P3_pos`: `P3 r > 0` (the phase angle above `Tq r`).

Both are proved by Bernstein certificates. After the substitutions `r = (113/625) ρ` and
`t = Tq r · y`, every Bernstein coefficient on `[0, 1]` (respectively `[0, 1]²`) is positive,
and `linarith` finds the certificate from the nonnegative Bernstein basis polynomials.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace Gap

/-- `1 + r²`, so that `𝖺 = 2r/A2`, `s = S2/A2`. -/
def A2 (r : ℝ) : ℝ := 1 + r ^ 2

/-- `1 - r²`. -/
def S2 (r : ℝ) : ℝ := 1 - r ^ 2

/-- The bound `θ - L ≤ Dm r` on `θ - L`, with `L ≥ π/4 + 0.1699` and
`θ ≤ π/2 + 2r - 0.65 r³`. -/
def Dm (r : ℝ) : ℝ := 1231 / 2000 + 2 * r - 13 / 20 * r ^ 3

/-- The Taylor upper bound `sin t ≤ t - t³/6 + t⁵/120`. -/
def S5 (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120

/-- `S2² · (1 - w x + w² x²/2)` with `w = 𝖺/s = 2r/S2`. -/
def Cp (r x : ℝ) : ℝ := S2 r ^ 2 - 2 * r * x * S2 r + 2 * r ^ 2 * x ^ 2

/-- `S2³ · (x/s) (1 - w x/2 + w² x²/6)`. -/
def Gp (r x : ℝ) : ℝ := x * A2 r * (S2 r ^ 2 - r * x * S2 r + 2 / 3 * r ^ 2 * x ^ 2)

/-- `A2 · (s (1 - t²/2) + 𝖺 (t - t³/6))`, a lower bound for `A2 · sin (θ - t)`. -/
def denq (r t : ℝ) : ℝ := S2 r * (1 - t ^ 2 / 2) + 2 * r * (t - t ^ 3 / 6)

/-- `A2` times the upper bound `(1/2 + 𝖺) t²/2 + (2 s + 0.644 (1 - 𝖺)) S5 t - 𝖺` of
`s u sin (θ - t)` given by the phase equation. -/
def Np (r t : ℝ) : ℝ :=
  (A2 r / 2 + 2 * r) * t ^ 2 / 2 + (2 * S2 r + 161 / 250 * (A2 r - 2 * r)) * S5 t - 2 * r

/-- The case `φ ≤ Tq r`, with the denominators `A2² S2²` cleared. -/
def M1 (r t : ℝ) : ℝ :=
  2 / 3 * denq r t * S2 r ^ 3 - Np r t * Cp r (Dm r - 2 * t) * A2 r -
    denq r t * Gp r (Dm r - 2 * t)

/-- The threshold for the phase angle `φ`. -/
def Tq (r : ℝ) : ℝ := 8 / 125 + 37 / 50 * r

/-- The case `φ > Tq r`, with `u < 1/(6 (1 + 𝖺)) = A2/(6 (1 + r)²)`, denominators cleared. -/
def P3 (r : ℝ) : ℝ :=
  4 * (1 + r) ^ 2 * S2 r ^ 3 - A2 r * Cp r (Dm r - 2 * Tq r) * S2 r -
    6 * (1 + r) ^ 2 * Gp r (Dm r - 2 * Tq r)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
/-- The Bernstein certificate for `M1` on `[0, 1]²`. -/
theorem M1_pos_unit (ρ y : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (g0 : 0 ≤ y) (g1 : y ≤ 1) :
    0 < M1 (113 / 625 * ρ) (Tq (113 / 625 * ρ) * y) := by
  simp only [M1, A2, S2, Dm, S5, Cp, Gp, denq, Np, Tq]
  have h1' : 0 ≤ 1 - ρ := by linarith
  have g1' : 0 ≤ 1 - y := by linarith
  linarith [mul_nonneg (mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1' 17)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1' 17)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1' 17)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1' 17)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1' 17)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1' 17)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1' 17)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1' 17)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1' 16)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1' 16)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1' 16)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1' 16)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1' 16)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1' 16)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1' 16)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1' 16)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1' 15)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1' 15)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1' 15)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1' 15)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1' 15)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1' 15)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1' 15)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1' 15)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1' 14)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1' 14)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1' 14)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1' 14)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1' 14)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1' 14)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1' 14)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1' 14)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1' 13)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1' 13)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1' 13)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1' 13)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1' 13)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1' 13)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1' 13)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1' 13)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1' 12)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1' 12)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1' 12)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1' 12)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1' 12)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1' 12)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1' 12)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1' 12)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 6) (pow_nonneg h1' 11)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 6) (pow_nonneg h1' 11)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 6) (pow_nonneg h1' 11)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 6) (pow_nonneg h1' 11)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 6) (pow_nonneg h1' 11)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 6) (pow_nonneg h1' 11)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 6) (pow_nonneg h1' 11)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 6) (pow_nonneg h1' 11)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 7) (pow_nonneg h1' 10)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 7) (pow_nonneg h1' 10)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 7) (pow_nonneg h1' 10)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 7) (pow_nonneg h1' 10)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 7) (pow_nonneg h1' 10)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 7) (pow_nonneg h1' 10)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 7) (pow_nonneg h1' 10)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 7) (pow_nonneg h1' 10)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 8) (pow_nonneg h1' 9)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 8) (pow_nonneg h1' 9)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 8) (pow_nonneg h1' 9)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 8) (pow_nonneg h1' 9)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 8) (pow_nonneg h1' 9)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 8) (pow_nonneg h1' 9)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 8) (pow_nonneg h1' 9)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 8) (pow_nonneg h1' 9)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 9) (pow_nonneg h1' 8)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 9) (pow_nonneg h1' 8)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 9) (pow_nonneg h1' 8)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 9) (pow_nonneg h1' 8)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 9) (pow_nonneg h1' 8)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 9) (pow_nonneg h1' 8)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 9) (pow_nonneg h1' 8)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 9) (pow_nonneg h1' 8)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 10) (pow_nonneg h1' 7)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 10) (pow_nonneg h1' 7)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 10) (pow_nonneg h1' 7)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 10) (pow_nonneg h1' 7)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 10) (pow_nonneg h1' 7)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 10) (pow_nonneg h1' 7)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 10) (pow_nonneg h1' 7)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 10) (pow_nonneg h1' 7)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 11) (pow_nonneg h1' 6)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 11) (pow_nonneg h1' 6)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 11) (pow_nonneg h1' 6)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 11) (pow_nonneg h1' 6)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 11) (pow_nonneg h1' 6)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 11) (pow_nonneg h1' 6)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 11) (pow_nonneg h1' 6)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 11) (pow_nonneg h1' 6)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 12) (pow_nonneg h1' 5)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 12) (pow_nonneg h1' 5)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 12) (pow_nonneg h1' 5)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 12) (pow_nonneg h1' 5)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 12) (pow_nonneg h1' 5)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 12) (pow_nonneg h1' 5)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 12) (pow_nonneg h1' 5)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 12) (pow_nonneg h1' 5)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 13) (pow_nonneg h1' 4)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 13) (pow_nonneg h1' 4)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 13) (pow_nonneg h1' 4)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 13) (pow_nonneg h1' 4)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 13) (pow_nonneg h1' 4)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 13) (pow_nonneg h1' 4)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 13) (pow_nonneg h1' 4)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 13) (pow_nonneg h1' 4)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 14) (pow_nonneg h1' 3)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 14) (pow_nonneg h1' 3)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 14) (pow_nonneg h1' 3)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 14) (pow_nonneg h1' 3)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 14) (pow_nonneg h1' 3)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 14) (pow_nonneg h1' 3)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 14) (pow_nonneg h1' 3)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 14) (pow_nonneg h1' 3)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 15) (pow_nonneg h1' 2)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 15) (pow_nonneg h1' 2)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 15) (pow_nonneg h1' 2)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 15) (pow_nonneg h1' 2)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 15) (pow_nonneg h1' 2)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 15) (pow_nonneg h1' 2)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 15) (pow_nonneg h1' 2)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 15) (pow_nonneg h1' 2)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 16) (pow_nonneg h1' 1)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 16) (pow_nonneg h1' 1)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 16) (pow_nonneg h1' 1)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 16) (pow_nonneg h1' 1)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 16) (pow_nonneg h1' 1)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 16) (pow_nonneg h1' 1)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 16) (pow_nonneg h1' 1)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 16) (pow_nonneg h1' 1)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 17) (pow_nonneg h1' 0)) (mul_nonneg (pow_nonneg g0 0) (pow_nonneg g1' 7)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 17) (pow_nonneg h1' 0)) (mul_nonneg (pow_nonneg g0 1) (pow_nonneg g1' 6)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 17) (pow_nonneg h1' 0)) (mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1' 5)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 17) (pow_nonneg h1' 0)) (mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1' 4)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 17) (pow_nonneg h1' 0)) (mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1' 3)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 17) (pow_nonneg h1' 0)) (mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1' 2)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 17) (pow_nonneg h1' 0)) (mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1' 1)),
    mul_nonneg (mul_nonneg (pow_nonneg h0 17) (pow_nonneg h1' 0)) (mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1' 0))]

/-- **The first polynomial inequality**: `M1 r t > 0` for `0 ≤ r ≤ 113/625`, `0 ≤ t ≤ Tq r`. -/
theorem M1_pos {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 113 / 625) (ht0 : 0 ≤ t) (ht1 : t ≤ Tq r) :
    0 < M1 r t := by
  have hT : 0 < Tq r := by unfold Tq; linarith
  have h := M1_pos_unit (r / (113 / 625)) (t / Tq r) (by positivity)
    (by rw [div_le_one (by norm_num)]; exact hr1) (div_nonneg ht0 hT.le)
    (by rw [div_le_one hT]; exact ht1)
  rwa [mul_div_cancel₀ _ (by norm_num : (113 / 625 : ℝ) ≠ 0), mul_div_cancel₀ _ hT.ne'] at h

set_option maxHeartbeats 4000000 in
/-- The Bernstein certificate for `P3` on `[0, 1]`. -/
theorem P3_pos_unit (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : 0 < P3 (113 / 625 * ρ) := by
  simp only [P3, A2, S2, Dm, Cp, Gp, Tq]
  have h1' : 0 ≤ 1 - ρ := by linarith
  linarith [mul_nonneg (pow_nonneg h0 0) (pow_nonneg h1' 15),
    mul_nonneg (pow_nonneg h0 1) (pow_nonneg h1' 14),
    mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1' 13),
    mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1' 12),
    mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1' 11),
    mul_nonneg (pow_nonneg h0 5) (pow_nonneg h1' 10),
    mul_nonneg (pow_nonneg h0 6) (pow_nonneg h1' 9),
    mul_nonneg (pow_nonneg h0 7) (pow_nonneg h1' 8),
    mul_nonneg (pow_nonneg h0 8) (pow_nonneg h1' 7),
    mul_nonneg (pow_nonneg h0 9) (pow_nonneg h1' 6),
    mul_nonneg (pow_nonneg h0 10) (pow_nonneg h1' 5),
    mul_nonneg (pow_nonneg h0 11) (pow_nonneg h1' 4),
    mul_nonneg (pow_nonneg h0 12) (pow_nonneg h1' 3),
    mul_nonneg (pow_nonneg h0 13) (pow_nonneg h1' 2),
    mul_nonneg (pow_nonneg h0 14) (pow_nonneg h1' 1),
    mul_nonneg (pow_nonneg h0 15) (pow_nonneg h1' 0)]

/-- **The second polynomial inequality**: `P3 r > 0` for `0 ≤ r ≤ 113/625`. -/
theorem P3_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 113 / 625) : 0 < P3 r := by
  have h := P3_pos_unit (r / (113 / 625)) (by positivity)
    (by rw [div_le_one (by norm_num)]; exact hr1)
  rwa [mul_div_cancel₀ _ (by norm_num : (113 / 625 : ℝ) ≠ 0)] at h

end Gap

end FiveSofa

end AngledSofa
