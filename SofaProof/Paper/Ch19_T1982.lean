import SofaProof.Obtuse.PatternI.Thm1982
import SofaProof.Obtuse.PatternI.Lem1433
import SofaProof.Paper.Ch21Lem2111

/-!
# Theorem 19.8.2 (`µ*_I < T` above `θc`), as printed

Suppose that `µ*_I(θc) = G(θc)` (Theorem 19.6.1 at the single angle `θc`). Then for every
`θ ∈ (θc, π)`, `µ*_I(θ) ≤ L(θc, θ)² T(θc) < T(θ)`.

Here `G(θc) = |G_θc|` and `L(ϕ, θ) = cos((2ϕ − θ)/4)/cos(θ/4)` (`PatternI.Lfac`, Lemma 19.8.1).
The two inequalities are `PatternI.muI_le_L_sq` and `PatternI.L_sq_mul_lt`; this file combines
them with the proved inputs: Lemma 14.3.3 (`PatternI.lem1433`), the crossing
`G(θc) = T(θc)` (Theorem 13.6.5, `Ch21.obtuseLower`), and `2π/3 < θc < π`
(Theorem 13.6.1(e), `ThreePhaseMatch.g3StrictAnti`).

## Main results

* `AngledSofa.Obtuse.PatternI.thm1982_full`: **Theorem 19.8.2**, both inequalities.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Obtuse
open scoped ENNReal

/-- **Theorem 19.8.2** (`µ*_I < T` above `θc`). If `µ*_I(θc) = G(θc)`, then for every
`θ ∈ (θc, π)`, `µ*_I(θ) ≤ L(θc, θ)² T(θc) < T(θ)`. -/
theorem thm1982_full (hmu : muI θc = volume (Gobtuse θc)) {θ : ℝ} (hcθ : θc < θ)
    (hθ : θ < π) :
    muI θ ≤ ENNReal.ofReal (Lfac θc θ ^ 2 * Tarea θc) ∧
      ENNReal.ofReal (Lfac θc θ ^ 2 * Tarea θc) < ENNReal.ofReal (Tarea θ) := by
  have hpi := pi_pos
  have hc0 := two_pi_div_three_lt_θc ThreePhaseMatch.g3StrictAnti
  have hc1 := θc_lt_pi Ch21.po
  have hmu' : muI θc = ENNReal.ofReal (Tarea θc) := by
    rw [hmu, Ch21.obtuseLower.crossing, Teardrop.obtuseBounds_tearArea' θc (by linarith) hc1]
  refine ⟨muI_le_L_sq (by linarith) hcθ hθ hmu', ?_⟩
  rw [ENNReal.ofReal_lt_ofReal_iff (Monotonicity.Tarea_pos (by linarith) hθ)]
  exact L_sq_mul_lt lem1433 hc0 hcθ hθ

end AngledSofa.Obtuse.PatternI
