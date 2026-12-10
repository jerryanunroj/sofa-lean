import SofaProof.FivePhase.BoundaryGap

/-!
# Lemma A.3.1: the endpoint gap from the two moments, for every `θ` with `2 L ≤ θ ≤ π / 2`

Lemma A.3.1 ("Endpoint gap from the two moments") states: let `0 < L ≤ θ / 2 ≤ π / 4`,
`u ≥ 0` and `z(x) ≥ min {1, (1 + u + x) / 2}` on `[0, L]`. Suppose that the kernels `K_L`,
`W_L` of the linearized matching equations satisfy, for some `ξ ≥ 0`,
`u + ξ ≥ ∫_0^L K_L z` and `1 - V ≥ ∫_0^L (1 - W_L) z + ξ`. Then `V < cos θ + θ - L`.

`FivePhase.endpoint_gap` proves the case `θ = 2 L`. The printed proof reduces to it: "As
`θ + cos θ` increases, it suffices to take `θ = 2 L`." Here we carry out that reduction, so
`lemmaA31` is the printed statement for every admissible `θ`.

The kernels are those of the linearized matching equations (16.2):
`K_L(x) = sin x - (1 - cos x) cot (L / 2)` (`FivePhase.kernelK`) and
`1 - W_L(x) = (1 - cos x) / (1 - cos L)`.
-/

noncomputable section

namespace AngledSofa.Paper.LA31

open MeasureTheory Real Set FivePhase

/-- `θ ↦ θ + cos θ` is monotone: `a + cos a ≤ b + cos b` for `a ≤ b`. -/
theorem add_cos_le_add_cos {a b : ℝ} (hab : a ≤ b) : a + cos a ≤ b + cos b := by
  have h := abs_cos_sub_cos_le a b
  rw [abs_sub_comm a b, abs_of_nonneg (by linarith : 0 ≤ b - a)] at h
  linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- **Lemma A.3.1** (Endpoint gap from the two moments), as printed: for
`0 < L ≤ θ / 2 ≤ π / 4`, `u ≥ 0`, `ξ ≥ 0` and `z ≥ min {1, (1 + u + x) / 2}` on `[0, L]`, the two
moment inequalities `∫_0^L K_L z ≤ u + ξ` and `∫_0^L (1 - W_L) z + ξ ≤ 1 - V` imply
`V < cos θ + θ - L`. (The integrability of `z` on `[0, L]` is implicit in the printed
statement.) -/
theorem lemmaA31 {θ L u ξ V : ℝ} {z : ℝ → ℝ} (hL₀ : 0 < L) (hLθ : L ≤ θ / 2)
    (hθ : θ / 2 ≤ π / 4) (hu : 0 ≤ u) (hξ : 0 ≤ ξ) (hz : IntervalIntegrable z volume 0 L)
    (hzb : ∀ x ∈ Icc 0 L, min 1 ((1 + u + x) / 2) ≤ z x)
    (hK : ∫ x in (0 : ℝ)..L, kernelK L x * z x ≤ u + ξ)
    (hW : (∫ x in (0 : ℝ)..L, (1 - cos x) / (1 - cos L) * z x) + ξ ≤ 1 - V) :
    V < cos θ + θ - L := by
  have h := endpoint_gap hL₀ (by linarith) hu hξ hz hzb hK hW
  have hm := add_cos_le_add_cos (by linarith : 2 * L ≤ θ)
  linarith

end AngledSofa.Paper.LA31
