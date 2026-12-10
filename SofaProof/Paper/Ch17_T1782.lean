import SofaProof.Paper.Ch17_T1701

/-!
# Theorem 17.8.2 (optimality of the teardrop among sets of full height), as printed

"Let `θ ∈ (π/2, π)`, and let `S ∈ S_II` meet both lines of the strip `P`. Then `|S| ≤ T(θ)`,
with equality if and only if `S = T_θ + (x₀, 1/2)` for some `x₀ ∈ ℝ`. More generally,
`A(K) ≤ T(θ)` for every cap `K` of full height that satisfies (C), with equality only if `K` is a
horizontal translate of `K_T`."

The repository's `Thm1782` (`FullHeight.lean`, proved by `thm1782_of` from the proved steps)
has the bound and the "only if". Here:

* `thm1782_full`: the first sentence with "if and only if" (the converse is
  `volume_translate_teardrop`);
* `thm1782_cap`: the "more generally" statement for caps, from Theorem 17.4.2 (`thm1742`,
  `A(K) ≤ Q_II(K)`) and Theorem 17.8.1 (`Identity.thm1781`, `Q_II(K) ≤ T(θ)` with equality only
  for translates of `K_T`), as in the printed proof.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped ENNReal

/-- Theorem 17.8.2 (`Thm1782`) from its proved steps. -/
theorem thm1782_proved : Thm1782 := thm1782_of thm1742 lem1732b Identity.thm1781 prop1761d

/-- **Theorem 17.8.2**, first sentence: for `θ ∈ (π/2, π)` and `S ∈ S_II` meeting both lines of
`P`, `|S| ≤ T(θ)`, with equality if and only if `S = T_θ + (x₀, 1/2)` for some `x₀`. -/
theorem thm1782_full {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {S : Set ℝ²} (hS : S ∈ classII θ)
    (hb : ∃ p ∈ S, p 1 = 0) (ht : ∃ p ∈ S, p 1 = 1) :
    volume S ≤ ENNReal.ofReal (Tarea θ) ∧
      (volume S = ENNReal.ofReal (Tarea θ) ↔ ∃ x₀ : ℝ, S = (· + !₂[x₀, 1 / 2]) '' teardrop θ) := by
  obtain ⟨hle, honly⟩ := thm1782_proved θ h0 h1 S hS hb ht
  refine ⟨hle, honly, ?_⟩
  rintro ⟨x₀, rfl⟩
  exact volume_translate_teardrop θ x₀ h0.le h1

/-- **Theorem 17.8.2**, "more generally": for `θ ∈ (π/2, π)`, every cap `K` of full height that
satisfies (C) has `A(K) ≤ T(θ)`, with equality only if `K` is a horizontal translate of `K_T`. -/
theorem thm1782_cap {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsCapII θ K)
    (hFH : IsFullHeight K) (hC : CondC K θ) :
    areaII K θ ≤ ENNReal.ofReal (Tarea θ) ∧
      (areaII K θ = ENNReal.ofReal (Tarea θ) →
        ∃ x₀ : ℝ, K = (· + !₂[x₀, 0]) '' capT θ) := by
  have hA := thm1742 θ h0 h1 K hK hFH hC
  obtain ⟨hQ, hQeq⟩ := Identity.thm1781 θ h0 h1 K hK hFH
  refine ⟨hA.trans (ENNReal.ofReal_le_ofReal hQ), fun heq => hQeq ?_⟩
  have hT := Monotonicity.Tarea_pos h0.le h1
  have hle : ENNReal.ofReal (Tarea θ) ≤ ENNReal.ofReal (QII K θ) := heq ▸ hA
  have hQpos : 0 < QII K θ := by
    by_contra hn
    push Not at hn
    rw [ENNReal.ofReal_of_nonpos hn, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  exact le_antisymm hQ ((ENNReal.ofReal_le_ofReal_iff hQpos.le).1 hle)

end AngledSofa.Obtuse
