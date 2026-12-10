import SofaProof.Acute.P723Main
import SofaProof.Acute.PolyCells

/-!
# Proposition 7.2.3 (Discrete inequality), for all `t ∈ {0} ∪ Θ_n`

"Let `k_θ(x) = Λ((x − τ)/s)`. For each `t ∈ {0} ∪ Θ_n`,
`σ_K({α(t)}) ≤ k_θ(g⁺(t)) δ + d_K(α(t))⁺ + O_{θ,D}(δ²)`, where the defect at `t = 0` is taken to
be zero."

The repository's `Acute.prop723 : Acute.Prop723` covers the nodes `t ∈ Θ_n`. This file adds the
case `t = 0` ("For `t = 0` the left side is zero"): the arc `(−π/2, α(0)]` carries no mass of
`σ_K` for a polygon cap (`SideLimit.sigmaK_Ioc_al_zero`), so `σ_K({α(0)}) = 0`, while the right
side is nonnegative since `Λ ≥ 0`. The constant `C` of the `O(δ²)` term of `Acute.prop723` is
replaced by `max C 0`, so that the error term is nonnegative; the bound at the nodes still holds.

The setting is that of `Acute.Prop723`: `Setup θ ω` (`0 < ω ≤ θ ≤ π/2`), a polygon ω-cap `K`
with the uniform angle set `Θ_n` (step `δ = ω/n`), contained in the ball of radius `R`
(the `D` of `O_{θ,D}`).

## Main results

* `Ch07P723Z.edgeLength_al_zero`: `σ_K({α(0)}) = 0` for a polygon cap.
* `Ch07P723Z.prop723_full`: **Proposition 7.2.3** for every `t ∈ {0} ∪ Θ_n`.
-/

noncomputable section

namespace AngledSofa.Acute.Ch07P723Z

open Real Set Sofa MeasureTheory

/-- `Λ ≥ 0`. -/
theorem Λ_nonneg (x : ℝ) : 0 ≤ Λ x := (abs_nonneg x).trans (le_max_left _ _)

/-- For a polygon ω-cap with angle set `Θ_n`, `σ_K({α(0)}) = 0` ("For `t = 0` the left side is
zero"). -/
theorem edgeLength_al_zero {θ ω : ℝ} {n : ℕ} {K : Set ℝ²} (hs : Setup θ ω)
    (hK : IsPolyCapθ θ ω (uniformAngles ω n) K) : edgeLength K (al θ 0) = 0 := by
  have := hs.θ_pos; have := hs.θ_le
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have hx : -(π / 2) < al θ 0 - 1 := by simp only [al]; linarith [pi_gt_three]
  have h0 := SideLimit.sigmaK_Ioc_al_zero hs hK hx
  have hsub : ({al θ 0} : Set ℝ) ⊆ Ioc (al θ 0 - 1) (al θ 0) := by
    intro x hx'; rw [mem_singleton_iff] at hx'; subst hx'; exact ⟨by linarith, le_rfl⟩
  have h1 : sigmaK K {al θ 0} = 0 := le_antisymm (h0 ▸ measure_mono hsub) (zero_le)
  rw [sigmaK_singleton hKc hne] at h1
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h1) (edgeLength_nonneg hKc hne _)

/-- **Proposition 7.2.3** (Discrete inequality), for every `t ∈ {0} ∪ Θ_n`, with the defect at
`t = 0` taken to be zero:
`σ_K({α(t)}) ≤ k_θ(g⁺(t)) δ + d_K(α(t))⁺ + C δ²`, `δ = ω/n`, with `C` depending on `θ, ω, R`. -/
theorem prop723_full :
    ∀ θ ω, Setup θ ω → ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ (n : ℕ) (K : Set ℝ²), N ≤ n → 1 < n →
      IsPolyCapθ θ ω (uniformAngles ω n) K → (∀ p ∈ K, ‖p‖ ≤ R) →
      ∀ t ∈ insert 0 (uniformAngles ω n),
        edgeLength K (al θ t) ≤ kθ θ (armGp θ K t) * (ω / n) +
          (if t = 0 then 0 else max (defectθ θ ω (uniformAngles ω n) K (al θ t)) 0) +
          C * (ω / n) ^ 2 := by
  intro θ ω hs R
  obtain ⟨C, N, hC⟩ := prop723 θ ω hs R
  refine ⟨max C 0, N, fun n K hN hn hK hR t ht => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδ : 0 < ω / n := div_pos hs.ω_pos hn0
  have hCδ : C * (ω / n) ^ 2 ≤ max C 0 * (ω / n) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hk : 0 ≤ kθ θ (armGp θ K t) * (ω / n) := mul_nonneg (Λ_nonneg _) hδ.le
  have hC0 : 0 ≤ max C 0 * (ω / n) ^ 2 := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  rcases Finset.mem_insert.1 ht with rfl | ht'
  · rw [if_pos rfl, edgeLength_al_zero hs hK]
    linarith
  · have hne : t ≠ 0 := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht'
      have hi0 : (0 : ℝ) < i := by exact_mod_cast (Finset.mem_Ioo.1 hi).1
      exact (div_pos (mul_pos hi0 hs.ω_pos) hn0).ne'
    rw [if_neg hne]
    have := hC n K hN hn hK hR t ht'
    linarith

end AngledSofa.Acute.Ch07P723Z
