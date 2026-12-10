import SofaProof.Obtuse.PartialII.Thm1852
import SofaProof.Obtuse.PartialII.PsiK
import SofaProof.Obtuse.PartialII.Thm1834
import SofaProof.Obtuse.PartialII.Translate

/-!
# Theorem 18.5.2: the maximum of `Q_ϰ`

Theorem 18.5.2 states: let `θ ∈ (π/2, π)`, `0 < ε < γ` and `ϰ = γ − ε`. For every `ϰ`-cap `K`,
translated horizontally so that `a_K(ϰ) = ½ cos ε`,
`Q_ϰ(K) = Q*_II(θ, ε) + Ψ_ϰ(y_K − y_{d*}) ≤ Q*_II(θ, ε)`.
Hence `|S| ≤ Q*_II(θ, ε)` for every full `S ∈ U_ϰ`.

`thm1852_full` states all of this at once, from proved results only:
* the identity `qK_identity`, with `η = y_K − y_{d*}` (`etaK1`, `etaK2`) in `𝒴_ϰ`;
* `Ψ_ϰ(η) ≤ 0` (Theorem 17.7.3 for a partial turn, `psiKNonpos`);
* the bound `Q_ϰ(K) ≤ Q*_II(θ, ε)`;
* the horizontal normalization: every `ϰ`-cap has a horizontal translate that is a `ϰ`-cap with
  `a(ϰ) = ½ cos ε` and the same `Q_ϰ`, so the bound holds for every `ϰ`-cap;
* the final sentence `|S| ≤ Q*_II(θ, ε)` for every full `S ∈ U_ϰ` (through Theorem 18.3.4,
  `thm1834`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PartialQ.T1852

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PartialQ

/-- **Theorem 18.5.2** (the maximum of `Q_ϰ`), the full printed statement. -/
theorem thm1852_full {θ ε : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ) :
    (∀ K : Set ℝ², IsCapK θ (π - θ - ε) K → dataA K θ (π - θ - ε) = 1 / 2 * cos ε →
      QK K θ (π - θ - ε) = QstarII θ ε + PsiK θ ε (etaK1 K θ ε) (etaK2 K θ ε) ∧
      Concavity.LipI (π - θ - ε) (etaK1 K θ ε) ∧ Concavity.LipI (π - θ - ε) (etaK2 K θ ε) ∧
      etaK2 K θ ε 0 = 0 ∧
      sin ε * etaK1 K θ ε (π - θ - ε) + cos ε * etaK2 K θ ε (π - θ - ε) = 0 ∧
      PsiK θ ε (etaK1 K θ ε) (etaK2 K θ ε) ≤ 0 ∧
      QK K θ (π - θ - ε) ≤ QstarII θ ε) ∧
    (∀ K : Set ℝ², IsCapK θ (π - θ - ε) K → ∃ x₀ : ℝ,
      IsCapK θ (π - θ - ε) ((· + !₂[x₀, 0]) '' K) ∧
      dataA ((· + !₂[x₀, 0]) '' K) θ (π - θ - ε) = 1 / 2 * cos ε ∧
      QK ((· + !₂[x₀, 0]) '' K) θ (π - θ - ε) = QK K θ (π - θ - ε) ∧
      QK K θ (π - θ - ε) ≤ QstarII θ ε) ∧
    (∀ S : Set ℝ², S ∈ classU θ (π - θ - ε) → IsFullU θ (π - θ - ε) S →
      volume S ≤ ENNReal.ofReal (QstarII θ ε)) := by
  have hpi := pi_pos
  have hκ0 : 0 < π - θ - ε := by linarith
  have hκ1 : π - θ - ε < π - θ := by linarith
  have e : π - θ - (π - θ - ε) = ε := by ring
  have h1852 := thm1852_of psiKNonpos
  refine ⟨?_, ?_, ?_⟩
  · intro K hK hnorm
    obtain ⟨hid, l1, l2, hz, hn⟩ := qK_identity h0 h1 hε0 hε1 hK hnorm
    have hP := psiKNonpos θ h0 h1 ε hε0 hε1 _ _ l1 l2 hz hn
    exact ⟨hid, l1, l2, hz, hn, hP, by rw [hid]; linarith⟩
  · intro K hcap
    set κ := π - θ - ε with hκ
    have hs : 0 < sin (θ + κ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    set x₀ := (1 / 2 * cos (π - θ - κ) - dataA K θ κ) / sin (θ + κ)
    have hv : (!₂[x₀, 0] : ℝ²) 1 = 0 := by simp
    have hK' := hcap.translate hv
    have hA : dataA ((· + !₂[x₀, 0]) '' K) θ κ = 1 / 2 * cos (π - θ - κ) := by
      rw [dataA_translate hcap.nonempty (hcap.bdd ⟨hκ0.le, le_rfl⟩).1, inner_eq, e1_zero, e1_one]
      simp only [x₀]
      simp
      field_simp
      ring
    have hT := qKTranslate θ h0 h1 κ hκ0 hκ1 K hcap x₀
    rw [hκ, e] at hA
    refine ⟨x₀, hK', hA, hT, ?_⟩
    have := h1852 θ h0 h1 κ hκ0 hκ1 _ hK' (by rw [hκ, e]; exact hA)
    rw [hT, hκ, e] at this
    exact this
  · intro S hU hF
    have := volume_le_of_isFullU thm1834 h1852 qKTranslate h0 h1 hκ0 hκ1 hU hF
    rwa [e] at this

end AngledSofa.Obtuse.PartialQ.T1852
