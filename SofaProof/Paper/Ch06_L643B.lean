import SofaProof.Paper.Ch06_L643

/-!
# Lemma 6.4.3(2) as a real identity

`lemma643_2` (`Paper/Ch06_L643.lean`) states Lemma 6.4.3(2) as
`H¹(N_Θ(K) ∩ ℓ_φ) = ENNReal.ofReal (σ_K({φ + π}) − τ_K(φ))`, with `τ_K = tauPolyθ` the polyline
length of Definition 6.4.2. The truncation of `ENNReal.ofReal` at `0` would hide a negative
difference. Here we prove that it is harmless: `0 ≤ τ_K(φ) ≤ σ_K({φ + π})` for every `φ ∈ Φ`
(`tauPolyθ_le_edgeLength`), the `H¹` value is finite, and Lemma 6.4.3(2) holds as the real
identity `H¹(N_Θ(K) ∩ ℓ_φ) = σ_K({φ + π}) − τ_K(φ)` (`lemma643_2_real`, `lemma643_real`).

Here `σ_K({φ + π})` is `edgeLength K (φ + π)`, the length of the edge `e_K(φ + π)`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {Θ : Finset ℝ}

section

variable (hP : PolySetupθ θ ω Θ) {K : Set ℝ²}
include hP

/-- `τ_K(φ) ≥ 0`: it is a length (Definition 6.4.2). -/
theorem tauPolyθ_nonneg (φ : ℝ) : 0 ≤ tauPolyθ θ ω Θ hP.nonempty K φ :=
  ENNReal.toReal_nonneg

/-- For `φ ∈ Φ`, the polyline length `τ_K(φ)` is at most the length `σ_K({φ + π})` of the
bottom edge `e_K(φ + π)`. -/
theorem tauPolyθ_le_edgeLength (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφF : φ ∈ fanθFin θ ω) :
    tauPolyθ θ ω Θ hP.nonempty K φ ≤ edgeLength K (φ + π) := by
  have hφ : φ ∈ diamondθFin θ ω Θ := mem_diamondθFin_of_fan hφF
  have hpin : φ ∈ pinnedθ θ ω := by
    rcases mem_fanθFin.1 hφF with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [tauPolyθ_eq_tauθ hP hK hφ, tauθ, if_pos hpin]
  linarith [(ENNReal.toReal_nonneg : (0 : ℝ) ≤
    (Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩
      line φ (supportFn K φ - 1))).toReal)]

/-- **Lemma 6.4.3(2)**, as printed, as a real identity: for `φ ∈ Φ` and `ℓ_φ = ℓ(φ, 0)`,
`H¹(N_Θ(K) ∩ ℓ_φ) = H¹(∂N_Θ(K) ∩ ℓ_φ)`, this value is finite, and
`H¹(N_Θ(K) ∩ ℓ_φ) = σ_K({φ + π}) − τ_K(φ)` in `ℝ`, where `0 ≤ τ_K(φ) ≤ σ_K({φ + π})`. -/
theorem lemma643_2_real (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφF : φ ∈ fanθFin θ ω) :
    Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) =
        Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩ line φ 0) ∧
      Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) ≠ ⊤ ∧
      (Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0)).toReal =
        edgeLength K (φ + π) - tauPolyθ θ ω Θ hP.nonempty K φ ∧
      0 ≤ tauPolyθ θ ω Θ hP.nonempty K φ ∧
      tauPolyθ θ ω Θ hP.nonempty K φ ≤ edgeLength K (φ + π) := by
  obtain ⟨h1, h2⟩ := lemma643_2 hP hK hφF
  have hle := tauPolyθ_le_edgeLength hP hK hφF
  refine ⟨h1, by rw [h2]; exact ENNReal.ofReal_ne_top, ?_, tauPolyθ_nonneg hP φ, hle⟩
  rw [h2, ENNReal.toReal_ofReal (by linarith)]

/-- **Lemma 6.4.3**, as printed (both parts), with part (2) as a real identity
(`lemma643_2_real`) and `τ_K` the polyline length of Definition 6.4.2. -/
theorem lemma643_real (hK : IsPolyCapθ θ ω Θ K) :
    (∀ t ∈ Θ,
      (Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩
          line (al θ t) (supportFn K (al θ t) - 1)) =
        ENNReal.ofReal (tauPolyθ θ ω Θ hP.nonempty K (al θ t)) ∧
      ((frontier (polyNicheθ θ ω Θ K) ∩ line (al θ t) (supportFn K (al θ t) - 1)) \
        {p | ∃ l : ℝ, 0 ≤ l ∧ p = innerC θ K t - l • v (al θ t)}).Finite) ∧
      (Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩
          line (be t) (supportFn K (be t) - 1)) =
        ENNReal.ofReal (tauPolyθ θ ω Θ hP.nonempty K (be t)) ∧
      ((frontier (polyNicheθ θ ω Θ K) ∩ line (be t) (supportFn K (be t) - 1)) \
        {p | ∃ l : ℝ, 0 ≤ l ∧ p = innerC θ K t + l • v (be t)}).Finite)) ∧
    (∀ φ ∈ fanθFin θ ω,
      Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) =
          Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩ line φ 0) ∧
        Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) ≠ ⊤ ∧
        (Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0)).toReal =
          edgeLength K (φ + π) - tauPolyθ θ ω Θ hP.nonempty K φ ∧
        0 ≤ tauPolyθ θ ω Θ hP.nonempty K φ ∧
        tauPolyθ θ ω Θ hP.nonempty K φ ≤ edgeLength K (φ + π)) :=
  ⟨(lemma643 hP hK).1, fun _ hφ => lemma643_2_real hP hK hφ⟩

end

end AngledSofa.Paper
