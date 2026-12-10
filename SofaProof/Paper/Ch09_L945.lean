import SofaProof.Acute.Triples

/-!
# Lemma 9.4.5 (Monotonicity on the tails)

For `0 < θ ≤ π/2` (the range of the geometric comparison of Chapter 9), a θ-cap `K` satisfying
the injectivity condition (Definition 9.4.1, `IsCapθ θ θ K` and `InjCond θ K`) and a cut
`0 < φ < θ`, put `H̆^R = H^b_K(φ)` and `H̆^L = H^d_K(θ − φ)`. **Lemma 9.4.5** says:

1. `t ↦ q_K(t) · u_{α(φ)}` is strictly decreasing on `[φ, θ]`. For `t ∈ (φ, θ]`,
   `q_K(t) ∉ H̆^R` and `H̆^R ∩ W_K(t) = H̆^R ∖ H^b_K(t)`.
2. `t ↦ q_K(t) · u_{β(θ−φ)}` is strictly increasing on `[0, θ − φ]`. For `t ∈ [0, θ − φ)`,
   `q_K(t) ∉ H̆^L` and `H̆^L ∩ W_K(t) = H̆^L ∖ H^d_K(t)`.

The chapter fixes `φ ∈ (0, θ/2)`; the proof needs only `0 < φ < θ`, so the lemma is stated for
that range. The monotonicity is `Acute.InjCond.strictAntiOn_innerC_al`,
`Acute.InjCond.strictMonoOn_innerC_be` (`Acute/Triples.lean`), and the cone inequalities are
`Acute.inner_le_of_cone_al`, `Acute.inner_le_of_cone_be`. Here `H^b_K(t) = Acute.hpB θ K t`,
`H^d_K(t) = Acute.hpD K t`, `W_K(t) = Acute.wedgeS θ K t` and `q_K = Acute.innerC θ K`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa
open AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ φ : ℝ} {K : Set ℝ²}

/-- **Lemma 9.4.5 (1)** (monotonicity on the right tail). For `0 < θ ≤ π/2`, a θ-cap `K` with
the injectivity condition and `0 < φ < θ`: `t ↦ q_K(t) · u_{α(φ)}` is strictly decreasing on
`[φ, θ]`, and for `t ∈ (φ, θ]`, `q_K(t) ∉ H̆^R = H^b_K(φ)` and
`H̆^R ∩ W_K(t) = H̆^R ∖ H^b_K(t)`. -/
theorem lemma945_right (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) (hI : InjCond θ K)
    (hφ0 : 0 < φ) (hφθ : φ < θ) :
    StrictAntiOn (fun t => ⟪innerC θ K t, u (al θ φ)⟫) (Icc φ θ) ∧
      ∀ t ∈ Ioc φ θ, innerC θ K t ∉ hpB θ K φ ∧
        hpB θ K φ ∩ wedgeS θ K t = hpB θ K φ \ hpB θ K t := by
  have hS : Setup θ θ := Setup.self hθ0 hθ1
  have hsn := hS.sin_pos
  have hc1 : 1 + cos θ ≠ 0 :=
    by linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ1⟩]
  have hA := hI.strictAntiOn_innerC_al hK hS hφ0 hφθ
  have hq : ∀ t ∈ Ioc φ θ, ⟪innerC θ K t, u (al θ φ)⟫ < supportFn K (al θ φ) - 1 := by
    intro t ht
    have h := hA ⟨le_rfl, hφθ.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    simp only at h
    rwa [inner_innerC_u_al hsn.ne' hc1] at h
  refine ⟨hA, fun t ht => ⟨fun hmem => ?_, ?_⟩⟩
  · have := hq t ht
    simp only [hpB, mem_ofPred_eq] at hmem
    linarith
  · ext p
    simp only [mem_inter_iff, mem_sdiff, wedgeS, hpLt, hpB, mem_ofPred_eq, not_le]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      by_contra h3
      rw [not_lt] at h3
      have h4 := inner_le_of_cone_al hS hφ0.le ht.1.le ht.2 h3 h2
      linarith [hq t ht]

/-- **Lemma 9.4.5 (2)** (monotonicity on the left tail). For `0 < θ ≤ π/2`, a θ-cap `K` with
the injectivity condition and `0 < φ < θ`: `t ↦ q_K(t) · u_{β(θ−φ)}` is strictly increasing on
`[0, θ − φ]`, and for `t ∈ [0, θ − φ)`, `q_K(t) ∉ H̆^L = H^d_K(θ − φ)` and
`H̆^L ∩ W_K(t) = H̆^L ∖ H^d_K(t)`. -/
theorem lemma945_left (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) (hI : InjCond θ K)
    (hφ0 : 0 < φ) (hφθ : φ < θ) :
    StrictMonoOn (fun t => ⟪innerC θ K t, u (be (θ - φ))⟫) (Icc 0 (θ - φ)) ∧
      ∀ t ∈ Ico 0 (θ - φ), innerC θ K t ∉ hpD K (θ - φ) ∧
        hpD K (θ - φ) ∩ wedgeS θ K t = hpD K (θ - φ) \ hpD K t := by
  have hS : Setup θ θ := Setup.self hθ0 hθ1
  have hsn := hS.sin_pos
  have hc1 : 1 + cos θ ≠ 0 :=
    by linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ1⟩]
  have hM := hI.strictMonoOn_innerC_be hK hS hφ0 hφθ
  have hq : ∀ t ∈ Ico 0 (θ - φ),
      ⟪innerC θ K t, u (be (θ - φ))⟫ < supportFn K (be (θ - φ)) - 1 := by
    intro t ht
    have h := hM ⟨ht.1, ht.2.le⟩ ⟨by linarith [ht.1, ht.2], le_rfl⟩ ht.2
    simp only at h
    rwa [inner_innerC_u_be hsn.ne' hc1] at h
  refine ⟨hM, fun t ht => ⟨fun hmem => ?_, ?_⟩⟩
  · have := hq t ht
    simp only [hpD, mem_ofPred_eq] at hmem
    linarith
  · ext p
    simp only [mem_inter_iff, mem_sdiff, wedgeS, hpLt, hpD, mem_ofPred_eq, not_le]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, h2⟩
      by_contra h3
      rw [not_lt] at h3
      have h4 := inner_le_of_cone_be hS ht.1 ht.2.le (by linarith) h3 h2
      linarith [hq t ht]

/-- **Lemma 9.4.5**, both parts together, as printed. -/
theorem lemma945 (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) (hI : InjCond θ K)
    (hφ0 : 0 < φ) (hφθ : φ < θ) :
    (StrictAntiOn (fun t => ⟪innerC θ K t, u (al θ φ)⟫) (Icc φ θ) ∧
      ∀ t ∈ Ioc φ θ, innerC θ K t ∉ hpB θ K φ ∧
        hpB θ K φ ∩ wedgeS θ K t = hpB θ K φ \ hpB θ K t) ∧
    (StrictMonoOn (fun t => ⟪innerC θ K t, u (be (θ - φ))⟫) (Icc 0 (θ - φ)) ∧
      ∀ t ∈ Ico 0 (θ - φ), innerC θ K t ∉ hpD K (θ - φ) ∧
        hpD K (θ - φ) ∩ wedgeS θ K t = hpD K (θ - φ) \ hpD K t) :=
  ⟨lemma945_right hθ0 hθ1 hK hI hφ0 hφθ, lemma945_left hθ0 hθ1 hK hI hφ0 hφθ⟩

end AngledSofa.Paper
