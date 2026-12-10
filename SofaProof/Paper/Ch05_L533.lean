import SofaProof.Acute.CapMirror

/-!
# Lemma 5.3.3 (mirror symmetry), as printed

**Lemma 5.3.3.** If `K` is an ω-cap, so is `RK`, and `a_{RK}(t) = b_K(ω − t)`,
`b_{RK}(t) = a_K(ω − t)`, `W_{RK}(t) = R W_K(ω − t)`, `q_{RK}(t) = R q_K(ω − t)`,
`N(RK) = R N(K)`.

`lemma533` (`Acute/CapMirror.lean`) proves the cap, support and niche identities. This file adds
the wedge identity `wedgeS_mirrorθ` (the set form of `mirrorθ_mem_wedgeS_iff`) and the inner
corner identity `innerC_mirrorθ`, and collects all five in `lemma533_full`.

The standing range is that of Part II, `Setup θ ω` (`0 < ω ≤ θ ≤ π/2`). The support, wedge and
niche identities hold for every set `K` and all `θ, ω`; the corner identity needs only
`sin θ ≠ 0` and `1 + cos θ ≠ 0`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa
open scoped RealInnerProductSpace

/-- **Lemma 5.3.3**: `W_{RK}(t) = R W_K(ω − t)`, for any set `K` and any `t`. -/
theorem wedgeS_mirrorθ (θ ω : ℝ) (K : Set ℝ²) (t : ℝ) :
    wedgeS θ (mirrorθ θ ω '' K) t = mirrorθ θ ω '' wedgeS θ K (ω - t) := by
  ext p
  rw [mem_mirrorθ_image, mirrorθ_mem_wedgeS_iff]

/-- **Lemma 5.3.3**: `q_{RK}(t) = R q_K(ω − t)`, for any set `K` and any `t`, when
`sin θ ≠ 0` and `1 + cos θ ≠ 0`. -/
theorem innerC_mirrorθ {θ : ℝ} (hθ : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (ω : ℝ) (K : Set ℝ²)
    (t : ℝ) : innerC θ (mirrorθ θ ω '' K) t = mirrorθ θ ω (innerC θ K (ω - t)) := by
  have e1 : al θ ω + π / 2 - al θ t = be (ω - t) := by simp only [al, be]; ring
  have e2 : al θ ω + π / 2 - be t = al θ (ω - t) := by simp only [al, be]; ring
  refine eq_of_inner_u_al_u_be (t := t) hθ ?_ ?_
  · rw [inner_innerC_u_al hθ hc, inner_mirrorθ_u', e1, inner_innerC_u_be hθ hc,
      (supportFn_mirrorθ_al_be K t).1]
  · rw [inner_innerC_u_be hθ hc, inner_mirrorθ_u', e2, inner_innerC_u_al hθ hc,
      (supportFn_mirrorθ_al_be K t).2]

/-- **Lemma 5.3.3** (mirror symmetry), as printed: if `K` is an ω-cap, so is `RK`, and for
every `t`, `a_{RK}(t) = b_K(ω − t)`, `b_{RK}(t) = a_K(ω − t)`, `W_{RK}(t) = R W_K(ω − t)`,
`q_{RK}(t) = R q_K(ω − t)`; moreover `N(RK) = R N(K)`. Range: `Setup θ ω`. -/
theorem lemma533_full {θ ω : ℝ} {K : Set ℝ²} (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    IsCapθ θ ω (mirrorθ θ ω '' K) ∧
    (∀ t, supportFn (mirrorθ θ ω '' K) (al θ t) = supportFn K (be (ω - t)) ∧
      supportFn (mirrorθ θ ω '' K) (be t) = supportFn K (al θ (ω - t)) ∧
      wedgeS θ (mirrorθ θ ω '' K) t = mirrorθ θ ω '' wedgeS θ K (ω - t) ∧
      innerC θ (mirrorθ θ ω '' K) t = mirrorθ θ ω (innerC θ K (ω - t))) ∧
    nicheθ θ ω (mirrorθ θ ω '' K) = mirrorθ θ ω '' nicheθ θ ω K := by
  have hθ : sin θ ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hs.θ_pos (by linarith [hs.θ_le, pi_pos])).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_nonneg_of_mem_Icc ⟨by linarith [hs.θ_pos, pi_pos], hs.θ_le⟩
    linarith
  obtain ⟨h1, h2, h3⟩ := lemma533 θ ω K hs hK
  exact ⟨h1, fun t => ⟨(h2 t).1, (h2 t).2, wedgeS_mirrorθ θ ω K t,
    innerC_mirrorθ hθ hc ω K t⟩, h3⟩

end AngledSofa.Acute
