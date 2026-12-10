import SofaProof.Obtuse.PatternI.S1961Defs

/-!
# Theorems 19.6.1 and 19.6.2 from their named steps

* `thm1961_of`: **Theorem 19.6.1** from `RefCut` (Proposition 19.5.9 with Theorem 19.4.8, and
  Corollary 19.3.5) and `G_θ ∈ S_I` (`gobtuseMem`, Theorems 13.6.1 and 13.6.3 with
  Lemma 16.6.1).
* `thm1962_of`: **Theorem 19.6.2** from `RefCut` (adding the rigidity step `Cor963Ref`) and
  `GobtuseFacts`. The support differences `x = v sin(θ − t)`, `y = −v sin t` say
  `h_K = h_{K*} + v cos` on `J`. A cap is determined by its supports on `J` in the strip `P`, so
  `K = K* + (v, 0)`, and the niche moves with the cap (`nicheI_translate`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ}

theorem inner_hvec_u (v ψ : ℝ) : ⟪(!₂[v, 0] : ℝ²), u ψ⟫ = v * cos ψ := by
  simp [inner_eq, u_coord_zero, u_coord_one]

/-- The support data on `[0, θ]` with the horizontal differences of a translation give the
supports on all of `J`. -/
theorem supports_J_of {K K' : Set ℝ²} {v : ℝ}
    (h : ∀ t ∈ Icc 0 θ, supportFn K (al θ t) = supportFn K' (al θ t) + v * sin (θ - t) ∧
      supportFn K (be t) = supportFn K' (be t) - v * sin t) :
    ∀ ψ ∈ Jθ θ, supportFn K ψ = supportFn K' ψ + v * cos ψ := by
  intro ψ hψ
  obtain ⟨h1, h2⟩ := hψ
  rcases le_total ψ (π / 2) with hle | hle
  · have ht : ψ - (π / 2 - θ) ∈ Icc 0 θ := ⟨by linarith, by linarith⟩
    have e : al θ (ψ - (π / 2 - θ)) = ψ := by simp only [al]; ring
    have := (h _ ht).1
    rw [e] at this
    have hs : sin (θ - (ψ - (π / 2 - θ))) = cos ψ := by
      rw [show θ - (ψ - (π / 2 - θ)) = π / 2 - ψ by ring, sin_pi_div_two_sub]
    rw [this, hs]
  · have ht : ψ - π / 2 ∈ Icc 0 θ := ⟨by linarith, by linarith⟩
    have e : be (ψ - π / 2) = ψ := by simp only [be]; ring
    have := (h _ ht).2
    rw [e] at this
    rw [this]
    have hs : sin (ψ - π / 2) = -cos ψ := by rw [sin_sub_pi_div_two]
    rw [hs]; ring

/-- A cap is determined by its supports on `J` in the strip: if `h_K = h_{K'} + v cos` on `J`,
then `K = K' + (v, 0)`. -/
theorem eq_translate_of_supports {K K' : Set ℝ²} (hK : IsCapI θ K) (hK' : IsCapI θ K') {v : ℝ}
    (h : ∀ ψ ∈ Jθ θ, supportFn K ψ = supportFn K' ψ + v * cos ψ) :
    K = (· + !₂[v, 0]) '' K' := by
  ext p
  rw [mem_image_add_iff]
  conv_lhs => rw [hK.eq_iInter]
  conv_rhs => rw [hK'.eq_iInter]
  have h1 : (p - !₂[v, 0]) 1 = p 1 := by simp
  simp only [mem_inter_iff, mem_iInter₂, Hstrip, hpLe, mem_ofPred_eq, h1, inner_sub_left,
    inner_hvec_u]
  constructor
  · rintro ⟨hp, hJ⟩
    exact ⟨hp, fun ψ hψ => by have := hJ ψ hψ; rw [h ψ hψ] at this; linarith⟩
  · rintro ⟨hp, hJ⟩
    exact ⟨hp, fun ψ hψ => by have := hJ ψ hψ; rw [h ψ hψ]; linarith⟩

/-- **Theorem 19.6.1** from the named steps at a reference cut. -/
theorem thm1961_of (hR : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ φ, RefCut θ φ) : Thm1961 := by
  intro θ h0 hc ⟨K, hK⟩
  obtain ⟨φ, hφ0, hφθ, h59, h35, -⟩ := hR θ h0 hc
  have hGc : IsCompact (Gobtuse θ) := (gobtuseMem θ h0 hc).1
  have hGfin : volume (Gobtuse θ) ≠ ∞ := hGc.measure_lt_top.ne
  obtain ⟨hT, hA⟩ := h59 K hK
  have hm : θ / 2 ∈ Icc φ (θ - φ) := ⟨by linarith, by linarith⟩
  obtain ⟨-, hle, -⟩ := h35 (θ / 2) hm K _ _ hT
  refine le_antisymm ?_ (volume_le_muI (gobtuseMem θ h0 hc))
  rw [← hK.area]
  refine hA.trans ?_
  rw [← ENNReal.ofReal_toReal hGfin]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Theorem 19.6.2** from the named steps at a reference cut and the facts on `G_θ`. -/
theorem thm1962_of (hR : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ φ, RefCut θ φ)
    (hG : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → GobtuseFacts θ) : Thm1962 := by
  intro θ h0 hc K hK
  have hmu := thm1961_of hR θ h0 hc ⟨K, hK⟩
  obtain ⟨φ, hφ0, hφθ, h59, h35, h63⟩ := hR θ h0 hc
  have hGc : IsCompact (Gobtuse θ) := (gobtuseMem θ h0 hc).1
  have hGfin : volume (Gobtuse θ) ≠ ∞ := hGc.measure_lt_top.ne
  obtain ⟨hT, hA⟩ := h59 K hK
  have hm : θ / 2 ∈ Icc φ (θ - φ) := ⟨by linarith, by linarith⟩
  obtain ⟨-, hle, heq⟩ := h35 (θ / 2) hm K _ _ hT
  have F := hG θ h0 hc
  -- `G(θ) > 0`: `G_θ` is regularly closed and nonempty.
  have hGpos : 0 < Gval θ := by
    obtain ⟨VL, hVL, -⟩ := F.floor
    have hint : (interior (Gobtuse θ)).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have := F.regular
      rw [hne, closure_empty] at this
      rw [← this] at hVL
      exact hVL
    have h1 := isOpen_interior.measure_pos volume hint
    have h2 : 0 < volume (Gobtuse θ) := lt_of_lt_of_le h1 (measure_mono interior_subset)
    exact ENNReal.toReal_pos h2.ne' hGfin
  -- `G(θ) = A(K) ≤ Q^pen ≤ G(θ)`.
  have hge : Gval θ ≤ Qpen θ φ (θ - φ) (θ / 2) K (Bcut θ φ K) (Dcut θ φ K) := by
    have h1 : volume (Gobtuse θ) ≤
        ENNReal.ofReal (Qpen θ φ (θ - φ) (θ / 2) K (Bcut θ φ K) (Dcut θ φ K)) := by
      rw [← hmu, ← hK.area]; exact hA
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal'] at h2
    have h3 : Gval θ ≤ max (Qpen θ φ (θ - φ) (θ / 2) K (Bcut θ φ K) (Dcut θ φ K)) 0 := h2
    rcases le_total 0 (Qpen θ φ (θ - φ) (θ / 2) K (Bcut θ φ K) (Dcut θ φ K)) with hq | hq
    · rwa [max_eq_left hq] at h3
    · rw [max_eq_right hq] at h3; linarith
  have hQ := heq (le_antisymm hle hge)
  obtain ⟨v, hv⟩ := h63 K _ _ hT hQ
  have hKx := eq_translate_of_supports hK.regular.isCap F.isCap (supports_J_of hv)
  refine ⟨v, hKx, ?_⟩
  rw [hKx, nicheI_translate F.isCap.isCompact F.isCap.nonempty]

end AngledSofa.Obtuse.PatternI
