import SofaProof.ThreeSofa.Params
import SofaProof.ThreeSofa.Volume
import SofaProof.ThreeSofa.Connected

/-!
# Proposition 13.3.5 (Assembly) for the three-phase sofa, from the swept niche

`AssemblyConclusion θ t₁` (connectedness and the area (13.4)) follows from (T1), (T2),
`θ ≤ 5π/6`, `cos θ < -1/4` and the swept-niche identity of Section 16.5.1 (`SweptNiche`).
On `[θ₂, θc]` (given `θc ≤ β`) the parameter hypotheses are proved, so only `SweptNiche`
remains.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

/-- **Proposition 13.3.5 (Assembly)** for the three-phase datum, from the swept niche. -/
theorem Hyp.assemblyConclusion_of_swept {θ t₁ : ℝ} (H : Hyp θ t₁) (hT1 : T1 θ t₁)
    (hT2 : T2 θ t₁) (hθ : θ ≤ 5 * π / 6) (hc4 : cos θ < -(1 / 4)) (hN : SweptNiche θ t₁) :
    AssemblyConclusion θ t₁ := by
  obtain ⟨h1, h1'⟩ := hT1
  have hW := H.one_sub_sin_psi_le h1 h1' hT2 hc4 hθ
  exact ⟨H.isPreconnected_sofa h1 h1' hT2 hW hN, H.volume_eq h1 h1' hT2 hW hN⟩

/-- `cos θ < -1/3` for `θ ≥ θ₂`, `θ < π`. -/
theorem cos_lt_of_θ₂_le {θ : ℝ} (h2 : θ₂ ≤ θ) (hπ : θ < π) : cos θ < -(1 / 3) := by
  have h := cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg _) hπ.le (θ₂_bounds.1.trans_le h2)
  rwa [cos_arccos (by norm_num) (by norm_num)] at h

/-- **Proposition 13.3.5 (Assembly) on `[θ₂, θc]`**, given `θc ≤ β` and the swept niche. -/
theorem assemblyConclusion_on (hθc : θc ≤ Theta3.β) :
    ∀ θ t₁, θ₂ ≤ θ → θ ≤ θc → ThreePhaseSpec θ t₁ → SweptNiche θ t₁ →
      AssemblyConclusion θ t₁ := by
  intro θ t₁ h2 hc hs hN
  have hθ := mem_range_of_le h2 (hc.trans hθc)
  obtain ⟨hgt, hlt, h56⟩ := mem_threePhaseRange_bounds hθ
  have H : Hyp θ t₁ := ⟨hgt, hlt, hs⟩
  exact H.assemblyConclusion_of_swept (T1_on hθc θ t₁ h2 hc hs) (T2_on hθc θ t₁ h2 hc hs) h56
    (by linarith [cos_lt_of_θ₂_le h2 hlt]) hN

end AngledSofa.ThreeSofa
