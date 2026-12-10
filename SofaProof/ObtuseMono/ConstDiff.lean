import SofaProof.ObtuseFive.LocalBranchRed
import SofaProof.ObtuseMono.VarSplit

/-!
# `ObtuseConstDiff`: the branch constants are differentiable off `θ₁`

Theorem 13.6.3(a): "The Jacobian is invertible in the applicable type ... The implicit function
theorem gives real analyticity on each open branch."  Off the interface `ψ = θ / 2`, the roots
near the branch point `(θ₀, c(θ₀))` are the zeros of one of the two `C¹` systems
`ObtuseFive.PhiG`, `ObtuseFive.PhiO` (`ObtuseFive.obtuseTriple_iff_G`, `_O`,
`ObtuseFive.contDiffOn_PhiG`, `_O`).  Their partial Jacobians are invertible at the roots
(`ObtuseFive.GerverSimple`, `ObtuseFive.ObtuseSimple`).  The implicit function of Mathlib is
strictly differentiable, and the branch, which is continuous (`IsGerverBranch`) and consists of
zeros of the system, coincides with it near `θ₀` by the local uniqueness of the implicit
function theorem.  No uniqueness of the roots beyond that is needed.
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology ObtuseFive

/-- A continuous curve of zeros of a strictly differentiable map with invertible partial
derivative is differentiable. -/
theorem differentiableAt_of_zeros {Φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}
    {Φ' : ℝ × (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {c : ℝ → ℝ × ℝ × ℝ} {θ₀ : ℝ}
    (hd : HasStrictFDerivAt Φ Φ' (θ₀, c θ₀))
    (hinv : (Φ' ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)).IsInvertible)
    (hc : ContinuousAt c θ₀) (h0 : ∀ᶠ θ in 𝓝 θ₀, Φ (θ, c θ) = 0) :
    DifferentiableAt ℝ c θ₀ := by
  have H := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have hp : Tendsto (fun θ => (θ, c θ)) (𝓝 θ₀) (𝓝 (θ₀, c θ₀)) := continuousAt_id.prodMk hc
  have h00 : Φ (θ₀, c θ₀) = 0 := h0.self_of_nhds
  have heq : ∀ᶠ θ in 𝓝 θ₀, hd.implicitFunctionOfProdDomain hinv θ = c θ := by
    filter_upwards [hp.eventually H, h0] with θ h1 h2
    exact h1.mp (by rw [h2, h00])
  exact (hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).differentiableAt
    |>.congr_of_eventuallyEq (heq.mono fun _ h => h.symm)

/-- The branch is differentiable at a point where it lies in an open region in which the roots
are the zeros of a `C¹` system with nonzero Jacobian determinant. -/
theorem differentiableAt_branch_of (po : ObtuseParameters) {Φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}
    {Ω : Set (ℝ × (ℝ × ℝ × ℝ))} {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (π / 2) θ₂)
    (hC : ContDiffOn ℝ 1 Φ SP) (hΩ : IsOpen Ω)
    (hiff : ∀ θ ∈ Ico (π / 2) θ₂, ∀ c, (θ, c) ∈ Ω → (obtuseTriple θ c ↔ Φ (θ, c) = 0))
    (hmem : (θ₀, obtuseFivePhaseConstants θ₀) ∈ Ω)
    (hdet : LinearMap.det
      (partialC Φ (θ₀, obtuseFivePhaseConstants θ₀) : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) ≠ 0) :
    DifferentiableAt ℝ obtuseFivePhaseConstants θ₀ := by
  have hIco : θ₀ ∈ Ico (π / 2) θ₂ := Ioo_subset_Ico_self hθ₀
  have hSP : (θ₀, obtuseFivePhaseConstants θ₀) ∈ SP := Ico_sub_W hIco
  have hd := (hC.contDiffAt (isOpen_SP.mem_nhds hSP)).hasStrictFDerivAt (by norm_num)
  have hc : ContinuousAt obtuseFivePhaseConstants θ₀ :=
    po.branch.1.continuousAt (Ico_mem_nhds hθ₀.1 hθ₀.2)
  refine differentiableAt_of_zeros hd (isInvertible_of_det_ne hdet) hc ?_
  have hpath : ContinuousAt (fun θ => (θ, obtuseFivePhaseConstants θ)) θ₀ :=
    continuousAt_id.prodMk hc
  filter_upwards [hpath.preimage_mem_nhds (hΩ.mem_nhds hmem), Ioo_mem_nhds hθ₀.1 hθ₀.2]
    with θ hθΩ hθ
  exact (hiff θ (Ioo_subset_Ico_self hθ) _ hθΩ).mp (obtuseTriple_branch po hθ)

/-- **`ObtuseConstDiff`** (Theorem 13.6.3(a)), from the simplicity of the roots
(`GerverSimple`, Lemma 16.4.2; `ObtuseSimple`, Lemma 16.4.1). -/
theorem obtuseConstDiff (po : ObtuseParameters) (hG : GerverSimple) (hO : ObtuseSimple) :
    ObtuseConstDiff := by
  intro θ₀ hθ₀ hne
  have hIco : θ₀ ∈ Ico (π / 2) θ₂ := Ioo_subset_Ico_self hθ₀
  have hT := obtuseTriple_branch po hθ₀
  rcases lt_or_gt_of_ne hne with h | h
  · have hψ := po.before θ₀ ⟨hθ₀.1.le, h⟩
    have hroot : GerverTypeRoot θ₀ (obtuseFivePhaseConstants θ₀).1
        (obtuseFivePhaseConstants θ₀).2.1 (obtuseFivePhaseConstants θ₀).2.2 := by
      rcases hT with hc | hc
      · exact hc
      · exact absurd hc.2.1 (not_le.mpr hψ)
    exact differentiableAt_branch_of po hθ₀ contDiffOn_PhiG isOpen_ΩG
      (fun θ hθ c hc => obtuseTriple_iff_G hθ hc) ⟨hroot.1, hroot.2.1, hroot.2.2.1⟩
      (hG θ₀ hIco _ hroot)
  · have hψ := po.after θ₀ ⟨h, hθ₀.2⟩
    have hroot : ObtuseTypeRoot θ₀ (obtuseFivePhaseConstants θ₀).1
        (obtuseFivePhaseConstants θ₀).2.1 (obtuseFivePhaseConstants θ₀).2.2 := by
      rcases hT with hc | hc
      · exact absurd hc.2.2.1 (not_lt.mpr hψ.le)
      · exact hc
    exact differentiableAt_branch_of po hθ₀ contDiffOn_PhiO isOpen_ΩO
      (fun θ hθ c hc => obtuseTriple_iff_O hθ hc) ⟨hroot.1, hψ, hroot.2.2.1⟩
      (hO θ₀ hIco _ hroot hψ)

end AngledSofa.ObtuseMono
