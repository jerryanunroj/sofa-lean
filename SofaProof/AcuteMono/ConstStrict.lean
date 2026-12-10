import SofaProof.AcuteMono.ConstDiff

/-!
# Strict differentiability of the five-phase constants

The implicit-function argument of `ConstDiff.lean`, keeping the strict derivative: `c(θ)` is
strictly differentiable at every `θ₀ ∈ (φ*, π/2)`, hence Lipschitz near `θ₀`
(`HasStrictFDerivAt.exists_lipschitzOnWith`). The Lipschitz bounds in `θ` needed to
differentiate the area integrals under the integral sign come from this.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology FivePhase

section IFT

variable (pa : AcuteParameters)
include pa

/-- **The five-phase constants are strictly differentiable in `θ`** on `(φ*, π/2)`
(Theorem 10.5.1): the same implicit-function argument as `differentiableAt_fivePhaseConstants`,
keeping the strict derivative. -/
theorem hasStrictFDerivAt_fivePhaseConstants {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) :
    HasStrictFDerivAt fivePhaseConstants (fderiv ℝ fivePhaseConstants θ₀) θ₀ := by
  suffices h : ∃ L : ℝ →L[ℝ] ℝ × ℝ × ℝ, HasStrictFDerivAt fivePhaseConstants L θ₀ by
    obtain ⟨L, hL⟩ := h
    rwa [hL.hasFDerivAt.fderiv]
  obtain ⟨hu, hN0, hT0, -⟩ := cut_constants pa h₀ h₁
  set φ₀ := (fivePhaseConstants θ₀).1
  set ψ₀ := (fivePhaseConstants θ₀).2.1
  set u : ℝ × ℝ × ℝ := (θ₀, (φ₀, ψ₀)) with hudef
  have hEs : HasStrictFDerivAt Eres (fderiv ℝ Eres u) u :=
    (reg_contDiffAt_Eres hu).hasStrictFDerivAt (by simp)
  set L := fderiv ℝ Eres u ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) with hL
  -- the partial derivative in `(φ, ψ)` is that of `(N, T)` at fixed `θ₀`
  have hEp : HasFDerivAt (fun p : ℝ × ℝ => Eres (θ₀, p)) L (φ₀, ψ₀) :=
    hEs.hasFDerivAt.comp (φ₀, ψ₀) (hasFDerivAt_prodMk_right θ₀ (φ₀, ψ₀))
  have hloc : ∀ᶠ p : ℝ × ℝ in 𝓝 (φ₀, ψ₀), ((θ₀, p) : ℝ × ℝ × ℝ) ∈ Reg :=
    ((continuous_const.prodMk continuous_id).continuousAt (x := (φ₀, ψ₀))).preimage_mem_nhds
      (isOpen_Reg.mem_nhds hu)
  obtain ⟨hNF, hTF, hdet⟩ := jacobian_ne hu.1 h₁.le hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2 hT0 hN0
  have hN1 : HasFDerivAt (fun q : ℝ × ℝ => Nres θ₀ q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp L) (φ₀, ψ₀) := by
    refine hEp.fst.congr_of_eventuallyEq ?_
    filter_upwards [hloc] with p hp
    exact (reg_Nres_eq hp)
  have hT1 : HasFDerivAt (fun q : ℝ × ℝ => Tres θ₀ q.1 q.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L) (φ₀, ψ₀) := by
    refine hEp.snd.congr_of_eventuallyEq ?_
    filter_upwards [hloc] with p hp
    exact (reg_Tres_eq hp)
  have eN := hNF.unique hN1
  have eT := hTF.unique hT1
  rw [eN, eT] at hdet
  have hinv : L.IsInvertible := isInvertible_of_det (by simpa using hdet)
  -- the implicit function
  set g := hEs.implicitFunctionOfProdDomain hinv with hg
  have hgd := hEs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have hgE := hEs.eventually_apply_implicitFunctionOfProdDomain hinv
  have hgc : ContinuousAt (fun θ => ((θ, g θ) : ℝ × ℝ × ℝ)) θ₀ :=
    continuousAt_id.prodMk hgd.continuousAt
  have hg0 : g θ₀ = (φ₀, ψ₀) := by
    have := (hEs.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds
    exact this.1 rfl
  have hgR : ∀ᶠ θ in 𝓝 θ₀, ((θ, g θ) : ℝ × ℝ × ℝ) ∈ Reg := by
    apply hgc.preimage_mem_nhds
    rw [hg0]
    exact isOpen_Reg.mem_nhds hu
  have hEu : Eres u = 0 := by
    rw [Eres, ← (reg_Nres_eq hu), ← (reg_Tres_eq hu), hN0, hT0]; rfl
  have hφ : ∀ᶠ θ in 𝓝 θ₀, φStar < θ := lt_mem_nhds h₀
  -- near `θ₀` the constants are the implicit function
  have heq : fivePhaseConstants =ᶠ[𝓝 θ₀]
      fun θ => ((g θ).1, (g θ).2, lamE θ (g θ).1 (g θ).2) := by
    filter_upwards [hgR, hgE, hφ] with θ hR hE hθ
    rw [hEu] at hE
    have hN : Nres θ (g θ).1 (g θ).2 = 0 := by
      rw [(reg_Nres_eq hR)]; exact congrArg Prod.fst hE
    have hT : Tres θ (g θ).1 (g θ).2 = 0 := by
      rw [(reg_Tres_eq hR)]; exact congrArg Prod.snd hE
    have hcs : CutSystem θ (g θ).1 (g θ).2 :=
      (cutSystem_iff hR.1 hR.2.1.le _ _).2 ⟨hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2, hN, hT⟩
    have hat : acuteTriple θ ((g θ).1, (g θ).2, lamOf θ (g θ).1 (g θ).2) :=
      (acuteTriple_iff hR.2.1.le _).2 ⟨hcs, rfl⟩
    have := (pa.fiveUnique θ hθ hR.2.1.le).unique (acuteTriple_constants pa hθ hR.2.1) hat
    rw [this, lamOf_eq (reg_sin_ne hR) (reg_cos_ne hR)]
  have hlam : ∃ L : ℝ →L[ℝ] ℝ, HasStrictFDerivAt (fun θ => lamE θ (g θ).1 (g θ).2) L θ₀ := by
    have h1 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => lamE q.1 q.2.1 q.2.2) (θ₀, g θ₀) := by
      rw [hg0]; exact reg_contDiffAt_lamE hu
    exact ⟨_, (h1.hasStrictFDerivAt (by simp)).comp θ₀
      ((hasStrictFDerivAt_id θ₀).prodMk hgd)⟩
  obtain ⟨Ll, hl⟩ := hlam
  exact ⟨_, (hgd.fst.prodMk (hgd.snd.prodMk hl)).congr_of_eventuallyEq heq.symm⟩

end IFT

end AngledSofa.AcuteMono
