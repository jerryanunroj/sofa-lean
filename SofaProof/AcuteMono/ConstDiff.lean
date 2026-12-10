import SofaProof.AcuteMono.ClosedForms

/-!
# The five-phase constants depend differentiably on the angle

For `φ* < θ < π/2` the constants `c(θ) = fivePhaseConstants θ = (φ, ψ, λ)` are differentiable
in `θ` (Theorem 10.5.1: the solution is real-analytic in `θ`). The proof applies the implicit
function theorem (`HasStrictFDerivAt.implicitFunctionOfProdDomain`) to the residual map
`(θ, φ, ψ) ↦ (N, T)` of Section 10.5:

* the residuals are elementary, hence smooth, functions of `(θ, φ, ψ)` near the solution
  (`ClosedForms.lean`);
* the Jacobian `∂(N, T)/∂(φ, ψ)` is invertible at the solution (Proposition 10.5.2:
  `det ∂(N,T)/∂(φ,ψ) > 0`; here from the computation of Lemma A.2.1, `FivePhase.crossing_signs`
  and `FivePhase.crossing_algebra`);
* the solution is unique (`AcuteParameters.fiveUnique`), so `c(θ)` is the implicit function
  near `θ₀`, and `λ = lamOf θ φ ψ` (the continuity equation (P)).
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology FivePhase

/-! ## The Jacobian at a solution -/

/-- At a common zero of `N` and `T` in the open triangle, the Jacobian determinant
`N_ψ T_φ - N_φ T_ψ` does not vanish (Lemma A.2.1). -/
theorem jacobian_ne {θ φ₀ ψ₀ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ₀ : 0 < φ₀)
    (hφψ : φ₀ < ψ₀) (hψ : ψ₀ < θ / 2) (hT0 : Tres θ φ₀ ψ₀ = 0) (hN0 : Nres θ φ₀ ψ₀ = 0) :
    HasFDerivAt (fun q : ℝ × ℝ => Nres θ q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀)) (φ₀, ψ₀) ∧
      HasFDerivAt (fun q : ℝ × ℝ => Tres θ q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀)) (φ₀, ψ₀) ∧
      fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (0, 1) *
          fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (1, 0) -
        fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (1, 0) *
          fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (0, 1) ≠ 0 := by
  have h : Tri θ φ₀ ψ₀ := ⟨hθ₀, hθ, hφ₀, hφψ, hψ⟩
  have hs0 := h.hs.ne'
  have hm : 0 < slopeP θ φ₀ ψ₀ := h.hslope
  have hψψ : ψ₀ < θ - ψ₀ := by linarith
  have hTC0 : TC θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = 0 := by
    rw [← Tres_eq_TC hs0 hφψ.le hψψ.le]; exact hT0
  have hNC0 : NC θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = 0 := by
    rw [← Nres_eq_NC hs0 hφψ.le hψψ.le]; exact hN0
  obtain ⟨hhpos, hMpos, hTdneg, hVD, hBT, hσ0, hBD, hproj, hκ⟩ := crossing_signs h hT0 hN0
  obtain ⟨ha1, hJ⟩ := crossing_algebra h.hs (h.hb : 0 < bOf θ φ₀ ψ₀) h.hd hhpos hm hMpos hTdneg
    hVD hBT hσ0 hBD hproj hκ
  have hU : ∀ᶠ q : ℝ × ℝ in nhds (φ₀, ψ₀), q.1 < q.2 ∧ q.2 < θ - q.2 := by
    have o1 : IsOpen {q : ℝ × ℝ | q.1 < q.2} := isOpen_lt continuous_fst continuous_snd
    have o2 : IsOpen {q : ℝ × ℝ | q.2 < θ - q.2} :=
      isOpen_lt continuous_snd (continuous_const.sub continuous_snd)
    filter_upwards [o1.mem_nhds (show ((φ₀, ψ₀) : ℝ × ℝ) ∈ {q : ℝ × ℝ | q.1 < q.2} from hφψ),
      o2.mem_nhds (show ((φ₀, ψ₀) : ℝ × ℝ) ∈ {q : ℝ × ℝ | q.2 < θ - q.2} from hψψ)] with q h1 h2
    exact ⟨h1, h2⟩
  have hTeq : (fun q : ℝ × ℝ => Tres θ q.1 q.2) =ᶠ[nhds (φ₀, ψ₀)]
      fun q => TC θ q.1 q.2 (dOf θ q.1 q.2) := by
    filter_upwards [hU] with q hq
    exact Tres_eq_TC hs0 hq.1.le hq.2.le
  have hNeq : (fun q : ℝ × ℝ => Nres θ q.1 q.2) =ᶠ[nhds (φ₀, ψ₀)]
      fun q => NC θ q.1 q.2 (dOf θ q.1 q.2) := by
    filter_upwards [hU] with q hq
    exact Nres_eq_NC hs0 hq.1.le hq.2.le
  have hTF := ((differentiableAt_TC (p₀ := (φ₀, ψ₀)) hm.ne').congr_of_eventuallyEq
    hTeq).hasFDerivAt
  have hNF := ((differentiableAt_NC (p₀ := (φ₀, ψ₀)) hm.ne').congr_of_eventuallyEq
    hNeq).hasFDerivAt
  have hφline : HasDerivAt (fun φ : ℝ => (φ, ψ₀)) ((1 : ℝ), (0 : ℝ)) φ₀ :=
    (hasDerivAt_id φ₀).prodMk (hasDerivAt_const φ₀ ψ₀)
  have hψline : HasDerivAt (fun ψ : ℝ => (φ₀, ψ)) ((0 : ℝ), (1 : ℝ)) ψ₀ :=
    (hasDerivAt_const ψ₀ φ₀).prodMk (hasDerivAt_id ψ₀)
  have cTφ : HasDerivAt (fun φ => Tres θ φ ψ₀)
      (fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (1, 0)) φ₀ :=
    by have := hTF.comp_hasDerivAt φ₀ hφline; exact this
  have cNφ : HasDerivAt (fun φ => Nres θ φ ψ₀)
      (fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (1, 0)) φ₀ :=
    by have := hNF.comp_hasDerivAt φ₀ hφline; exact this
  have cTψ : HasDerivAt (fun ψ => Tres θ φ₀ ψ)
      (fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (0, 1)) ψ₀ :=
    by have := hTF.comp_hasDerivAt ψ₀ hψline; exact this
  have cNψ : HasDerivAt (fun ψ => Nres θ φ₀ ψ)
      (fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (0, 1)) ψ₀ :=
    by have := hNF.comp_hasDerivAt ψ₀ hψline; exact this
  have pTφ := cTφ.unique (hasDerivAt_Tres_phi hs0 hm.ne' hφψ hψψ.le)
  have pNφ := cNφ.unique (hasDerivAt_Nres_phi hs0 hm.ne' hφψ hψψ.le)
  have pTψ := cTψ.unique (hasDerivAt_Tres_psi hs0 hm.ne' hφψ hψψ)
  have pNψ := cNψ.unique (hasDerivAt_Nres_psi hs0 hm.ne' hφψ hψψ)
  rw [hNC0] at pTφ
  rw [hTC0] at pNφ
  have hTφ : fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (1, 0) =
      -bOf θ φ₀ ψ₀ + TdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ := by rw [pTφ]; ring
  have hNφ : fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (1, 0) =
      -(dOf θ φ₀ ψ₀ + bOf θ φ₀ ψ₀ * cos θ) / sin θ +
        NdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ := by
    rw [pNφ]; ring
  have hTψ : fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (0, 1) =
      hf θ φ₀ ψ₀ * (BTf φ₀ ψ₀ - TdOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀) := by
    rw [pTψ]; ring
  have hNψ : fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (0, 1) =
      hf θ φ₀ ψ₀ * (BNf θ φ₀ ψ₀ - NdOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀) := by
    rw [pNψ]; ring
  refine ⟨hNF, hTF, ?_⟩
  rw [hTφ, hNφ, hTψ, hNψ]
  intro h0
  unfold bOf at h0
  rw [h0, zero_div] at hJ
  exact lt_irrefl _ hJ

/-! ## The implicit function -/

/-- The residual map `(θ, φ, ψ) ↦ (N, T)` in closed form. -/
def Eres (v : ℝ × ℝ × ℝ) : ℝ × ℝ := (NE v.1 v.2.1 v.2.2, TE v.1 v.2.1 v.2.2)

/-- The open region `0 < θ < π/2`, `0 < φ < ψ < θ/2`. -/
def Reg : Set (ℝ × ℝ × ℝ) :=
  {v | 0 < v.1 ∧ v.1 < π / 2 ∧ 0 < v.2.1 ∧ v.2.1 < v.2.2 ∧ v.2.2 < v.1 / 2}

theorem isOpen_Reg : IsOpen Reg := by
  have c1 : Continuous fun v : ℝ × ℝ × ℝ => v.1 := continuous_fst
  have c2 : Continuous fun v : ℝ × ℝ × ℝ => v.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun v : ℝ × ℝ × ℝ => v.2.2 := continuous_snd.comp continuous_snd
  exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter
    ((isOpen_lt continuous_const c2).inter ((isOpen_lt c2 c3).inter
      (isOpen_lt c3 (c1.div_const 2)))))

section Reg

variable {v : ℝ × ℝ × ℝ} (hv : v ∈ Reg)
include hv

theorem reg_sin_ne : sin v.1 ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hv.2.1, pi_pos])).ne'

theorem reg_cos_ne : cos v.1 ≠ 0 :=
  (cos_pos_of_mem_Ioo ⟨by linarith [hv.1, pi_pos], hv.2.1⟩).ne'

theorem reg_Nres_eq : Nres v.1 v.2.1 v.2.2 = NE v.1 v.2.1 v.2.2 :=
  Nres_eq_NE (reg_sin_ne hv) (reg_cos_ne hv) hv.2.2.2.1.le (by linarith [hv.2.2.2.2])

theorem reg_Tres_eq : Tres v.1 v.2.1 v.2.2 = TE v.1 v.2.1 v.2.2 :=
  Tres_eq_TE (reg_sin_ne hv) (reg_cos_ne hv) hv.2.2.2.1.le (by linarith [hv.2.2.2.2])

theorem reg_tri : Tri v.1 v.2.1 v.2.2 :=
  ⟨hv.1, hv.2.1.le, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩

theorem reg_slope_ne : sin (v.1 - v.2.1) - Bde v.1 v.2.1 v.2.2 * sin v.2.1 ≠ 0 := by
  rw [← Bdiag_eq (reg_sin_ne hv) (reg_cos_ne hv)]
  exact (reg_tri hv).hslope.ne'

theorem reg_contDiffAt_Eres : ContDiffAt ℝ ⊤ Eres v :=
  (contDiffAt_NE (reg_sin_ne hv) (reg_cos_ne hv) (reg_slope_ne hv)).prodMk
    (contDiffAt_TE (reg_sin_ne hv) (reg_cos_ne hv) (reg_slope_ne hv))

theorem reg_contDiffAt_lamE : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => lamE q.1 q.2.1 q.2.2) v :=
  contDiffAt_lamE (reg_sin_ne hv) (reg_cos_ne hv) (reg_slope_ne hv)
    (sin_pos_of_pos_of_lt_pi hv.2.2.1 (by linarith [hv.2.2.2.1, hv.2.2.2.2, hv.2.1, pi_pos])).ne'
    (cos_pos_of_mem_Ioo ⟨by linarith [hv.1, pi_pos], by linarith [hv.2.1, pi_pos]⟩).ne'

end Reg

/-- A linear map of the plane with nonzero determinant is invertible. -/
theorem isInvertible_of_det {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h : (L (0, 1)).1 * (L (1, 0)).2 - (L (1, 0)).1 * (L (0, 1)).2 ≠ 0) : L.IsInvertible := by
  have hinj : Function.Injective (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have e : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hw' : L w = 0 := hw
    rw [e, map_add, map_smul, map_smul] at hw'
    have h1 := congrArg Prod.fst hw'
    have h2 := congrArg Prod.snd hw'
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    have ha : w.1 * ((L (0, 1)).1 * (L (1, 0)).2 - (L (1, 0)).1 * (L (0, 1)).2) = 0 := by
      linear_combination (-(L (0, 1)).2) * h1 + (L (0, 1)).1 * h2
    have hb : w.2 * ((L (0, 1)).1 * (L (1, 0)).2 - (L (1, 0)).1 * (L (0, 1)).2) = 0 := by
      linear_combination (L (1, 0)).2 * h1 - (L (1, 0)).1 * h2
    have hw1 := (mul_eq_zero.1 ha).resolve_right h
    have hw2 := (mul_eq_zero.1 hb).resolve_right h
    exact Prod.ext hw1 hw2
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun x => rfl⟩

section IFT

variable (pa : AcuteParameters)
include pa

theorem acuteTriple_constants {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ < π / 2) :
    acuteTriple θ (fivePhaseConstants θ) :=
  Classical.epsilon_spec (pa.fiveUnique θ h₀ h₁.le).exists

theorem cut_constants {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ < π / 2) :
    (θ, ((fivePhaseConstants θ).1, (fivePhaseConstants θ).2.1)) ∈ Reg ∧
      Nres θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 = 0 ∧
      Tres θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 = 0 ∧
      (fivePhaseConstants θ).2.2 =
        lamOf θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 := by
  have hpos : 0 < θ := (φStar_pos pa).trans h₀
  obtain ⟨hcs, hl⟩ := (acuteTriple_iff h₁.le _).1 (acuteTriple_constants pa h₀ h₁)
  obtain ⟨a, b, c, hN, hT⟩ := (cutSystem_iff hpos h₁.le _ _).1 hcs
  exact ⟨⟨hpos, h₁, a, b, c⟩, hN, hT, hl⟩

/-- **The five-phase constants are differentiable in `θ`** on `(φ*, π/2)`
(Theorem 10.5.1; Proposition 10.5.2 for the invertibility of the Jacobian). -/
theorem differentiableAt_fivePhaseConstants {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) :
    DifferentiableAt ℝ fivePhaseConstants θ₀ := by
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
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have hgD : DifferentiableAt ℝ g θ₀ := hgd.differentiableAt
  have hlam : DifferentiableAt ℝ (fun θ => lamE θ (g θ).1 (g θ).2) θ₀ := by
    have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => lamE q.1 q.2.1 q.2.2) (θ₀, g θ₀) := by
      rw [hg0]; exact (reg_contDiffAt_lamE hu).differentiableAt (by simp)
    exact h1.comp θ₀ (differentiableAt_id.prodMk hgD)
  exact hgD.fst.prodMk (hgD.snd.prodMk hlam)

/-- The five-phase constants are differentiable on the open branch `(φ*, π/2)`. -/
theorem differentiableOn_fivePhaseConstants :
    DifferentiableOn ℝ fivePhaseConstants (Ioo φStar (π / 2)) := fun _ h =>
  (differentiableAt_fivePhaseConstants pa h.1 h.2).differentiableWithinAt

/-- The five-phase constants are continuous on the open branch `(φ*, π/2)`. -/
theorem continuousOn_fivePhaseConstants :
    ContinuousOn fivePhaseConstants (Ioo φStar (π / 2)) :=
  (differentiableOn_fivePhaseConstants pa).continuousOn

end IFT

end AngledSofa.AcuteMono
