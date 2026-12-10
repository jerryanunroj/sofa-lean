import SofaProof.Paper.Ch13_T1363Basic
import SofaProof.ObtuseFive.RegEnd5
import SofaProof.ObtuseFive.ExclZero
import SofaProof.ObtuseMono.ClusterTheta2
import SofaProof.ObtuseFive.Theta2None1

/-!
# Theorem 13.6.3(d): the end of the branch at `θ₂` and the extended system

* `clause_d_end`: the branch ends at `L = 0`, `ψ = θ₂ - φ`, with `(λ, φ) = (λ, t₁)` of the
  three-phase sofa `G_{θ₂}` (`t₁ = threePhaseAngle θ₂`, written `ObtuseMono.t₂` in the
  repository, and `λ = lam3 θ₂ t₁`), and it is the limit of the five-phase roots from the left.
* `extSys`: the extended system `(J_O, R, I/L²)` at `θ = θ₂` as a map of `(λ, φ, L)`
  (`ObtuseFive.jq`, `ObtuseFive.MRreg`, `ObtuseFive.MIreg`; `I/L²` is the integral
  `∫₀¹ Y(φ + L y) y sinc(L y) dy`, defined for every `L`). For `L ≠ 0` its zeros are the zeros of the
  obtuse system `PhiO` (`extSys_eq_zero_iff`).
* `clause_d_zero`, `clause_d_unique`: the end point is a zero, and it is the only zero with
  `L = 0`, `0 < φ < θ₂/2`, `λ ∈ ℝ`.
* `clause_d_jacobian`: the Jacobian of `extSys` at the end point is invertible. The proof is the
  Schur-complement argument of Section 16.4.1 ("The regularized endpoint"): the `(φ, λ)`-block of
  the moments is invertible (`ObtuseFive.Tb_inv`), and along the resulting implicit curve the
  junction has `L`-derivative `dJ < 0` (`ObtuseFive.dJ_neg`).

Here `extSys` is used as a `C¹` map near the end point (the smoothness proved in `RegEnd1.lean`),
which is what the implicit function theorem uses; its real analyticity, as printed, is
`extSys_analytic` (`Ch13_T1363Printed.lean`). The statement "at `θ₂` there is no positive-length
five-phase solution" is `clause_d_none_of` here, from simplicity at `θ₂`; the unconditional form is
`clause_d_none` (`Ch13_T1363End.lean`).
-/

noncomputable section

namespace AngledSofa.Paper.T1363

open Real Set Filter Topology AngledSofa.ObtuseFive AngledSofa.ThreePhaseMatch

local notation "E3" => ℝ × ℝ × ℝ
local notation "Q" => (ℝ × ℝ) × (ℝ × ℝ)

/-! ## The end point -/

/-- **Theorem 13.6.3(d), the end point**: `fiveBranch θ₂ = (t₁, θ₂ - t₁, λ)` with
`t₁ = threePhaseAngle θ₂` the switching angle of the three-phase sofa `G_{θ₂}` (which solves
`ThreePhaseSpec θ₂ t₁`) and `λ = lam3 θ₂ t₁` its phase-I constant; so `L = 0` and `ψ = θ₂ - φ`
there; `G_{θ₂}` is that three-phase sofa; and the five-phase roots tend to this point as
`θ ↑ θ₂` (with `L → 0`). -/
theorem clause_d_end :
    fiveBranch θ₂ = (ObtuseMono.t₂, θ₂ - ObtuseMono.t₂, lam3 θ₂ ObtuseMono.t₂) ∧
    ObtuseMono.t₂ = threePhaseAngle θ₂ ∧ ThreePhaseSpec θ₂ ObtuseMono.t₂ ∧
    Gobtuse θ₂ = threePhaseSofa θ₂ ObtuseMono.t₂ ∧
    θ₂ - (fiveBranch θ₂).2.1 - (fiveBranch θ₂).1 = 0 ∧
    (fiveBranch θ₂).2.1 = θ₂ - (fiveBranch θ₂).1 ∧
    Tendsto obtuseFivePhaseConstants (𝓝[<] θ₂) (𝓝 (fiveBranch θ₂)) ∧
    Tendsto (fun θ => θ - (obtuseFivePhaseConstants θ).2.1 - (obtuseFivePhaseConstants θ).1)
      (𝓝[<] θ₂) (𝓝 0) := by
  have he : fiveBranch θ₂ = (ObtuseMono.t₂, θ₂ - ObtuseMono.t₂, lam3 θ₂ ObtuseMono.t₂) :=
    fiveBranch_θ₂
  have hT : Tendsto obtuseFivePhaseConstants (𝓝[<] θ₂) (𝓝 (fiveBranch θ₂)) := by
    rw [fiveBranch_θ₂]
    exact obtuseBranchEndθ₂_of_regEnd obtuseFiveInputs.unique regularizedEndθ₂
  have hθc : θ₂ ≤ θc := (Obtuse.Ch21.po.order.2.2.1).le
  have hS : ThreePhaseSpec θ₂ ObtuseMono.t₂ :=
    threePhaseSpec_threePhaseAngle Obtuse.Ch21.po
      (mem_threePhaseRange_of_mem_Icc Obtuse.Ch21.po le_rfl hθc)
  refine ⟨he, rfl, hS, by rw [Gobtuse, if_neg (lt_irrefl _)]; rfl, ?_, ?_, hT, ?_⟩
  · rw [he]; ring
  · rw [he]
  · have h1 : Tendsto (fun θ : ℝ => θ) (𝓝[<] θ₂) (𝓝 θ₂) := nhdsWithin_le_nhds
    have h2 := ((continuous_fst.comp continuous_snd).tendsto _).comp hT
    have h3 := (continuous_fst.tendsto _).comp hT
    have := (h1.sub h2).sub h3
    rw [he] at this
    simpa [Function.comp_def] using this

/-! ## The extended system -/

/-- The embedding `(λ, φ, L) ↦ ((θ₂, L), (φ, λ))` into the variables of `RegEnd1.lean`. -/
def ιE (x : E3) : Q := ((θ₂, x.2.2), (x.2.1, x.1))

/-- **The extended system `(J_O, R, I/L²)` at `θ₂`**, in the unknowns `(λ, φ, L)`. -/
def extSys (x : E3) : E3 := (jq (ιE x), MRreg (ιE x), MIreg (ιE x))

/-- The end point `(λ, φ, L) = (λ₃, t₁, 0)`. -/
def xEnd : E3 := (lam₀, ObtuseMono.t₂, 0)

theorem ιE_xEnd : ιE xEnd = bQ := rfl

/-- `xEnd` is the end point of the branch in the unknowns `(λ, φ, L)`. -/
theorem xEnd_eq : xEnd = ((fiveBranch θ₂).2.2, (fiveBranch θ₂).1,
    θ₂ - (fiveBranch θ₂).2.1 - (fiveBranch θ₂).1) := by
  rw [fiveBranch_θ₂]
  simp only [xEnd, ObtuseMono.endX, lam₀]
  congr 2; ring

/-- **The extended system restricts to the obtuse system**: for `L ≠ 0`, `(λ, φ, L)` is a zero of
`(J_O, R, I/L²)` exactly when `(φ, ψ, λ)` with `ψ = θ₂ - φ - L` is a zero of the obtuse system
`(J_O, I, R)` at `θ₂`. -/
theorem extSys_eq_zero_iff {lam φ L : ℝ} (hL : L ≠ 0) :
    extSys (lam, φ, L) = 0 ↔ PhiO (θ₂, φ, θ₂ - φ - L, lam) = 0 := by
  have hI := momentIO_eq θ₂ φ L lam
  simp only [extSys, ιE, PhiO, jq, Pq, MRreg, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  rw [hI]
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by rw [h3, mul_zero], h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, (mul_eq_zero.mp h2).resolve_left hL2⟩

/-- **Theorem 13.6.3(d)**: the end point is a zero of the extended system. -/
theorem clause_d_zero : extSys xEnd = 0 := by
  have hM := Mreg_base
  simp only [Mreg, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hM
  simp only [extSys, ιE_xEnd, jq_base, hM.1, hM.2, Prod.mk_zero_zero]

/-- **Theorem 13.6.3(d), uniqueness**: the end point is the only zero of the extended system with
`L = 0`, `0 < φ < θ₂/2` and `λ ∈ ℝ`. (Only the two moment equations are used: at `L = 0` they
force `f(φ) = τ` and `g(φ) = τ + s`, hence `F₂(θ₂, φ) = 0` and `φ = t₁`.) -/
theorem clause_d_unique {lam φ : ℝ} (h0 : 0 < φ) (h1 : φ < θ₂ / 2)
    (h : extSys (lam, φ, 0) = 0) : (lam, φ, (0 : ℝ)) = xEnd := by
  simp only [extSys, ιE, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  obtain ⟨-, hR, hI⟩ := h
  rw [MRreg_zero] at hR
  rw [MIreg_zero] at hI
  have hs : sin θ₂ ≠ 0 := sθ₂_pos.ne'
  have hf : fI θ₂ lam φ = tan (θ₂ / 2) := by linarith
  have hg : gI θ₂ lam φ = tan (θ₂ / 2) + sin θ₂ := by
    have : (gI θ₂ lam φ - tan (θ₂ / 2)) / sin θ₂ = 1 := by linarith
    rw [div_eq_one_iff_eq hs] at this
    linarith
  have hch : cos (θ₂ / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_div_two_lt_θ₂', pi_pos], by linarith [θ₂_lt_pi']⟩).ne'
  have hF := F₂_eq_zero_of_uv hs hch hf hg
  have hφ : φ = ObtuseMono.t₂ := by
    rw [ObtuseMono.t₂_eq_tTwo]
    exact eq_tTwo pi_div_two_lt_θ₂' θ₂_lt_pi' h0.le h1.le hF
  subst hφ
  have hlam : lam = lam₀ := by
    have e := hf.trans fI_base.symm
    unfold fI at e
    have : (lam - lam₀) * sin ObtuseMono.t₂ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h sin_t₂_pos.ne'
  rw [hlam]; rfl

/-! ## The Jacobian -/

/-- The linear part of `ιE`. -/
def ℓE : E3 →L[ℝ] Q :=
  ((0 : E3 →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))

theorem ℓE_apply (v : E3) : ℓE v = ((0, v.2.2), (v.2.1, v.1)) := rfl

theorem hasFDerivAt_ιE (x : E3) : HasFDerivAt ιE ℓE x := by
  have h : ιE = fun y => ℓE y + (((θ₂, 0), (0, 0)) : Q) := by
    funext y; simp [ιE, ℓE_apply]
  rw [h]
  exact ℓE.hasFDerivAt.add_const _

theorem hasFDerivAt_comp_ιE {F : Q → ℝ} (hF : ContDiffOn ℝ 1 F UQ) :
    HasFDerivAt (fun x => F (ιE x)) ((fderiv ℝ F bQ).comp ℓE) xEnd :=
  (hasFDerivAt_bQ hF).comp xEnd (hasFDerivAt_ιE xEnd)

/-- The derivative of `extSys` at the end point. -/
def DE : E3 →L[ℝ] E3 :=
  ((fderiv ℝ jq bQ).comp ℓE).prod
    (((fderiv ℝ MRreg bQ).comp ℓE).prod ((fderiv ℝ MIreg bQ).comp ℓE))

theorem hasFDerivAt_extSys : HasFDerivAt extSys DE xEnd :=
  (hasFDerivAt_comp_ιE cd_jq).prodMk
    ((hasFDerivAt_comp_ιE cd_MRreg).prodMk (hasFDerivAt_comp_ιE cd_MIreg))

/-- The total `L`-derivative along the implicit curve of the moments. -/
theorem fderiv_line {F : Q → ℝ} (hF : ContDiffOn ℝ 1 F UQ) {v : ℝ}
    (hv : HasDerivAt (fun L => F (γ L)) v 0) :
    fderiv ℝ F bQ ((0, 1), (0, 0)) + fderiv ℝ F bQ ((0, 0), (δψ.1, δψ.2)) = v :=
  (fderiv_γ hF).unique hv

theorem DE_injective : Function.Injective DE := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨dl, dp, dL⟩ hv'
  simp only [DE, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, ℓE_apply,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hv'
  obtain ⟨hJ, hR, hI⟩ := hv'
  -- the decomposition along the implicit curve
  set w : ℝ × ℝ := (dp, dl) - dL • δψ with hw
  have hdec : (((0, dL), (dp, dl)) : Q) =
      dL • ((((0, 1), (0, 0)) : Q) + ((0, 0), (δψ.1, δψ.2))) + ((0, 0), w) := by
    rw [hw]; ext <;> simp
  have hzI := zero_of_eventually (fderiv_γ cd_MIreg)
    (Mreg_γ_eventually.mono fun L h => congrArg Prod.fst h)
  have hzR := zero_of_eventually (fderiv_γ cd_MRreg)
    (Mreg_γ_eventually.mono fun L h => congrArg Prod.snd h)
  have hzJ := fderiv_line cd_jq hasDerivAt_Jline
  have key : ∀ F : Q → ℝ, fderiv ℝ F bQ ((0, dL), (dp, dl)) =
      dL * (fderiv ℝ F bQ ((0, 1), (0, 0)) + fderiv ℝ F bQ ((0, 0), (δψ.1, δψ.2))) +
        fderiv ℝ F bQ ((0, 0), w) := by
    intro F
    rw [hdec, map_add, map_smul, map_add, smul_eq_mul]
  have hwI : fderiv ℝ MIreg bQ ((0, 0), w) = 0 := by
    have := key MIreg; rw [hzI, hI] at this; linarith
  have hwR : fderiv ℝ MRreg bQ ((0, 0), w) = 0 := by
    have := key MRreg; rw [hzR, hR] at this; linarith
  have hTw : Tb w = Tb 0 := by
    rw [map_zero]
    simp only [Tb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, fderiv_Mreg,
      ContinuousLinearMap.prod_apply]
    show (fderiv ℝ MIreg bQ (((0, 0), w) : Q), fderiv ℝ MRreg bQ (((0, 0), w) : Q)) = 0
    rw [hwI, hwR]; rfl
  have hw0 : w = 0 := Tb_inj hTw
  have hJ' := key jq
  rw [hzJ, hJ, hw0] at hJ'
  have hdL : dL = 0 := by
    have : dL * dJ = 0 := by
      have h0 : fderiv ℝ jq bQ (((0, 0), (0 : ℝ × ℝ)) : Q) = 0 := by
        rw [show (((0, 0), (0 : ℝ × ℝ)) : Q) = 0 from rfl, map_zero]
      linarith
    exact (mul_eq_zero.mp this).resolve_right dJ_neg.ne
  subst hdL
  have : (dp, dl) = (0 : ℝ × ℝ) := by
    rw [hw, zero_smul, sub_zero] at hw0; exact hw0
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at this
  obtain ⟨rfl, rfl⟩ := this
  rfl

/-- **Theorem 13.6.3(d), the Jacobian**: the extended system is differentiable at the end point
and its Jacobian in `(λ, φ, L)` is invertible. -/
theorem clause_d_jacobian :
    HasFDerivAt extSys DE xEnd ∧ fderiv ℝ extSys xEnd = DE ∧ DE.IsInvertible :=
  ⟨hasFDerivAt_extSys, hasFDerivAt_extSys.fderiv, isInvertible_of_injective DE DE_injective⟩

/-! ## No positive-length solution at `θ₂`, conditionally -/

/-- **Theorem 13.6.3(d), "at `θ₂` there is no positive-length five-phase solution"**, from
simplicity at `θ₂`: given Lemma 16.4.2 at `θ₂` (`GerverSimpleθ₂`), the pivots of the obtuse
system at `θ₂` (`ObtuseSimpleθ₂`) and the regularity at the switch at `θ₂`
(`InterfaceTransversalθ₂`), there is no five-phase root of either type at `θ₂` (every such root
has `L > 0`). These three hypotheses are the statements proved on `[π/2, θ₂)`
(`gerverSimple`, `obtuseSimple`, `PivotIface5.interface_regular`), at the closed end `θ₂`. -/
theorem clause_d_none_of (hG : GerverSimpleθ₂) (hO : ObtuseSimpleθ₂)
    (hI : InterfaceTransversalθ₂) : ∀ c : E3, ¬ obtuseTriple θ₂ c := by
  have hGn := gerverNoneAtθ₂Strict_of obtuseFiveInputs.unique regularizedEndθ₂ hG hI
  have hOn := obtuseNoneAtθ₂Strict_of obtuseFiveInputs.unique regularizedEndθ₂ hO
  rintro ⟨φ, ψ, lam⟩ (hr | hr)
  · exact hGn φ ψ lam hr.1 hr.2.1 hr.2.2.1.le hr.2.2.2
  · rcases eq_or_lt_of_le hr.2.1 with e | e
    · have hs : sin θ₂ ≠ 0 := sθ₂_pos.ne'
      simp only at e
      subst e
      have hφ : φ < θ₂ / 2 := by have := hr.2.2.1; simp only at this; linarith
      exact hGn φ (θ₂ / 2) lam hr.1 hφ le_rfl ((gerverTypeMatch_half_iff hs).mpr hr.2.2.2)
    · exact hOn φ ψ lam e hr

end AngledSofa.Paper.T1363
