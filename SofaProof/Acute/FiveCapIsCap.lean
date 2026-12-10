import SofaProof.Acute.Thm1041Max

/-!
# The five-phase cap is a θ-cap (the cap part of (S1) of Theorem 10.4.1)

For the five-phase cap `K = fiveCap θ φ ψ lam` at a five-phase root this file proves
`IsCapθ θ θ K` (`isCapθ_fiveCap`): `K` is a compact convex body in the strip with
`h_K(π/2) = 1`, cut out by its supporting half-planes with normals in `J`. The proof uses the
support function `h_K(α(t)) = y(t) · u_α(t)`, `h_K(β(t)) = y(t) · u_β(t)` of
`Thm1041Value.lean`.

`FiveInjCap` (that is, `K ∈ K^i_θ`) then reduces to the injectivity condition `FiveInjCond`
((I1) and (I2) of Definition 9.4.1, which (S1) of Theorem 10.4.1 asserts) and the width
condition `FiveWidth` ((W), i.e. (W-G) of Proposition 10.3.1(c), the first half of
Proposition A.4.3) (`fiveInjCap_of`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

namespace Setup

open Real Set Sofa MeasureTheory FivePhase
open scoped RealInnerProductSpace

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-- `K` is bounded. -/
theorem isBounded_fiveCap : Bornology.IsBounded (Acute.fiveCap θ φ ψ lam) := by
  have hs := S.hs
  have hc := S.hc
  set A := |Y1 θ 𝔣 0| + |Y1 θ 𝔣 θ| + cos θ / sin θ
  refine isBounded_iff_forall_norm_le.2 ⟨A + 1, fun p hp => ?_⟩
  have hy0 : 0 ≤ p 1 := hp.1
  have hy1 : p 1 ≤ 1 := hp.2.1
  have ha := (hp.2.2 0 ⟨le_rfl, S.h0.le⟩).1
  have hb := (hp.2.2 θ ⟨S.h0.le, le_rfl⟩).2
  simp only [aval, bval, sub_zero, Y2_zero, Y2_self S.hf] at ha hb
  have hk : 0 ≤ cos θ / sin θ := div_nonneg hc hs.le
  have hk' : cos θ / sin θ * sin θ = cos θ := div_mul_cancel₀ _ hs.ne'
  have h1 := le_abs_self (Y1 θ 𝔣 0)
  have h2 := neg_abs_le (Y1 θ 𝔣 θ)
  have h3 := abs_nonneg (Y1 θ 𝔣 0)
  have h4 := abs_nonneg (Y1 θ 𝔣 θ)
  refine norm_le_add_of_abs_coord_le ?_ (abs_le.2 ⟨by linarith, hy1⟩)
  rw [abs_le]
  constructor
  · -- `x ≥ Y1(θ) − (1 − y) c / s`
    have : (Y1 θ 𝔣 θ - cos θ / sin θ) * sin θ ≤ p 0 * sin θ := by
      rw [sub_mul, hk']; nlinarith [mul_nonneg hy0 hc]
    have := le_of_mul_le_mul_right this hs
    linarith
  · have : p 0 * sin θ ≤ (Y1 θ 𝔣 0 + cos θ / sin θ) * sin θ := by
      rw [add_mul, hk']; nlinarith [mul_nonneg hy0 hc]
    have := le_of_mul_le_mul_right this hs
    linarith

/-- `K` is compact. -/
theorem isCompact_fiveCap : IsCompact (Acute.fiveCap θ φ ψ lam) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_cap θ 𝔣) S.isBounded_fiveCap

/-- `K` lies in the strip. -/
theorem fiveCap_subset_Pθ : Acute.fiveCap θ φ ψ lam ⊆ Acute.Pθ θ θ := by
  intro p hp
  refine ⟨⟨hp.1, hp.2.1⟩, ?_, ?_⟩ <;>
    simp only [Acute.inner_u_al, sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add]
  · exact hp.1
  · exact hp.2.1

/-- `h_K(π/2) = 1`. -/
theorem supportFn_top : supportFn (Acute.fiveCap θ φ ψ lam) (π / 2) = 1 := by
  rw [← Acute.al_self θ, S.supportFn_al ⟨S.h0.le, le_rfl⟩]
  simp [Y2_self S.hf]

/-- `K = P ∩ ⋂_{φ ∈ J} H_K(φ)`. -/
theorem fiveCap_eq_iInter :
    Acute.fiveCap θ φ ψ lam = Acute.Pθ θ θ ∩
      ⋂ φ' ∈ Acute.capJ θ θ, hpLe φ' (supportFn (Acute.fiveCap θ φ ψ lam) φ') := by
  ext p
  constructor
  · intro hp
    refine ⟨S.fiveCap_subset_Pθ hp, mem_iInter₂.2 fun φ' _ => ?_⟩
    exact le_supportFn S.isCompact_fiveCap hp φ'
  · rintro ⟨hP, hJ⟩
    have hJ' := mem_iInter₂.1 hJ
    have hy : 0 ≤ p 1 ∧ p 1 ≤ 1 := hP.1
    refine ⟨hy.1, hy.2, fun t ht => ⟨?_, ?_⟩⟩
    · have h := hJ' _ (Acute.al_mem_capJ (θ := θ) ht)
      simp only [hpLe, mem_ofPred_eq, S.supportFn_al ht, Acute.inner_u_al] at h
      unfold aval; linarith
    · have h := hJ' _ (Acute.be_mem_capJ (θ := θ) ht)
      simp only [hpLe, mem_ofPred_eq, S.supportFn_be ht, Acute.inner_u_be] at h
      unfold bval; linarith

/-- **The five-phase cap is a θ-cap** (Definition 5.3.1). -/
theorem isCapθ_fiveCap : Acute.IsCapθ θ θ (Acute.fiveCap θ φ ψ lam) := by
  have hs : Acute.Setup θ θ := ⟨S.h0, S.h1, S.h0, le_rfl⟩
  refine (Acute.isCapθ_iff hs).mpr ⟨convex_cap θ 𝔣, S.isCompact_fiveCap,
    ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩, S.fiveCap_subset_Pθ, S.supportFn_top, ?_,
    S.fiveCap_eq_iInter⟩
  rw [Acute.al_self]; exact S.supportFn_top

/-- The outer corner of the supporting hallway of `K` is the five-phase outer corner. -/
theorem outerC_fiveCap {t : ℝ} (ht : t ∈ Icc 0 θ) :
    Acute.outerC θ (Acute.fiveCap θ φ ψ lam) t = pt (Y1 θ 𝔣 t) (Y2 θ 𝔣 t) := by
  have hs := S.hs.ne'
  have e1 : sin (θ - t) = sin θ * cos t - cos θ * sin t := sin_sub θ t
  have e2 : cos (θ - t) = cos θ * cos t + sin θ * sin t := cos_sub θ t
  ext i
  fin_cases i
  · simp only [Acute.outerC, S.supportFn_al ht, S.supportFn_be ht, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, Acute.v_al_zero, Acute.v_be_zero, Fin.zero_eta, pt_zero]
    rw [e1, e2]; field_simp; linear_combination (Y1 θ 𝔣 t * sin θ) * sin_sq_add_cos_sq t
  · simp only [Acute.outerC, S.supportFn_al ht, S.supportFn_be ht, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, Acute.v_al_one, Acute.v_be_one, Fin.mk_one, pt_one]
    rw [e1, e2]; field_simp; linear_combination (Y2 θ 𝔣 t * sin θ) * sin_sq_add_cos_sq t

/-- The inner corner `q_K(t)` of `K` is the five-phase inner corner `q(t)` on `[0, θ]`. -/
theorem innerC_fiveCap {t : ℝ} (ht : t ∈ Icc 0 θ) :
    Acute.innerC θ (Acute.fiveCap θ φ ψ lam) t = pt (Q1 θ 𝔣 t) (Q2 θ 𝔣 t) := by
  have hs := S.hs.ne'
  have hc1 : 1 + cos θ ≠ 0 := by linarith [S.hc]
  have hτ : tan (θ / 2) = sin θ / (1 + cos θ) := by
    rw [S.tau_eq']; field_simp; nlinarith [sin_sq_add_cos_sq θ]
  have e1 : sin (θ - t) = sin θ * cos t - cos θ * sin t := sin_sub θ t
  have e2 : cos (θ - t) = cos θ * cos t + sin θ * sin t := cos_sub θ t
  rw [Acute.innerC, S.outerC_fiveCap ht]
  ext i
  fin_cases i
  · simp only [Acute.wθ, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Acute.u_al_zero, Acute.u_be_zero, Fin.zero_eta, pt_zero, Q1, hτ]
    rw [e1]; field_simp; ring
  · simp only [Acute.wθ, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Acute.u_al_one, Acute.u_be_one, Fin.mk_one, pt_one, Q2, hτ]
    rw [e2]; field_simp; ring

end Setup

end RA

end FiveSofa

namespace Acute

open Real Set Sofa MeasureTheory

/-- The five-phase cap is a θ-cap at every five-phase root, `φ* < θ ≤ π/2`. -/
theorem isCapθ_fiveCap {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hs : FivePhaseSpec θ φ ψ lam) : IsCapθ θ θ (fiveCap θ φ ψ lam) :=
  (⟨φStar_pos'.trans hθ, h1, hs⟩ : FiveSofa.RA.Setup θ φ ψ lam).isCapθ_fiveCap

/-- **(S1) of Theorem 10.4.1**, the injectivity part: the five-phase cap satisfies the
injectivity condition of Definition 9.4.1, (I1) `σ_K` has no atoms in
`[α(0), π/2) ∪ (π/2, β(θ)]` and (I2) `f⁺, g⁺ > τ` on `(0, θ)`. -/
def FiveInjCond : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
    InjCond θ (fiveCap θ φ ψ lam)

/-- **(S4) of Theorem 10.4.1**, the width part: the five-phase cap satisfies (W), i.e. (W-G) of
Proposition 10.3.1(c) (the first half of Proposition A.4.3). -/
def FiveWidth : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
    WidthCond θ φ (fiveCap θ φ ψ lam)

/-- `FiveInjCap` from the injectivity and width conditions. -/
theorem fiveInjCap_of (hI : FiveInjCond) (hW : FiveWidth) : FiveInjCap :=
  fun θ hθ h1 φ ψ lam hs =>
    ⟨isCapθ_fiveCap hθ h1 hs, hI θ hθ h1 φ ψ lam hs, hW θ hθ h1 φ ψ lam hs⟩

end Acute

end AngledSofa
