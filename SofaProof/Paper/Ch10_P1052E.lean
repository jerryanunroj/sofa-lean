import SofaProof.Paper.Ch10_D1021Ex
import SofaProof.Paper.Ch10_P1031G
import SofaProof.Paper.Ch10_T1064Cap
import SofaProof.Paper.Ch19_T1962
import SofaProof.Paper.Ch08_T845

/-!
# Proposition 10.5.2: existence of the five-phase cap for prescribed cuts

**Proposition 10.5.2 (Uniqueness).** Let `φ* < θ ≤ π/2`. For every `(φ, ψ)` with
`0 < φ < ψ < θ/2` there is exactly one five-phase cap with parameters `(φ, ψ)` and
`y(0) = (0, 1)`. It has `f(φ) > τ`, `f(θ − φ) > τ`, and `f` strictly increasing on `[φ, θ − φ]`.
The matching equation (10.3) has exactly one solution `(φ, ψ)` with `0 < φ < ψ < θ/2`, namely the
solution of Theorem 10.5.1. At it, `det ∂(N, T)/∂(φ, ψ) > 0` and `F(ψ) < 1`.

The repository proves the uniqueness of the cap (`prop1052_cap_translate`), the arm statements
(`prop1052_cap'`), the matching statements (`prop1052_cap_matching`, `prop1052`), and the
existence of a five-phase cap *at the solution of the matching equation*
(`exists_fivePhaseCap_matching`). This file proves the existence for **every** pair of cuts:

* `isFivePhaseCap_fiveCap_of_noMatch`, `isFivePhaseCap_fiveCap_lamOf`: for `0 < θ ≤ π/2`,
  `0 < φ < ψ < θ/2` and `λ = lamOf θ φ ψ` (the constant of (P)), the spec-frame cap
  `fiveCap θ φ ψ λ` is a five-phase cap with parameters `(φ, ψ)` (Definition 10.2.1,
  `IsFivePhaseCap`). No matching equation is assumed.
* `p1052e_isFivePhaseCap_translate`, `p1052e_normalize`: horizontal translates of five-phase caps
  are five-phase caps with the same parameters (the contacts and `y` move with the translation,
  the arms and the surface area measure `σ_K` do not), and every five-phase cap has a translate
  with `y(0) = (0, 1)`.
* `prop1052_existsUnique_cap`: **exactly one** five-phase cap with parameters `(φ, ψ)` and
  `y(0) = (0, 1)`, for every `0 < θ ≤ π/2`; `prop1052_existsUnique_cap'` is the printed range
  `φ* < θ ≤ π/2`. Uniqueness is `prop1052_cap_translate` (`Ch10_T1064Cap.lean`).
* `prop1052_cap_full`: the cap statements of Proposition 10.5.2 together.

## Method

`Ch10_D1021Ex.lean` proves `IsFivePhaseCap` for `fiveCap` under `FiveSofa.RA.Setup` (which
includes the matching equation). Its proof, and the lemmas of `Acute/FiveCapIsCap.lean`,
`Acute/FiveInjCond.lean`, `Acute/FiveTails.lean` and `AcuteMono/RA/Curves.lean` on which it
depends, never use the matching equation. As in `Ch10_P1031G.lean`, we repeat them in the
namespace `FiveSofa.RA.Setup.NoMatch` (hypotheses without the matching equation), with the prefix
`e_` on each name; the proofs are unchanged. The hypotheses `NoMatch` follow from the cuts alone
(`NoMatch.of_junction`, the continuity equation with `λ = lamOf θ φ ψ`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

namespace Setup

namespace NoMatch

open Real Set Sofa MeasureTheory Filter Topology FivePhase
open scoped RealInnerProductSpace

variable {θ φ ψ lam : ℝ} (S : NoMatch θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

local notation "𝒦" => Acute.fiveCap θ φ ψ lam

/-! ### Copied from `SofaProof.Acute.FiveCapIsCap` -/

theorem e_isBounded_fiveCap : Bornology.IsBounded (Acute.fiveCap θ φ ψ lam) := by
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
  · have : (Y1 θ 𝔣 θ - cos θ / sin θ) * sin θ ≤ p 0 * sin θ := by
      rw [sub_mul, hk']; nlinarith [mul_nonneg hy0 hc]
    have := le_of_mul_le_mul_right this hs
    linarith
  · have : p 0 * sin θ ≤ (Y1 θ 𝔣 0 + cos θ / sin θ) * sin θ := by
      rw [add_mul, hk']; nlinarith [mul_nonneg hy0 hc]
    have := le_of_mul_le_mul_right this hs
    linarith

theorem e_isCompact_fiveCap : IsCompact (Acute.fiveCap θ φ ψ lam) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_cap θ 𝔣) S.e_isBounded_fiveCap

theorem e_fiveCap_subset_Pθ : Acute.fiveCap θ φ ψ lam ⊆ Acute.Pθ θ θ := by
  intro p hp
  refine ⟨⟨hp.1, hp.2.1⟩, ?_, ?_⟩ <;>
    simp only [Acute.inner_u_al, sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add]
  · exact hp.1
  · exact hp.2.1

theorem e_supportFn_top : supportFn (Acute.fiveCap θ φ ψ lam) (π / 2) = 1 := by
  rw [← Acute.al_self θ, S.supportFn_al ⟨S.h0.le, le_rfl⟩]
  simp [Y2_self S.hf]

theorem e_fiveCap_eq_iInter :
    Acute.fiveCap θ φ ψ lam = Acute.Pθ θ θ ∩
      ⋂ φ' ∈ Acute.capJ θ θ, hpLe φ' (supportFn (Acute.fiveCap θ φ ψ lam) φ') := by
  ext p
  constructor
  · intro hp
    refine ⟨S.e_fiveCap_subset_Pθ hp, mem_iInter₂.2 fun φ' _ => ?_⟩
    exact le_supportFn S.e_isCompact_fiveCap hp φ'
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

theorem e_isCapθ_fiveCap : Acute.IsCapθ θ θ (Acute.fiveCap θ φ ψ lam) := by
  have hs : Acute.Setup θ θ := ⟨S.h0, S.h1, S.h0, le_rfl⟩
  refine (Acute.isCapθ_iff hs).mpr ⟨convex_cap θ 𝔣, S.e_isCompact_fiveCap,
    ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩, S.e_fiveCap_subset_Pθ, S.e_supportFn_top, ?_,
    S.e_fiveCap_eq_iInter⟩
  rw [Acute.al_self]; exact S.e_supportFn_top

theorem e_outerC_fiveCap {t : ℝ} (ht : t ∈ Icc 0 θ) :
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

/-! ### Copied from `SofaProof.Acute.FiveInjCond` -/

theorem e_hasDerivAt_aval (x y t : ℝ) :
    HasDerivAt (fun s => aval θ 𝔣 s x y)
      (𝔣 t - (x - Y1 θ 𝔣 t) * cos (θ - t) + (y - Y2 θ 𝔣 t) * sin (θ - t)) t := by
  have hs := S.hs.ne'
  have h1 := hasDerivAt_Y1 (θ := θ) S.hf t
  have h2 := hasDerivAt_Y2 (θ := θ) S.hf t
  have hsn : HasDerivAt (fun s => sin (θ - s)) (cos (θ - t) * (-1)) t :=
    ((hasDerivAt_id t).const_sub θ).sin
  have hcs : HasDerivAt (fun s => cos (θ - s)) (-sin (θ - t) * (-1)) t :=
    ((hasDerivAt_id t).const_sub θ).cos
  have key : sin (θ - t) * cos t + cos (θ - t) * sin t = sin θ := by
    rw [← sin_add]; ring_nf
  refine ((((hasDerivAt_const t x).sub h1).mul hsn).add
    (((hasDerivAt_const t y).sub h2).mul hcs)).congr_deriv ?_
  simp only [Pi.sub_apply]
  field_simp
  linear_combination 𝔣 t * key

theorem e_hasDerivAt_bval (x y t : ℝ) :
    HasDerivAt (fun s => bval θ 𝔣 s x y)
      (-𝔣 (θ - t) - (x - Y1 θ 𝔣 t) * cos t - (y - Y2 θ 𝔣 t) * sin t) t := by
  have hs := S.hs.ne'
  have h1 := hasDerivAt_Y1 (θ := θ) S.hf t
  have h2 := hasDerivAt_Y2 (θ := θ) S.hf t
  have key : sin (θ - t) * cos t + cos (θ - t) * sin t = sin θ := by
    rw [← sin_add]; ring_nf
  refine ((((hasDerivAt_const t x).sub h1).mul (hasDerivAt_sin t)).neg.add
    (((hasDerivAt_const t y).sub h2).mul (hasDerivAt_cos t))).congr_deriv ?_
  simp only [Pi.sub_apply]
  field_simp
  linear_combination (-𝔣 (θ - t)) * key

theorem e_face_al {t : ℝ} (ht : t ∈ Ico 0 θ) {p : ℝ²} (hp : p ∈ 𝒦)
    (hpt : ⟪p, u (Acute.al θ t)⟫ = supportFn 𝒦 (Acute.al θ t)) :
    p = pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) := by
  have htI : t ∈ Icc 0 θ := ⟨ht.1, ht.2.le⟩
  set x := p 0
  set y := p 1
  have hA : aval θ 𝔣 t x y = 0 := by
    rw [Acute.inner_u_al, S.supportFn_al htI] at hpt
    unfold aval; linarith
  have hle : ∀ s ∈ Icc 0 θ, aval θ 𝔣 s x y ≤ aval θ 𝔣 t x y := fun s hs => by
    rw [hA]; exact (hp.2.2 s hs).1
  set D := 𝔣 t - (x - Y1 θ 𝔣 t) * cos (θ - t) + (y - Y2 θ 𝔣 t) * sin (θ - t) with hDdef
  have hDer := S.e_hasDerivAt_aval x y t
  have hpy := sin_sq_add_cos_sq (θ - t)
  unfold aval at hA
  have hD : D = 0 := by
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have hD0 := deriv_nonpos_of_max_left S.h0 hle hDer
      have hy0 : 0 ≤ y := hp.1
      have hf0 := S.arm_zero
      have hs := S.hs
      rw [sub_zero] at hpy hA hDdef
      rw [Y2_zero] at hA hDdef
      have e : sin θ * (1 / sin θ) = 1 := by field_simp
      have hyD : y = sin θ * D := by
        rw [hDdef, hf0]
        linear_combination cos θ * hA - (y - 1) * hpy - e
      have : 0 ≤ D := by
        by_contra hneg; push Not at hneg; nlinarith
      linarith
    · exact deriv_eq_zero_of_max_Icc ⟨h0, ht.2⟩ hle hDer
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pt_zero, Ca1]
    linear_combination sin (θ - t) * hA - cos (θ - t) * hD + -(x - Y1 θ 𝔣 t) * hpy
  · simp only [Fin.mk_one, pt_one, Ca2]
    linear_combination cos (θ - t) * hA + sin (θ - t) * hD + -(y - Y2 θ 𝔣 t) * hpy

theorem e_face_be {t : ℝ} (ht : t ∈ Ioc 0 θ) {p : ℝ²} (hp : p ∈ 𝒦)
    (hpt : ⟪p, u (Acute.be t)⟫ = supportFn 𝒦 (Acute.be t)) :
    p = pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) := by
  have htI : t ∈ Icc 0 θ := ⟨ht.1.le, ht.2⟩
  set x := p 0
  set y := p 1
  have hB : bval θ 𝔣 t x y = 0 := by
    rw [Acute.inner_u_be, S.supportFn_be htI] at hpt
    unfold bval; linarith
  have hle : ∀ s ∈ Icc 0 θ, bval θ 𝔣 s x y ≤ bval θ 𝔣 t x y := fun s hs => by
    rw [hB]; exact (hp.2.2 s hs).2
  set D := -𝔣 (θ - t) - (x - Y1 θ 𝔣 t) * cos t - (y - Y2 θ 𝔣 t) * sin t with hDdef
  have hDer := S.e_hasDerivAt_bval x y t
  have hpy := sin_sq_add_cos_sq t
  unfold bval at hB
  have hD : D = 0 := by
    rcases ht.2.eq_or_lt with h0 | h0
    · subst t
      have hD0 := deriv_nonneg_of_max_right S.h0 hle hDer
      have hy0 : 0 ≤ y := hp.1
      have hf0 := S.arm_zero
      have hs := S.hs
      rw [sub_self] at hDdef
      rw [Y2_self S.hf] at hB hDdef
      have e : sin θ * (1 / sin θ) = 1 := by field_simp
      have hyD : y = -(sin θ * D) := by
        rw [hDdef, hf0]
        linear_combination cos θ * hB - (y - 1) * hpy - e
      have : D ≤ 0 := by
        by_contra hneg; push Not at hneg; nlinarith
      linarith
    · exact deriv_eq_zero_of_max_Icc ⟨ht.1, h0⟩ hle hDer
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pt_zero, Cb1]
    linear_combination -(sin t) * hB - cos t * hD + -(x - Y1 θ 𝔣 t) * hpy
  · simp only [Fin.mk_one, pt_one, Cb2]
    linear_combination cos t * hB - sin t * hD + -(y - Y2 θ 𝔣 t) * hpy

theorem e_vtxP_al {t : ℝ} (ht : t ∈ Ico 0 θ) :
    vtxP 𝒦 (Acute.al θ t) = pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) := by
  have h := vtxP_mem_edge S.e_isCompact_fiveCap ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩ (Acute.al θ t)
  rw [mem_edge_iff] at h
  exact S.e_face_al ht h.1 h.2

theorem e_vtxP_be {t : ℝ} (ht : t ∈ Ioc 0 θ) :
    vtxP 𝒦 (Acute.be t) = pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) := by
  have h := vtxP_mem_edge S.e_isCompact_fiveCap ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩ (Acute.be t)
  rw [mem_edge_iff] at h
  exact S.e_face_be ht h.1 h.2

theorem e_vtxM_be {t : ℝ} (ht : t ∈ Ioc 0 θ) :
    vtxM 𝒦 (Acute.be t) = pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) := by
  have h := vtxM_mem_edge S.e_isCompact_fiveCap ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩ (Acute.be t)
  rw [mem_edge_iff] at h
  exact S.e_face_be ht h.1 h.2

/-! ### Copied from `SofaProof.Acute.FiveTails` and `SofaProof.AcuteMono.RA` -/

theorem e_fiveCap_nonempty : (𝒦).Nonempty := ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩

theorem e_countable_mbreaks : ((fun b => θ - b) '' breaks θ φ ψ).Countable :=
  (breaks_countable θ φ ψ).image _

theorem e_intervalIntegrable_rhoA_sub (a b : ℝ) :
    IntervalIntegrable (fun u => rhoA θ φ ψ lam (θ - u)) volume a b := by
  have := (S.intervalIntegrable_rhoA (θ - a) (θ - b)).comp_sub_left θ
  rwa [sub_sub_cancel, sub_sub_cancel] at this

theorem e_arcFn_al_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < θ) :
    arcFn 𝒦 (Acute.al θ b) - arcFn 𝒦 (Acute.al θ a) = ∫ t in a..b, rhoA θ φ ψ lam t := by
  have hh := continuous_supportFn S.e_isCompact_fiveCap S.e_fiveCap_nonempty
  set G : ℝ → ℝ := fun t => -(Ca1 θ 𝔣 t * cos (θ - t)) + Ca2 θ 𝔣 t * sin (θ - t) with hGdef
  set H : ℝ → ℝ := fun t => Ca1 θ 𝔣 t * sin (θ - t) + Ca2 θ 𝔣 t * cos (θ - t) with hHdef
  have hG : ∀ t ∈ Ico 0 θ, ⟪vtxP 𝒦 (Acute.al θ t), v (Acute.al θ t)⟫ = G t := fun t ht => by
    rw [S.e_vtxP_al ht, inner_eq]
    simp only [pt_zero, pt_one, Acute.v_al_zero, Acute.v_al_one, hGdef]; ring
  have hH : ∀ t ∈ Icc 0 θ, supportFn 𝒦 (Acute.al θ t) = H t := fun t ht => by
    rw [S.supportFn_al ht]; simp only [hHdef, Ca1, Ca2]; ring
  have hc1 := continuous_Ca1 (θ := θ) S.hf
  have hc2 := continuous_Ca2 (θ := θ) S.hf
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hHc : Continuous H := by simp only [hHdef]; fun_prop
  have hGd : ∀ t ∉ breaks θ φ ψ, HasDerivAt G (rhoA θ φ ψ lam t - H t) t := fun t ht => by
    have hsn : HasDerivAt (fun s => sin (θ - s)) (cos (θ - t) * (-1)) t :=
      ((hasDerivAt_id t).const_sub θ).sin
    have hcs : HasDerivAt (fun s => cos (θ - s)) (-sin (θ - t) * (-1)) t :=
      ((hasDerivAt_id t).const_sub θ).cos
    refine (((S.hasDerivAt_Ca1 ht).mul hcs).neg.add ((S.hasDerivAt_Ca2 ht).mul hsn)).congr_deriv ?_
    simp only [hHdef]
    linear_combination rhoA θ φ ψ lam t * sin_sq_add_cos_sq (θ - t)
  have hFTC := integral_eq_sub_of_deriv_off (breaks_countable θ φ ψ) hGc hGd
    ((S.intervalIntegrable_rhoA a b).sub (hHc.intervalIntegrable a b))
  rw [intervalIntegral.integral_sub (S.intervalIntegrable_rhoA a b)
    (hHc.intervalIntegrable a b)] at hFTC
  have hint : ∫ s in Acute.al θ a..Acute.al θ b, supportFn 𝒦 s = ∫ t in a..b, H t := by
    rw [show Acute.al θ a = a + (π / 2 - θ) from rfl, show Acute.al θ b = b + (π / 2 - θ) from rfl,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact hH t ⟨ha.trans ht.1, ht.2.trans hb.le⟩
  have hsub := intervalIntegral.integral_interval_sub_left
    (hh.intervalIntegrable (μ := volume) 0 (Acute.al θ b))
    (hh.intervalIntegrable (μ := volume) 0 (Acute.al θ a))
  unfold arcFn
  rw [hG b ⟨ha.trans hab, hb⟩, hG a ⟨ha, hab.trans_lt hb⟩]
  linarith

theorem e_arcFn_be_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ θ) :
    arcFn 𝒦 (Acute.be b) - arcFn 𝒦 (Acute.be a) = ∫ t in a..b, rhoA θ φ ψ lam (θ - t) := by
  have hh := continuous_supportFn S.e_isCompact_fiveCap S.e_fiveCap_nonempty
  set G : ℝ → ℝ := fun t => -(Cb1 θ 𝔣 t * cos t) - Cb2 θ 𝔣 t * sin t with hGdef
  set H : ℝ → ℝ := fun t => -(Cb1 θ 𝔣 t * sin t) + Cb2 θ 𝔣 t * cos t with hHdef
  have hG : ∀ t ∈ Ioc 0 θ, ⟪vtxP 𝒦 (Acute.be t), v (Acute.be t)⟫ = G t := fun t ht => by
    rw [S.e_vtxP_be ht, inner_eq]
    simp only [pt_zero, pt_one, Acute.v_be_zero, Acute.v_be_one, hGdef]; ring
  have hH : ∀ t ∈ Icc 0 θ, supportFn 𝒦 (Acute.be t) = H t := fun t ht => by
    rw [S.supportFn_be ht]; simp only [hHdef, Cb1, Cb2]; ring
  have hc1 := continuous_Cb1 (θ := θ) S.hf
  have hc2 := continuous_Cb2 (θ := θ) S.hf
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hHc : Continuous H := by simp only [hHdef]; fun_prop
  have hGd : ∀ t ∉ (fun b => θ - b) '' breaks θ φ ψ,
      HasDerivAt G (rhoA θ φ ψ lam (θ - t) - H t) t := fun t ht => by
    have hb' : θ - t ∉ breaks θ φ ψ := fun h => ht ⟨θ - t, h, sub_sub_cancel θ t⟩
    have e1 : Cb1 θ 𝔣 = fun u => Mid θ 𝔣 - Ca1 θ 𝔣 (θ - u) := funext (Cb1_eq S.hf)
    have e2 : Cb2 θ 𝔣 = fun u => Ca2 θ 𝔣 (θ - u) := funext (Cb2_eq S.hf)
    have d1 : HasDerivAt (Cb1 θ 𝔣) (-(rhoA θ φ ψ lam (θ - t) * cos t)) t := by
      rw [e1]
      refine (((S.hasDerivAt_Ca1 hb').comp_const_sub θ t).const_sub (Mid θ 𝔣)).congr_deriv ?_
      rw [sub_sub_cancel]; ring
    have d2 : HasDerivAt (Cb2 θ 𝔣) (-(rhoA θ φ ψ lam (θ - t) * sin t)) t := by
      rw [e2]
      refine ((S.hasDerivAt_Ca2 hb').comp_const_sub θ t).congr_deriv ?_
      rw [sub_sub_cancel]
    refine ((d1.mul (hasDerivAt_cos t)).neg.sub (d2.mul (hasDerivAt_sin t))).congr_deriv ?_
    simp only [hHdef]
    linear_combination rhoA θ φ ψ lam (θ - t) * sin_sq_add_cos_sq t
  have hFTC := integral_eq_sub_of_deriv_off S.e_countable_mbreaks hGc hGd
    ((S.e_intervalIntegrable_rhoA_sub a b).sub (hHc.intervalIntegrable a b))
  rw [intervalIntegral.integral_sub (S.e_intervalIntegrable_rhoA_sub a b)
    (hHc.intervalIntegrable a b)] at hFTC
  have hint : ∫ s in Acute.be a..Acute.be b, supportFn 𝒦 s = ∫ t in a..b, H t := by
    rw [show Acute.be a = a + π / 2 from rfl, show Acute.be b = b + π / 2 from rfl,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact hH t ⟨ha.le.trans ht.1, ht.2.trans hb⟩
  have hsub := intervalIntegral.integral_interval_sub_left
    (hh.intervalIntegrable (μ := volume) 0 (Acute.be b))
    (hh.intervalIntegrable (μ := volume) 0 (Acute.be a))
  unfold arcFn
  rw [hG b ⟨ha.trans_le hab, hb⟩, hG a ⟨ha, hab.trans hb⟩]
  linarith

theorem e_rhoA_of_mid {t : ℝ} (h₁ : φ < t) (h₂ : t ≤ θ - ψ) :
    rhoA θ φ ψ lam t = Ga θ 𝔣 t := by
  rw [rhoA, if_neg (not_le.mpr h₁), if_pos h₂]

theorem e_rhoA_of_IV {t : ℝ} (h₁ : θ - ψ < t) (h₂ : t ≤ θ - φ) :
    rhoA θ φ ψ lam t = (1 + Ga θ 𝔣 t) / 2 := by
  rw [rhoA, if_neg (by linarith [S.φ_lt_θψ]), if_neg (not_le.mpr h₁), if_pos h₂]

theorem e_rhoA_of_V {t : ℝ} (h : θ - φ < t) : rhoA θ φ ψ lam t = 1 / 2 := by
  rw [rhoA, if_neg (by linarith [S.φ_lt_θφ]), if_neg (by linarith [S.θψ_lt_θφ]),
    if_neg (not_le.mpr h)]

end NoMatch

end Setup

end RA

end FiveSofa

namespace Paper

open Real Set Sofa MeasureTheory Filter Topology FivePhase FiveSofa
open scoped RealInnerProductSpace

/-! ### Copied from `SofaProof.Paper.Ch10_D1021Ex`, with `NoMatch` in place of `Setup` -/

section P1052E

variable {θ φ ψ lam : ℝ} (S : RA.Setup.NoMatch θ φ ψ lam)
include S

local notation "𝔣" => fivePhaseArm θ φ ψ lam

local notation "𝒦" => Acute.fiveCap θ φ ψ lam

set_option linter.unusedSectionVars false

theorem p1052e_rhoA_continuousAt {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    ContinuousAt (rhoA θ φ ψ lam) t := by
  simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or] at ht
  obtain ⟨h1, h2, h3⟩ := ht
  have hG := continuous_Ga (θ := θ) S.continuous_arm
  rcases lt_or_gt_of_ne h1 with a | a
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds a] with s hs
    rw [rhoA, if_pos (le_of_lt hs)]
  rcases lt_or_gt_of_ne h2 with b | b
  · refine hG.continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds a b] with s hs
    rw [S.e_rhoA_of_mid hs.1 hs.2.le]
  rcases lt_or_gt_of_ne h3 with c | c
  · refine ((by fun_prop : Continuous fun s => (1 + Ga θ 𝔣 s) / 2)).continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds b c] with s hs
    rw [S.e_rhoA_of_IV hs.1 hs.2.le]
  · refine (continuousAt_const (y := (1 / 2 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds c] with s hs
    rw [S.e_rhoA_of_V hs]

theorem p1052e_isOpen_V : IsOpen (breaks θ φ ψ)ᶜ :=
  (((Set.finite_singleton _).insert _).insert _ : (breaks θ φ ψ).Finite).isClosed.isOpen_compl

theorem p1052e_rhoA_continuousOn : ContinuousOn (rhoA θ φ ψ lam) (breaks θ φ ψ)ᶜ :=
  fun _ ht => ((p1052e_rhoA_continuousAt S) ht).continuousWithinAt

theorem p1052e_Ca1_C1 : ContDiffOn ℝ 1 (Ca1 θ 𝔣) (breaks θ φ ψ)ᶜ :=
  d1021_contDiffOn_one (p1052e_isOpen_V S) (fun _ ht => S.hasDerivAt_Ca1 ht)
    (((p1052e_rhoA_continuousOn S).mul
      (by fun_prop : Continuous fun t => cos (θ - t)).continuousOn).neg)

theorem p1052e_Ca2_C1 : ContDiffOn ℝ 1 (Ca2 θ 𝔣) (breaks θ φ ψ)ᶜ :=
  d1021_contDiffOn_one (p1052e_isOpen_V S) (fun _ ht => S.hasDerivAt_Ca2 ht)
    ((p1052e_rhoA_continuousOn S).mul
      (by fun_prop : Continuous fun t => sin (θ - t)).continuousOn)

theorem p1052e_contactA {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveContactA θ 𝒦 t = FiveSofa.pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) := by
  have hP : Continuous fun t => FiveSofa.pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) := by
    have := continuous_Ca1 (θ := θ) S.hf
    have := continuous_Ca2 (θ := θ) S.hf
    unfold FiveSofa.pt; fun_prop
  unfold fiveContactA
  split_ifs with h
  · exact S.e_vtxP_al ⟨ht.1, h⟩
  · have hθ : t = θ := le_antisymm ht.2 (not_lt.1 h)
    subst hθ
    exact d1021_vtxM_of_left S.e_isCompact_fiveCap S.e_fiveCap_nonempty (π / 2 - t) S.h0 hP
      (fun s hs => S.e_vtxP_al ⟨hs.1.le, hs.2⟩)

theorem p1052e_contactB {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveContactB θ 𝒦 t = FiveSofa.pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) := by
  have hP : Continuous fun t => FiveSofa.pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) := by
    have := continuous_Cb1 (θ := θ) S.hf
    have := continuous_Cb2 (θ := θ) S.hf
    unfold FiveSofa.pt; fun_prop
  unfold fiveContactB
  split_ifs with h
  · rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have := d1021_vtxP_of_right S.e_isCompact_fiveCap S.e_fiveCap_nonempty (π / 2) S.h0 hP
        (fun s hs => S.e_vtxP_be ⟨hs.1, hs.2.le⟩)
      simpa using this
    · exact S.e_vtxP_be ⟨h0, ht.2⟩
  · exact S.e_vtxM_be ⟨S.h0.trans_le (not_lt.1 h), ht.2⟩

theorem p1052e_armF {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveArmF θ 𝒦 t = 𝔣 t := by
  rw [fiveArmF, p1052e_contactA S ht, S.e_outerC_fiveCap ht, inner_eq]
  simp only [PiLp.sub_apply, FiveSofa.pt_zero, FiveSofa.pt_one, Acute.v_al_zero, Acute.v_al_one,
    Ca1, Ca2]
  linear_combination 𝔣 t * sin_sq_add_cos_sq (θ - t)

theorem p1052e_armG {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveArmG θ 𝒦 t = 𝔣 (θ - t) := by
  rw [fiveArmG, p1052e_contactB S ht, S.e_outerC_fiveCap ht, inner_eq]
  simp only [PiLp.sub_apply, FiveSofa.pt_zero, FiveSofa.pt_one, Acute.v_be_zero, Acute.v_be_one,
    Cb1, Cb2]
  linear_combination 𝔣 (θ - t) * sin_sq_add_cos_sq t

theorem p1052e_densA {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ θ) {r : ℝ → ℝ}
    (hr : ∀ t ∈ Ioo a b, rhoA θ φ ψ lam t = r t) : PhaseDensity 𝒦 (Acute.al θ) r a b := by
  intro u x hu hux hx
  rw [sigmaK_Ioc S.e_isCompact_fiveCap S.e_fiveCap_nonempty,
    S.e_arcFn_al_sub (ha.trans hu.le) hux (hx.trans_le hb),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hux fun t ht =>
      S.rhoA_nonneg ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hux] at ht
  exact hr t ⟨hu.trans_le ht.1, ht.2.trans_lt hx⟩

theorem p1052e_densB {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ θ) {r : ℝ → ℝ}
    (hr : ∀ t ∈ Ioo a b, rhoA θ φ ψ lam (θ - t) = r t) : PhaseDensity 𝒦 Acute.be r a b := by
  intro u x hu hux hx
  rw [sigmaK_Ioc S.e_isCompact_fiveCap S.e_fiveCap_nonempty,
    S.e_arcFn_be_sub (ha.trans_lt hu) hux (hx.le.trans hb),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hux fun t ht =>
      S.rhoA_nonneg ⟨by linarith [ht.2, hx, hb], by linarith [ht.1, hu, ha]⟩)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hux] at ht
  exact hr t ⟨hu.trans_le ht.1, ht.2.trans_lt hx⟩

/-- **Definition 10.2.1 for every pair of cuts**: under `NoMatch` (no matching equation), the
spec-frame cap `fiveCap θ φ ψ λ` is a five-phase cap with parameters `(φ, ψ)`. -/
theorem isFivePhaseCap_fiveCap_of_noMatch : IsFivePhaseCap θ φ ψ 𝒦 := by
  have hφ := S.φpos
  have hφψ := S.φψ
  have hψ := S.ψθ
  have h0 := S.h0
  have mem : ∀ {t : ℝ}, 0 ≤ t → t ≤ θ → t ∈ Icc 0 θ := fun a b => ⟨a, b⟩
  have hGt : ∀ {t : ℝ}, t ∈ Icc 0 θ →
      Ga θ 𝔣 t = (fiveArmG θ 𝒦 t - tan (θ / 2)) / sin θ := fun ht => by
    rw [p1052e_armG S ht, Ga]
  have hFt : ∀ {t : ℝ}, t ∈ Icc 0 θ →
      Ga θ 𝔣 (θ - t) = (fiveArmF θ 𝒦 t - tan (θ / 2)) / sin θ := fun ht => by
    rw [p1052e_armF S ht, Ga, sub_sub_cancel]
  have hcA : ContinuousOn (fiveContactA θ 𝒦) (Icc 0 θ) := by
    have := continuous_Ca1 (θ := θ) S.hf
    have := continuous_Ca2 (θ := θ) S.hf
    refine (by unfold FiveSofa.pt; fun_prop :
      Continuous fun t => FiveSofa.pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t)).continuousOn.congr
      fun t ht => p1052e_contactA S ht
  have hcB : ContinuousOn (fiveContactB θ 𝒦) (Icc 0 θ) := by
    have := continuous_Cb1 (θ := θ) S.hf
    have := continuous_Cb2 (θ := θ) S.hf
    refine (by unfold FiveSofa.pt; fun_prop :
      Continuous fun t => FiveSofa.pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t)).continuousOn.congr
      fun t ht => p1052e_contactB S ht
  have hZ : (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ).Finite := by
    have hb : (breaks θ φ ψ).Finite := ((Set.finite_singleton _).insert _).insert _
    exact hb.union (hb.image _)
  have hpw : ContDiffOn ℝ 1 (fiveContactA θ 𝒦)
        (Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ)) ∧
      ContDiffOn ℝ 1 (fiveContactB θ 𝒦)
        (Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ)) := by
    have hsub : Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ) ⊆
        (breaks θ φ ψ)ᶜ := fun t ht hb => ht.2 (Or.inl hb)
    have hsub' : MapsTo (fun t => θ - t)
        (Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ)) (breaks θ φ ψ)ᶜ :=
      fun t ht hb => ht.2 (Or.inr ⟨θ - t, hb, sub_sub_cancel θ t⟩)
    have hmem : ∀ {t}, t ∈ Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ) →
        t ∈ Icc 0 θ := fun ht => Ioo_subset_Icc_self ht.1
    have hrefl : ContDiff ℝ 1 fun t : ℝ => θ - t := by fun_prop
    refine ⟨?_, ?_⟩
    · refine (d1021_contDiffOn_pt ((p1052e_Ca1_C1 S).mono hsub)
        ((p1052e_Ca2_C1 S).mono hsub)).congr fun t ht => p1052e_contactA S (hmem ht)
    · have e1 : Cb1 θ 𝔣 = fun u => Mid θ 𝔣 - Ca1 θ 𝔣 (θ - u) := funext (Cb1_eq S.hf)
      have e2 : Cb2 θ 𝔣 = fun u => Ca2 θ 𝔣 (θ - u) := funext (Cb2_eq S.hf)
      have c1 : ContDiffOn ℝ 1 (Cb1 θ 𝔣)
          (Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ)) := by
        rw [e1]
        exact contDiffOn_const.sub ((p1052e_Ca1_C1 S).comp hrefl.contDiffOn hsub')
      have c2 : ContDiffOn ℝ 1 (Cb2 θ 𝔣)
          (Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ)) := by
        rw [e2]
        exact (p1052e_Ca2_C1 S).comp hrefl.contDiffOn hsub'
      exact (d1021_contDiffOn_pt c1 c2).congr fun t ht => p1052e_contactB S (hmem ht)
  refine ⟨h0, S.h1, hφ, hφψ, hψ, S.e_isCapθ_fiveCap, hcA, hcB, ⟨_, hZ, hpw.1, hpw.2⟩,
    by rw [p1052e_armF S (mem le_rfl h0.le), fivePhaseArm_zero hφ.le],
    by rw [p1052e_armG S (mem h0.le le_rfl), sub_self, fivePhaseArm_zero hφ.le],
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  -- phase I
  · exact p1052e_densA S le_rfl (by linarith) fun t ht => by rw [rhoA, if_pos ht.2.le]
  · exact p1052e_densB S le_rfl (by linarith) fun t ht => S.e_rhoA_of_V (by linarith [ht.2])
  -- phase II
  · refine p1052e_densA S hφ.le (by linarith) fun t ht => ?_
    rw [S.e_rhoA_of_mid ht.1 (by linarith [ht.2]),
      hGt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  · refine p1052e_densB S hφ.le (by linarith) fun t ht => ?_
    rw [S.e_rhoA_of_IV (by linarith [ht.2]) (by linarith [ht.1]),
      hFt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  -- phase III
  · refine p1052e_densA S (by linarith) (by linarith) fun t ht => ?_
    rw [S.e_rhoA_of_mid (by linarith [ht.1]) ht.2.le,
      hGt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  · refine p1052e_densB S (by linarith) (by linarith) fun t ht => ?_
    rw [S.e_rhoA_of_mid (by linarith [ht.2]) (by linarith [ht.1]),
      hFt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  -- phase IV
  · refine p1052e_densA S (by linarith) (by linarith) fun t ht => ?_
    rw [S.e_rhoA_of_IV ht.1 ht.2.le, hGt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  · refine p1052e_densB S (by linarith) (by linarith) fun t ht => ?_
    rw [S.e_rhoA_of_mid (by linarith [ht.2]) (by linarith [ht.1]),
      hFt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  -- phase V
  · exact p1052e_densA S (by linarith) le_rfl fun t ht => S.e_rhoA_of_V ht.1
  · exact p1052e_densB S (by linarith) le_rfl fun t ht => by
      rw [rhoA, if_pos (by linarith [ht.1])]

end P1052E

/-! ## Translation and the normalization `y(0) = (0, 1)` -/

/-- The image of a set under the horizontal translation by `x₀`. -/
theorem p1052e_mem_image_add {A : Set ℝ²} {w p : ℝ²} : p ∈ (· + w) '' A ↔ p - w ∈ A := by
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨p - w, h, by simp⟩

/-- **Proposition 10.5.2**, existence for prescribed cuts, in the spec frame: for `0 < θ ≤ π/2`
and every `0 < φ < ψ < θ/2`, the cap `fiveCap θ φ ψ (lamOf θ φ ψ)` is a five-phase cap with
parameters `(φ, ψ)` (no matching equation assumed). -/
theorem isFivePhaseCap_fiveCap_lamOf {θ φ ψ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) :
    IsFivePhaseCap θ φ ψ (Acute.fiveCap θ φ ψ (lamOf θ φ ψ)) :=
  isFivePhaseCap_fiveCap_of_noMatch (RA.Setup.NoMatch.of_junction h0 h1 hφ hφψ hψ
    ((junction_iff h0 h1 hφ hφψ hψ).2 rfl))

/-! ## Horizontal translates of five-phase caps -/

section Translate

open AngledSofa.Obtuse.PatternI.Ch19T1962 (edgeMax_translate edgeMin_translate)

variable {K : Set ℝ²}

theorem p1052e_inner_u (q : ℝ²) (s : ℝ) : ⟪q, u s⟫ = q 0 * cos s + q 1 * sin s := by
  simp [Sofa.u, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]; ring

theorem p1052e_inner_v (q : ℝ²) (s : ℝ) : ⟪q, v s⟫ = -(q 0 * sin s) + q 1 * cos s := by
  simp [Sofa.v, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]; ring

theorem p1052e_decomp (q : ℝ²) (t : ℝ) : ⟪q, u t⟫ • u t + ⟪q, v t⟫ • v t = q := by
  rw [p1052e_inner_u, p1052e_inner_v]
  ext i
  fin_cases i
  · simp [Sofa.u, Sofa.v]; linear_combination q 0 * sin_sq_add_cos_sq t
  · simp [Sofa.u, Sofa.v]; linear_combination q 1 * sin_sq_add_cos_sq t

theorem p1052e_vtxP_translate (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²) (t : ℝ) :
    vtxP ((· + q) '' K) t = vtxP K t + q := by
  unfold vtxP
  rw [supportFn_translate hK hne, edgeMax_translate hK hne]
  conv_rhs => rw [← p1052e_decomp q t]
  simp only [add_smul]; abel

theorem p1052e_vtxM_translate (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²) (t : ℝ) :
    vtxM ((· + q) '' K) t = vtxM K t + q := by
  unfold vtxM
  rw [supportFn_translate hK hne, edgeMin_translate hK hne]
  conv_rhs => rw [← p1052e_decomp q t]
  simp only [add_smul]; abel

theorem p1052e_contactA_translate {θ : ℝ} (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²)
    (t : ℝ) : fiveContactA θ ((· + q) '' K) t = fiveContactA θ K t + q := by
  unfold fiveContactA
  split_ifs
  · exact p1052e_vtxP_translate hK hne q _
  · exact p1052e_vtxM_translate hK hne q _

theorem p1052e_contactB_translate {θ : ℝ} (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²)
    (t : ℝ) : fiveContactB θ ((· + q) '' K) t = fiveContactB θ K t + q := by
  unfold fiveContactB
  split_ifs
  · exact p1052e_vtxP_translate hK hne q _
  · exact p1052e_vtxM_translate hK hne q _

theorem p1052e_armF_translate {θ : ℝ} (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (q : ℝ²) (t : ℝ) : fiveArmF θ ((· + q) '' K) t = fiveArmF θ K t := by
  unfold fiveArmF
  rw [t813cap_outerC_translate hK hne hs, p1052e_contactA_translate hK hne,
    add_sub_add_right_eq_sub]

theorem p1052e_armG_translate {θ : ℝ} (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (q : ℝ²) (t : ℝ) : fiveArmG θ ((· + q) '' K) t = fiveArmG θ K t := by
  unfold fiveArmG
  rw [t813cap_outerC_translate hK hne hs, p1052e_contactB_translate hK hne,
    add_sub_add_right_eq_sub]

/-- `arcFn` of a translate differs by a constant (the second coordinate of the vector). -/
theorem p1052e_arcFn_translate (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²) (t : ℝ) :
    arcFn ((· + q) '' K) t = arcFn K t + q 1 := by
  unfold arcFn
  have hi : ∫ s in (0 : ℝ)..t, supportFn ((· + q) '' K) s =
      (∫ s in (0 : ℝ)..t, supportFn K s) + ∫ s in (0 : ℝ)..t, (q 0 * cos s + q 1 * sin s) := by
    rw [← intervalIntegral.integral_add ((continuous_supportFn hK hne).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s => q 0 * cos s + q 1 * sin s).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [supportFn_translate hK hne, p1052e_inner_u]
  have hc : ∫ s in (0 : ℝ)..t, (q 0 * cos s + q 1 * sin s) = q 0 * sin t + q 1 * (1 - cos t) := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s => q 0 * cos s).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s => q 1 * sin s).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos,
      integral_sin]
    simp
  rw [hi, hc, p1052e_vtxP_translate hK hne, inner_add_left, p1052e_inner_v q t]
  ring

/-- The surface area measure is invariant under translation (on half-open intervals). -/
theorem p1052e_sigmaK_translate (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²) (a b : ℝ) :
    (sigmaK ((· + q) '' K) (Ioc a b)).toReal = (sigmaK K (Ioc a b)).toReal := by
  rcases le_or_gt a b with h | h
  · rw [sigmaK_Ioc_toReal (hK.image (continuous_add_const q)) (hne.image _) h,
      sigmaK_Ioc_toReal hK hne h, p1052e_arcFn_translate hK hne, p1052e_arcFn_translate hK hne]
    ring
  · rw [Ioc_eq_empty (not_lt.2 h.le), measure_empty, measure_empty]

/-- **Horizontal translates of five-phase caps are five-phase caps** (with the same
parameters). -/
theorem p1052e_isFivePhaseCap_translate {θ φ ψ : ℝ} (hK : IsFivePhaseCap θ φ ψ K) (a : ℝ) :
    IsFivePhaseCap θ φ ψ ((· + FiveSofa.pt a 0) '' K) := by
  have hc := hK.cap.isCompact
  have hne := hK.cap.nonempty
  have hs := hK.sin_pos.ne'
  set q := FiveSofa.pt a 0 with hq
  have eA : fiveContactA θ ((· + q) '' K) = fun t => fiveContactA θ K t + q :=
    funext (p1052e_contactA_translate hc hne q)
  have eB : fiveContactB θ ((· + q) '' K) = fun t => fiveContactB θ K t + q :=
    funext (p1052e_contactB_translate hc hne q)
  have eF : fiveArmF θ ((· + q) '' K) = fiveArmF θ K := funext (p1052e_armF_translate hc hne hs q)
  have eG : fiveArmG θ ((· + q) '' K) = fiveArmG θ K := funext (p1052e_armG_translate hc hne hs q)
  have eσ : ∀ γ ρ : ℝ → ℝ, ∀ a b : ℝ,
      PhaseDensity ((· + q) '' K) γ ρ a b ↔ PhaseDensity K γ ρ a b := by
    intro γ ρ a b
    unfold PhaseDensity
    simp only [p1052e_sigmaK_translate hc hne]
  obtain ⟨Z, hZ, h1, h2⟩ := hK.pwC1
  refine ⟨hK.h0, hK.h1, hK.hφ, hK.hφψ, hK.hψ, t845_isCapθ_translate hK.cap a, ?_, ?_,
    ⟨Z, hZ, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eA]; exact hK.contA.add continuousOn_const
  · rw [eB]; exact hK.contB.add continuousOn_const
  · rw [eA]; exact h1.add contDiffOn_const
  · rw [eB]; exact h2.add contDiffOn_const
  · rw [eF]; exact hK.f0
  · rw [eG]; exact hK.gθ
  · rw [eσ, eσ]; exact hK.dI
  · rw [eσ, eσ, eF, eG]; exact hK.dII
  · rw [eσ, eσ, eF, eG]; exact hK.dIII
  · rw [eσ, eσ, eF, eG]; exact hK.dIV
  · rw [eσ, eσ]; exact hK.dV

/-- The second coordinate of `y(0)` of a five-phase cap is `1`. -/
theorem p1052e_outerC_zero_one {θ φ ψ : ℝ} (hK : IsFivePhaseCap θ φ ψ K) :
    Acute.outerC θ K 0 1 = 1 := by
  have := Acute.inner_outerC_u_be hK.sin_pos.ne' K 0
  rw [Acute.inner_u_be_zero, Acute.be_zero, hK.cap.supp_top] at this
  exact this

/-- Every five-phase cap has a horizontal translate (a five-phase cap with the same parameters)
with `y(0) = (0, 1)`. -/
theorem p1052e_normalize {θ φ ψ : ℝ} (hK : IsFivePhaseCap θ φ ψ K) :
    IsFivePhaseCap θ φ ψ ((· + FiveSofa.pt (-(Acute.outerC θ K 0 0)) 0) '' K) ∧
      Acute.outerC θ ((· + FiveSofa.pt (-(Acute.outerC θ K 0 0)) 0) '' K) 0 =
        FiveSofa.pt 0 1 := by
  refine ⟨p1052e_isFivePhaseCap_translate hK _, ?_⟩
  rw [t813cap_outerC_translate hK.cap.isCompact hK.cap.nonempty hK.sin_pos.ne']
  ext i
  fin_cases i
  · simp [FiveSofa.pt_zero]
  · simp [FiveSofa.pt_one, p1052e_outerC_zero_one hK]

end Translate

/-! ## Proposition 10.5.2 -/

/-- **Proposition 10.5.2 (existence and uniqueness of the cap)**, for every `0 < θ ≤ π/2` (the
printed range `φ* < θ ≤ π/2` is a special case, `prop1052_existsUnique_cap'`): for every
`(φ, ψ)` with `0 < φ < ψ < θ/2` there is exactly one five-phase cap with parameters `(φ, ψ)` and
`y(0) = (0, 1)`. No matching equation is assumed. -/
theorem prop1052_existsUnique_cap {θ φ ψ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) :
    ∃! K : Set ℝ², IsFivePhaseCap θ φ ψ K ∧ Acute.outerC θ K 0 = FiveSofa.pt 0 1 := by
  obtain ⟨hK, hy⟩ := p1052e_normalize (isFivePhaseCap_fiveCap_lamOf h0 h1 hφ hφψ hψ)
  exact ⟨_, ⟨hK, hy⟩, fun K' ⟨hK', hy'⟩ =>
    (prop1052_cap_translate (θ := θ) (φ := φ) (ψ := ψ)).2.2 K' _ hK' hK hy' hy⟩

/-- **Proposition 10.5.2 (existence and uniqueness of the cap)** in the printed range
`φ* < θ ≤ π/2`. -/
theorem prop1052_existsUnique_cap' {θ φ ψ : ℝ} (h0 : φStar < θ) (h1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) :
    ∃! K : Set ℝ², IsFivePhaseCap θ φ ψ K ∧ Acute.outerC θ K 0 = FiveSofa.pt 0 1 :=
  prop1052_existsUnique_cap (φStar_pos'.trans h0) h1 hφ hφψ hψ

/-- **Proposition 10.5.2**, the cap statements together, as printed (range `φ* < θ ≤ π/2`): for
every `0 < φ < ψ < θ/2` there is exactly one five-phase cap `K` with parameters `(φ, ψ)` and
`y(0) = (0, 1)`, and every five-phase cap with parameters `(φ, ψ)` has `f(φ) > τ`,
`f(θ − φ) > τ` (`τ = tan(θ/2)`) and `f` strictly increasing on `[φ, θ − φ]`. The statements on
the matching equation are `prop1052_cap_matching` and `prop1052` (unchanged). -/
theorem prop1052_cap_full {θ : ℝ} (h0 : φStar < θ) (h1 : θ ≤ π / 2) :
    ∀ φ ψ : ℝ, 0 < φ → φ < ψ → ψ < θ / 2 →
      (∃! K : Set ℝ², IsFivePhaseCap θ φ ψ K ∧ Acute.outerC θ K 0 = FiveSofa.pt 0 1) ∧
      ∀ K : Set ℝ², IsFivePhaseCap θ φ ψ K →
        tan (θ / 2) < fiveArmF θ K φ ∧ tan (θ / 2) < fiveArmF θ K (θ - φ) ∧
          StrictMonoOn (fiveArmF θ K) (Icc φ (θ - φ)) :=
  fun _ _ hφ hφψ hψ => ⟨prop1052_existsUnique_cap' h0 h1 hφ hφψ hψ,
    fun K hK => (prop1052_cap'.2 K hK).2⟩

end Paper

end AngledSofa
