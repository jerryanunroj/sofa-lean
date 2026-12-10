import SofaProof.Acute.FiveCapIsCap
import SofaProof.Acute.FiveWidth

/-!
# The injectivity condition for the five-phase cap ((S1) of Theorem 10.4.1)

`fiveInjCond : FiveInjCond`: at every five-phase root, `φ* < θ ≤ π/2`, the five-phase cap
`K = fiveCap θ φ ψ lam` satisfies the injectivity condition of Definition 9.4.1:

* (I1) `σ_K` has no atoms in `[α(0), π/2) ∪ (π/2, β(θ)]`;
* (I2) `f⁺(t) > τ` and `g⁺(t) > τ` for `t ∈ (0, θ)`.

Both follow from the fact that the face of `K` in the direction `α(t)`, `t ∈ [0, θ)`, is the
single point `c_α(t)` (`face_al`), and the face in the direction `β(t)`, `t ∈ (0, θ]`, is the
single point `c_β(t)` (`face_be`). This is the envelope argument: for `p ∈ K` on the face, the
function `s ↦ (p − y(s)) · u_α(s)` is `≤ 0` on `[0, θ]` and vanishes at `s = t`. Its derivative
at `t` is `f(t) + (p − y(t)) · v_α(t)`, because `y′ · u_α = −f`. At an interior `t` the
derivative vanishes, which forces `p = y(t) − f(t) v_α(t) = c_α(t)`. At the endpoint `t = 0`
the one-sided derivative is `≤ 0`, and the floor condition `p₂ ≥ 0` (with `c_α(0)₂ = 0`) forces
it to vanish. The `β` side is the same computation, with the endpoint `t = θ`.

Then `v⁺ = v⁻ = c_α(t)`, so the edge has length `0` (no atom, `sigmaK_singleton`), and
`f⁺(t) = (y(t) − c_α(t)) · v_α(t) = f(t) > τ` (`tau_lt_arm`); similarly `g⁺(t) = f(θ − t) > τ`.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

open Real Set Sofa Filter Topology FivePhase
open scoped RealInnerProductSpace

/-! ## One-variable extremum facts -/

/-- At an interior maximum the derivative vanishes. -/
theorem deriv_eq_zero_of_max_Icc {g : ℝ → ℝ} {D a b t : ℝ} (ht : t ∈ Ioo a b)
    (hg : ∀ s ∈ Icc a b, g s ≤ g t) (hD : HasDerivAt g D t) : D = 0 :=
  IsLocalMax.hasDerivAt_eq_zero (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hg) hD

/-- At a maximum at the left endpoint the derivative is `≤ 0`. -/
theorem deriv_nonpos_of_max_left {g : ℝ → ℝ} {D a b : ℝ} (hab : a < b)
    (hg : ∀ s ∈ Icc a b, g s ≤ g a) (hD : HasDerivAt g D a) : D ≤ 0 := by
  refine le_of_tendsto hD.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < b - a by linarith)] with s hs
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs.1.le)
    (sub_nonpos.2 (hg _ ⟨by linarith [hs.1], by linarith [hs.2]⟩))

/-- At a maximum at the right endpoint the derivative is `≥ 0`. -/
theorem deriv_nonneg_of_max_right {g : ℝ → ℝ} {D a b : ℝ} (hab : a < b)
    (hg : ∀ s ∈ Icc a b, g s ≤ g b) (hD : HasDerivAt g D b) : 0 ≤ D := by
  refine ge_of_tendsto hD.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (show a - b < (0 : ℝ) by linarith)] with s hs
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hs.2.le)
    (sub_nonpos.2 (hg _ ⟨by linarith [hs.1], by linarith [hs.2]⟩))

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

local notation "𝒦" => Acute.fiveCap θ φ ψ lam

/-! ## The envelope derivatives -/

/-- `d/ds [(p − y(s)) · u_α(s)] = f(s) + (p − y(s)) · v_α(s)`. -/
theorem hasDerivAt_aval (x y t : ℝ) :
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

/-- `d/ds [(p − y(s)) · u_β(s)] = −g(s) + (p − y(s)) · (−cos s, −sin s)`. -/
theorem hasDerivAt_bval (x y t : ℝ) :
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

/-! ## The faces in the directions `α(t)` and `β(t)` -/

/-- **The face of `K` in the direction `α(t)`, `t ∈ [0, θ)`, is the single point `c_α(t)`.** -/
theorem face_al {t : ℝ} (ht : t ∈ Ico 0 θ) {p : ℝ²} (hp : p ∈ 𝒦)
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
  have hDer := S.hasDerivAt_aval x y t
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
      -- `y = sin θ · D`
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

/-- **The face of `K` in the direction `β(t)`, `t ∈ (0, θ]`, is the single point `c_β(t)`.** -/
theorem face_be {t : ℝ} (ht : t ∈ Ioc 0 θ) {p : ℝ²} (hp : p ∈ 𝒦)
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
  have hDer := S.hasDerivAt_bval x y t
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
      -- `y = −sin θ · D`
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

/-! ## Vertices, edge lengths and arms -/

theorem vtxP_al {t : ℝ} (ht : t ∈ Ico 0 θ) :
    vtxP 𝒦 (Acute.al θ t) = pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) := by
  have h := vtxP_mem_edge S.isCompact_fiveCap ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩ (Acute.al θ t)
  rw [mem_edge_iff] at h
  exact S.face_al ht h.1 h.2

theorem vtxM_al {t : ℝ} (ht : t ∈ Ico 0 θ) :
    vtxM 𝒦 (Acute.al θ t) = pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) := by
  have h := vtxM_mem_edge S.isCompact_fiveCap ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩ (Acute.al θ t)
  rw [mem_edge_iff] at h
  exact S.face_al ht h.1 h.2

theorem vtxP_be {t : ℝ} (ht : t ∈ Ioc 0 θ) :
    vtxP 𝒦 (Acute.be t) = pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) := by
  have h := vtxP_mem_edge S.isCompact_fiveCap ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩ (Acute.be t)
  rw [mem_edge_iff] at h
  exact S.face_be ht h.1 h.2

theorem vtxM_be {t : ℝ} (ht : t ∈ Ioc 0 θ) :
    vtxM 𝒦 (Acute.be t) = pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) := by
  have h := vtxM_mem_edge S.isCompact_fiveCap ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩ (Acute.be t)
  rw [mem_edge_iff] at h
  exact S.face_be ht h.1 h.2

theorem edgeLength_al {t : ℝ} (ht : t ∈ Ico 0 θ) : edgeLength 𝒦 (Acute.al θ t) = 0 := by
  rw [edgeLength, ← inner_vtxP_v, ← inner_vtxM_v, S.vtxP_al ht, S.vtxM_al ht, sub_self]

theorem edgeLength_be {t : ℝ} (ht : t ∈ Ioc 0 θ) : edgeLength 𝒦 (Acute.be t) = 0 := by
  rw [edgeLength, ← inner_vtxP_v, ← inner_vtxM_v, S.vtxP_be ht, S.vtxM_be ht, sub_self]

/-- (I1): `σ_K` has no atoms in `[α(0), π/2) ∪ (π/2, β(θ)]`. -/
theorem noAtoms :
    ∀ ψ' ∈ Ico (Acute.al θ 0) (π / 2) ∪ Ioc (π / 2) (Acute.be θ), sigmaK 𝒦 {ψ'} = 0 := by
  intro ψ' hψ
  have hne : (𝒦).Nonempty := ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩
  rw [sigmaK_singleton S.isCompact_fiveCap hne]
  rcases hψ with h | h
  · have e : Acute.al θ (ψ' - (π / 2 - θ)) = ψ' := by simp only [Acute.al]; ring
    simp only [Acute.al, zero_add] at h
    rw [← e, S.edgeLength_al ⟨by linarith [h.1], by linarith [h.2]⟩, ENNReal.ofReal_zero]
  · have e : Acute.be (ψ' - π / 2) = ψ' := by simp only [Acute.be]; ring
    simp only [Acute.be] at h
    rw [← e, S.edgeLength_be ⟨by linarith [h.1], by linarith [h.2]⟩, ENNReal.ofReal_zero]

/-- `f⁺(t) = f(t)` for `t ∈ [0, θ)`. -/
theorem armFp_eq_arm {t : ℝ} (ht : t ∈ Ico 0 θ) : Acute.armFp θ 𝒦 t = 𝔣 t := by
  rw [Acute.armFp, S.outerC_fiveCap ⟨ht.1, ht.2.le⟩, S.vtxP_al ht, inner_eq]
  simp only [PiLp.sub_apply, pt_zero, pt_one, Acute.v_al_zero, Acute.v_al_one, Ca1, Ca2]
  linear_combination 𝔣 t * sin_sq_add_cos_sq (θ - t)

/-- `g⁺(t) = f(θ − t)` for `t ∈ (0, θ]`. -/
theorem armGp_eq_arm {t : ℝ} (ht : t ∈ Ioc 0 θ) : Acute.armGp θ 𝒦 t = 𝔣 (θ - t) := by
  rw [Acute.armGp, S.outerC_fiveCap ⟨ht.1.le, ht.2⟩, S.vtxP_be ht, inner_eq]
  simp only [PiLp.sub_apply, pt_zero, pt_one, Acute.v_be_zero, Acute.v_be_one, Cb1, Cb2]
  linear_combination 𝔣 (θ - t) * sin_sq_add_cos_sq t

/-- The injectivity condition (I1), (I2) for the five-phase cap. -/
theorem injCond : Acute.InjCond θ 𝒦 where
  noAtoms := S.noAtoms
  f_gt t ht := by
    rw [S.armFp_eq_arm ⟨ht.1.le, ht.2⟩]; exact S.tau_lt_arm ⟨ht.1.le, ht.2.le⟩ ht.1
  g_gt t ht := by
    rw [S.armGp_eq_arm ⟨ht.1, ht.2.le⟩]; exact S.tau_lt_arm_sub ⟨ht.1.le, ht.2.le⟩ ht.2

end Setup

end RA

end FiveSofa

namespace Acute

open Real Set Sofa

/-- **(S1) of Theorem 10.4.1**, the injectivity part: at every five-phase root the five-phase
cap satisfies (I1) and (I2) of Definition 9.4.1. -/
theorem fiveInjCond : FiveInjCond := fun θ hθ h1 φ ψ lam hs =>
  (⟨φStar_pos'.trans hθ, h1, hs⟩ : FiveSofa.RA.Setup θ φ ψ lam).injCond

/-- **(S1) and (S4) of Theorem 10.4.1** (the `K^i_θ` part): the five-phase cap lies in
`K^i_θ`. -/
theorem fiveInjCap : FiveInjCap := fiveInjCap_of fiveInjCond fiveWidth

end Acute

end AngledSofa
