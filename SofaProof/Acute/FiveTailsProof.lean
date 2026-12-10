import SofaProof.Acute.FiveContactBalance
import SofaProof.Acute.FiveQValue

/-!
# The tail arcs of the five-phase triple ((S3) of Theorem 10.4.1)

`fiveTails : FiveTails`: "The boundary in (S3)" of Section 10.6 and "Contact lengths" in the
proof of Theorem 10.4.1, for `B = B_K` and `D = D_K`.

For `B` (the `D` side is the mirror image, with `E_D` on `[0, ψ]` and the corner
`E_D(ψ) = q(χ)`, `χ = θ − φ`):

* `E_B(x) ∈ B` for `x ∈ [θ − ψ, θ]` (Proposition 10.6.6 and Theorem 10.6.4(c) in the
  form `sigma_EB_inCap`, `avalEB_ge_all`).
* For `t ∈ [θ − ψ, θ]` the normal `−u_{α(t)}` supports `B` at `E_B(t)`, which lies on the inner
  wall at time `t`. For `t ∈ [φ, θ − ψ]` it supports `B` at the corner
  `X_B = E_B(θ − ψ) = q(φ)`: the two extreme normals `−u_{α(φ)}`, `−u_{α(θ−ψ)}` support `B`
  there, hence so do all intermediate ones (`sinusoid_comb`).
* The faces are single points for `t ∈ (φ, θ)`: by the envelope argument on the tail
  (`face_Bcut_late`), and by the strict corner inequality on `(φ, θ − ψ)` (`face_Bcut_mid`).
  So `v⁺_B(α(t) + π)` is `E_B(max(t, θ − ψ))`, and sofa-formal's arc-length function has
  derivative `(1 − ρ_α) 𝟙_{t > θ−ψ}` there, since `E_B' = (ρ_α − 1) v_α`.
* At `t = φ` the face may be a segment, but its end in the direction `v_{α(φ)+π}` is `q(φ)`,
  since `B ⊆ H^b(θ − ψ)` (`vtxP_Bcut_phi`).
-/

noncomputable section

namespace AngledSofa

open Real Set Sofa MeasureTheory Filter Topology FivePhase
open scoped RealInnerProductSpace ENNReal

namespace FiveSofa

/-- Three values of a sinusoid: `sin(b − a) g(t) = sin(b − t) g(a) + sin(t − a) g(b)` for
`g(r) = w₀ sin(θ − r) + w₁ cos(θ − r)`. -/
theorem sinusoid_comb (w0 w1 θ a t b : ℝ) :
    sin (b - a) * (w0 * sin (θ - t) + w1 * cos (θ - t)) =
      sin (b - t) * (w0 * sin (θ - a) + w1 * cos (θ - a)) +
        sin (t - a) * (w0 * sin (θ - b) + w1 * cos (θ - b)) := by
  have h1 : b - a = (b - t) + (t - a) := by ring
  have h2 : θ - a = (θ - t) + (t - a) := by ring
  have h3 : θ - b = (θ - t) - (b - t) := by ring
  rw [h1, h2, h3]
  simp only [sin_add, cos_add, sin_sub, cos_sub]
  ring

/-- The mirror form, `g(r) = −w₀ sin r + w₁ cos r`. -/
theorem sinusoid_comb' (w0 w1 a t b : ℝ) :
    sin (b - a) * (-(w0 * sin t) + w1 * cos t) =
      sin (b - t) * (-(w0 * sin a) + w1 * cos a) + sin (t - a) * (-(w0 * sin b) + w1 * cos b) := by
  have h := sinusoid_comb w1 (-w0) (π / 2) a t b
  simp only [sin_pi_div_two_sub, cos_pi_div_two_sub] at h
  linear_combination h

theorem v_add_pi_eq (x : ℝ) : v (x + π) = -v x := by
  ext i; fin_cases i <;> simp [sin_add_pi, cos_add_pi]

theorem inner_u_al_pi (θ t : ℝ) (p : ℝ²) :
    ⟪p, u (Acute.al θ t + π)⟫ = -(p 0 * sin (θ - t) + p 1 * cos (θ - t)) := by
  rw [u_add_pi, inner_neg_right, Acute.inner_u_al]

theorem inner_v_al_pi (θ t : ℝ) (p : ℝ²) :
    ⟪p, v (Acute.al θ t + π)⟫ = p 0 * cos (θ - t) - p 1 * sin (θ - t) := by
  rw [v_add_pi_eq, inner_neg_right, inner_eq, Acute.v_al_zero, Acute.v_al_one]; ring

theorem inner_u_be_pi (t : ℝ) (p : ℝ²) :
    ⟪p, u (Acute.be t + π)⟫ = -(-(p 0 * sin t) + p 1 * cos t) := by
  rw [u_add_pi, inner_neg_right, Acute.inner_u_be]

theorem inner_v_be_pi (t : ℝ) (p : ℝ²) :
    ⟪p, v (Acute.be t + π)⟫ = p 0 * cos t + p 1 * sin t := by
  rw [v_add_pi_eq, inner_neg_right, inner_eq, Acute.v_be_zero, Acute.v_be_one]; ring

/-- A support point determines the support function. -/
theorem supportFn_eq_of_max {S : Set ℝ²} {t : ℝ} {P : ℝ²} (hP : P ∈ S)
    (hub : ∀ p ∈ S, ⟪p, u t⟫ ≤ ⟪P, u t⟫) : supportFn S t = ⟪P, u t⟫ := by
  apply le_antisymm
  · exact csSup_le ⟨_, mem_image_of_mem _ hP⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hub p hp)
  · exact le_csSup ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hub p hp⟩ (mem_image_of_mem _ hP)

namespace RA

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

local notation "𝒦" => Acute.fiveCap θ φ ψ lam

local notation "𝔅" => Acute.Bcut θ φ (Acute.fiveCap θ φ ψ lam)

local notation "𝔇" => Acute.Dcut θ φ (Acute.fiveCap θ φ ψ lam)

/-! ## The body `B_K` -/

theorem mem_Bcut {p : ℝ²} : p ∈ 𝔅 ↔ p ∈ 𝒦 ∧ ∀ t ∈ Icc φ θ, -1 ≤ aval θ 𝔣 t (p 0) (p 1) := by
  simp only [Acute.Bcut, mem_inter_iff, mem_iInter₂, Acute.hpB, mem_ofPred_eq]
  refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
  rw [S.supportFn_al ⟨by linarith [ht.1, S.φpos], ht.2⟩, Acute.inner_u_al]
  unfold aval
  constructor <;> intro h <;> linarith

theorem isCompact_Bcut : IsCompact 𝔅 :=
  S.isCompact_fiveCap.inter_right (isClosed_biInter fun _ _ =>
    isClosed_le continuous_const (continuous_id.inner continuous_const))

theorem EB_mem_Bcut (hH : FiveHeight θ φ ψ lam) {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) :
    pt (EB1 θ 𝔣 x) (EB2 θ 𝔣 x) ∈ 𝔅 := by
  rw [S.mem_Bcut, S.mem_fiveCap]
  simp only [pt_zero, pt_one]
  exact ⟨S.sigma_EB_inCap hH hx, fun t ht => S.avalEB_ge_all ht hx⟩

theorem Bcut_nonempty (hH : FiveHeight θ φ ψ lam) : (𝔅).Nonempty :=
  ⟨_, S.EB_mem_Bcut hH ⟨by linarith [S.φpos, S.φψ], le_rfl⟩⟩

theorem qφ_eq_EB : pt (Q1 θ 𝔣 φ) (Q2 θ 𝔣 φ) = pt (EB1 θ 𝔣 (θ - ψ)) (EB2 θ 𝔣 (θ - ψ)) := by
  rw [S.match1, S.match2]

/-- `−u_{α(t)}` supports `B` at `E_B(max(t, θ − ψ))` for `t ∈ [φ, θ]`. -/
theorem aval_PB_le {t : ℝ} (ht : t ∈ Icc φ θ) {p : ℝ²} (hp : p ∈ 𝔅) :
    aval θ 𝔣 t (EB1 θ 𝔣 (max t (θ - ψ))) (EB2 θ 𝔣 (max t (θ - ψ))) ≤ aval θ 𝔣 t (p 0) (p 1) := by
  have hpB := (S.mem_Bcut.1 hp).2
  rcases le_total (θ - ψ) t with h | h
  · rw [max_eq_left h, aval_EB_self]; exact hpB t ht
  rw [max_eq_right h]
  set T := θ - ψ
  have hT : φ < T := S.φ_lt_θψ
  set w0 := p 0 - EB1 θ 𝔣 T
  set w1 := p 1 - EB2 θ 𝔣 T
  have hA : ∀ r, aval θ 𝔣 r (p 0) (p 1) - aval θ 𝔣 r (EB1 θ 𝔣 T) (EB2 θ 𝔣 T) =
      w0 * sin (θ - r) + w1 * cos (θ - r) := fun r => by simp only [aval, w0, w1]; ring
  have hAφ : 0 ≤ w0 * sin (θ - φ) + w1 * cos (θ - φ) := by
    rw [← hA, ← S.match1, ← S.match2, aval_Q_self S.hs.ne']
    linarith [hpB φ ⟨le_rfl, S.φθ⟩]
  have hAT : 0 ≤ w0 * sin (θ - T) + w1 * cos (θ - T) := by
    rw [← hA, aval_EB_self]
    linarith [hpB T ⟨hT.le, S.θψ_le⟩]
  have hc := sinusoid_comb w0 w1 θ φ t T
  have h1 : 0 < sin (T - φ) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [S.h1, pi_pos, S.ψθ, S.φpos, S.φψ])
  have h2 : 0 ≤ sin (T - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [S.h1, pi_pos, S.ψθ, ht.1, S.φpos, S.φψ])
  have h3 : 0 ≤ sin (t - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
    (by linarith [S.h1, pi_pos, S.ψθ, S.φpos, S.φψ])
  have : 0 ≤ w0 * sin (θ - t) + w1 * cos (θ - t) := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg h2 hAφ, mul_nonneg h3 hAT, mul_pos h1 (neg_pos.2 hneg)]
  linarith [hA t]

/-- The support value of `B` on the normals `−u_{α(t)}`, `t ∈ [φ, θ]`. -/
theorem supportFn_Bcut {t : ℝ} (ht : t ∈ Icc φ θ) (hH : FiveHeight θ φ ψ lam) :
    supportFn 𝔅 (Acute.al θ t + π) =
      -(EB1 θ 𝔣 (max t (θ - ψ)) * sin (θ - t) + EB2 θ 𝔣 (max t (θ - ψ)) * cos (θ - t)) := by
  have hP := S.EB_mem_Bcut hH (x := max t (θ - ψ)) ⟨le_max_right _ _, max_le ht.2 S.θψ_le⟩
  rw [supportFn_eq_of_max hP, inner_u_al_pi, pt_zero, pt_one]
  intro p hp
  have := S.aval_PB_le ht hp
  rw [inner_u_al_pi, inner_u_al_pi, pt_zero, pt_one]
  unfold aval at this
  linarith

/-- The envelope argument on the `B`-tail: the face of `B` on the normal `−u_{α(t)}`,
`t ∈ [θ − ψ, θ)`, is `{E_B(t)}`. -/
theorem face_Bcut_late {t : ℝ} (ht : t ∈ Ico (θ - ψ) θ) {p : ℝ²} (hp : p ∈ 𝔅)
    (hpt : aval θ 𝔣 t (p 0) (p 1) = -1) : p = pt (EB1 θ 𝔣 t) (EB2 θ 𝔣 t) := by
  set x := p 0
  set y := p 1
  have hpB := (S.mem_Bcut.1 hp).2
  have hle : ∀ s ∈ Icc φ θ, (fun s => -aval θ 𝔣 s x y) s ≤ (fun s => -aval θ 𝔣 s x y) t :=
    fun s hs => by simp only [hpt]; linarith [hpB s hs]
  have hD0 := deriv_eq_zero_of_max_Icc ⟨by linarith [ht.1, S.φ_lt_θψ], ht.2⟩ hle
    (S.hasDerivAt_aval x y t).neg
  have hD : 𝔣 t - (x - Y1 θ 𝔣 t) * cos (θ - t) + (y - Y2 θ 𝔣 t) * sin (θ - t) = 0 :=
    neg_eq_zero.1 hD0
  have hpy := sin_sq_add_cos_sq (θ - t)
  unfold aval at hpt
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pt_zero, EB1, Ca1]
    linear_combination sin (θ - t) * hpt - cos (θ - t) * hD - (x - Y1 θ 𝔣 t) * hpy
  · simp only [Fin.mk_one, pt_one, EB2, Ca2]
    linear_combination cos (θ - t) * hpt + sin (θ - t) * hD - (y - Y2 θ 𝔣 t) * hpy

/-- The corner: the face of `B` on the normal `−u_{α(t)}`, `t ∈ (φ, θ − ψ)`, is `{q(φ)}`. -/
theorem face_Bcut_mid {t : ℝ} (ht : t ∈ Ioo φ (θ - ψ)) {p : ℝ²} (hp : p ∈ 𝔅)
    (hpt : aval θ 𝔣 t (p 0) (p 1) = aval θ 𝔣 t (EB1 θ 𝔣 (θ - ψ)) (EB2 θ 𝔣 (θ - ψ))) :
    p = pt (EB1 θ 𝔣 (θ - ψ)) (EB2 θ 𝔣 (θ - ψ)) := by
  have hpB := (S.mem_Bcut.1 hp).2
  set T := θ - ψ
  have hT : φ < T := S.φ_lt_θψ
  set w0 := p 0 - EB1 θ 𝔣 T
  set w1 := p 1 - EB2 θ 𝔣 T
  have hA : ∀ r, aval θ 𝔣 r (p 0) (p 1) - aval θ 𝔣 r (EB1 θ 𝔣 T) (EB2 θ 𝔣 T) =
      w0 * sin (θ - r) + w1 * cos (θ - r) := fun r => by simp only [aval, w0, w1]; ring
  have hAφ : 0 ≤ w0 * sin (θ - φ) + w1 * cos (θ - φ) := by
    rw [← hA, ← S.match1, ← S.match2, aval_Q_self S.hs.ne']
    linarith [hpB φ ⟨le_rfl, S.φθ⟩]
  have hAT : 0 ≤ w0 * sin (θ - T) + w1 * cos (θ - T) := by
    rw [← hA, aval_EB_self]
    linarith [hpB T ⟨hT.le, S.θψ_le⟩]
  have hAt : w0 * sin (θ - t) + w1 * cos (θ - t) = 0 := by rw [← hA]; linarith
  have hc := sinusoid_comb w0 w1 θ φ t T
  have h1 : 0 < sin (T - φ) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [S.h1, pi_pos, S.ψθ, S.φpos, S.φψ])
  have h2 : 0 < sin (T - t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.2])
    (by linarith [S.h1, pi_pos, S.ψθ, ht.1, S.φpos, S.φψ])
  have h3 : 0 < sin (t - φ) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
    (by linarith [S.h1, pi_pos, S.ψθ, ht.2, S.φpos, S.φψ])
  rw [hAt, mul_zero] at hc
  have e1 : w0 * sin (θ - φ) + w1 * cos (θ - φ) = 0 := by
    nlinarith [mul_nonneg h2.le hAφ, mul_nonneg h3.le hAT]
  have e2 : w0 * sin (θ - T) + w1 * cos (θ - T) = 0 := by
    nlinarith [mul_nonneg h2.le hAφ, mul_nonneg h3.le hAT]
  have hdet : sin (T - φ) = sin (θ - φ) * cos (θ - T) - cos (θ - φ) * sin (θ - T) := by
    rw [← sin_sub]; ring_nf
  have hw0 : w0 * sin (T - φ) = 0 := by
    rw [hdet]; linear_combination cos (θ - T) * e1 - cos (θ - φ) * e2
  have hw1 : w1 * sin (T - φ) = 0 := by
    rw [hdet]; linear_combination -sin (θ - T) * e1 + sin (θ - φ) * e2
  have hw0' : w0 = 0 := (mul_eq_zero.1 hw0).resolve_right h1.ne'
  have hw1' : w1 = 0 := (mul_eq_zero.1 hw1).resolve_right h1.ne'
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pt_zero]; linarith
  · simp only [Fin.mk_one, pt_one]; linarith

/-- `v⁺_B(α(t) + π) = E_B(max(t, θ − ψ))` for `t ∈ (φ, θ)`. -/
theorem vtxP_Bcut (hH : FiveHeight θ φ ψ lam) {t : ℝ} (ht : t ∈ Ioo φ θ) :
    vtxP 𝔅 (Acute.al θ t + π) = pt (EB1 θ 𝔣 (max t (θ - ψ))) (EB2 θ 𝔣 (max t (θ - ψ))) := by
  have h := vtxP_mem_edge S.isCompact_Bcut (S.Bcut_nonempty hH) (Acute.al θ t + π)
  rw [mem_edge_iff, S.supportFn_Bcut (Ioo_subset_Icc_self ht) hH, inner_u_al_pi] at h
  obtain ⟨hp, he⟩ := h
  have ha : aval θ 𝔣 t ((vtxP 𝔅 (Acute.al θ t + π)) 0) ((vtxP 𝔅 (Acute.al θ t + π)) 1) =
      aval θ 𝔣 t (EB1 θ 𝔣 (max t (θ - ψ))) (EB2 θ 𝔣 (max t (θ - ψ))) := by
    unfold aval; linarith
  rcases le_or_gt (θ - ψ) t with h' | h'
  · rw [max_eq_left h'] at ha ⊢
    rw [aval_EB_self] at ha
    exact S.face_Bcut_late ⟨h', ht.2⟩ hp ha
  · rw [max_eq_right h'.le] at ha ⊢
    exact S.face_Bcut_mid ⟨ht.1, h'⟩ hp ha

/-- `X_B = v⁺_B(α(φ) + π) = q(φ)`. -/
theorem vtxP_Bcut_phi (hH : FiveHeight θ φ ψ lam) :
    vtxP 𝔅 (Acute.al θ φ + π) = pt (Q1 θ 𝔣 φ) (Q2 θ 𝔣 φ) := by
  have hK := S.isCompact_Bcut
  have hφT : φ < θ - ψ := S.φ_lt_θψ
  have hq := S.EB_mem_Bcut hH (x := θ - ψ) ⟨le_rfl, S.θψ_le⟩
  have hsupp := S.supportFn_Bcut ⟨le_rfl, S.φθ⟩ hH
  rw [max_eq_right hφT.le] at hsupp
  have hqe : pt (EB1 θ 𝔣 (θ - ψ)) (EB2 θ 𝔣 (θ - ψ)) ∈ edge 𝔅 (Acute.al θ φ + π) := by
    rw [mem_edge_iff, hsupp, inner_u_al_pi, pt_zero, pt_one]; exact ⟨hq, rfl⟩
  have h := vtxP_mem_edge hK (S.Bcut_nonempty hH) (Acute.al θ φ + π)
  have hmax := inner_v_le_edgeMax hK hqe
  rw [← inner_vtxP_v] at hmax
  rw [mem_edge_iff, hsupp, inner_u_al_pi] at h
  obtain ⟨hp, he⟩ := h
  rw [S.qφ_eq_EB]
  set P := vtxP 𝔅 (Acute.al θ φ + π)
  set T := θ - ψ
  rw [inner_v_al_pi, inner_v_al_pi, pt_zero, pt_one] at hmax
  have hpT := (S.mem_Bcut.1 hp).2 T ⟨hφT.le, S.θψ_le⟩
  have hET := aval_EB_self θ 𝔣 T
  set w0 := P 0 - EB1 θ 𝔣 T
  set w1 := P 1 - EB2 θ 𝔣 T
  have hα : w0 * sin (θ - φ) + w1 * cos (θ - φ) = 0 := by simp only [w0, w1]; linarith
  have hβ : -(w0 * cos (θ - φ)) + w1 * sin (θ - φ) ≤ 0 := by simp only [w0, w1]; linarith
  have hT : 0 ≤ w0 * sin (θ - T) + w1 * cos (θ - T) := by
    unfold aval at hpT hET; simp only [w0, w1]; linarith
  have hpy := sin_sq_add_cos_sq (θ - φ)
  set β := -(w0 * cos (θ - φ)) + w1 * sin (θ - φ)
  have hw0 : w0 = -(β * cos (θ - φ)) := by
    simp only [β]; linear_combination sin (θ - φ) * hα - w0 * hpy
  have hw1 : w1 = β * sin (θ - φ) := by
    simp only [β]; linear_combination cos (θ - φ) * hα - w1 * hpy
  have hs : 0 < sin (T - φ) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [S.h1, pi_pos, S.ψθ, S.φpos, S.φψ])
  have hdet : w0 * sin (θ - T) + w1 * cos (θ - T) = β * sin (T - φ) := by
    have e : sin (T - φ) = sin (θ - φ) * cos (θ - T) - cos (θ - φ) * sin (θ - T) := by
      rw [← sin_sub]; ring_nf
    rw [hw0, hw1, e]; ring
  have hβ0 : β = 0 := by
    rw [hdet] at hT
    have : 0 ≤ β := by
      by_contra h
      push Not at h
      nlinarith [mul_neg_of_neg_of_pos h hs]
    linarith
  have hw0' : w0 = 0 := by rw [hw0, hβ0]; ring
  have hw1' : w1 = 0 := by rw [hw1, hβ0]; ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pt_zero]; linarith
  · simp only [Fin.mk_one, pt_one]; linarith

/-- The length density of the `B`-tail: `(1 − ρ_α) 𝟙_{t > θ−ψ}`. -/
def wB (θ φ ψ lam : ℝ) (t : ℝ) : ℝ := (Ioi (θ - ψ)).indicator (fun t => 1 - rhoA θ φ ψ lam t) t

theorem intervalIntegrable_wB (a b : ℝ) : IntervalIntegrable (wB θ φ ψ lam) volume a b :=
  intervalIntegrable_iff.2
    ((intervalIntegrable_const.sub (S.intervalIntegrable_rhoA a b)).def'.indicator measurableSet_Ioi)

/-- The arc-length function of `B` on the tail normals: `σ_B` has density `(1 − ρ_α) 𝟙_{t>θ−ψ}`
on `α((φ, θ)) + π`. -/
theorem arcFn_Bcut_sub (hH : FiveHeight θ φ ψ lam) {a b : ℝ} (ha : φ < a) (hab : a ≤ b)
    (hb : b < θ) :
    arcFn 𝔅 (Acute.al θ b + π) - arcFn 𝔅 (Acute.al θ a + π) = ∫ t in a..b, wB θ φ ψ lam t := by
  have hh := continuous_supportFn S.isCompact_Bcut (S.Bcut_nonempty hH)
  set T := θ - ψ with hTdef
  have hc1 := continuous_EB1 (θ := θ) S.hf
  have hc2 := continuous_EB2 (θ := θ) S.hf
  have hm : Continuous fun t : ℝ => max t T := continuous_id.max continuous_const
  have hE1 : Continuous fun t => EB1 θ 𝔣 (max t T) := hc1.comp hm
  have hE2 : Continuous fun t => EB2 θ 𝔣 (max t T) := hc2.comp hm
  set G : ℝ → ℝ := fun t => EB1 θ 𝔣 (max t T) * cos (θ - t) - EB2 θ 𝔣 (max t T) * sin (θ - t)
    with hGdef
  set H : ℝ → ℝ := fun t =>
    -(EB1 θ 𝔣 (max t T) * sin (θ - t) + EB2 θ 𝔣 (max t T) * cos (θ - t)) with hHdef
  have hG : ∀ t ∈ Ioo φ θ, ⟪vtxP 𝔅 (Acute.al θ t + π), v (Acute.al θ t + π)⟫ = G t :=
    fun t ht => by rw [S.vtxP_Bcut hH ht, inner_v_al_pi, pt_zero, pt_one]
  have hHv : ∀ t ∈ Icc φ θ, supportFn 𝔅 (Acute.al θ t + π) = H t := fun t ht =>
    S.supportFn_Bcut ht hH
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hHc : Continuous H := by simp only [hHdef]; fun_prop
  have hsn : ∀ t, HasDerivAt (fun s => sin (θ - s)) (cos (θ - t) * (-1)) t := fun t =>
    ((hasDerivAt_id t).const_sub θ).sin
  have hcs : ∀ t, HasDerivAt (fun s => cos (θ - s)) (-sin (θ - t) * (-1)) t := fun t =>
    ((hasDerivAt_id t).const_sub θ).cos
  have hGd : ∀ t ∉ breaks θ φ ψ ∪ {T}, HasDerivAt G (wB θ φ ψ lam t - H t) t := by
    intro t ht
    simp only [mem_union, mem_singleton_iff, not_or] at ht
    rcases lt_or_gt_of_ne ht.2 with h | h
    · have hev : G =ᶠ[𝓝 t] fun s => EB1 θ 𝔣 T * cos (θ - s) - EB2 θ 𝔣 T * sin (θ - s) := by
        filter_upwards [Iio_mem_nhds h] with s hs
        simp only [hGdef, max_eq_right (mem_Iio.1 hs).le]
      refine ((((hcs t).const_mul _).sub ((hsn t).const_mul _)).congr_of_eventuallyEq
        hev).congr_deriv ?_
      simp only [wB, hHdef, max_eq_right h.le]
      rw [indicator_of_notMem (show t ∉ Ioi (θ - ψ) from not_lt.2 h.le)]
      ring
    · have hev : G =ᶠ[𝓝 t] fun s => EB1 θ 𝔣 s * cos (θ - s) - EB2 θ 𝔣 s * sin (θ - s) := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        simp only [hGdef, max_eq_left (mem_Ioi.1 hs).le]
      refine ((((S.hasDerivAt_EB1 ht.1).mul (hcs t)).sub
        ((S.hasDerivAt_EB2 ht.1).mul (hsn t))).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [wB, hHdef, max_eq_left h.le]
      rw [indicator_of_mem (show t ∈ Ioi (θ - ψ) from h)]
      linear_combination (1 - rhoA θ φ ψ lam t) * sin_sq_add_cos_sq (θ - t)
  have hFTC := integral_eq_sub_of_deriv_off
    ((breaks_countable θ φ ψ).union (countable_singleton T)) hGc hGd
    ((S.intervalIntegrable_wB a b).sub (hHc.intervalIntegrable a b))
  rw [intervalIntegral.integral_sub (S.intervalIntegrable_wB a b)
    (hHc.intervalIntegrable a b)] at hFTC
  have hint : ∫ s in Acute.al θ a + π..Acute.al θ b + π, supportFn 𝔅 s = ∫ t in a..b, H t := by
    rw [show Acute.al θ a + π = a + (π / 2 - θ + π) by simp only [Acute.al]; ring,
      show Acute.al θ b + π = b + (π / 2 - θ + π) by simp only [Acute.al]; ring,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have e : t + (π / 2 - θ + π) = Acute.al θ t + π := by simp only [Acute.al]; ring
    simp only [e]
    exact hHv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub := intervalIntegral.integral_interval_sub_left
    (hh.intervalIntegrable (μ := volume) 0 (Acute.al θ b + π))
    (hh.intervalIntegrable (μ := volume) 0 (Acute.al θ a + π))
  unfold arcFn
  rw [hG b ⟨ha.trans_le hab, hb⟩, hG a ⟨ha, hab.trans_lt hb⟩]
  linarith

/-- **The length measure of the `B`-tail**: `dσ̆_B = (1 − ρ_α) 𝟙_{(θ−ψ, θ)} dt`. -/
theorem brSigB_Bcut (hH : FiveHeight θ φ ψ lam) :
    Acute.brSigB θ φ 𝔅 = (volume.restrict (Ioo (θ - ψ) θ)).withDensity
      (fun t => ENNReal.ofReal (1 - rhoA θ φ ψ lam t)) := by
  have hρ : Measurable fun t => 1 - rhoA θ φ ψ lam t := measurable_const.sub S.measurable_rhoA
  have h1 : Acute.brSigB θ φ 𝔅 = (volume.restrict (Ioo φ θ)).withDensity
      (fun t => ENNReal.ofReal (wB θ φ ψ lam t)) := by
    unfold Acute.brSigB
    rw [show (fun ψ' : ℝ => ψ' - π - (π / 2 - θ)) = (fun x => x - (π / 2 - θ + π)) from
      funext fun x => by ring]
    refine Acute.restrict_Ioo_eq_withDensity_of_Ioc (hρ.indicator measurableSet_Ioi)
      (fun a b => (S.intervalIntegrable_wB a b).def'.mono_set Ioc_subset_uIoc)
      (fun t ht => ?_) fun a b ha hab hb => ?_
    · simp only [wB, indicator_apply]
      split_ifs with h
      · linarith [S.rhoA_le_one (x := t) ⟨(mem_Ioi.1 h).le, ht.2.le⟩]
      · exact le_rfl
    · rw [Measure.map_apply (measurable_sub_const _) measurableSet_Ioc, preimage_sub_const_Ioc,
        show a + (π / 2 - θ + π) = Acute.al θ a + π by simp only [Acute.al]; ring,
        show b + (π / 2 - θ + π) = Acute.al θ b + π by simp only [Acute.al]; ring,
        sigmaK_Ioc S.isCompact_Bcut (S.Bcut_nonempty hH)]
      exact congrArg ENNReal.ofReal (S.arcFn_Bcut_sub hH ha hab.le hb)
  rw [h1, ← withDensity_indicator measurableSet_Ioo, ← withDensity_indicator measurableSet_Ioo]
  congr 1
  funext t
  simp only [wB, indicator_apply, mem_Ioo, mem_Ioi]
  have := S.φ_lt_θψ
  by_cases hA : θ - ψ < t ∧ t < θ
  · rw [if_pos hA, if_pos (show φ < t ∧ t < θ from ⟨by linarith [hA.1], hA.2⟩), if_pos hA.1]
  · rw [if_neg hA]
    by_cases hB : φ < t ∧ t < θ
    · rw [if_pos hB, if_neg (fun h => hA ⟨h, hB.2⟩), ENNReal.ofReal_zero]
    · rw [if_neg hB]

/-! ## The body `D_K` -/

theorem mem_Dcut {p : ℝ²} :
    p ∈ 𝔇 ↔ p ∈ 𝒦 ∧ ∀ t ∈ Icc 0 (θ - φ), -1 ≤ bval θ 𝔣 t (p 0) (p 1) := by
  simp only [Acute.Dcut, mem_inter_iff, mem_iInter₂, Acute.hpD, mem_ofPred_eq]
  refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
  rw [S.supportFn_be ⟨ht.1, by linarith [ht.2, S.φpos]⟩, Acute.inner_u_be]
  unfold bval
  constructor <;> intro h <;> linarith

theorem isCompact_Dcut : IsCompact 𝔇 :=
  S.isCompact_fiveCap.inter_right (isClosed_biInter fun _ _ =>
    isClosed_le continuous_const (continuous_id.inner continuous_const))

theorem ED_mem_Dcut (hH : FiveHeight θ φ ψ lam) {x : ℝ} (hx : x ∈ Icc 0 ψ) :
    pt (ED1 θ 𝔣 x) (ED2 θ 𝔣 x) ∈ 𝔇 := by
  rw [S.mem_Dcut, S.mem_fiveCap]
  simp only [pt_zero, pt_one]
  refine ⟨S.sigma_ED_inCap hH hx, fun t ht => ?_⟩
  rw [bval_eq_aval S.hf, ED1_eq S.hf, sub_sub_cancel, ED2_eq S.hf]
  exact S.avalEB_ge_all ⟨by linarith [ht.2], by linarith [ht.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem Dcut_nonempty (hH : FiveHeight θ φ ψ lam) : (𝔇).Nonempty :=
  ⟨_, S.ED_mem_Dcut hH ⟨le_rfl, by linarith [S.φpos, S.φψ]⟩⟩

theorem qχ_eq_ED :
    pt (Q1 θ 𝔣 (θ - φ)) (Q2 θ 𝔣 (θ - φ)) = pt (ED1 θ 𝔣 ψ) (ED2 θ 𝔣 ψ) := by
  rw [S.ED1_psi, S.ED2_psi]

theorem ψ_lt_χ : ψ < θ - φ := by linarith [S.φ_lt_θψ]

/-- `−u_{β(t)}` supports `D` at `E_D(min(t, ψ))` for `t ∈ [0, χ]`. -/
theorem bval_PD_le {t : ℝ} (ht : t ∈ Icc 0 (θ - φ)) {p : ℝ²} (hp : p ∈ 𝔇) :
    bval θ 𝔣 t (ED1 θ 𝔣 (min t ψ)) (ED2 θ 𝔣 (min t ψ)) ≤ bval θ 𝔣 t (p 0) (p 1) := by
  have hpD := (S.mem_Dcut.1 hp).2
  have hψχ := S.ψ_lt_χ
  rcases le_total t ψ with h | h
  · rw [min_eq_left h, bval_ED_self]; exact hpD t ht
  rw [min_eq_right h]
  set χ := θ - φ
  set w0 := p 0 - ED1 θ 𝔣 ψ
  set w1 := p 1 - ED2 θ 𝔣 ψ
  have hB : ∀ r, bval θ 𝔣 r (p 0) (p 1) - bval θ 𝔣 r (ED1 θ 𝔣 ψ) (ED2 θ 𝔣 ψ) =
      -(w0 * sin r) + w1 * cos r := fun r => by simp only [bval, w0, w1]; ring
  have hBψ : 0 ≤ -(w0 * sin ψ) + w1 * cos ψ := by
    rw [← hB, bval_ED_self]
    linarith [hpD ψ ⟨by linarith [S.φpos, S.φψ], hψχ.le⟩]
  have hBχ : 0 ≤ -(w0 * sin χ) + w1 * cos χ := by
    rw [← hB, S.ED1_psi, S.ED2_psi, bval_Q_self]
    linarith [hpD χ ⟨by linarith [S.φ_lt_θφ, S.φpos], le_rfl⟩]
  have hc := sinusoid_comb' w0 w1 ψ t χ
  have h1 : 0 < sin (χ - ψ) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [S.h1, pi_pos, S.ψθ, S.φpos, S.φψ])
  have h2 : 0 ≤ sin (χ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
    (by linarith [S.h1, pi_pos, S.ψθ, S.φpos, S.φψ])
  have h3 : 0 ≤ sin (t - ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [S.h1, pi_pos, S.ψθ, ht.2, S.φpos, S.φψ])
  have : 0 ≤ -(w0 * sin t) + w1 * cos t := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg h2 hBψ, mul_nonneg h3 hBχ, mul_pos h1 (neg_pos.2 hneg)]
  linarith [hB t]

/-- The support value of `D` on the normals `−u_{β(t)}`, `t ∈ [0, χ]`. -/
theorem supportFn_Dcut {t : ℝ} (ht : t ∈ Icc 0 (θ - φ)) (hH : FiveHeight θ φ ψ lam) :
    supportFn 𝔇 (Acute.be t + π) =
      -(-(ED1 θ 𝔣 (min t ψ) * sin t) + ED2 θ 𝔣 (min t ψ) * cos t) := by
  have hP := S.ED_mem_Dcut hH (x := min t ψ)
    ⟨le_min ht.1 (by linarith [S.φpos, S.φψ]), min_le_right _ _⟩
  rw [supportFn_eq_of_max hP, inner_u_be_pi, pt_zero, pt_one]
  intro p hp
  have := S.bval_PD_le ht hp
  rw [inner_u_be_pi, inner_u_be_pi, pt_zero, pt_one]
  unfold bval at this
  linarith

/-- The envelope argument on the `D`-tail: the face of `D` on the normal `−u_{β(t)}`,
`t ∈ (0, ψ]`, is `{E_D(t)}`. -/
theorem face_Dcut_early {t : ℝ} (ht : t ∈ Ioc 0 ψ) {p : ℝ²} (hp : p ∈ 𝔇)
    (hpt : bval θ 𝔣 t (p 0) (p 1) = -1) : p = pt (ED1 θ 𝔣 t) (ED2 θ 𝔣 t) := by
  set x := p 0
  set y := p 1
  have hpD := (S.mem_Dcut.1 hp).2
  have hle : ∀ s ∈ Icc 0 (θ - φ), (fun s => -bval θ 𝔣 s x y) s ≤ (fun s => -bval θ 𝔣 s x y) t :=
    fun s hs => by simp only [hpt]; linarith [hpD s hs]
  have hD0 := deriv_eq_zero_of_max_Icc ⟨ht.1, by linarith [ht.2, S.ψ_lt_χ]⟩ hle
    (S.hasDerivAt_bval x y t).neg
  have hD : -𝔣 (θ - t) - (x - Y1 θ 𝔣 t) * cos t - (y - Y2 θ 𝔣 t) * sin t = 0 :=
    neg_eq_zero.1 hD0
  have hpy := sin_sq_add_cos_sq t
  unfold bval at hpt
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pt_zero, ED1, Cb1]
    linear_combination -sin t * hpt - cos t * hD - (x - Y1 θ 𝔣 t) * hpy
  · simp only [Fin.mk_one, pt_one, ED2, Cb2]
    linear_combination cos t * hpt - sin t * hD - (y - Y2 θ 𝔣 t) * hpy

/-- The corner: the face of `D` on the normal `−u_{β(t)}`, `t ∈ (ψ, χ)`, is `{q(χ)}`. -/
theorem face_Dcut_mid {t : ℝ} (ht : t ∈ Ioo ψ (θ - φ)) {p : ℝ²} (hp : p ∈ 𝔇)
    (hpt : bval θ 𝔣 t (p 0) (p 1) = bval θ 𝔣 t (ED1 θ 𝔣 ψ) (ED2 θ 𝔣 ψ)) :
    p = pt (ED1 θ 𝔣 ψ) (ED2 θ 𝔣 ψ) := by
  have hpD := (S.mem_Dcut.1 hp).2
  have hψχ := S.ψ_lt_χ
  set χ := θ - φ
  set w0 := p 0 - ED1 θ 𝔣 ψ
  set w1 := p 1 - ED2 θ 𝔣 ψ
  have hB : ∀ r, bval θ 𝔣 r (p 0) (p 1) - bval θ 𝔣 r (ED1 θ 𝔣 ψ) (ED2 θ 𝔣 ψ) =
      -(w0 * sin r) + w1 * cos r := fun r => by simp only [bval, w0, w1]; ring
  have hBψ : 0 ≤ -(w0 * sin ψ) + w1 * cos ψ := by
    rw [← hB, bval_ED_self]
    linarith [hpD ψ ⟨by linarith [S.φpos, S.φψ], hψχ.le⟩]
  have hBχ : 0 ≤ -(w0 * sin χ) + w1 * cos χ := by
    rw [← hB, S.ED1_psi, S.ED2_psi, bval_Q_self]
    linarith [hpD χ ⟨by linarith [S.φ_lt_θφ, S.φpos], le_rfl⟩]
  have hBt : -(w0 * sin t) + w1 * cos t = 0 := by rw [← hB]; linarith
  have hc := sinusoid_comb' w0 w1 ψ t χ
  have h1 : 0 < sin (χ - ψ) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [S.h1, pi_pos, S.ψθ, S.φpos, S.φψ])
  have h2 : 0 < sin (χ - t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.2])
    (by linarith [S.h1, pi_pos, S.ψθ, S.φpos, S.φψ, ht.1])
  have h3 : 0 < sin (t - ψ) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
    (by linarith [S.h1, pi_pos, S.ψθ, ht.2, S.φpos, S.φψ])
  rw [hBt, mul_zero] at hc
  have e1 : -(w0 * sin ψ) + w1 * cos ψ = 0 := by
    nlinarith [mul_nonneg h2.le hBψ, mul_nonneg h3.le hBχ]
  have e2 : -(w0 * sin χ) + w1 * cos χ = 0 := by
    nlinarith [mul_nonneg h2.le hBψ, mul_nonneg h3.le hBχ]
  have hdet : sin (χ - ψ) = sin χ * cos ψ - cos χ * sin ψ := sin_sub χ ψ
  have hw0 : w0 * sin (χ - ψ) = 0 := by
    rw [hdet]; linear_combination cos χ * e1 - cos ψ * e2
  have hw1 : w1 * sin (χ - ψ) = 0 := by
    rw [hdet]; linear_combination sin χ * e1 - sin ψ * e2
  have hw0' : w0 = 0 := (mul_eq_zero.1 hw0).resolve_right h1.ne'
  have hw1' : w1 = 0 := (mul_eq_zero.1 hw1).resolve_right h1.ne'
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pt_zero]; linarith
  · simp only [Fin.mk_one, pt_one]; linarith

/-- `v⁺_D(β(t) + π) = E_D(min(t, ψ))` for `t ∈ (0, χ)`. -/
theorem vtxP_Dcut (hH : FiveHeight θ φ ψ lam) {t : ℝ} (ht : t ∈ Ioo 0 (θ - φ)) :
    vtxP 𝔇 (Acute.be t + π) = pt (ED1 θ 𝔣 (min t ψ)) (ED2 θ 𝔣 (min t ψ)) := by
  have h := vtxP_mem_edge S.isCompact_Dcut (S.Dcut_nonempty hH) (Acute.be t + π)
  rw [mem_edge_iff, S.supportFn_Dcut (Ioo_subset_Icc_self ht) hH, inner_u_be_pi] at h
  obtain ⟨hp, he⟩ := h
  have hb : bval θ 𝔣 t ((vtxP 𝔇 (Acute.be t + π)) 0) ((vtxP 𝔇 (Acute.be t + π)) 1) =
      bval θ 𝔣 t (ED1 θ 𝔣 (min t ψ)) (ED2 θ 𝔣 (min t ψ)) := by
    unfold bval; linarith
  rcases le_or_gt t ψ with h' | h'
  · rw [min_eq_left h'] at hb ⊢
    rw [bval_ED_self] at hb
    exact S.face_Dcut_early ⟨ht.1, h'⟩ hp hb
  · rw [min_eq_right h'.le] at hb ⊢
    exact S.face_Dcut_mid ⟨h', ht.2⟩ hp hb

/-- `Y_D = v⁻_D(β(χ) + π) = q(χ)`. -/
theorem vtxM_Dcut_chi (hH : FiveHeight θ φ ψ lam) :
    vtxM 𝔇 (Acute.be (θ - φ) + π) = pt (Q1 θ 𝔣 (θ - φ)) (Q2 θ 𝔣 (θ - φ)) := by
  have hK := S.isCompact_Dcut
  have hψχ := S.ψ_lt_χ
  have hq := S.ED_mem_Dcut hH (x := ψ) ⟨by linarith [S.φpos, S.φψ], le_rfl⟩
  have hsupp := S.supportFn_Dcut ⟨by linarith [S.φ_lt_θφ, S.φpos], le_rfl⟩ hH
  rw [min_eq_right hψχ.le] at hsupp
  have hqe : pt (ED1 θ 𝔣 ψ) (ED2 θ 𝔣 ψ) ∈ edge 𝔇 (Acute.be (θ - φ) + π) := by
    rw [mem_edge_iff, hsupp, inner_u_be_pi, pt_zero, pt_one]; exact ⟨hq, rfl⟩
  have h := vtxM_mem_edge hK (S.Dcut_nonempty hH) (Acute.be (θ - φ) + π)
  have hmin := edgeMin_le_inner_v hK hqe
  rw [← inner_vtxM_v] at hmin
  rw [mem_edge_iff, hsupp, inner_u_be_pi] at h
  obtain ⟨hp, he⟩ := h
  rw [S.qχ_eq_ED]
  set P := vtxM 𝔇 (Acute.be (θ - φ) + π)
  set χ := θ - φ
  rw [inner_v_be_pi, inner_v_be_pi, pt_zero, pt_one] at hmin
  have hpψ := (S.mem_Dcut.1 hp).2 ψ ⟨by linarith [S.φpos, S.φψ], hψχ.le⟩
  have hEψ := bval_ED_self θ 𝔣 ψ
  set w0 := P 0 - ED1 θ 𝔣 ψ
  set w1 := P 1 - ED2 θ 𝔣 ψ
  have hBχ : -(w0 * sin χ) + w1 * cos χ = 0 := by simp only [w0, w1]; linarith
  have hβ : w0 * cos χ + w1 * sin χ ≤ 0 := by simp only [w0, w1]; linarith
  have hBψ : 0 ≤ -(w0 * sin ψ) + w1 * cos ψ := by
    unfold bval at hpψ hEψ; simp only [w0, w1]; linarith
  have hpy := sin_sq_add_cos_sq χ
  set β := w0 * cos χ + w1 * sin χ
  have hw0 : w0 = β * cos χ := by
    simp only [β]; linear_combination -sin χ * hBχ - w0 * hpy
  have hw1 : w1 = β * sin χ := by
    simp only [β]; linear_combination cos χ * hBχ - w1 * hpy
  have hs : 0 < sin (χ - ψ) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [S.h1, pi_pos, S.ψθ, S.φpos, S.φψ])
  have hdet : -(w0 * sin ψ) + w1 * cos ψ = β * sin (χ - ψ) := by
    have e := sin_sub χ ψ
    rw [hw0, hw1, e]; ring
  have hβ0 : β = 0 := by
    rw [hdet] at hBψ
    have : 0 ≤ β := by
      by_contra h
      push Not at h
      nlinarith [mul_neg_of_neg_of_pos h hs]
    linarith
  have hw0' : w0 = 0 := by rw [hw0, hβ0]; ring
  have hw1' : w1 = 0 := by rw [hw1, hβ0]; ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pt_zero]; linarith
  · simp only [Fin.mk_one, pt_one]; linarith

/-- The length density of the `D`-tail: `(1 − ρ_β) 𝟙_{t < ψ}`. -/
def wD (θ φ ψ lam : ℝ) (t : ℝ) : ℝ := (Iio ψ).indicator (fun t => 1 - rhoA θ φ ψ lam (θ - t)) t

theorem intervalIntegrable_wD (a b : ℝ) : IntervalIntegrable (wD θ φ ψ lam) volume a b :=
  intervalIntegrable_iff.2
    ((intervalIntegrable_const.sub (S.intervalIntegrable_rhoA_sub a b)).def'.indicator
      measurableSet_Iio)

/-- The arc-length function of `D` on the tail normals. -/
theorem arcFn_Dcut_sub (hH : FiveHeight θ φ ψ lam) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < θ - φ) :
    arcFn 𝔇 (Acute.be b + π) - arcFn 𝔇 (Acute.be a + π) = ∫ t in a..b, wD θ φ ψ lam t := by
  have hh := continuous_supportFn S.isCompact_Dcut (S.Dcut_nonempty hH)
  have hc1 := continuous_ED1 (θ := θ) S.hf
  have hc2 := continuous_ED2 (θ := θ) S.hf
  have hm : Continuous fun t : ℝ => min t ψ := continuous_id.min continuous_const
  have hE1 : Continuous fun t => ED1 θ 𝔣 (min t ψ) := hc1.comp hm
  have hE2 : Continuous fun t => ED2 θ 𝔣 (min t ψ) := hc2.comp hm
  set G : ℝ → ℝ := fun t => ED1 θ 𝔣 (min t ψ) * cos t + ED2 θ 𝔣 (min t ψ) * sin t with hGdef
  set H : ℝ → ℝ := fun t =>
    -(-(ED1 θ 𝔣 (min t ψ) * sin t) + ED2 θ 𝔣 (min t ψ) * cos t) with hHdef
  have hG : ∀ t ∈ Ioo 0 (θ - φ), ⟪vtxP 𝔇 (Acute.be t + π), v (Acute.be t + π)⟫ = G t :=
    fun t ht => by rw [S.vtxP_Dcut hH ht, inner_v_be_pi, pt_zero, pt_one]
  have hHv : ∀ t ∈ Icc 0 (θ - φ), supportFn 𝔇 (Acute.be t + π) = H t := fun t ht =>
    S.supportFn_Dcut ht hH
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hHc : Continuous H := by simp only [hHdef]; fun_prop
  have hGd : ∀ t ∉ (fun b => θ - b) '' breaks θ φ ψ ∪ {ψ},
      HasDerivAt G (wD θ φ ψ lam t - H t) t := by
    intro t ht
    simp only [mem_union, mem_singleton_iff, not_or] at ht
    rcases lt_or_gt_of_ne ht.2 with h | h
    · have hev : G =ᶠ[𝓝 t] fun s => ED1 θ 𝔣 s * cos s + ED2 θ 𝔣 s * sin s := by
        filter_upwards [Iio_mem_nhds h] with s hs
        simp only [hGdef, min_eq_left (mem_Iio.1 hs).le]
      refine ((((S.hasDerivAt_ED1 ht.1).mul (hasDerivAt_cos t)).add
        ((S.hasDerivAt_ED2 ht.1).mul (hasDerivAt_sin t))).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [wD, hHdef, min_eq_left h.le]
      rw [indicator_of_mem (show t ∈ Iio ψ from h)]
      linear_combination (1 - rhoA θ φ ψ lam (θ - t)) * sin_sq_add_cos_sq t
    · have hev : G =ᶠ[𝓝 t] fun s => ED1 θ 𝔣 ψ * cos s + ED2 θ 𝔣 ψ * sin s := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        simp only [hGdef, min_eq_right (mem_Ioi.1 hs).le]
      refine ((((hasDerivAt_cos t).const_mul _).add ((hasDerivAt_sin t).const_mul _)
        ).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [wD, hHdef, min_eq_right h.le]
      rw [indicator_of_notMem (show t ∉ Iio ψ from not_lt.2 h.le)]
      ring
  have hFTC := integral_eq_sub_of_deriv_off
    (S.countable_mbreaks.union (countable_singleton ψ)) hGc hGd
    ((S.intervalIntegrable_wD a b).sub (hHc.intervalIntegrable a b))
  rw [intervalIntegral.integral_sub (S.intervalIntegrable_wD a b)
    (hHc.intervalIntegrable a b)] at hFTC
  have hint : ∫ s in Acute.be a + π..Acute.be b + π, supportFn 𝔇 s = ∫ t in a..b, H t := by
    rw [show Acute.be a + π = a + (π / 2 + π) by simp only [Acute.be]; ring,
      show Acute.be b + π = b + (π / 2 + π) by simp only [Acute.be]; ring,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have e : t + (π / 2 + π) = Acute.be t + π := by simp only [Acute.be]; ring
    simp only [e]
    exact hHv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub := intervalIntegral.integral_interval_sub_left
    (hh.intervalIntegrable (μ := volume) 0 (Acute.be b + π))
    (hh.intervalIntegrable (μ := volume) 0 (Acute.be a + π))
  unfold arcFn
  rw [hG b ⟨ha.trans_le hab, hb⟩, hG a ⟨ha, hab.trans_lt hb⟩]
  linarith

/-- **The length measure of the `D`-tail**: `dσ̆_D = (1 − ρ_β) 𝟙_{(0, ψ)} dt`. -/
theorem brSigD_Dcut (hH : FiveHeight θ φ ψ lam) :
    Acute.brSigD θ φ 𝔇 = (volume.restrict (Ioo 0 ψ)).withDensity
      (fun t => ENNReal.ofReal (1 - rhoA θ φ ψ lam (θ - t))) := by
  have hρ : Measurable fun t => 1 - rhoA θ φ ψ lam (θ - t) :=
    measurable_const.sub (S.measurable_rhoA.comp (measurable_const.sub measurable_id))
  have h1 : Acute.brSigD θ φ 𝔇 = (volume.restrict (Ioo 0 (θ - φ))).withDensity
      (fun t => ENNReal.ofReal (wD θ φ ψ lam t)) := by
    unfold Acute.brSigD
    rw [show (fun ψ' : ℝ => ψ' - π - π / 2) = (fun x => x - (π / 2 + π)) from
      funext fun x => by ring]
    refine Acute.restrict_Ioo_eq_withDensity_of_Ioc (hρ.indicator measurableSet_Iio)
      (fun a b => (S.intervalIntegrable_wD a b).def'.mono_set Ioc_subset_uIoc)
      (fun t ht => ?_) fun a b ha hab hb => ?_
    · simp only [wD, indicator_apply]
      split_ifs with h
      · linarith [S.rhoA_le_one (x := θ - t)
          ⟨by linarith [(mem_Iio.1 h).le], by linarith [ht.1]⟩]
      · exact le_rfl
    · rw [Measure.map_apply (measurable_sub_const _) measurableSet_Ioc, preimage_sub_const_Ioc,
        show a + (π / 2 + π) = Acute.be a + π by simp only [Acute.be]; ring,
        show b + (π / 2 + π) = Acute.be b + π by simp only [Acute.be]; ring,
        sigmaK_Ioc S.isCompact_Dcut (S.Dcut_nonempty hH)]
      exact congrArg ENNReal.ofReal (S.arcFn_Dcut_sub hH ha hab.le hb)
  rw [h1, ← withDensity_indicator measurableSet_Ioo, ← withDensity_indicator measurableSet_Ioo]
  congr 1
  funext t
  simp only [wD, indicator_apply, mem_Ioo, mem_Iio]
  have := S.ψ_lt_χ
  by_cases hA : 0 < t ∧ t < ψ
  · rw [if_pos hA, if_pos (show 0 < t ∧ t < θ - φ from ⟨hA.1, by linarith [hA.2]⟩), if_pos hA.2]
  · rw [if_neg hA]
    by_cases hB : 0 < t ∧ t < θ - φ
    · rw [if_pos hB, if_neg (fun h => hA ⟨hB.1, h⟩), ENNReal.ofReal_zero]
    · rw [if_neg hB]

/-! ## The tail data -/

/-- **(S3) of Theorem 10.4.1**, the tail arcs, at a five-phase root. -/
theorem fiveTailData (hH : FiveHeight θ φ ψ lam) : Acute.FiveTailData θ φ ψ lam where
  joinB := S.vtxP_Bcut_phi hH
  joinD := S.vtxM_Dcut_chi hH
  sigB := S.brSigB_Bcut hH
  sigD := S.brSigD_Dcut hH
  suppB t ht := by
    rw [S.supportFn_Bcut ⟨by linarith [ht.1, S.φ_lt_θψ], ht.2.le⟩ hH, max_eq_left ht.1.le,
      Acute.inner_u_al, pt_zero, pt_one]
  suppD t ht := by
    rw [S.supportFn_Dcut ⟨ht.1.le, by linarith [ht.2, S.ψ_lt_χ]⟩ hH, min_eq_left ht.2.le,
      Acute.inner_u_be, pt_zero, pt_one]

end Setup

end RA

end FiveSofa

namespace Acute

/-- **(S3) of Theorem 10.4.1**, the identification of the tail arcs, at every five-phase root. -/
theorem fiveTails : FiveTails := fun θ hθ h1 φ ψ lam hs =>
  (⟨φStar_pos'.trans hθ, h1, hs⟩ : FiveSofa.RA.Setup θ φ ψ lam).fiveTailData
    (FiveSofa.RA.fiveHeight_of_root hθ h1 hs)

/-- **"Contact lengths" and "Balance"** in the proof of Theorem 10.4.1. -/
theorem fiveContactBalance : FiveContactBalance := fiveContactBalance_of fiveTails

/-- **The value step of Theorem 10.4.1**: `Q_θ(K, B_K, D_K) = |K| − |N(K)|`. -/
theorem fiveQValue : FiveQValue := fiveQValue_of fiveTails

end Acute

end AngledSofa
