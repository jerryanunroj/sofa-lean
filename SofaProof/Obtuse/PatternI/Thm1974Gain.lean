import SofaProof.Obtuse.PatternI.Thm1974Geom
import SofaProof.OnePhase.Area
import Sofa.SupportLipschitz

/-!
# Lemma 19.7.2 (gain against loss)

`lem1972 : Lem1972`. Let `S` be a full set of `S_ω` in the rhombus, `θ + ε ≤ π`, and
`ζ = min(ζ_β, r_ω, 1 − sin ε / sin ω) ≥ 0`. The triangle
`Z = {Y − µ e − (v, 0) : 0 ≤ µ ≤ ζ, 0 ≤ v ≤ µ s / sin ω}` (`Zset`, written in coordinates:
at height `y = (r_ω − µ) sin ε` it is the interval `[zLo y, zHi y]`) lies between the two
floors and the last outer `β`-wall. Then `(S \ U) ∪ Z ∈ S_I`, `Z` meets `S` only along the
slanted floor, and `|Z| = ζ² s sin ε / (2 sin ω)`.

## Main statements

* `Zset_param`: the points of `Z` are `(r_ω − µ) e − v (1, 0)` with
  `0 ≤ µ ≤ ζ`, `0 ≤ v ≤ µ s / sin ω`.
* `T_mem_classI`: `(S \ U) ∪ Z ∈ S_I`, by the wall estimates of the paper.
* `volume_Zset`: `|Z| = ζ² s sin ε / (2 sin ω)` by integration in height.
* `lem1972`: **Lemma 19.7.2**.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.T1974

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal

/-! ## Preliminaries -/

theorem sin_mul_sin_sub (θ ε t : ℝ) :
    sin θ * sin t - sin (θ - ε) * sin (t + ε) = sin ε * sin (t - (θ - ε)) := by
  simp only [sin_sub, sin_add, cos_sub]
  linear_combination (-(sin θ * sin t)) * sin_sq_add_cos_sq ε

/-- `C` maximizes `p · n(γ)`, `0 ≤ γ ≤ ε`, below both ceilings. -/
theorem le_Cpt_of {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) {p : ℝ²} (hp1 : p 1 ≤ 1)
    (hp3 : ⟪p, nv ε⟫ ≤ 1) {γ : ℝ} (hγ : γ ∈ Icc 0 ε) : ⟪p, nv γ⟫ ≤ ⟪Cpt ε, nv γ⟫ := by
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have h := sin_mul_inner_nv (Cpt ε - p) 0 γ ε
  rw [sub_zero, sub_zero, inner_sub_left, inner_sub_left, inner_sub_left, inner_Cpt_zero,
    inner_Cpt_self h0 h1, inner_nv_zero] at h
  have e1 : 0 ≤ sin (ε - γ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hγ.2]) (by linarith [hγ.1, pi_pos])
  have e2 : 0 ≤ sin γ := sin_nonneg_of_nonneg_of_le_pi hγ.1 (by linarith [hγ.2, pi_pos])
  have : 0 ≤ sin ε * (⟪Cpt ε, nv γ⟫ - ⟪p, nv γ⟫) := by
    rw [h]
    exact add_nonneg (mul_nonneg e1 (by linarith)) (mul_nonneg e2 (by linarith))
  have := (mul_nonneg_iff_of_pos_left hs).1 this
  linarith

/-- For `ω ≤ t ≤ π` the outer `β`-wall through `Y'` contains every point above the floor and
behind the last outer `β`-wall. -/
theorem le_Ypr_of {θ ε : ℝ} {S : Set ℝ²} (hω0 : 0 < θ - ε) (hω1 : θ - ε < π) {p : ℝ²}
    (hp1 : 0 ≤ p 1) (hb : ⟪p, nv (-(θ - ε))⟫ ≤ bS S (θ - ε)) {t : ℝ}
    (ht : t ∈ Icc (θ - ε) π) : ⟪p, nv (-t)⟫ ≤ ⟪Ypr θ ε S, nv (-t)⟫ := by
  set ω := θ - ε with hω
  have hsω : 0 < sin ω := sin_pos_of_pos_of_lt_pi hω0 hω1
  have h := sin_mul_inner_nv (Ypr θ ε S - p) (-π) (-t) (-ω)
  rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_nv_neg_pi, inner_nv_neg_pi,
    inner_Ypr, inner_Ypr] at h
  have hY1 : (Ypr θ ε S) 1 = 0 := by simp [Ypr]
  have hYω : -(bS S ω / sin ω) * sin (-ω) = bS S ω := by
    rw [sin_neg]; field_simp
  rw [hYω, hY1] at h
  have e0 : 0 < sin (-ω - -π) := by
    rw [show -ω - -π = π - ω by ring, sin_pi_sub]; exact hsω
  have e1 : 0 ≤ sin (-ω - -t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have e2 : 0 ≤ sin (-t - -π) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have : 0 ≤ sin (-ω - -π) * (-(bS S ω / sin ω) * sin (-t) - ⟪p, nv (-t)⟫) := by
    rw [h]
    exact add_nonneg (mul_nonneg e1 (by simp only [neg_zero]; linarith))
      (mul_nonneg e2 (by linarith))
  have := (mul_nonneg_iff_of_pos_left e0).1 this
  rw [inner_Ypr]
  linarith

/-- A non-vertical line `a x + b y = c`, `a ≠ 0`, is null. -/
theorem volume_line_null {a b c : ℝ} (ha : a ≠ 0) :
    volume {p : ℝ² | a * p 0 + b * p 1 = c} = 0 := by
  have hm : MeasurableSet {p : ℝ² | a * p 0 + b * p 1 = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [OnePhase.volume_eq_lintegral_horiz hm]
  have : ∀ y : ℝ, {x : ℝ | !₂[x, y] ∈ {p : ℝ² | a * p 0 + b * p 1 = c}} =
      {(c - b * y) / a} := by
    intro y
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp; ring
  simp_rw [this, Real.volume_singleton, lintegral_zero]

/-! ## The triangle `Z` -/

/-- The right end `−(y / sin ε) cos ε` of the slice of `Z` at height `y` (on the slanted
floor). -/
def zHi (ε y : ℝ) : ℝ := -(y / sin ε * cos ε)

/-- The left end of the slice of `Z` at height `y` (on the last outer `β`-wall). -/
def zLo (θ ε : ℝ) (S : Set ℝ²) (y : ℝ) : ℝ :=
  zHi ε y - (rOm θ ε S - y / sin ε) * (sin θ / sin (θ - ε))

/-- The triangle `Z = {Y − µ e − (v, 0) : 0 ≤ µ ≤ ζ, 0 ≤ v ≤ µ s / sin ω}`, in coordinates. -/
def Zset (θ ε : ℝ) (S : Set ℝ²) : Set ℝ² :=
  {p | (rOm θ ε S - zetaG θ ε S) * sin ε ≤ p 1 ∧ p 1 ≤ rOm θ ε S * sin ε ∧
    zLo θ ε S (p 1) ≤ p 0 ∧ p 0 ≤ zHi ε (p 1)}

theorem Zset_param {θ ε : ℝ} {S : Set ℝ²} (hse : 0 < sin ε) {p : ℝ²} (hp : p ∈ Zset θ ε S) :
    ∃ μ v : ℝ, 0 ≤ μ ∧ μ ≤ zetaG θ ε S ∧ 0 ≤ v ∧ v ≤ μ * (sin θ / sin (θ - ε)) ∧
      ∀ γ, ⟪p, nv γ⟫ = (rOm θ ε S - μ) * sin (ε - γ) - v * sin γ := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨rOm θ ε S - p 1 / sin ε, zHi ε (p 1) - p 0, ?_, ?_, ?_, ?_, fun γ => ?_⟩
  · rw [sub_nonneg, div_le_iff₀ hse]; exact h2
  · rw [sub_le_comm, le_div_iff₀ hse]; exact h1
  · linarith
  · rw [zLo] at h3; linarith
  · rw [inner_nv, sin_sub, zHi]; field_simp; ring

theorem continuous_zHi (ε : ℝ) : Continuous (zHi ε) := by unfold zHi; fun_prop

theorem continuous_zLo (θ ε : ℝ) (S : Set ℝ²) : Continuous (zLo θ ε S) := by
  unfold zLo; exact (continuous_zHi ε).sub (by fun_prop)

theorem isClosed_Zset (θ ε : ℝ) (S : Set ℝ²) : IsClosed (Zset θ ε S) := by
  have hc1 : Continuous fun p : ℝ² => p 1 := by fun_prop
  have hc0 : Continuous fun p : ℝ² => p 0 := by fun_prop
  exact (isClosed_le continuous_const hc1).inter ((isClosed_le hc1 continuous_const).inter
    ((isClosed_le ((continuous_zLo θ ε S).comp hc1) hc0).inter
      (isClosed_le hc0 ((continuous_zHi ε).comp hc1))))

/-! ## Standing hypotheses of Lemma 19.7.2 -/

/-- The hypotheses of Lemma 19.7.2. -/
structure GainHyp (θ ε : ℝ) (S : Set ℝ²) : Prop where
  hθ0 : π / 2 < θ
  hθ1 : θ < π
  hε0 : 0 < ε
  hε1 : ε < π / 2
  hθε : θ + ε ≤ π
  hF : Frame θ ε S
  hζ : 0 ≤ zetaG θ ε S

namespace GainHyp

variable {θ ε : ℝ} {S : Set ℝ²} (H : GainHyp θ ε S)
include H

theorem hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi H.hε0 (by linarith [H.hε1, pi_pos])

theorem hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [H.hθ0, pi_pos]) H.hθ1

theorem hω0 : 0 < θ - ε := by linarith [H.hθ0, H.hε1]

theorem hsω : 0 < sin (θ - ε) :=
  sin_pos_of_pos_of_lt_pi H.hω0 (by linarith [H.hθ1, H.hε0])

set_option linter.unusedSectionVars false in
theorem ζ_le_r : zetaG θ ε S ≤ rOm θ ε S := (min_le_left _ _).trans (min_le_right _ _)

set_option linter.unusedSectionVars false in
theorem ζ_le_B : zetaG θ ε S ≤ zetaB θ ε S := (min_le_left _ _).trans (min_le_left _ _)

set_option linter.unusedSectionVars false in
theorem ζ_le_room : zetaG θ ε S ≤ 1 - sin ε / sin (θ - ε) := min_le_right _ _

theorem r_nonneg : 0 ≤ rOm θ ε S := H.hζ.trans H.ζ_le_r

theorem h_le : rOm θ ε S * sin ε ≤ 1 := h_le_one H.hθ0 H.hθ1 H.hε0 H.hε1 H.hF

theorem bω : bS S (θ - ε) = rOm θ ε S * sin θ := by
  have := H.hs; rw [rOm]; field_simp

/-- `ζ sin(t + ε) ≤ 1 − o(t)` for `0 ≤ t ≤ ω`, by the choice of `ζ_β`. -/
theorem quot {t : ℝ} (ht : t ∈ Icc 0 (θ - ε)) :
    zetaG θ ε S * sin (t + ε) ≤ 1 - oS θ ε S t := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  have hpos : ∀ t ∈ Icc 0 (θ - ε), 0 < sin (t + ε) := fun t ht =>
    sin_pos_of_pos_of_lt_pi (by linarith [ht.1, H.hε0]) (by linarith [ht.2, H.hθ1])
  have hsc := continuous_supportFn H.hF.compact H.hF.nonempty
  have hnum : Continuous fun t => 1 - oS θ ε S t := by
    unfold oS bS be; fun_prop
  have hcont : ContinuousOn (fun t => (1 - oS θ ε S t) / sin (t + ε)) (Icc 0 (θ - ε)) :=
    hnum.continuousOn.div (by fun_prop) fun t ht => (hpos t ht).ne'
  have hbdd := (isCompact_Icc.image_of_continuousOn hcont).bddBelow
  have h1 : zetaB θ ε S ≤ (1 - oS θ ε S t) / sin (t + ε) := csInf_le hbdd (mem_image_of_mem _ ht)
  have h2 := H.ζ_le_B.trans h1
  rwa [le_div_iff₀ (hpos t ht)] at h2

/-! ### Wall estimates for `Z` -/

/-- For `t ≤ ω` the `α`-projection of `Z` is nonpositive. -/
theorem Z_al_early {t : ℝ} (ht : t ∈ Icc 0 (θ - ε)) {q : ℝ²} (hq : q ∈ Zset θ ε S) :
    ⟪q, nv (θ - t)⟫ ≤ 0 := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  obtain ⟨μ, v, hμ0, hμζ, hv0, -, hq'⟩ := Zset_param H.hse hq
  rw [hq']
  have hrμ : 0 ≤ rOm θ ε S - μ := by linarith [H.ζ_le_r]
  have e1 : sin (ε - (θ - t)) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1, H.hθ1])
  have e2 : 0 ≤ sin (θ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2, H.hε0]) (by linarith [ht.1, H.hθ1])
  have := mul_nonpos_of_nonneg_of_nonpos hrμ e1
  have := mul_nonneg hv0 e2
  linarith

/-- The `α`-support of `S` is nonnegative (a point of `S` on the horizontal floor). -/
theorem al_nonneg {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ supportFn S (al θ t) := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  obtain ⟨q, hq, hq1⟩ := H.hF.2.1.1
  have hqe := (H.hF.exit hq).1
  rw [inner_nv, hq1] at hqe
  have hq0 : 0 ≤ q 0 := by
    have := H.hse
    nlinarith
  have h := le_supportFn H.hF.compact hq (al θ t)
  rw [u_al_eq_nv, inner_nv, hq1] at h
  have : 0 ≤ sin (θ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1, H.hθ1])
  nlinarith

/-- For `t ≤ ω` the `β`-projection of `Z` is at most `Y · u_β(t) = r_ω sin(t + ε)`. -/
theorem Z_be_early {t : ℝ} (ht : t ∈ Icc 0 (θ - ε)) {q : ℝ²} (hq : q ∈ Zset θ ε S) :
    ⟪q, nv (-t)⟫ ≤ rOm θ ε S * sin (t + ε) := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  obtain ⟨μ, v, hμ0, -, -, hvμ, hq'⟩ := Zset_param H.hse hq
  rw [hq', show ε - -t = t + ε by ring, sin_neg]
  have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, H.hθ1])
  have hk : sin θ / sin (θ - ε) * sin t ≤ sin (t + ε) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ H.hsω]
    have := sin_mul_sin_sub θ ε t
    have : sin ε * sin (t - (θ - ε)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos H.hse.le
        (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1, H.hθ1]))
    linarith
  have hv : v * sin t ≤ μ * (sin θ / sin (θ - ε)) * sin t := mul_le_mul_of_nonneg_right hvμ hst
  have hμ : μ * (sin θ / sin (θ - ε)) * sin t ≤ μ * sin (t + ε) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk hμ0
  linarith

/-- For `t ≤ ω` every point of `Z` lies in the `β`-arm: `o(t) + µ sin(t + ε) ≤ 1`. -/
theorem Z_be_early_inner {t : ℝ} (ht : t ∈ Icc 0 (θ - ε)) {q : ℝ²} (hq : q ∈ Zset θ ε S) :
    bS S t - 1 ≤ ⟪q, nv (-t)⟫ := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  obtain ⟨μ, v, hμ0, hμζ, hv0, -, hq'⟩ := Zset_param H.hse hq
  rw [hq', show ε - -t = t + ε by ring, sin_neg]
  have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, H.hθ1])
  have hste : 0 ≤ sin (t + ε) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, H.hε0]) (by linarith [ht.2, H.hθ1])
  have h1 := H.quot ht
  have h2 : μ * sin (t + ε) ≤ zetaG θ ε S * sin (t + ε) := mul_le_mul_of_nonneg_right hμζ hste
  have h3 := mul_nonneg hv0 hst
  rw [oS] at h1
  nlinarith

/-- For `t > ω` the `α`-projection of `Z` is at most that of `C`. -/
theorem Z_al_late {t : ℝ} (ht : t ∈ Ioc (θ - ε) θ) {q : ℝ²} (hq : q ∈ Zset θ ε S) :
    ⟪q, nv (θ - t)⟫ ≤ ⟪Cpt ε, nv (θ - t)⟫ := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  obtain ⟨μ, v, hμ0, -, hv0, -, hq'⟩ := Zset_param H.hse hq
  refine le_Cpt_of H.hε0 H.hε1 ?_ ?_ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [← inner_nv_zero, hq', sub_zero, sin_zero, mul_zero, sub_zero]
    have := mul_le_mul_of_nonneg_right (by linarith : rOm θ ε S - μ ≤ rOm θ ε S) H.hse.le
    linarith [H.h_le]
  · rw [hq', sub_self, sin_zero, mul_zero, zero_sub]
    have := mul_nonneg hv0 H.hse.le
    linarith

/-- For `t > ω` the `β`-projection of `Z` is at most that of `Y'`. -/
theorem Z_be_late {t : ℝ} (ht : t ∈ Ioc (θ - ε) θ) {q : ℝ²} (hq : q ∈ Zset θ ε S) :
    ⟪q, nv (-t)⟫ ≤ ⟪Ypr θ ε S, nv (-t)⟫ := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  obtain ⟨μ, v, hμ0, hμζ, hv0, hvμ, hq'⟩ := Zset_param H.hse hq
  refine le_Ypr_of H.hω0 (by linarith [H.hθ1, H.hε0]) ?_ ?_ ⟨ht.1.le, by linarith [ht.2, H.hθ1]⟩
  · rw [← inner_nv_zero, hq', sub_zero, sin_zero, mul_zero, sub_zero]
    exact mul_nonneg (by linarith [H.ζ_le_r]) H.hse.le
  · rw [hq', show ε - -(θ - ε) = θ by ring, sin_neg, H.bω]
    have hk : μ * (sin θ / sin (θ - ε)) * sin (θ - ε) = μ * sin θ := by
      have := H.hsω; field_simp
    have := mul_le_mul_of_nonneg_right hvμ H.hsω.le
    nlinarith

/-- For `t > ω` every point of `Z` lies in the `β`-arm:
`(Y' − Y) · u_β(t) + µ sin(t + ε) ≤ h sin ε / sin ω + ζ ≤ 1`. -/
theorem Z_be_late_inner {t : ℝ} (ht : t ∈ Ioc (θ - ε) θ) {q : ℝ²} (hq : q ∈ Zset θ ε S) :
    ⟪Ypr θ ε S, nv (-t)⟫ - 1 ≤ ⟪q, nv (-t)⟫ := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  obtain ⟨μ, v, hμ0, hμζ, hv0, -, hq'⟩ := Zset_param H.hse hq
  rw [← u_be_eq_nv, inner_Ypr_be, H.bω, u_be_eq_nv, hq', show ε - -t = t + ε by ring, sin_neg]
  have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, H.hω0])
    (by linarith [ht.2, H.hθ1])
  have hd0 : 0 ≤ sin (t - (θ - ε)) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, H.hε1, pi_pos])
  have hd1 : sin (t - (θ - ε)) ≤ sin ε :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, pi_pos]) H.hε1.le (by linarith [ht.2])
  have hid := sin_mul_sin_sub θ ε t
  have hr := H.r_nonneg
  have hh := H.h_le
  -- `r (s sin t − sin ω sin(t + ε)) = r sin ε sin(t − ω) ≤ sin ε`
  have h1 : rOm θ ε S * sin ε * sin (t - (θ - ε)) ≤ sin ε := by
    have : rOm θ ε S * sin ε * sin (t - (θ - ε)) ≤ 1 * sin (t - (θ - ε)) :=
      mul_le_mul_of_nonneg_right hh hd0
    linarith
  have h2 : rOm θ ε S * sin θ * sin t / sin (θ - ε) ≤
      rOm θ ε S * sin (t + ε) + sin ε / sin (θ - ε) := by
    rw [div_le_iff₀ H.hsω, add_mul, div_mul_cancel₀ _ H.hsω.ne']
    nlinarith
  have h3 : μ * sin (t + ε) ≤ zetaG θ ε S := by
    have := mul_le_mul_of_nonneg_left (sin_le_one (t + ε)) hμ0
    linarith
  have h4 := H.ζ_le_room
  have h5 := mul_nonneg hv0 hst
  nlinarith

/-! ### `(S \ U) ∪ Z ∈ S_I` -/

theorem isCompact_Zset : IsCompact (Zset θ ε S) := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  refine (isCompact_closedBall (0 : ℝ²) (rOm θ ε S * (cos ε + sin θ / sin (θ - ε)) + 1)).of_isClosed_subset
    (isClosed_Zset θ ε S) fun p hp => ?_
  obtain ⟨μ, v, hμ0, hμζ, hv0, hvμ, hq'⟩ := Zset_param H.hse hp
  have hp1 : p 1 = (rOm θ ε S - μ) * sin ε := by
    rw [← inner_nv_zero, hq', sub_zero, sin_zero, mul_zero, sub_zero]
  have hp0 : p 0 = -((rOm θ ε S - μ) * cos ε) - v := by
    have h := hq' (π / 2)
    rw [inner_nv, sin_pi_div_two, cos_pi_div_two, sin_sub, sin_pi_div_two, cos_pi_div_two] at h
    linarith
  have hk : 0 < sin θ / sin (θ - ε) := div_pos H.hs H.hsω
  have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [H.hε0, pi_pos], H.hε1⟩
  have hrμ : 0 ≤ rOm θ ε S - μ := by linarith [H.ζ_le_r]
  have hμr : μ ≤ rOm θ ε S := hμζ.trans H.ζ_le_r
  set R := rOm θ ε S * (cos ε + sin θ / sin (θ - ε)) + 1 with hR
  have hb0 : |p 0| ≤ R - 1 := by
    rw [hp0, abs_le]
    have e1 : (rOm θ ε S - μ) * cos ε ≤ rOm θ ε S * cos ε :=
      mul_le_mul_of_nonneg_right (by linarith) hce.le
    have e2 : v ≤ rOm θ ε S * (sin θ / sin (θ - ε)) :=
      hvμ.trans (mul_le_mul_of_nonneg_right hμr hk.le)
    have e3 := mul_nonneg hrμ hce.le
    constructor <;> nlinarith
  have hb1 : |p 1| ≤ 1 := by
    rw [hp1, abs_le]
    have := mul_le_mul_of_nonneg_right (by linarith : rOm θ ε S - μ ≤ rOm θ ε S) H.hse.le
    have := mul_nonneg hrμ H.hse.le
    constructor <;> linarith [H.h_le]
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]; ring
  have hR1 : 1 ≤ R := by
    have := mul_nonneg H.r_nonneg (add_pos hce hk).le
    linarith
  have h0' : p 0 ^ 2 ≤ (R - 1) ^ 2 := sq_le_sq' (abs_le.1 hb0).1 (abs_le.1 hb0).2
  have h1' : p 1 ^ 2 ≤ 1 := by nlinarith [abs_le.1 hb1]
  nlinarith [norm_nonneg p]

theorem Zset_strip : Zset θ ε S ⊆ Hstrip := by
  intro p hp
  obtain ⟨h1, h2, -, -⟩ := hp
  have := mul_nonneg (by linarith [H.ζ_le_r] : (0 : ℝ) ≤ rOm θ ε S - zetaG θ ε S) H.hse.le
  exact ⟨by linarith, by linarith [H.h_le]⟩

/-- `(S \ U) ∪ Z ∈ S_I`. -/
theorem T_mem_classI : S \ Uset θ ε S ∪ Zset θ ε S ∈ classI θ := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  have hF := H.hF
  have hsθ : sin θ ≠ 0 := H.hs.ne'
  have hTc : IsCompact (S \ Uset θ ε S ∪ Zset θ ε S) :=
    (isCompact_diff_Uset hF.compact).union H.isCompact_Zset
  refine ⟨hTc, union_subset (sdiff_subset.trans hF.strip) H.Zset_strip, fun t ht => ?_⟩
  rcases (S \ Uset θ ε S ∪ Zset θ ε S).eq_empty_or_nonempty with he | hne
  · exact ⟨0, by rw [he]; exact empty_subset _⟩
  rw [exists_subset_hallAt_iff_wb hsθ hTc hne]
  intro p hp
  by_cases htω : t ≤ θ - ε
  · -- the old hallway, `0 ≤ t ≤ ω`
    have ht' : t ∈ Icc 0 (θ - ε) := ⟨ht.1, htω⟩
    have hTα : ∀ q ∈ S \ Uset θ ε S ∪ Zset θ ε S, ⟪q, nv (θ - t)⟫ ≤ supportFn S (al θ t) := by
      rintro q (hq | hq)
      · rw [← u_al_eq_nv]; exact le_supportFn hF.compact hq.1 _
      · exact (H.Z_al_early ht' hq).trans (H.al_nonneg ht)
    have hTβ : ∀ q ∈ S \ Uset θ ε S ∪ Zset θ ε S, ⟪q, nv (-t)⟫ ≤ supportFn S (be t) := by
      rintro q (hq | hq)
      · rw [← u_be_eq_nv]; exact le_supportFn hF.compact hq.1 _
      · have := oS_nonneg H.hθ0 H.hθ1 H.hε0 H.hε1 hF ht'
        rw [oS] at this
        have := H.Z_be_early ht' hq
        rw [bS] at *
        linarith
    rcases hp with hp | hp
    · rcases (exists_subset_hallAt_iff_wb hsθ hF.compact hF.nonempty).1
        (hF.fit H.hω0.le t ht') p hp.1 with h | h
      · left
        have hs : supportFn S (al θ t) ≤ ⟪p, nv (θ - t)⟫ + 1 :=
          (supportFn_le_iff hF.compact hF.nonempty _ _).2 fun r hr => by
            have := h r hr
            rw [inner_sub_left] at this
            rw [u_al_eq_nv]
            linarith
        intro q hq
        rw [inner_sub_left]
        linarith [hTα q hq]
      · right
        have hs : supportFn S (be t) ≤ ⟪p, nv (-t)⟫ + 1 :=
          (supportFn_le_iff hF.compact hF.nonempty _ _).2 fun r hr => by
            have := h r hr
            rw [inner_sub_left] at this
            rw [u_be_eq_nv]
            linarith
        intro q hq
        rw [inner_sub_left]
        linarith [hTβ q hq]
    · right
      intro q hq
      have := H.Z_be_early_inner ht' hp
      rw [inner_sub_left]
      rw [bS] at this
      linarith [hTβ q hq]
  · -- the new hallways, `ω < t ≤ θ`, with outer walls through `C` and `Y'`
    push Not at htω
    have ht' : t ∈ Ioc (θ - ε) θ := ⟨htω, ht.2⟩
    have hTα : ∀ q ∈ S \ Uset θ ε S ∪ Zset θ ε S, ⟪q, nv (θ - t)⟫ ≤ ⟪Cpt ε, nv (θ - t)⟫ := by
      rintro q (hq | hq)
      · exact le_Cpt H.hε0 H.hε1 (hF.rhomb hq.1) ⟨by linarith [ht.2], by linarith⟩
      · exact H.Z_al_late ht' hq
    have hTβ : ∀ q ∈ S \ Uset θ ε S ∪ Zset θ ε S, ⟪q, nv (-t)⟫ ≤ ⟪Ypr θ ε S, nv (-t)⟫ := by
      rintro q (hq | hq)
      · have := le_Ypr hF.compact hF.strip H.hω0 (by linarith [H.hθ1, H.hε0]) hq.1
          (t := t) ⟨htω.le, by linarith [ht.2, H.hθ1]⟩
        rwa [u_be_eq_nv] at this
      · exact H.Z_be_late ht' hq
    rcases hp with hp | hp
    · have hnot : ¬ (⟪p, u (al θ t)⟫ < ⟪Cpt ε, u (al θ t)⟫ - 1 ∧
          ⟪p, u (be t)⟫ < ⟪Ypr θ ε S, u (be t)⟫ - 1) :=
        fun h => hp.2 ⟨hp.1, t, ht', h⟩
      rcases not_and_or.1 hnot with h | h
      · left
        push Not at h
        rw [u_al_eq_nv] at h
        intro q hq
        rw [inner_sub_left]
        linarith [hTα q hq]
      · right
        push Not at h
        rw [u_be_eq_nv] at h
        intro q hq
        rw [inner_sub_left]
        linarith [hTβ q hq]
    · right
      intro q hq
      have := H.Z_be_late_inner ht' hp
      rw [inner_sub_left]
      linarith [hTβ q hq]

/-! ### Areas -/

omit H in
theorem volume_slice_Zset (y : ℝ) :
    volume {x : ℝ | !₂[x, y] ∈ Zset θ ε S} =
      (Icc ((rOm θ ε S - zetaG θ ε S) * sin ε) (rOm θ ε S * sin ε)).indicator
        (fun y => ENNReal.ofReal (zHi ε y - zLo θ ε S y)) y := by
  by_cases hy : y ∈ Icc ((rOm θ ε S - zetaG θ ε S) * sin ε) (rOm θ ε S * sin ε)
  · rw [indicator_of_mem hy]
    have : {x : ℝ | !₂[x, y] ∈ Zset θ ε S} = Icc (zLo θ ε S y) (zHi ε y) := by
      ext x; simp [Zset, hy.1, hy.2]
    rw [this, Real.volume_Icc]
  · rw [indicator_of_notMem hy]
    have : {x : ℝ | !₂[x, y] ∈ Zset θ ε S} = ∅ := by
      ext x
      simp only [Zset, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h0, h1, -⟩
      exact hy ⟨by simpa using h0, by simpa using h1⟩
    rw [this, measure_empty]

/-- `|Z| = ζ² s sin ε / (2 sin ω)`. -/
theorem volume_Zset :
    volume (Zset θ ε S) = ENNReal.ofReal
      (zetaG θ ε S ^ 2 * sin θ * sin ε / (2 * sin (θ - ε))) := by
  obtain ⟨hθ0, hθ1, hε0, hε1, hθε, -, -⟩ := id H
  have hπ := pi_pos
  have hse := H.hse
  have hsω := H.hsω
  have hk : 0 < sin θ / sin (θ - ε) := div_pos H.hs hsω
  set a := (rOm θ ε S - zetaG θ ε S) * sin ε with ha
  set b := rOm θ ε S * sin ε with hb
  have hab : a ≤ b := by
    rw [ha, hb]; exact mul_le_mul_of_nonneg_right (by linarith [H.hζ]) hse.le
  have hfun : (fun y => zHi ε y - zLo θ ε S y) =
      fun y => (rOm θ ε S - y / sin ε) * (sin θ / sin (θ - ε)) := by
    funext y; rw [zLo]; ring
  have hnn : ∀ y ∈ Icc a b, 0 ≤ zHi ε y - zLo θ ε S y := by
    intro y hy
    rw [show zHi ε y - zLo θ ε S y = (rOm θ ε S - y / sin ε) * (sin θ / sin (θ - ε)) by
      rw [zLo]; ring]
    refine mul_nonneg ?_ hk.le
    rw [sub_nonneg, div_le_iff₀ hse]
    exact hy.2
  rw [OnePhase.volume_eq_lintegral_horiz (isClosed_Zset θ ε S).measurableSet]
  simp_rw [volume_slice_Zset]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    (by apply Continuous.integrableOn_Icc; exact (continuous_zHi ε).sub (continuous_zLo θ ε S))
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hnn)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, hfun]
  congr 1
  have hd : ∀ y ∈ uIcc a b, HasDerivAt
      (fun y => (rOm θ ε S * y - y ^ 2 / (2 * sin ε)) * (sin θ / sin (θ - ε)))
      ((rOm θ ε S - y / sin ε) * (sin θ / sin (θ - ε))) y := by
    intro y _
    have := (((hasDerivAt_id' y).const_mul (rOm θ ε S)).sub
      ((hasDerivAt_pow 2 y).div_const (2 * sin ε))).mul_const (sin θ / sin (θ - ε))
    refine this.congr_deriv ?_
    field_simp
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop), ha, hb]
  field_simp
  ring

/-- `Z` meets `S` only on the slanted floor. -/
theorem aedisjoint : AEDisjoint volume (S \ Uset θ ε S) (Zset θ ε S) := by
  refine measure_mono_null (fun p hp => ?_)
    (volume_line_null (a := sin ε) (b := cos ε) (c := 0) H.hse.ne')
  obtain ⟨μ, v, -, -, hv0, -, hq'⟩ := Zset_param H.hse hp.2
  have h1 := (H.hF.exit hp.1.1).1
  have h2 := hq' ε
  rw [sub_self, sin_zero, mul_zero, zero_sub] at h2
  have := mul_nonneg hv0 H.hse.le
  rw [inner_nv] at h1 h2
  show sin ε * p 0 + cos ε * p 1 = 0
  linarith

end GainHyp

/-- **Lemma 19.7.2** (gain against loss). -/
theorem lem1972 : Lem1972 := by
  intro θ hθ0 hθ1 ε hε0 hε1 hθε S hF hζ
  have H : GainHyp θ ε S := ⟨hθ0, hθ1, hε0, hε1, hθε, hF, hζ⟩
  have hvol : volume (S \ Uset θ ε S ∪ Zset θ ε S) =
      volume (S \ Uset θ ε S) + volume (Zset θ ε S) :=
    measure_union₀ (isClosed_Zset θ ε S).measurableSet.nullMeasurableSet H.aedisjoint
  rw [← H.volume_Zset, ← hvol]
  exact volume_le_muI H.T_mem_classI

end AngledSofa.Obtuse.PatternI.T1974
