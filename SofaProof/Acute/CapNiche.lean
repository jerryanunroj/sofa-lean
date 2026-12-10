import SofaProof.Acute.Monotone
import SofaProof.Acute.CapMirror

/-!
# The niche of a cap (Sections 5.1, 5.3, 5.5)

## Main definitions

* `cornerR θ K = V_R = (h_K(α(0))/s, 0)`, the right end of the lower boundary on the floor
  (Lemma 5.3.2(d)); `cornerL θ ω K = V_L = R V_R(RK)`, the left end.

## Main statements

* `IsCapθ.cornerR_mem`, `IsCapθ.cornerL_mem`: `V_R, V_L ∈ K` (Lemma 5.3.2(d)).
* `IsCapθ.cornerR_not_mem_nicheθ`, `IsCapθ.cornerL_not_mem_nicheθ`: **Lemma 5.5.2**.
* `IsCapθ.floor_le_cornerR`: **Lemma 5.5.1** (the form used: the closed inner α-wall meets the
  floor left of `V_R`).
* `IsCapθ.sub_smul_mem`: **Lemma 5.3.2(a)**, `K` is closed downward inside `Υ`.
* `wedgeS_dir`: **Lemma 5.1.1**, wedge directions strictly decrease both fan coordinates.
* `IsCapθ.wedgeS_subset`: **Lemma 5.5.3**, if `q_K(t) ∈ K` then `Υ ∩ W_K(t) ⊆ K`.
* `interior_fanθ`: `Υ° = {y > 0, p · n_ε > 0}`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-! ## Elementary helpers -/

/-- Coordinates of `x` in the frame `(u_a, v_a)`. -/
theorem inner_u_decomp_at (x : ℝ²) (φ a : ℝ) :
    ⟪x, u φ⟫ = ⟪x, u a⟫ * cos (φ - a) + ⟪x, v a⟫ * sin (φ - a) := by
  simp only [inner_eq, u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, cos_sub, sin_sub]
  have := sin_sq_add_cos_sq a
  linear_combination (-(x 0 * cos φ + x 1 * sin φ)) * this

theorem inner_e2_u (φ : ℝ) : ⟪u (π / 2), u φ⟫ = sin φ := by
  rw [inner_u_u_eq_cos, cos_pi_div_two_sub]

theorem Setup.sin_ε_pos_of_lt (hs : Setup θ ω) (hlt : ω < θ) : 0 < sin (θ - ω) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_le, hs.ω_pos, pi_pos])

theorem Setup.sin_ε_nonneg (hs : Setup θ ω) : 0 ≤ sin (θ - ω) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.ω_le]) (by linarith [hs.θ_le, hs.ω_pos, pi_pos])

theorem Setup.cos_ε_pos (hs : Setup θ ω) : 0 < cos (θ - ω) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.ω_le, pi_pos], by linarith [hs.θ_le, hs.ω_pos]⟩

theorem Setup.sin_al_nonneg_of_mem_Icc (hs : Setup θ ω) {φ : ℝ} (hφ : φ ∈ Icc (al θ 0) (be ω)) :
    0 ≤ sin φ := by
  simp only [al, be, mem_Icc] at hφ
  exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.θ_le]) (by linarith [hs.ω_le, hs.θ_le])

theorem mem_fanθ_iff {p : ℝ²} : p ∈ fanθ θ ω ↔ 0 ≤ p 1 ∧ 0 ≤ ⟪p, u (al θ ω)⟫ := Iff.rfl

theorem capJ_subset_Icc (hs : Setup θ ω) : capJ θ ω ⊆ Icc (al θ 0) (be ω) := by
  rintro φ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp only [al, be, mem_Icc] <;>
    constructor <;> linarith [ht.1, ht.2, hs.ω_le, hs.θ_le]

theorem isCompact_capJ (θ ω : ℝ) : IsCompact (capJ θ ω) :=
  (isCompact_Icc.image (continuous_add_const _)).union
    (isCompact_Icc.image (continuous_add_const _))

/-! ## Basic facts about caps -/

namespace IsCapθ

theorem inner_le (hK : IsCapθ θ ω K) {p : ℝ²} (hp : p ∈ K) (φ : ℝ) :
    ⟪p, u φ⟫ ≤ supportFn K φ := le_supportFn hK.isCompact hp φ

/-- A point of the fan satisfying the support inequalities on `J` lies in `K`. -/
theorem mem_of_fan_of_J (hK : IsCapθ θ ω K) {p : ℝ²} (hp : p ∈ fanθ θ ω)
    (hJ : ∀ φ ∈ capJ θ ω, ⟪p, u φ⟫ ≤ supportFn K φ) : p ∈ K := by
  rw [hK.eq_iInter]
  refine mem_iInter₂.2 fun φ hφ => ?_
  rcases hφ with hφ | hφ
  · exact hJ φ hφ
  · simp only [hpLe, mem_ofPred_eq]
    rcases hφ with rfl | hφ
    · rw [hK.supp_end_pi, inner_u_add_pi]; linarith [hp.2]
    · rw [mem_singleton_iff] at hφ; subst hφ
      rw [hK.supp_floor, inner_u_three_pi_div_two]; linarith [hp.1]

theorem exists_J_of_not_mem (hK : IsCapθ θ ω K) {q : ℝ²} (hq : q ∈ fanθ θ ω) (hqK : q ∉ K) :
    ∃ φ ∈ capJ θ ω, supportFn K φ < ⟪q, u φ⟫ := by
  by_contra h
  push Not at h
  exact hqK (hK.mem_of_fan_of_J hq h)

/-- **Lemma 5.3.2(a).** `K` is closed downward inside `Υ`. -/
theorem sub_smul_mem (hs : Setup θ ω) (hK : IsCapθ θ ω K) {p : ℝ²} (hp : p ∈ K) {l : ℝ}
    (hl : 0 ≤ l) (hF : p - l • u (π / 2) ∈ fanθ θ ω) : p - l • u (π / 2) ∈ K := by
  refine hK.mem_of_fan_of_J hF fun φ hφ => ?_
  rw [inner_sub_left, real_inner_smul_left, inner_e2_u]
  nlinarith [hK.inner_le hp φ, hs.sin_nonneg_of_mem_capJ hφ]

theorem exists_floor_point (hK : IsCapθ θ ω K) : ∃ B ∈ K, B 1 = 0 := by
  obtain ⟨B, hB, hB1⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (3 * π / 2)
  rw [hK.supp_floor, inner_u_three_pi_div_two] at hB1
  exact ⟨B, hB, by linarith⟩

end IsCapθ

/-! ## The right corner `V_R` -/

/-- `V_R = (h_K(α(0))/s, 0)`: the floor point on the supporting line at `α(0)`. -/
def cornerR (θ : ℝ) (K : Set ℝ²) : ℝ² := !₂[supportFn K (al θ 0) / sin θ, 0]

@[simp] theorem cornerR_zero (θ : ℝ) (K : Set ℝ²) :
    cornerR θ K 0 = supportFn K (al θ 0) / sin θ := by simp [cornerR]

@[simp] theorem cornerR_one (θ : ℝ) (K : Set ℝ²) : cornerR θ K 1 = 0 := by simp [cornerR]

theorem inner_cornerR_u_al (θ t : ℝ) (K : Set ℝ²) :
    ⟪cornerR θ K, u (al θ t)⟫ = cornerR θ K 0 * sin (θ - t) := by
  rw [inner_u_al, cornerR_one]; ring

namespace IsCapθ

variable (hs : Setup θ ω) (hK : IsCapθ θ ω K)
include hs hK

/-- **Lemma 5.3.2(d)**: `V_R ∈ K`. -/
theorem cornerR_mem : cornerR θ K ∈ K := by
  have hsθ := hs.sin_pos
  obtain ⟨B, hB, hB1⟩ := hK.exists_floor_point
  obtain ⟨R, hR, hR1⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (al θ 0)
  have hVa : ⟪cornerR θ K, u (al θ 0)⟫ = supportFn K (al θ 0) := by
    rw [inner_cornerR_u_al, cornerR_zero, sub_zero]; field_simp
  refine hK.mem_of_fan_of_J ⟨by simp, ?_⟩ fun φ hφ => ?_
  · -- `V_R` is in the fan: `h(α(0)) sin ε ≥ 0`
    rw [inner_cornerR_u_al, cornerR_zero]
    have hBF := (hK.subset_fanθ hB).2
    rw [inner_u_al, hB1, zero_mul, add_zero] at hBF
    have hBa := hK.inner_le hB (al θ 0)
    rw [inner_u_al, hB1, zero_mul, add_zero, sub_zero] at hBa
    have hε := hs.sin_ε_nonneg
    have : 0 ≤ supportFn K (al θ 0) * sin (θ - ω) := by
      nlinarith [mul_le_mul_of_nonneg_right hBa hε, mul_nonneg hBF hsθ.le]
    rw [div_mul_eq_mul_div]
    exact div_nonneg this hsθ.le
  · -- compare with the contact point `R` at `α(0)`
    refine le_trans ?_ (hK.inner_le hR φ)
    have hRa : ⟪R - cornerR θ K, u (al θ 0)⟫ = 0 := by rw [inner_sub_left, hR1, hVa, sub_self]
    have e := inner_u_decomp_at (R - cornerR θ K) φ (al θ 0)
    rw [hRa, zero_mul, zero_add, inner_sub_left] at e
    have e2 := inner_u_decomp_at (R - cornerR θ K) (π / 2) (al θ 0)
    rw [hRa, zero_mul, zero_add, inner_u_pi_div_two,
      show π / 2 - al θ 0 = θ by simp only [al]; ring] at e2
    simp only [PiLp.sub_apply, cornerR_one, sub_zero] at e2
    have hR0 : 0 ≤ R 1 := (hK.subset_Pθ hR).1.1
    have hlam : 0 ≤ ⟪R - cornerR θ K, v (al θ 0)⟫ := by
      by_contra hneg; push Not at hneg; nlinarith
    have hsφ : 0 ≤ sin (φ - al θ 0) := by
      have := capJ_subset_Icc hs hφ
      simp only [al, be, mem_Icc] at this
      exact sin_nonneg_of_nonneg_of_le_pi (by simp only [al]; linarith [this.1])
        (by simp only [al]; linarith [this.2, hs.ω_le, hs.θ_le])
    nlinarith [mul_nonneg hlam hsφ]

/-- Every point of `K` lies left of `V_R`. -/
theorem coord_le_cornerR {p : ℝ²} (hp : p ∈ K) : p 0 ≤ cornerR θ K 0 := by
  have h := hK.inner_le hp (al θ 0)
  rw [inner_u_al, sub_zero] at h
  rw [cornerR_zero, le_div_iff₀ hs.sin_pos]
  nlinarith [(hK.subset_Pθ hp).1.1, hs.cos_nonneg]

/-- The support at `α(t)` is at most the value at `V_R` of the line through `(·, 1)`. -/
theorem supportFn_al_le {t : ℝ} (ht : t ∈ Icc 0 ω) :
    supportFn K (al θ t) ≤ cornerR θ K 0 * sin (θ - t) + cos (θ - t) := by
  obtain ⟨c, hc, hc1⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (al θ t)
  rw [← hc1, inner_u_al]
  have h0 := hK.coord_le_cornerR hs hc
  have h1 := (hK.subset_Pθ hc).1.2
  have hsγ : 0 ≤ sin (θ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2, hs.ω_le])
      (by linarith [ht.1, hs.θ_le, pi_pos])
  have hcγ : 0 ≤ cos (θ - t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.2, hs.ω_le, pi_pos], by linarith [ht.1, hs.θ_le]⟩
  nlinarith [mul_le_mul_of_nonneg_right h0 hsγ, mul_le_mul_of_nonneg_right h1 hcγ]

/-- **Lemma 5.5.1** (the form used below): a floor point under the inner α-wall at `t < θ`
lies left of `V_R`. -/
theorem floor_le_cornerR {t : ℝ} (ht : t ∈ Icc 0 ω) (htθ : t < θ) {x : ℝ²} (hx1 : x 1 = 0)
    (hx : ⟪x, u (al θ t)⟫ ≤ supportFn K (al θ t) - 1) : x 0 ≤ cornerR θ K 0 := by
  have h := hK.supportFn_al_le hs ht
  rw [inner_u_al, hx1, zero_mul, add_zero] at hx
  have hsγ : 0 < sin (θ - t) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1, hs.θ_le, pi_pos])
  have hc1 := cos_le_one (θ - t)
  have : x 0 * sin (θ - t) ≤ cornerR θ K 0 * sin (θ - t) := by linarith
  exact le_of_mul_le_mul_right this hsγ

/-- A point above the floor on or below the inner α-wall at `t < θ` lies strictly left of
`V_R`. -/
theorem lt_cornerR {t : ℝ} (ht : t ∈ Icc 0 ω) (htθ : t < θ) {x : ℝ²} (hx1 : 0 < x 1)
    (hx : ⟪x, u (al θ t)⟫ ≤ supportFn K (al θ t) - 1) : x 0 < cornerR θ K 0 := by
  have h := hK.supportFn_al_le hs ht
  rw [inner_u_al] at hx
  have hsγ : 0 < sin (θ - t) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1, hs.θ_le, pi_pos])
  have hc1 := cos_le_one (θ - t)
  have hcγ : 0 ≤ cos (θ - t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.2, hs.ω_le, pi_pos], by linarith [ht.1, hs.θ_le]⟩
  have key : x 1 * cos (θ - t) + 1 - cos (θ - t) > 0 := by
    rcases hcγ.lt_or_eq with hc | hc
    · nlinarith [mul_pos hx1 hc]
    · rw [← hc]; norm_num
  have : x 0 * sin (θ - t) < cornerR θ K 0 * sin (θ - t) := by linarith
  exact lt_of_mul_lt_mul_right this hsγ.le

/-- **Lemma 5.5.2**: `V_R ∉ N(K)`. -/
theorem cornerR_not_mem_nicheθ : cornerR θ K ∉ nicheθ θ ω K := by
  rintro ⟨-, hN⟩
  obtain ⟨t, ht, hw⟩ := mem_iUnion₂.1 hN
  have h := hK.supportFn_al_le hs (Ioo_subset_Icc_self ht)
  have hw1 := hw.1
  simp only [hpLt, mem_ofPred_eq, inner_cornerR_u_al] at hw1
  have := cos_le_one (θ - t)
  linarith

end IsCapθ

/-! ## The left corner `V_L` -/

/-- `V_L = R V_R(RK)`. -/
def cornerL (θ ω : ℝ) (K : Set ℝ²) : ℝ² := mirrorθ θ ω (cornerR θ (mirrorθ θ ω '' K))

theorem mirrorθ_image_image (θ ω : ℝ) (S : Set ℝ²) :
    mirrorθ θ ω '' (mirrorθ θ ω '' S) = S := mirror_image_mirror_image _ S

namespace IsCapθ

variable (hs : Setup θ ω) (hK : IsCapθ θ ω K)
include hs hK

theorem cornerL_mem : cornerL θ ω K ∈ K := by
  have := hK.image_mirrorθ.cornerR_mem hs
  rwa [mem_mirrorθ_image] at this

/-- **Lemma 5.5.2**: `V_L ∉ N(K)`. -/
theorem cornerL_not_mem_nicheθ : cornerL θ ω K ∉ nicheθ θ ω K := by
  intro h
  apply hK.image_mirrorθ.cornerR_not_mem_nicheθ hs
  rw [nicheθ_mirrorθ, mem_mirrorθ_image]
  exact h

/-- A point above `ℓ_ε` on or below the inner β-wall at `t > 0` lies strictly right of `V_L`. -/
theorem cornerL_lt {t : ℝ} (ht : t ∈ Icc 0 ω) (ht0 : 0 < t) {x : ℝ²}
    (hx1 : 0 < ⟪x, u (al θ ω)⟫) (hx : ⟪x, u (be t)⟫ ≤ supportFn K (be t) - 1) :
    cornerL θ ω K 0 < x 0 := by
  have ht' : ω - t ∈ Icc 0 ω := ⟨by linarith [ht.2], by linarith⟩
  have hR1 : 0 < (mirrorθ θ ω x) 1 := by
    rw [← inner_u_pi_div_two, inner_mirrorθ_u', show al θ ω + π / 2 - π / 2 = al θ ω by ring]
    exact hx1
  have hlt := hK.image_mirrorθ.lt_cornerR hs ht' (by linarith [hs.ω_le]) hR1 (by
      rw [inner_mirrorθ_u', supportFn_mirrorθ,
        show al θ ω + π / 2 - al θ (ω - t) = be t by simp only [al, be]; ring]
      exact hx)
  have hw0 : (mirrorθ θ ω x - cornerR θ (mirrorθ θ ω '' K)) 0 < 0 := by
    simp only [PiLp.sub_apply]; linarith
  have hw1 : 0 < (mirrorθ θ ω x - cornerR θ (mirrorθ θ ω '' K)) 1 := by
    simp only [PiLp.sub_apply, cornerR_one]; linarith
  have a1 : x 0 = ⟪mirrorθ θ ω x, u (al θ ω + π / 2)⟫ := by
    conv_lhs => rw [← inner_u_zero, ← mirrorθ_mirrorθ θ ω x]
    rw [inner_mirrorθ_u', sub_zero]
  have a2 : cornerL θ ω K 0 = ⟪cornerR θ (mirrorθ θ ω '' K), u (al θ ω + π / 2)⟫ := by
    rw [cornerL, ← inner_u_zero, inner_mirrorθ_u', sub_zero]
  have e : x 0 - cornerL θ ω K 0 =
      -((mirrorθ θ ω x - cornerR θ (mirrorθ θ ω '' K)) 0) * cos (θ - ω) +
        (mirrorθ θ ω x - cornerR θ (mirrorθ θ ω '' K)) 1 * sin (θ - ω) := by
    rw [a1, a2, ← inner_sub_left, mirror_const, inner_eq, u_coord_zero, u_coord_one, cos_pi_sub,
      sin_pi_sub]
    ring
  have hc := hs.cos_ε_pos
  have hsε := hs.sin_ε_nonneg
  nlinarith [mul_pos (neg_pos.2 hw0) hc, mul_nonneg hw1.le hsε]

end IsCapθ

theorem cornerL_zero (θ ω : ℝ) (K : Set ℝ²) :
    cornerL θ ω K 0 = -(supportFn K (be ω) * cos (θ - ω)) / sin θ := by
  rw [cornerL, ← inner_u_zero, inner_mirrorθ_u', sub_zero, cornerR, supportFn_mirrorθ,
    show al θ ω + π / 2 - al θ 0 = be ω by simp only [al, be]; ring, mirror_const, inner_eq,
    u_coord_zero, u_coord_one, cos_pi_sub]
  simp
  ring

theorem inner_cornerL_u_al (θ ω : ℝ) (K : Set ℝ²) : ⟪cornerL θ ω K, u (al θ ω)⟫ = 0 := by
  rw [cornerL, inner_mirrorθ_u', show al θ ω + π / 2 - al θ ω = π / 2 by ring,
    inner_u_pi_div_two, cornerR_one]

/-- Every point of `K` lies right of `V_L`. -/
theorem IsCapθ.cornerL_le_coord (hs : Setup θ ω) (hK : IsCapθ θ ω K) {p : ℝ²} (hp : p ∈ K) :
    cornerL θ ω K 0 ≤ p 0 := by
  rw [cornerL_zero, div_le_iff₀ hs.sin_pos]
  have h1 := hK.inner_le hp (be ω)
  rw [inner_u_be] at h1
  have h2 := (hK.subset_fanθ hp).2
  rw [inner_u_al] at h2
  have e : sin θ = sin (θ - ω) * cos ω + cos (θ - ω) * sin ω := by
    rw [← sin_add, sub_add_cancel]
  have hc := hs.cos_ε_pos
  have hcω : 0 ≤ cos ω :=
    cos_nonneg_of_mem_Icc ⟨by linarith [hs.ω_pos, pi_pos], hs.ω_le_pi_div_two⟩
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right h1 hc.le, mul_nonneg h2 hcω]

/-! ## Floor points and Lemma 5.5.3 -/

/-- A point of a horizontal segment. -/
theorem mem_segment_of_floor {A B x : ℝ²} (hA : A 1 = 0) (hB : B 1 = 0) (hx : x 1 = 0)
    (h1 : A 0 ≤ x 0) (h2 : x 0 ≤ B 0) : x ∈ segment ℝ A B := by
  rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
  · have : x = A := ext_two (by linarith) (by rw [hx, hA])
    rw [this]; exact left_mem_segment ℝ A B
  · set l := (x 0 - A 0) / (B 0 - A 0)
    have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
    have hl1 : l ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    refine ⟨1 - l, l, by linarith, hl0, by ring, ext_two ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, l]
      field_simp; ring
    · simp [hA, hB, hx]

namespace IsCapθ

variable (hs : Setup θ ω) (hK : IsCapθ θ ω K)
include hs hK

/-- Floor points of the fan under both closed inner walls at `t ∈ (0, ω)` lie in `K`
(the exit points of the proof of Lemma 5.5.3). -/
theorem mem_of_floor {t : ℝ} (ht : t ∈ Ioo 0 ω) {x : ℝ²} (hx1 : x 1 = 0)
    (hxF : x ∈ fanθ θ ω) (hα : ⟪x, u (al θ t)⟫ ≤ supportFn K (al θ t) - 1)
    (hβ : ⟪x, u (be t)⟫ ≤ supportFn K (be t) - 1) : x ∈ K := by
  have htI := Ioo_subset_Icc_self ht
  have hR := hK.floor_le_cornerR hs htI (by linarith [ht.2, hs.ω_le]) hx1 hα
  have hconv := hK.convex
  rcases hs.ω_le.lt_or_eq with hlt | heq
  · -- partial turn: `x ∈ [O, V_R]`
    have hx0 : 0 ≤ x 0 := by
      have := hxF.2
      rw [inner_u_al, hx1, zero_mul, add_zero] at this
      exact nonneg_of_mul_nonneg_left this (hs.sin_ε_pos_of_lt hlt)
    exact hconv.segment_subset (hK.zero_mem hs hlt) (hK.cornerR_mem hs)
      (mem_segment_of_floor (by simp) (cornerR_one θ K) hx1 (by simpa using hx0) hR)
  · -- full turn: `x ∈ [V_L, V_R]`
    subst heq
    have hRx1 : (mirrorθ ω ω x) 1 = 0 := by
      rw [← inner_u_pi_div_two, inner_mirrorθ_u', show al ω ω + π / 2 - π / 2 = al ω ω by ring,
        al_self, inner_u_pi_div_two, hx1]
    have hRx := hK.image_mirrorθ.floor_le_cornerR hs (t := ω - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith [ht.1]) hRx1 (by
        rw [inner_mirrorθ_u', supportFn_mirrorθ,
          show al ω ω + π / 2 - al ω (ω - t) = be t by simp only [al, be]; ring]
        exact hβ)
    have hc : al ω ω + π / 2 = π := by rw [al_self]; ring
    have e1 : (mirrorθ ω ω x) 0 = -x 0 := by
      rw [← inner_u_zero, inner_mirrorθ_u', sub_zero, hc, inner_eq, u_coord_zero, u_coord_one,
        cos_pi, sin_pi, hx1]; ring
    have e2 : cornerL ω ω K 0 = -cornerR ω (mirrorθ ω ω '' K) 0 := by
      rw [cornerL, ← inner_u_zero, inner_mirrorθ_u', sub_zero, hc, inner_eq, u_coord_zero,
        u_coord_one, cos_pi, sin_pi, cornerR_one]; ring
    have e3 : cornerL ω ω K 1 = 0 := by
      rw [cornerL, ← inner_u_pi_div_two, inner_mirrorθ_u',
        show al ω ω + π / 2 - π / 2 = al ω ω by ring, al_self, inner_u_pi_div_two, cornerR_one]
    exact hconv.segment_subset (hK.cornerL_mem hs) (hK.cornerR_mem hs)
      (mem_segment_of_floor e3 (cornerR_one ω K) hx1 (by linarith) hR)

end IsCapθ

/-- **Lemma 5.1.1**: the generators `−v_α(t)`, `v_β(t)` of the wedges, `t ∈ (0, ω)`, strictly
decrease both fan coordinates. -/
theorem Setup.wedge_gen_dir (hs : Setup θ ω) {t : ℝ} (ht : t ∈ Ioo 0 ω) :
    ⟪-v (al θ t), u (π / 2)⟫ < 0 ∧ ⟪v (be t), u (π / 2)⟫ < 0 ∧
      ⟪-v (al θ t), u (al θ ω)⟫ < 0 ∧ ⟪v (be t), u (al θ ω)⟫ < 0 := by
  simp only [inner_neg_left, inner_v_u_eq_sin, al, be]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [neg_neg_iff_pos, show π / 2 - (t + (π / 2 - θ)) = θ - t by ring]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2, hs.ω_le])
      (by linarith [ht.1, hs.θ_le, pi_pos])
  · rw [show π / 2 - (t + π / 2) = -t by ring, sin_neg, neg_neg_iff_pos]
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, hs.ω_le, hs.θ_le, pi_pos])
  · rw [neg_neg_iff_pos, show ω + (π / 2 - θ) - (t + (π / 2 - θ)) = ω - t by ring]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2])
      (by linarith [ht.1, hs.ω_le, hs.θ_le, pi_pos])
  · rw [show ω + (π / 2 - θ) - (t + π / 2) = -(θ - ω + t) by ring, sin_neg, neg_neg_iff_pos]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, hs.ω_le])
      (by linarith [ht.2, hs.θ_le, pi_pos])

/-- **Lemma 5.1.1**: from the apex, a point of an interior wedge has strictly smaller fan
coordinates. -/
theorem Setup.wedgeS_dir (hs : Setup θ ω) (S : Set ℝ²) {t : ℝ} (ht : t ∈ Ioo 0 ω) {p : ℝ²}
    (hp : p ∈ wedgeS θ S t) :
    ⟪p - innerC θ S t, u (π / 2)⟫ < 0 ∧ ⟪p - innerC θ S t, u (al θ ω)⟫ < 0 := by
  obtain ⟨l, m, hl, hm, rfl⟩ := (mem_wedgeS_iff_cone hs.sin_pos hs.one_add_cos_pos.ne').1 hp
  obtain ⟨h1, h2, h3, h4⟩ := hs.wedge_gen_dir ht
  have e : innerC θ S t + l • -v (al θ t) + m • v (be t) - innerC θ S t =
      l • -v (al θ t) + m • v (be t) := by abel
  rw [e]
  simp only [inner_add_left, real_inner_smul_left]
  constructor <;> nlinarith [mul_neg_of_pos_of_neg hl h1, mul_neg_of_pos_of_neg hm h2,
    mul_neg_of_pos_of_neg hl h3, mul_neg_of_pos_of_neg hm h4]

/-- The points directly below the inner corner are in the wedge. -/
theorem Setup.innerC_sub_mem_wedgeS (hs : Setup θ ω) (S : Set ℝ²) {t : ℝ} (ht : t ∈ Ioo 0 ω)
    {l : ℝ} (hl : 0 < l) : innerC θ S t - l • u (π / 2) ∈ wedgeS θ S t := by
  have hθ := hs.sin_pos.ne'
  have hc := hs.one_add_cos_pos.ne'
  have hca : 0 < cos (θ - t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.2, hs.ω_le, pi_pos], by linarith [ht.1, hs.θ_le]⟩
  have hcb : 0 < cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, hs.ω_le, hs.θ_le]⟩
  simp only [wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq, inner_sub_left, real_inner_smul_left,
    inner_innerC_u_al hθ hc, inner_innerC_u_be hθ hc, inner_e2_u]
  have e1 : sin (al θ t) = cos (θ - t) := by rw [al, ← cos_pi_div_two_sub]; congr 1; ring
  have e2 : sin (be t) = cos t := by rw [be, sin_add_pi_div_two]
  rw [e1, e2]
  constructor <;> nlinarith

/-- `Υ° = {y > 0} ∩ {p · n_ε > 0}`. -/
theorem interior_fanθ (θ ω : ℝ) :
    interior (fanθ θ ω) = {p | 0 < p 1 ∧ 0 < ⟪p, u (al θ ω)⟫} := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
    have hmem : ∀ w : ℝ², ‖w‖ = 1 → p - (δ / 2) • w ∈ fanθ θ ω := fun w hw =>
      interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hw,
          mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith))
    have h1 := (hmem (u (π / 2)) (norm_u _)).1
    have h2 := (hmem (u (al θ ω)) (norm_u _)).2
    rw [← inner_u_pi_div_two, inner_sub_left, real_inner_smul_left, inner_u_u,
      inner_u_pi_div_two] at h1
    rw [inner_sub_left, real_inner_smul_left, inner_u_u] at h2
    exact ⟨by linarith, by linarith⟩
  · apply interior_maximal
    · exact fun p hp => ⟨hp.1.le, hp.2.le⟩
    · have : {p : ℝ² | 0 < p 1 ∧ 0 < ⟪p, u (al θ ω)⟫} =
          {p | 0 < ⟪p, u (π / 2)⟫} ∩ {p | 0 < ⟪p, u (al θ ω)⟫} := by
        ext p; simp [inner_u_pi_div_two]
      rw [this]
      exact (isOpen_lt continuous_const (continuous_inner_u _)).inter
        (isOpen_lt continuous_const (continuous_inner_u _))

namespace IsCapθ

variable (hs : Setup θ ω) (hK : IsCapθ θ ω K)
include hs hK

/-- **Lemma 5.5.3** (niche inside the cap). If `t ∈ (0, ω)` and `q_K(t) ∈ K`, then
`Υ ∩ W_K(t) ⊆ K`. -/
theorem wedgeS_subset {t : ℝ} (ht : t ∈ Ioo 0 ω) (hq : innerC θ K t ∈ K) :
    fanθ θ ω ∩ wedgeS θ K t ⊆ K := by
  rintro p ⟨hpF, hpW⟩
  set q := innerC θ K t
  set d := p - q
  obtain ⟨hd1, hd2⟩ := hs.wedgeS_dir K ht hpW
  have hqF := hK.subset_fanθ hq
  set f1 : ℝ² → ℝ := fun z => ⟪z, u (π / 2)⟫
  set f2 : ℝ² → ℝ := fun z => ⟪z, u (al θ ω)⟫
  have hq1 : 0 ≤ f1 q := by simp only [f1, inner_u_pi_div_two]; exact hqF.1
  have hq2 : 0 ≤ f2 q := hqF.2
  have hp1 : 0 ≤ f1 q + f1 d := by
    have : f1 q + f1 d = p 1 := by simp only [f1, d, inner_u_pi_div_two, PiLp.sub_apply]; ring
    rw [this]; exact hpF.1
  have hp2 : 0 ≤ f2 q + f2 d := by
    have : f2 q + f2 d = ⟪p, u (al θ ω)⟫ := by simp only [f2, d, inner_sub_left]; ring
    rw [this]; exact hpF.2
  set s1 := f1 q / -f1 d
  set s2 := f2 q / -f2 d
  have hs1 : 1 ≤ s1 := by rw [le_div_iff₀ (by simpa [f1] using hd1)]; linarith
  have hs2 : 1 ≤ s2 := by rw [le_div_iff₀ (by simpa [f2] using hd2)]; linarith
  set s := min s1 s2
  have hs0 : 1 ≤ s := le_min hs1 hs2
  set e := q + s • d
  have he1 : f1 e = f1 q + s * f1 d := by simp [f1, e, inner_add_left, real_inner_smul_left]
  have he2 : f2 e = f2 q + s * f2 d := by simp [f2, e, inner_add_left, real_inner_smul_left]
  have hd1' : f1 d < 0 := by simpa [f1] using hd1
  have hd2' : f2 d < 0 := by simpa [f2] using hd2
  have hf1s1 : f1 q + s1 * f1 d = 0 := by
    simp only [s1, div_neg, neg_mul, div_mul_cancel₀ _ hd1'.ne]; ring
  have hf2s2 : f2 q + s2 * f2 d = 0 := by
    simp only [s2, div_neg, neg_mul, div_mul_cancel₀ _ hd2'.ne]; ring
  have heF : e ∈ fanθ θ ω := by
    refine ⟨?_, ?_⟩
    · rw [← inner_u_pi_div_two]
      change 0 ≤ f1 e
      rw [he1]; nlinarith [min_le_left s1 s2]
    · change 0 ≤ f2 e
      rw [he2]; nlinarith [min_le_right s1 s2]
  -- `e` lies in the wedge
  have heW : e ∈ wedgeS θ K t := by
    obtain ⟨l, m, hl, hm, hpe⟩ :=
      (mem_wedgeS_iff_cone hs.sin_pos hs.one_add_cos_pos.ne').1 hpW
    refine (mem_wedgeS_iff_cone hs.sin_pos hs.one_add_cos_pos.ne').2
      ⟨s * l, s * m, by positivity, by positivity, ?_⟩
    have : d = l • -v (al θ t) + m • v (be t) := by
      simp only [d, hpe]; abel
    simp only [e, this, smul_add, smul_smul, add_assoc]
    rfl
  -- `p ∈ [q, e]`
  have hpseg : p ∈ segment ℝ q e := by
    refine ⟨1 - 1 / s, 1 / s, ?_, by positivity, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one (by linarith)]; exact hs0
    · simp only [e, d, smul_add, smul_smul]
      rw [show 1 / s * s = 1 by field_simp, one_smul]
      module
  refine hK.convex.segment_subset hq ?_ hpseg
  obtain ⟨heα, heβ⟩ := heW
  simp only [hpLt, mem_ofPred_eq] at heα heβ
  rcases min_choice s1 s2 with hmin | hmin
  · -- the exit point is on the floor
    have he0 : e 1 = 0 := by
      rw [← inner_u_pi_div_two]; change f1 e = 0; rw [he1, show s = s1 from hmin, hf1s1]
    exact hK.mem_of_floor hs ht he0 heF heα.le heβ.le
  · -- the exit point is on `ℓ_ε`: reflect
    have he0 : f2 e = 0 := by rw [he2, show s = s2 from hmin, hf2s2]
    have ht' : ω - t ∈ Ioo 0 ω := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hRe := hK.image_mirrorθ.mem_of_floor hs ht' (x := mirrorθ θ ω e)
      (by rw [← inner_u_pi_div_two, inner_mirrorθ_u',
        show al θ ω + π / 2 - π / 2 = al θ ω by ring]; exact he0)
      (mirrorθ_mem_fanθ_iff.2 heF)
      (by rw [inner_mirrorθ_u', supportFn_mirrorθ,
        show al θ ω + π / 2 - al θ (ω - t) = be t by simp only [al, be]; ring]; exact heβ.le)
      (by rw [inner_mirrorθ_u', supportFn_mirrorθ,
        show al θ ω + π / 2 - be (ω - t) = al θ t by simp only [al, be]; ring]; exact heα.le)
    rwa [mem_mirrorθ_image, mirrorθ_mirrorθ] at hRe

end IsCapθ

end AngledSofa.Acute
