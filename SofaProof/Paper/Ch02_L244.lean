import SofaProof.Paper.Ch02_C245

/-!
# Lemma 2.4.4 (Shape of the wedge), as printed

**Lemma 2.4.4 (Shape of the wedge).** `Q⁺_S(t) = y_S(t) + {λ(−v_α) + µ v_β : λ, µ ≥ 0}` and
`W_S(t) = q_S(t) + {λ(−v_α) + µ v_β : λ, µ > 0}`. The rays issuing from `y_S(t)` in the outer
sector have angles in `[π + t, 2π + t − θ]`. For the open wedge at `q_S(t)` the endpoints are
excluded.

Both sets are closed in the downward direction if and only if `cos t` and `cos(θ − t)` are
nonnegative. The open downward ray from `q_S(t)` lies in `W_S(t)` if and only if both cosines
are positive. On `[0, θ]` the weak inequalities hold throughout for `θ ≤ π/2`, and only on
`[θ − π/2, π/2]` for `θ > π/2`.

## Conventions

* The hallway angle is `0 < θ < π` (Section 2.1). The set `S` is arbitrary: every statement
  only involves the support values `a(t) = h_S(α(t))`, `b(t) = h_S(β(t))`.
* A ray from `p` with angle `φ` is `{p + r u_φ : r ≥ 0}`; it lies in the outer sector when it is
  contained in `Q⁺_S(t)`. The open ray at `q_S(t)` is `{q_S(t) + r u_φ : r > 0}`. Angles are
  taken mod `2π`: "`φ` in `[π + t, 2π + t − θ]`" is `∃ k : ℤ, φ + 2πk ∈ [π + t, 2π + t − θ]`.
* "Closed in the downward direction" is `IsClosedDir X (0, −1)` (Section 2.2,
  `Paper/Ch02_C245.lean`).

## Main statements

* The cone descriptions: `Acute.mem_QplusSθ_iff_cone`, `Acute.mem_wedgeS_iff_cone`
  (`Acute/Hallway.lean`), and the decomposition of `(0, −1)`, `Acute.neg_e1_eq`.
* `lem244_ray_Qplus`, `lem244_ray_wedge`: the angles of the rays.
* `lem244_down_Qplus`, `lem244_down_wedge`: closed downward iff `cos t, cos(θ − t) ≥ 0`.
* `lem244_down_ray`: the open downward ray from `q_S(t)` lies in `W_S(t)` iff both cosines
  are positive.
* `lem244_cos_nonneg_of_le`, `lem244_cos_nonneg_iff_of_gt`: the ranges of `t`.
* `lem244_full`: all of the above together.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-! ## Signs of the sine on `[π, 3π)` -/

theorem lem244_sin_nonpos_iff {x : ℝ} (h1 : π ≤ x) (h2 : x < 3 * π) :
    sin x ≤ 0 ↔ x ≤ 2 * π := by
  have hpi := pi_pos
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have : 0 < sin (x - 2 * π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_sub_two_pi] at this
    linarith
  · intro h
    exact cor245_sin_nonpos_of_mem_Icc_pi h1 h

theorem lem244_sin_neg_iff {x : ℝ} (h1 : π ≤ x) (h2 : x < 3 * π) :
    sin x < 0 ↔ π < x ∧ x < 2 * π := by
  have hpi := pi_pos
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hle
      have : x = π := le_antisymm (not_lt.1 hle) h1
      rw [this, sin_pi] at h
      exact lt_irrefl _ h
    · by_contra hle
      push Not at hle
      have := (lem244_sin_nonpos_iff h1 h2)
      rcases hle.lt_or_eq with hlt | heq
      · have : 0 < sin (x - 2 * π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [sin_sub_two_pi] at this
        linarith
      · rw [← heq, sin_two_pi] at h
        exact lt_irrefl _ h
  · rintro ⟨ha, hb⟩
    have : sin (x - 2 * π) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    rwa [sin_sub_two_pi] at this

/-- The single-time arc: for `0 < θ < π`, `sin(φ − t) ≤ 0` and `sin(φ + θ − t) ≤ 0` iff `φ`
lies on the arc `[π + t, 2π + t − θ]` mod `2π`; with strict inequalities, on the open arc. -/
theorem lem244_arc_iff (h₀ : 0 < θ) (h₁ : θ < π) (φ t : ℝ) :
    ((sin (φ + θ - t) ≤ 0 ∧ sin (φ - t) ≤ 0) ↔
      ∃ k : ℤ, φ + k * (2 * π) ∈ Icc (π + t) (2 * π + t - θ)) ∧
    ((sin (φ + θ - t) < 0 ∧ sin (φ - t) < 0) ↔
      ∃ k : ℤ, φ + k * (2 * π) ∈ Ioo (π + t) (2 * π + t - θ)) := by
  have hpi := pi_pos
  set ψ := toIcoMod two_pi_pos π (φ - t) with hψ
  have hψmem : ψ ∈ Ico π (π + 2 * π) := toIcoMod_mem_Ico two_pi_pos π (φ - t)
  have hψ1 := hψmem.1
  have hψ2 := hψmem.2
  have hψeq : φ - t - toIcoDiv two_pi_pos π (φ - t) • (2 * π) = ψ :=
    self_sub_toIcoDiv_zsmul _ _ _
  rw [zsmul_eq_mul] at hψeq
  set k := toIcoDiv two_pi_pos π (φ - t)
  have hsin : ∀ x : ℝ, sin (φ - t + x) = sin (ψ + x) := by
    intro x
    rw [← hψeq, show φ - t - k * (2 * π) + x = φ - t + x + (-k : ℤ) * (2 * π) by push_cast; ring,
      sin_add_int_mul_two_pi]
  have e1 : sin (φ + θ - t) = sin (ψ + θ) := by rw [← hsin θ]; ring_nf
  have e2 : sin (φ - t) = sin ψ := by rw [← add_zero (φ - t), hsin 0, add_zero]
  have hk : φ + ((-k : ℤ) : ℝ) * (2 * π) = ψ + t := by rw [← hψeq]; push_cast; ring
  -- the converse direction, from any representative
  have hrep : ∀ j : ℤ, sin (φ + θ - t) = sin (φ + j * (2 * π) - t + θ) ∧
      sin (φ - t) = sin (φ + j * (2 * π) - t) := by
    intro j
    constructor
    · rw [show φ + j * (2 * π) - t + θ = φ + θ - t + j * (2 * π) by ring,
        sin_add_int_mul_two_pi]
    · rw [show φ + j * (2 * π) - t = φ - t + j * (2 * π) by ring, sin_add_int_mul_two_pi]
  refine ⟨⟨fun ⟨ha, hb⟩ => ?_, fun ⟨j, hj1, hj2⟩ => ?_⟩, ⟨fun ⟨ha, hb⟩ => ?_,
    fun ⟨j, hj1, hj2⟩ => ?_⟩⟩
  · rw [e2] at hb
    rw [e1] at ha
    have h2 := (lem244_sin_nonpos_iff hψmem.1 (by linarith [hψmem.2])).1 hb
    by_cases hψθ : ψ + θ < 3 * π
    · have h3 := (lem244_sin_nonpos_iff (by linarith [hψmem.1]) hψθ).1 ha
      exact ⟨-k, by rw [hk]; constructor <;> linarith⟩
    · exfalso; linarith
  · obtain ⟨r1, r2⟩ := hrep j
    rw [r1, r2]
    exact ⟨cor245_sin_nonpos_of_mem_Icc_pi (by linarith) (by linarith),
      cor245_sin_nonpos_of_mem_Icc_pi (by linarith) (by linarith)⟩
  · rw [e2] at hb
    rw [e1] at ha
    have h2 := (lem244_sin_neg_iff hψmem.1 (by linarith [hψmem.2])).1 hb
    have h3 := (lem244_sin_neg_iff (by linarith [hψmem.1]) (by linarith)).1 ha
    exact ⟨-k, by rw [hk]; constructor <;> linarith⟩
  · obtain ⟨r1, r2⟩ := hrep j
    rw [r1, r2]
    exact ⟨(lem244_sin_neg_iff (by linarith) (by linarith)).2 ⟨by linarith, by linarith⟩,
      (lem244_sin_neg_iff (by linarith) (by linarith)).2 ⟨by linarith, by linarith⟩⟩

theorem lem244_sin_ne (h₀ : 0 < θ) (h₁ : θ < π) : sin θ ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi h₀ h₁).ne'

theorem lem244_one_add_cos_ne (h₀ : 0 < θ) (h₁ : θ < π) : 1 + cos θ ≠ 0 := by
  have := cos_lt_cos_of_nonneg_of_le_pi h₀.le le_rfl h₁
  rw [cos_pi] at this
  linarith

/-! ## The rays -/

/-- **Lemma 2.4.4**: the rays issuing from `y_S(t)` in the outer sector `Q⁺_S(t)` are those with
angle in `[π + t, 2π + t − θ]` (mod `2π`). -/
theorem lem244_ray_Qplus (h₀ : 0 < θ) (h₁ : θ < π) (S : Set ℝ²) (t φ : ℝ) :
    (∀ r : ℝ, 0 ≤ r → outerC θ S t + r • u φ ∈ QplusSθ θ S t) ↔
      ∃ k : ℤ, φ + k * (2 * π) ∈ Icc (π + t) (2 * π + t - θ) := by
  have hθ := lem244_sin_ne h₀ h₁
  rw [← (lem244_arc_iff h₀ h₁ φ t).1, ← cor245_inner_u_u_al, ← cor245_inner_u_u_be]
  simp only [QplusSθ, hpLe, mem_inter_iff, mem_ofPred_eq, inner_add_left, real_inner_smul_left,
    inner_outerC_u_al hθ, inner_outerC_u_be hθ]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h 1 zero_le_one
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ r hr
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Lemma 2.4.4**: the open rays issuing from `q_S(t)` in the open wedge `W_S(t)` are those
with angle in the open arc `(π + t, 2π + t − θ)` (mod `2π`): the endpoints are excluded. -/
theorem lem244_ray_wedge (h₀ : 0 < θ) (h₁ : θ < π) (S : Set ℝ²) (t φ : ℝ) :
    (∀ r : ℝ, 0 < r → innerC θ S t + r • u φ ∈ wedgeS θ S t) ↔
      ∃ k : ℤ, φ + k * (2 * π) ∈ Ioo (π + t) (2 * π + t - θ) := by
  have hθ := lem244_sin_ne h₀ h₁
  have hc := lem244_one_add_cos_ne h₀ h₁
  rw [← (lem244_arc_iff h₀ h₁ φ t).2, ← cor245_inner_u_u_al, ← cor245_inner_u_u_be]
  simp only [wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq, inner_add_left, real_inner_smul_left,
    inner_innerC_u_al hθ hc, inner_innerC_u_be hθ hc]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h 1 zero_lt_one
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ r hr
    exact ⟨by nlinarith, by nlinarith⟩

/-! ## The downward direction -/

theorem lem244_inner_down_al (t : ℝ) :
    ⟪(!₂[0, -1] : ℝ²), u (al θ t)⟫ = -cos (θ - t) := by
  rw [inner_eq]; simp

theorem lem244_inner_down_be (t : ℝ) : ⟪(!₂[0, -1] : ℝ²), u (be t)⟫ = -cos t := by
  rw [inner_eq]; simp

/-- **Lemma 2.4.4**: `Q⁺_S(t)` is closed in the downward direction iff `cos t ≥ 0` and
`cos(θ − t) ≥ 0`. -/
theorem lem244_down_Qplus (h₀ : 0 < θ) (h₁ : θ < π) (S : Set ℝ²) (t : ℝ) :
    IsClosedDir (QplusSθ θ S t) !₂[0, -1] ↔ 0 ≤ cos t ∧ 0 ≤ cos (θ - t) := by
  rw [cor245_QplusSθ_eq_bool, cor245_closedDir_inter_iff (lem244_sin_ne h₀ h₁),
    lem244_inner_down_al, lem244_inner_down_be, neg_nonpos, neg_nonpos]
  exact and_comm

/-- **Lemma 2.4.4**: `W_S(t)` is closed in the downward direction iff `cos t ≥ 0` and
`cos(θ − t) ≥ 0`. -/
theorem lem244_down_wedge (h₀ : 0 < θ) (h₁ : θ < π) (S : Set ℝ²) (t : ℝ) :
    IsClosedDir (wedgeS θ S t) !₂[0, -1] ↔ 0 ≤ cos t ∧ 0 ≤ cos (θ - t) := by
  rw [cor245_wedgeS_eq_bool, cor245_closedDir_inter_iff (lem244_sin_ne h₀ h₁),
    lem244_inner_down_al, lem244_inner_down_be, neg_nonpos, neg_nonpos]
  exact and_comm

/-- **Lemma 2.4.4**: the open downward ray from `q_S(t)` lies in `W_S(t)` iff `cos t > 0` and
`cos(θ − t) > 0`. -/
theorem lem244_down_ray (h₀ : 0 < θ) (h₁ : θ < π) (S : Set ℝ²) (t : ℝ) :
    (∀ r : ℝ, 0 < r → innerC θ S t + r • (!₂[0, -1] : ℝ²) ∈ wedgeS θ S t) ↔
      0 < cos t ∧ 0 < cos (θ - t) := by
  have hθ := lem244_sin_ne h₀ h₁
  have hc := lem244_one_add_cos_ne h₀ h₁
  simp only [wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq, inner_add_left, real_inner_smul_left,
    inner_innerC_u_al hθ hc, inner_innerC_u_be hθ hc, lem244_inner_down_al,
    lem244_inner_down_be]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h 1 zero_lt_one
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ r hr
    exact ⟨by nlinarith, by nlinarith⟩

/-! ## The ranges of `t` -/

/-- **Lemma 2.4.4**: for `θ ≤ π/2` the weak inequalities hold on all of `[0, θ]`. -/
theorem lem244_cos_nonneg_of_le (h₀ : 0 < θ) (h₁ : θ ≤ π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    0 ≤ cos t ∧ 0 ≤ cos (θ - t) := by
  have hpi := pi_pos
  exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- **Lemma 2.4.4**: for `π/2 < θ < π` and `t ∈ [0, θ]`, the weak inequalities hold exactly on
`[θ − π/2, π/2]`. -/
theorem lem244_cos_nonneg_iff_of_gt (h₀ : π / 2 < θ) (h₁ : θ < π) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    (0 ≤ cos t ∧ 0 ≤ cos (θ - t)) ↔ t ∈ Icc (θ - π / 2) (π / 2) := by
  have hpi := pi_pos
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      linarith [cos_neg_of_pi_div_two_lt_of_lt (x := θ - t) (by linarith) (by linarith [ht.1])]
    · by_contra hlt
      push Not at hlt
      linarith [cos_neg_of_pi_div_two_lt_of_lt (x := t) hlt (by linarith [ht.2])]
  · rintro ⟨h1, h2⟩
    exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], h2⟩,
      cos_nonneg_of_mem_Icc ⟨by linarith [ht.2], by linarith⟩⟩

/-! ## Lemma 2.4.4 -/

/-- **Lemma 2.4.4 (Shape of the wedge)**, as printed, for `0 < θ < π` and any set `S`:
the cone descriptions of `Q⁺_S(t)` and `W_S(t)`; the angles `[π + t, 2π + t − θ]` of the rays
from `y_S(t)` in `Q⁺_S(t)`, with the endpoints excluded for the open rays from `q_S(t)` in
`W_S(t)`; both sets closed downward iff `cos t, cos(θ − t) ≥ 0`; the open downward ray from
`q_S(t)` in `W_S(t)` iff `cos t, cos(θ − t) > 0`; and the ranges of `t ∈ [0, θ]` where the weak
inequalities hold. -/
theorem lem244_full (h₀ : 0 < θ) (h₁ : θ < π) (S : Set ℝ²) (t : ℝ) :
    (∀ p, p ∈ QplusSθ θ S t ↔ ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
      p = outerC θ S t + l • (-v (al θ t)) + m • v (be t)) ∧
    (∀ p, p ∈ wedgeS θ S t ↔ ∃ l m : ℝ, 0 < l ∧ 0 < m ∧
      p = innerC θ S t + l • (-v (al θ t)) + m • v (be t)) ∧
    (∀ φ, (∀ r : ℝ, 0 ≤ r → outerC θ S t + r • u φ ∈ QplusSθ θ S t) ↔
      ∃ k : ℤ, φ + k * (2 * π) ∈ Icc (π + t) (2 * π + t - θ)) ∧
    (∀ φ, (∀ r : ℝ, 0 < r → innerC θ S t + r • u φ ∈ wedgeS θ S t) ↔
      ∃ k : ℤ, φ + k * (2 * π) ∈ Ioo (π + t) (2 * π + t - θ)) ∧
    (IsClosedDir (QplusSθ θ S t) !₂[0, -1] ↔ 0 ≤ cos t ∧ 0 ≤ cos (θ - t)) ∧
    (IsClosedDir (wedgeS θ S t) !₂[0, -1] ↔ 0 ≤ cos t ∧ 0 ≤ cos (θ - t)) ∧
    ((∀ r : ℝ, 0 < r → innerC θ S t + r • (!₂[0, -1] : ℝ²) ∈ wedgeS θ S t) ↔
      0 < cos t ∧ 0 < cos (θ - t)) ∧
    (θ ≤ π / 2 → ∀ s ∈ Icc 0 θ, 0 ≤ cos s ∧ 0 ≤ cos (θ - s)) ∧
    (π / 2 < θ → ∀ s ∈ Icc 0 θ, (0 ≤ cos s ∧ 0 ≤ cos (θ - s)) ↔ s ∈ Icc (θ - π / 2) (π / 2)) := by
  have hs := sin_pos_of_pos_of_lt_pi h₀ h₁
  exact ⟨fun _ => mem_QplusSθ_iff_cone hs, fun _ => mem_wedgeS_iff_cone hs
    (lem244_one_add_cos_ne h₀ h₁), lem244_ray_Qplus h₀ h₁ S t, lem244_ray_wedge h₀ h₁ S t,
    lem244_down_Qplus h₀ h₁ S t, lem244_down_wedge h₀ h₁ S t, lem244_down_ray h₀ h₁ S t,
    fun h s hs' => lem244_cos_nonneg_of_le h₀ h hs', fun h s hs' =>
    lem244_cos_nonneg_iff_of_gt h h₁ hs'⟩

end AngledSofa.Paper
