import SofaProof.Obtuse.PatternII.CrossingsXi

/-!
# Lemma 17.3.4 (Two positions of the inner corner), parts (a) and (b)

Let `K` be a cap of full height, `ξ ≥ 0` and `0 ≤ t₁ < t₂ ≤ γ`, `γ = π − θ`, with
`q^ξ(t₁) = (x₁, h)` and `q^ξ(t₂) = (x₂, h)`. Put `δ = t₂ − t₁` and `t̄ = (t₁ + t₂)/2`.

(a) Let `A₂` be a point of `K` on wall 1 at time `t₂`, with offset `α`, that is
`A₂ = q^ξ(t₂) + (1 + ξ) e₁(t₂) + α v₁(t₂)`. Then
`sin(γ − t₁)(x₂ − x₁) ≤ (1 + ξ)(1 − cos δ) + α sin δ`. If `x₂ > x₁`, then
`α > −(1 + ξ) tan(δ/2)` and `h ≤ 1/2 − (1 + ξ) cos(γ − t̄)/cos(δ/2)`.

(b) Let `C₁` be a point of `K` on wall 2 at time `t₁`, with offset `β`, that is
`C₁ = q^ξ(t₁) + (1 + ξ) e₂(t₁) − β v₂(t₁)`. Then
`sin t₂ (x₁ − x₂) ≤ (1 + ξ)(1 − cos δ) + β sin δ`. If `x₁ > x₂`, then
`β > −(1 + ξ) tan(δ/2)` and `h ≥ −1/2 + (1 + ξ) cos t̄ / cos(δ/2)`.

Part (a) and the first implications in (c), (d) still hold if `(x₂, h)` is any point `p` of the
inner wall 1 at `t₂`, with `α` measured from `p + (1 + ξ) e₁(t₂)`.

Parts (c) and (d) for `q^ξ(t₁), q^ξ(t₂)` are `CrossingsXi.lem1734c_top`, `lem1734c_bot`,
`lem1734d_C`, `lem1734d_A` (`Obtuse/PatternII/CrossingsXi.lean`).

The sign conventions of the offsets are those of the proof of Lemma 17.3.4: `α` is the
`v₁(t₂)`-coordinate of `A₂ − q^ξ(t₂)`, and `−β` is the `v₂(t₁)`-coordinate of `C₁ − q^ξ(t₁)`.
The chapter's angle range `π/2 < θ < π` is assumed throughout.

## Main results

* `lem1734a_gen`: (a) for any point `p` at height `h` (the last sentence of the lemma); the
  inequality (17.9) does not even need `p` to lie on the inner wall.
* `lem1734a`: **Lemma 17.3.4(a)** as printed, with `α = v₁(t₂) · (A₂ − q^ξ(t₂))`.
* `lem1734b_gen`, `lem1734b`: **Lemma 17.3.4(b)**.
* `lem1734c_top_gen`, `lem1734d_C_gen`: the first implications of (c), (d) for any point `p`
  of the inner wall 1 at `t₂`.
-/

noncomputable section

namespace AngledSofa.Obtuse.Paper1734

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse.Crossings AngledSofa.Obtuse.CrossingsXi
open scoped RealInnerProductSpace

variable {θ : ℝ}

theorem v1_zero' (θ t : ℝ) : v1 θ t 0 = cos (θ + t) := by
  simp only [v1, u, vec_coord_zero]

theorem v1_one' (θ t : ℝ) : v1 θ t 1 = sin (θ + t) := by
  simp only [v1, u, vec_coord_one]

theorem v2_zero' (t : ℝ) : v2 t 0 = cos t := by simp only [v2, u, vec_coord_zero]

theorem v2_one' (t : ℝ) : v2 t 1 = sin t := by simp only [v2, u, vec_coord_one]

theorem inner_v1' (θ t : ℝ) (z : ℝ²) : ⟪z, v1 θ t⟫ = z 0 * cos (θ + t) + z 1 * sin (θ + t) := by
  rw [inner_eq]; simp [v1_zero', v1_one']

theorem inner_v2' (t : ℝ) (z : ℝ²) : ⟪z, v2 t⟫ = z 0 * cos t + z 1 * sin t := by
  rw [inner_eq]; simp [v2_zero', v2_one']

/-- The frame `e₁(t), v₁(t)` is orthonormal. -/
theorem decomp1 (θ t : ℝ) (z : ℝ²) : z = ⟪z, e1 θ t⟫ • e1 θ t + ⟪z, v1 θ t⟫ • v1 θ t := by
  have hn := sin_sq_add_cos_sq (θ + t)
  rw [inner_e1, inner_v1']
  ext i; fin_cases i
  · simp [v1_zero']; linear_combination (-(z 0)) * hn
  · simp [v1_one']; linear_combination (-(z 1)) * hn

/-- The frame `e₂(t), v₂(t)` is orthonormal. -/
theorem decomp2 (t : ℝ) (z : ℝ²) : z = ⟪z, e2 t⟫ • e2 t + ⟪z, v2 t⟫ • v2 t := by
  have hn := sin_sq_add_cos_sq t
  rw [inner_e2, inner_v2']
  ext i; fin_cases i
  · simp [v2_zero']; linear_combination (-(z 0)) * hn
  · simp [v2_one']; linear_combination (-(z 1)) * hn

/-- A point `A` with `e₁(t) · (A − p) = W` is `p + W e₁(t) + α v₁(t)`, `α = v₁(t) · (A − p)`. -/
theorem rep1 {θ t W : ℝ} {A p : ℝ²} (h : ⟪A - p, e1 θ t⟫ = W) :
    A = p + W • e1 θ t + ⟪A - p, v1 θ t⟫ • v1 θ t := by
  have := decomp1 θ t (A - p)
  rw [h] at this
  rw [add_assoc, ← this]; abel

/-- A point `C` with `e₂(t) · (C − p) = W` is `p + W e₂(t) − β v₂(t)`, `β = −v₂(t) · (C − p)`. -/
theorem rep2 {t W : ℝ} {C p : ℝ²} (h : ⟪C - p, e2 t⟫ = W) :
    C = p + W • e2 t - (-⟪C - p, v2 t⟫) • v2 t := by
  have := decomp2 t (C - p)
  rw [h] at this
  rw [neg_smul, sub_neg_eq_add, add_assoc, ← this]; abel

/-- `(1 − cos δ)/sin δ = tan(δ/2)`, in the form used below. -/
theorem one_sub_cos_eq {δ : ℝ} (hc : cos (δ / 2) ≠ 0) : 1 - cos δ = tan (δ / 2) * sin δ := by
  have h2 : sin δ = 2 * sin (δ / 2) * cos (δ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have h3 : cos δ = 1 - 2 * sin (δ / 2) ^ 2 := by
    conv_lhs => rw [show δ = 2 * (δ / 2) by ring]
    rw [cos_two_mul, cos_sq']; ring
  rw [tan_eq_sin_div_cos, h2, h3]; field_simp; ring

/-- `cos(γ − t₂) − tan(δ/2) sin(γ − t₂) = cos(γ − t̄)/cos(δ/2)`. -/
theorem cos_sub_tan_mul (a δ : ℝ) (hc : 0 < cos (δ / 2)) :
    cos a - tan (δ / 2) * sin a = cos (a + δ / 2) / cos (δ / 2) := by
  rw [tan_eq_sin_div_cos, cos_add]; field_simp

section Main

variable (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsCapII θ K) {ξ : ℝ}
include h0 h1 hK

/-- **Lemma 17.3.4(a)** for any point `p = (x₂, h)` in place of `q^ξ(t₂)` (the last sentence of
the lemma). If `A₂ = p + (1 + ξ) e₁(t₂) + α v₁(t₂)` lies in `K`, then
`sin(γ − t₁)(x₂ − x₁) ≤ (1 + ξ)(1 − cos δ) + α sin δ` (17.9); if `x₂ > x₁`, then
`α > −(1 + ξ) tan(δ/2)` and `h ≤ 1/2 − (1 + ξ) cos(γ − t̄)/cos(δ/2)`. -/
theorem lem1734a_gen {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) {p : ℝ²} (hp : p 1 = qXi K θ ξ t₁ 1) {A : ℝ²} (hA : A ∈ K) {α : ℝ}
    (hAα : A = p + (1 + ξ) • e1 θ t₂ + α • v1 θ t₂) :
    sin (π - θ - t₁) * (p 0 - qXi K θ ξ t₁ 0) ≤
        (1 + ξ) * (1 - cos (t₂ - t₁)) + α * sin (t₂ - t₁) ∧
      (qXi K θ ξ t₁ 0 < p 0 → -((1 + ξ) * tan ((t₂ - t₁) / 2)) < α ∧
        p 1 ≤ 1 / 2 - (1 + ξ) * cos (π - θ - (t₁ + t₂) / 2) / cos ((t₂ - t₁) / 2)) := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have hsg : sin (π - θ - t₁) = sin (θ + t₁) := by
    rw [show π - θ - t₁ = π - (θ + t₁) by ring, sin_pi_sub]
  have hA0 : A 0 = p 0 + (1 + ξ) * sin (θ + t₂) + α * cos (θ + t₂) := by
    rw [hAα]; simp [v1_zero']
  have hA1 : A 1 = p 1 - (1 + ξ) * cos (θ + t₂) + α * sin (θ + t₂) := by
    rw [hAα]; simp [v1_one']; ring
  have k1 := le_dataA (hK.bdd ht₁).1 hA
  rw [inner_e1, sub_eq_iff_eq_add.1 (q_rel1 hs hc K ξ t₁).symm, hA0, hA1] at k1
  have hcd : cos (t₂ - t₁) = cos (θ + t₂) * cos (θ + t₁) + sin (θ + t₂) * sin (θ + t₁) := by
    rw [← cos_sub]; congr 1; ring
  have hsd : sin (t₂ - t₁) = sin (θ + t₂) * cos (θ + t₁) - cos (θ + t₂) * sin (θ + t₁) := by
    rw [← sin_sub]; congr 1; ring
  have key : sin (π - θ - t₁) * (p 0 - qXi K θ ξ t₁ 0) ≤
      (1 + ξ) * (1 - cos (t₂ - t₁)) + α * sin (t₂ - t₁) := by
    rw [hsg, hcd, hsd]; rw [hp] at k1; nlinarith [k1]
  refine ⟨key, fun hx => ?_⟩
  have hδ : 0 < t₂ - t₁ := sub_pos.2 h12
  have hδπ : t₂ - t₁ < π := by linarith [ht₁.1, ht₂.2, pi_pos]
  have hsδ : 0 < sin (t₂ - t₁) := sin_pos_of_pos_of_lt_pi hδ hδπ
  have hs1 : 0 < sin (π - θ - t₁) := by
    rw [hsg]; exact sin_pos_of_pos_of_lt_pi (by linarith [ht₁.1, pi_pos]) (by linarith [ht₂.2])
  have hpos : 0 < sin (π - θ - t₁) * (p 0 - qXi K θ ξ t₁ 0) := mul_pos hs1 (by linarith)
  have hcδ : 0 < cos ((t₂ - t₁) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hα : -((1 + ξ) * tan ((t₂ - t₁) / 2)) < α := by
    have := one_sub_cos_eq hcδ.ne'
    have h' : 0 < (α + (1 + ξ) * tan ((t₂ - t₁) / 2)) * sin (t₂ - t₁) := by
      rw [this] at key; nlinarith
    have := (pos_iff_pos_of_mul_pos h').2 hsδ
    linarith
  refine ⟨hα, ?_⟩
  have hs2 : 0 ≤ sin (θ + t₂) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht₂.1]) (by linarith [ht₂.2])
  have hAtop : A 1 ≤ 1 / 2 := (hK.subset hA).2
  have hct := cos_sub_tan_mul (π - θ - t₂) (t₂ - t₁) hcδ
  rw [show π - θ - t₂ + (t₂ - t₁) / 2 = π - θ - (t₁ + t₂) / 2 by ring] at hct
  have hcg : cos (π - θ - t₂) = -cos (θ + t₂) := by
    rw [show π - θ - t₂ = π - (θ + t₂) by ring, cos_pi_sub]
  have hsg2 : sin (π - θ - t₂) = sin (θ + t₂) := by
    rw [show π - θ - t₂ = π - (θ + t₂) by ring, sin_pi_sub]
  rw [hcg, hsg2] at hct
  have hm := mul_le_mul_of_nonneg_right hα.le hs2
  have : p 1 + (1 + ξ) * (cos (π - θ - (t₁ + t₂) / 2) / cos ((t₂ - t₁) / 2)) ≤ 1 / 2 := by
    rw [← hct]; nlinarith
  rw [mul_div_assoc]; linarith

/-- **Lemma 17.3.4(a)** as printed: `A₂` is a point of `K` on wall 1 at time `t₂` and
`α = v₁(t₂) · (A₂ − q^ξ(t₂))` is its offset, so that
`A₂ = q^ξ(t₂) + (1 + ξ) e₁(t₂) + α v₁(t₂)`. -/
theorem lem1734a {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) (hq : qXi K θ ξ t₁ 1 = qXi K θ ξ t₂ 1) {A : ℝ²} (hA : A ∈ K)
    (hAe : ⟪A, e1 θ t₂⟫ = dataA K θ t₂) :
    A = qXi K θ ξ t₂ + (1 + ξ) • e1 θ t₂ + ⟪A - qXi K θ ξ t₂, v1 θ t₂⟫ • v1 θ t₂ ∧
    sin (π - θ - t₁) * (qXi K θ ξ t₂ 0 - qXi K θ ξ t₁ 0) ≤
        (1 + ξ) * (1 - cos (t₂ - t₁)) + ⟪A - qXi K θ ξ t₂, v1 θ t₂⟫ * sin (t₂ - t₁) ∧
      (qXi K θ ξ t₁ 0 < qXi K θ ξ t₂ 0 →
        -((1 + ξ) * tan ((t₂ - t₁) / 2)) < ⟪A - qXi K θ ξ t₂, v1 θ t₂⟫ ∧
        qXi K θ ξ t₂ 1 ≤
          1 / 2 - (1 + ξ) * cos (π - θ - (t₁ + t₂) / 2) / cos ((t₂ - t₁) / 2)) := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have hrep : A = qXi K θ ξ t₂ + (1 + ξ) • e1 θ t₂ +
      ⟪A - qXi K θ ξ t₂, v1 θ t₂⟫ • v1 θ t₂ := by
    refine rep1 ?_
    rw [inner_sub_left, hAe, inner_qXi_e1 hs hc]; ring
  have := lem1734a_gen h0 h1 hK ht₁ ht₂ h12 hq.symm hA hrep
  exact ⟨hrep, this⟩

/-- **Lemma 17.3.4(b)** for any point `p = (x₁, h)` in place of `q^ξ(t₁)`. If
`C₁ = p + (1 + ξ) e₂(t₁) − β v₂(t₁)` lies in `K` and `x₂ = q^ξ₁(t₂)`, `p₂ = q^ξ₂(t₂)`, then
`sin t₂ (x₁ − x₂) ≤ (1 + ξ)(1 − cos δ) + β sin δ`; if `x₁ > x₂`, then
`β > −(1 + ξ) tan(δ/2)` and `h ≥ −1/2 + (1 + ξ) cos t̄ / cos(δ/2)`. -/
theorem lem1734b_gen {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) {p : ℝ²} (hp : p 1 = qXi K θ ξ t₂ 1) {C : ℝ²} (hC : C ∈ K) {β : ℝ}
    (hCβ : C = p + (1 + ξ) • e2 t₁ - β • v2 t₁) :
    sin t₂ * (p 0 - qXi K θ ξ t₂ 0) ≤ (1 + ξ) * (1 - cos (t₂ - t₁)) + β * sin (t₂ - t₁) ∧
      (qXi K θ ξ t₂ 0 < p 0 → -((1 + ξ) * tan ((t₂ - t₁) / 2)) < β ∧
        -(1 / 2) + (1 + ξ) * cos ((t₁ + t₂) / 2) / cos ((t₂ - t₁) / 2) ≤ p 1) := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have hC0 : C 0 = p 0 + (1 + ξ) * sin t₁ - β * cos t₁ := by
    rw [hCβ]; simp [v2_zero']
  have hC1 : C 1 = p 1 - (1 + ξ) * cos t₁ - β * sin t₁ := by
    rw [hCβ]; simp [v2_one']; ring
  have k1 := le_dataB (hK.bdd ht₂).2 hC
  rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K ξ t₂).symm, hC0, hC1] at k1
  have hcd : cos (t₂ - t₁) = cos t₂ * cos t₁ + sin t₂ * sin t₁ := cos_sub _ _
  have hsd : sin (t₂ - t₁) = sin t₂ * cos t₁ - cos t₂ * sin t₁ := sin_sub _ _
  have key : sin t₂ * (p 0 - qXi K θ ξ t₂ 0) ≤
      (1 + ξ) * (1 - cos (t₂ - t₁)) + β * sin (t₂ - t₁) := by
    rw [hcd, hsd]; rw [hp] at k1; nlinarith [k1]
  refine ⟨key, fun hx => ?_⟩
  have hδ : 0 < t₂ - t₁ := sub_pos.2 h12
  have hδπ : t₂ - t₁ < π := by linarith [ht₁.1, ht₂.2, pi_pos]
  have hsδ : 0 < sin (t₂ - t₁) := sin_pos_of_pos_of_lt_pi hδ hδπ
  have hs2 : 0 < sin t₂ := sin_pos_of_pos_of_lt_pi (by linarith [ht₁.1]) (by linarith [ht₂.2])
  have hpos : 0 < sin t₂ * (p 0 - qXi K θ ξ t₂ 0) := mul_pos hs2 (by linarith)
  have hcδ : 0 < cos ((t₂ - t₁) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hβ : -((1 + ξ) * tan ((t₂ - t₁) / 2)) < β := by
    have := one_sub_cos_eq hcδ.ne'
    have h' : 0 < (β + (1 + ξ) * tan ((t₂ - t₁) / 2)) * sin (t₂ - t₁) := by
      rw [this] at key; nlinarith
    have := (pos_iff_pos_of_mul_pos h').2 hsδ
    linarith
  refine ⟨hβ, ?_⟩
  have hs1 : 0 ≤ sin t₁ := sin_nonneg_of_nonneg_of_le_pi ht₁.1 (by linarith [ht₁.2])
  have hCbot : -(1 / 2) ≤ C 1 := (hK.subset hC).1
  have hct := cos_sub_tan_mul t₁ (t₂ - t₁) hcδ
  rw [show t₁ + (t₂ - t₁) / 2 = (t₁ + t₂) / 2 by ring] at hct
  have hm := mul_le_mul_of_nonneg_right hβ.le hs1
  have : -(1 / 2) + (1 + ξ) * (cos ((t₁ + t₂) / 2) / cos ((t₂ - t₁) / 2)) ≤ p 1 := by
    rw [← hct]; nlinarith
  rw [mul_div_assoc]; linarith

/-- **Lemma 17.3.4(b)** as printed: `C₁` is a point of `K` on wall 2 at time `t₁` and
`β = −v₂(t₁) · (C₁ − q^ξ(t₁))` is its offset, so that
`C₁ = q^ξ(t₁) + (1 + ξ) e₂(t₁) − β v₂(t₁)`. -/
theorem lem1734b {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) (hq : qXi K θ ξ t₁ 1 = qXi K θ ξ t₂ 1) {C : ℝ²} (hC : C ∈ K)
    (hCe : ⟪C, e2 t₁⟫ = dataB K t₁) :
    C = qXi K θ ξ t₁ + (1 + ξ) • e2 t₁ - (-⟪C - qXi K θ ξ t₁, v2 t₁⟫) • v2 t₁ ∧
    sin t₂ * (qXi K θ ξ t₁ 0 - qXi K θ ξ t₂ 0) ≤
        (1 + ξ) * (1 - cos (t₂ - t₁)) + (-⟪C - qXi K θ ξ t₁, v2 t₁⟫) * sin (t₂ - t₁) ∧
      (qXi K θ ξ t₂ 0 < qXi K θ ξ t₁ 0 →
        -((1 + ξ) * tan ((t₂ - t₁) / 2)) < -⟪C - qXi K θ ξ t₁, v2 t₁⟫ ∧
        -(1 / 2) + (1 + ξ) * cos ((t₁ + t₂) / 2) / cos ((t₂ - t₁) / 2) ≤
          qXi K θ ξ t₁ 1) := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have hrep : C = qXi K θ ξ t₁ + (1 + ξ) • e2 t₁ -
      (-⟪C - qXi K θ ξ t₁, v2 t₁⟫) • v2 t₁ := by
    refine rep2 ?_
    rw [inner_sub_left, hCe, inner_qXi_e2 hs hc]; ring
  exact ⟨hrep, lem1734b_gen h0 h1 hK ht₁ ht₂ h12 hq hC hrep⟩

omit hK in
/-- `cos t + cos(γ − t) > 1` for `0 ≤ t ≤ γ` (17.10). -/
theorem cos_add_cos_gt_one {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    1 < cos t + cos (π - θ - t) := by
  have := one_lt_cos_sub h0 h1 ht
  rwa [show π - θ - t = π - (θ + t) by ring, cos_pi_sub, ← sub_eq_add_neg]

variable (hξ : 0 ≤ ξ) (hFH : IsFullHeight K)
include hξ hFH

/-- The first implication of **Lemma 17.3.4(c)** for any point `p` of the inner wall 1 at
`t₂`: if `p₂ = q^ξ₂(t₁) ≥ 1/2`, then `p₁ ≤ q^ξ₁(t₁)`. -/
theorem lem1734c_top_gen {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) {p : ℝ²} (hpw : ⟪p - qXi K θ ξ t₂, e1 θ t₂⟫ = 0)
    (hp : p 1 = qXi K θ ξ t₁ 1) (hh : 1 / 2 ≤ p 1) : p 0 ≤ qXi K θ ξ t₁ 0 := by
  by_contra hX
  rw [not_le] at hX
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := Crossings.exists_contactA h0 h1 hK hFH x₀ hx₀ ht₂
  have hrep : A = p + (1 + ξ) • e1 θ t₂ + ⟪A - p, v1 θ t₂⟫ • v1 θ t₂ := by
    refine rep1 ?_
    have : ⟪A - p, e1 θ t₂⟫ = ⟪A - qXi K θ ξ t₂, e1 θ t₂⟫ - ⟪p - qXi K θ ξ t₂, e1 θ t₂⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [this, hpw, inner_sub_left, hAe, inner_qXi_e1 hs hc]; ring
  obtain ⟨-, h2⟩ := lem1734a_gen h0 h1 hK ht₁ ht₂ h12 hp hA hrep
  obtain ⟨-, hb⟩ := h2 hX
  have hδ : 0 < t₂ - t₁ := sub_pos.2 h12
  have hcδ : 0 < cos ((t₂ - t₁) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [ht₁.1,
    ht₂.2, pi_pos]⟩
  have hcm : 0 < cos (π - θ - (t₁ + t₂) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht₁.2, ht₂.2, pi_pos], by linarith [ht₁.1, ht₂.1]⟩
  have : 0 < (1 + ξ) * cos (π - θ - (t₁ + t₂) / 2) / cos ((t₂ - t₁) / 2) :=
    div_pos (mul_pos (by linarith) hcm) hcδ
  linarith

/-- The first implication of **Lemma 17.3.4(d)** for any point `p` of the inner wall 1 at
`t₂`: if `K` has a point `C₁` on wall 2 at time `t₁` with offset `β ≥ 0`, that is
`v₂(t₁) · (C₁ − q^ξ(t₁)) ≤ 0`, and `p₂ = q^ξ₂(t₁)`, then `p₁ ≤ q^ξ₁(t₁)`. -/
theorem lem1734d_C_gen {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) {p : ℝ²} (hpw : ⟪p - qXi K θ ξ t₂, e1 θ t₂⟫ = 0)
    (hp : p 1 = qXi K θ ξ t₁ 1) {C : ℝ²} (hC : C ∈ K) (hCe : ⟪C, e2 t₁⟫ = dataB K t₁)
    (hβ : ⟪C - qXi K θ ξ t₁, v2 t₁⟫ ≤ 0) : p 0 ≤ qXi K θ ξ t₁ 0 := by
  by_contra hX
  rw [not_le] at hX
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := Crossings.exists_contactA h0 h1 hK hFH x₀ hx₀ ht₂
  have hrep : A = p + (1 + ξ) • e1 θ t₂ + ⟪A - p, v1 θ t₂⟫ • v1 θ t₂ := by
    refine rep1 ?_
    have : ⟪A - p, e1 θ t₂⟫ = ⟪A - qXi K θ ξ t₂, e1 θ t₂⟫ - ⟪p - qXi K θ ξ t₂, e1 θ t₂⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [this, hpw, inner_sub_left, hAe, inner_qXi_e1 hs hc]; ring
  obtain ⟨-, h2⟩ := lem1734a_gen h0 h1 hK ht₁ ht₂ h12 hp hA hrep
  obtain ⟨-, hb⟩ := h2 hX
  -- the height of `C₁`
  have hC1 : C 1 = qXi K θ ξ t₁ 1 - (1 + ξ) * cos t₁ + ⟪C - qXi K θ ξ t₁, v2 t₁⟫ * sin t₁ := by
    have he := hCe
    rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K ξ t₁).symm] at he
    have hn := sin_sq_add_cos_sq t₁
    rw [inner_v2']
    simp only [PiLp.sub_apply]
    linear_combination (-(cos t₁)) * he - (C 1 - qXi K θ ξ t₁ 1) * hn
  have hCbot : -(1 / 2) ≤ C 1 := (hK.subset hC).1
  have hs1 : 0 ≤ sin t₁ := sin_nonneg_of_nonneg_of_le_pi ht₁.1 (by linarith [ht₁.2])
  have hδ : 0 < t₂ - t₁ := sub_pos.2 h12
  have hcδ : 0 < cos ((t₂ - t₁) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [ht₁.1,
    ht₂.2, pi_pos]⟩
  -- `cos(γ − t̄)/cos(δ/2) = cos(γ − t₁) + sin(γ − t₁) tan(δ/2) ≥ cos(γ − t₁)`
  have hct := cos_sub_tan_mul (π - θ - t₁) (-(t₂ - t₁)) (by rw [neg_div, cos_neg]; exact hcδ)
  rw [show π - θ - t₁ + -(t₂ - t₁) / 2 = π - θ - (t₁ + t₂) / 2 by ring, neg_div, cos_neg,
    tan_neg] at hct
  have htan : 0 ≤ tan ((t₂ - t₁) / 2) := tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith)
    (by linarith [ht₁.1, ht₂.2, pi_pos])
  have hsg : 0 ≤ sin (π - θ - t₁) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht₁.2]) (by linarith [ht₁.1])
  have hge : cos (π - θ - t₁) ≤ cos (π - θ - (t₁ + t₂) / 2) / cos ((t₂ - t₁) / 2) := by
    rw [← hct]; nlinarith [mul_nonneg htan hsg]
  have h1710 := cos_add_cos_gt_one h0 h1 ht₁
  have hm := mul_le_mul_of_nonneg_right hβ hs1
  rw [mul_div_assoc] at hb
  have : (1 + ξ) * (cos t₁ + cos (π - θ - t₁)) ≤ 1 := by
    rw [hp] at hb; nlinarith
  nlinarith

end Main

end AngledSofa.Obtuse.Paper1734
