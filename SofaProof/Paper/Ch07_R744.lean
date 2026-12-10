import SofaProof.Acute.Assembly
import SofaProof.Acute.P723Main

/-!
# Remark 7.4.4: the corner path of a cap as in Proposition 7.3.2 is injective

Remark 7.4.4 reads: for a cap as in Proposition 7.3.2,
`q' = ((g − τ) v_α + (f − τ) v_β)/s`. So if `f, g ≥ τ`, then
`q₁' = −((g − τ) sin α + (f − τ) cos t)/s ≤ 0`, which is (WI). By Theorem 7.4.3 the derivative
is strictly negative at every interior time. Thus `q₁` is strictly decreasing and the corner
path is injective.

We prove this for every `0 < ω ≤ θ ≤ π/2` (`Setup θ ω`), full and partial turns, where
`f = f⁻ = armFm`, `g = g⁺ = armGp`, `τ = tan(θ/2)`, `α = α(t) = al θ t` and `q = innerC θ K`:

* `remark744_hasDerivWithinAt`: under the conclusions of Proposition 7.3.2
  (`DensityBounds`), `q₁' = −((g − τ) sin α + (f − τ) cos t)/s` on `[0, ω]`;
* `remark744_wi`: if moreover `f, g ≥ τ` on `[0, ω]`, then (WI) holds;
* `remark744_deriv_neg`: under the conclusions of Theorem 7.4.3 (`CurvBounds`), the derivative
  is strictly negative at every interior time;
* `remark744_strictAntiOn`, `remark744_injOn`: `q₁` is strictly decreasing on `[0, ω]` and the
  corner path `q` is injective on `[0, ω]`;
* `remark744`: all of this for every cap as in Proposition 7.3.2 (`IsDefectLimit`), using the
  proved Proposition 7.3.2 and Theorem 7.4.3 (`thm743_of (prop732_of prop732Sigma)`).
-/

noncomputable section

namespace AngledSofa.Paper.R744

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-- The printed derivative `−((g − τ) sin α + (f − τ) cos t)/s` of `q₁`. -/
def q1Deriv (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ :=
  -((armGp θ K t - tan (θ / 2)) * sin (al θ t) + (armFm θ K t - tan (θ / 2)) * cos t) / sin θ

/-- **Remark 7.4.4** (velocity of the corner): for a cap with the conclusions of
Proposition 7.3.2, `q₁' = −((g − τ) sin α + (f − τ) cos t)/s` on `[0, ω]`. -/
theorem remark744_hasDerivWithinAt (hS : Setup θ ω) (h : DensityBounds θ ω K) {t : ℝ}
    (ht : t ∈ Icc 0 ω) :
    HasDerivWithinAt (fun s => innerC θ K s 0) (q1Deriv θ K t) (Icc 0 ω) t := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hS.θ_pos (by linarith [hS.θ_le, pi_pos])
  have hc1 : 0 < 1 + cos θ := by
    have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hS.θ_pos], hS.θ_le⟩; linarith
  have hτ := tan_half_mul_one_add_cos hs.ne'
  have hinv : (1 + cos θ)⁻¹ = tan (θ / 2) / sin θ := by
    rw [eq_div_iff hs.ne', ← hτ]; field_simp
  have := ((h.hasDerivWithinAt_outerC t ht).sub
    (hasDerivAt_wθ (θ := θ) t).hasDerivWithinAt).inner
    (𝕜 := ℝ) (hasDerivWithinAt_const t (Icc 0 ω) (u 0))
  have e : (fun s => innerC θ K s 0) = fun s => ⟪(outerC θ K - wθ θ) s, u 0⟫ :=
    funext fun s => (inner_u_zero _).symm
  rw [e]
  refine this.congr_deriv ?_
  rw [inner_zero_right, zero_add, inner_sub_left, inner_smul_left, inner_smul_left,
    inner_add_left, inner_add_left,
    inner_smul_left, inner_smul_left, inner_v_u_eq_sin, inner_v_u_eq_sin]
  simp only [zero_sub, sin_neg, RCLike.conj_to_real, q1Deriv, hinv]
  have hb : sin (be t) = cos t := by rw [be, sin_add_pi_div_two]
  rw [hb]
  field_simp
  ring

/-- `sin α(t) = cos(θ − t) ≥ 0` and `cos t ≥ 0` on `[0, ω]`. -/
theorem remark744_sin_al_nonneg (hS : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    0 ≤ sin (al θ t) := by
  rw [al, show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, sin_pi_div_two_sub]
  exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, ht.2, hS.ω_le, hS.θ_le],
    by linarith [ht.1, hS.θ_le, hS.θ_pos]⟩

/-- **Remark 7.4.4** ((WI)): if `f, g ≥ τ` on `[0, ω]`, then `q₁' ≤ 0` there, which is (WI). -/
theorem remark744_wi (hS : Setup θ ω) (h : DensityBounds θ ω K)
    (hf : ∀ t ∈ Icc 0 ω, tan (θ / 2) ≤ armFm θ K t)
    (hg : ∀ t ∈ Icc 0 ω, tan (θ / 2) ≤ armGp θ K t) : WIθ θ ω K := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hS.θ_pos (by linarith [hS.θ_le, pi_pos])
  have hD0 : ∀ t ∈ Icc 0 ω, q1Deriv θ K t ≤ 0 := by
    intro t ht
    have hA := remark744_sin_al_nonneg hS ht
    have hB : 0 ≤ cos t := cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, hS.ω_le, hS.θ_le]⟩
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (add_nonneg
      (mul_nonneg (sub_nonneg.2 (hg t ht)) hA) (mul_nonneg (sub_nonneg.2 (hf t ht)) hB))) hs.le
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 ω)
    (fun t ht => (remark744_hasDerivWithinAt hS h ht).continuousWithinAt)
    (fun t ht => (remark744_hasDerivWithinAt hS h (interior_subset ht)).mono interior_subset)
    (fun t ht => hD0 t (interior_subset ht))

/-- `τ ≤ 1/s` for `0 < θ ≤ π/2`. -/
theorem remark744_tau_le (hS : Setup θ ω) : tan (θ / 2) ≤ 1 / sin θ :=
  tan_half_le_inv_sin hS.θ_pos hS.θ_le

/-- **Remark 7.4.4** ((WI) for a cap as in Theorem 7.4.3): `f, g ≥ 1/s ≥ τ`. -/
theorem remark744_wi_of_curvBounds (hS : Setup θ ω) (h : CurvBounds θ ω K) : WIθ θ ω K :=
  remark744_wi hS h.toDensityBounds (fun t ht => (remark744_tau_le hS).trans (h.f_ge t ht))
    (fun t ht => (remark744_tau_le hS).trans (h.g_ge t ht))

/-- **Remark 7.4.4** (strict sign): under the conclusions of Theorem 7.4.3, `q₁` is
differentiable at every interior time `t ∈ (0, ω)`, with strictly negative derivative
`−((g − τ) sin α + (f − τ) cos t)/s`. -/
theorem remark744_deriv_neg (hS : Setup θ ω) (h : CurvBounds θ ω K) {t : ℝ}
    (ht : t ∈ Ioo 0 ω) :
    HasDerivAt (fun s => innerC θ K s 0) (q1Deriv θ K t) t ∧ q1Deriv θ K t < 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hS.θ_pos (by linarith [hS.θ_le, pi_pos])
  refine ⟨(remark744_hasDerivWithinAt hS h.toDensityBounds (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2), ?_⟩
  have hA : 0 < sin (al θ t) := by
    rw [al, show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, sin_pi_div_two_sub]
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.2, hS.ω_le, hS.θ_le],
      by linarith [ht.1, hS.θ_le, hS.θ_pos]⟩
  have hB : 0 < cos t := cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, hS.ω_le, hS.θ_le]⟩
  have hf : tan (θ / 2) < armFm θ K t :=
    (remark744_tau_le hS).trans_lt (h.f_gt t ⟨ht.1, ht.2.le⟩)
  have hg : tan (θ / 2) < armGp θ K t :=
    (remark744_tau_le hS).trans_lt (h.g_gt t ⟨ht.1.le, ht.2⟩)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos (mul_pos (sub_pos.2 hg) hA)
    (mul_pos (sub_pos.2 hf) hB))) hs

/-- **Remark 7.4.4** (monotonicity): `q₁` is strictly decreasing on `[0, ω]`. -/
theorem remark744_strictAntiOn (hS : Setup θ ω) (h : CurvBounds θ ω K) :
    StrictAntiOn (fun s => innerC θ K s 0) (Icc 0 ω) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 ω)
    (fun t ht => (remark744_hasDerivWithinAt hS h.toDensityBounds ht).continuousWithinAt)
    (f' := q1Deriv θ K) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (remark744_deriv_neg hS h ht).1.hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (remark744_deriv_neg hS h ht).2

/-- **Remark 7.4.4** (injectivity): the corner path `q_K` is injective on `[0, ω]`. -/
theorem remark744_injOn (hS : Setup θ ω) (h : CurvBounds θ ω K) :
    InjOn (innerC θ K) (Icc 0 ω) := by
  intro a ha b hb hab
  exact (remark744_strictAntiOn hS h).injOn ha hb (by simp only [hab])

/-- **Remark 7.4.4**, for every cap as in Proposition 7.3.2 (the Hausdorff limit of polygon
ω-caps on refining dyadic meshes with vanishing defects, which is an ω-cap; this includes every
balanced maximum cap), for `0 < ω ≤ θ ≤ π/2`: (WI) holds, `q₁'` is strictly negative at every
interior time, `q₁` is strictly decreasing on `[0, ω]` and the corner path is injective there.
Proposition 7.3.2 and Theorem 7.4.3 are the proved `prop732_of prop732Sigma` and `thm743_of`. -/
theorem remark744 (hS : Setup θ ω) (hK : IsDefectLimit θ ω K) :
    WIθ θ ω K ∧
    (∀ t ∈ Ioo 0 ω, HasDerivAt (fun s => innerC θ K s 0) (q1Deriv θ K t) t ∧
      q1Deriv θ K t < 0) ∧
    StrictAntiOn (fun s => innerC θ K s 0) (Icc 0 ω) ∧
    InjOn (innerC θ K) (Icc 0 ω) := by
  have h : CurvBounds θ ω K := thm743_of (prop732_of prop732Sigma) θ ω K hS hK
  exact ⟨remark744_wi_of_curvBounds hS h, fun t ht => remark744_deriv_neg hS h ht,
    remark744_strictAntiOn hS h, remark744_injOn hS h⟩

end AngledSofa.Paper.R744
