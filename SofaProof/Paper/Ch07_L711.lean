import SofaProof.Acute.Arms
import Sofa.ConcaveQ

/-!
# Lemma 7.1.1 (Corners), as printed

**Lemma 7.1.1** (Corners). `y_K` and `q_K` have right derivatives on `[0, ω)` and left
derivatives on `(0, ω]`:

  `∂^± y = (g^± v_α + f^± v_β)/s`,   `∂^± q = ((g^± − τ) v_α + (f^± − τ) v_β)/s`.

Section 7.1 states the contact formulas for every convex body `K` and `0 < ω ≤ θ < π`. Here
`y_K = outerC θ K`, `q_K = innerC θ K = y_K − w`, and `f^±`, `g^±` are the arm lengths
`armFp`, `armFm`, `armGp`, `armGm` of `Acute/Arms.lean`, defined from the one-sided contacts
`c^±_γ(t) = v^±_K(γ(t))`. Atoms are allowed: at an edge the two one-sided derivatives differ.

The statements below hold for every compact nonempty `K` (the support function and the contacts
are those of its convex hull) and every `0 < θ < π`, at every real `t`. This contains the printed
ranges `t ∈ [0, ω)` (right) and `t ∈ (0, ω]` (left).

## Proof (as printed)

`y = (b v_α − a v_β)/s` with `a = h_K(α(t))`, `b = h_K(β(t))`. By Corollary 2.3.3 the support
function has one-sided derivatives `(h_K)'_±(φ) = v^±_K(φ) · v_φ`. Differentiate from the right
(left) and compare the projections on `u_α`, `u_β` (Lemma 2.1.1). For `q = y − w` subtract
`w' = (v_α + v_β)/(1 + c)` and use `1/(1 + c) = τ/s`.

## Main statements

* `lem711_right_outerC`, `lem711_left_outerC`: the one-sided derivatives of `y`.
* `lem711_right_innerC`, `lem711_left_innerC`: the one-sided derivatives of `q`.
* `lem711`: the combined statement on the printed ranges.
* `lem711_hasDerivAt_wθ`, `lem711_inv_one_add_cos`: `w' = (v_α + v_β)/(1 + c)` and
  `(1 + c)⁻¹ = τ/s`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-- The derivative of `w(t) = (u_α + u_β)/(1 + c)` (Lemma 2.4.2). -/
theorem lem711_hasDerivAt_wθ (θ t : ℝ) :
    HasDerivAt (wθ θ) ((1 + cos θ)⁻¹ • (v (al θ t) + v (be t))) t := by
  have ha : HasDerivAt (fun s => u (al θ s)) (v (al θ t)) t :=
    (hasDerivAt_u (al θ t)).comp_add_const t (π / 2 - θ)
  have hb : HasDerivAt (fun s => u (be s)) (v (be t)) t :=
    (hasDerivAt_u (be t)).comp_add_const t (π / 2)
  exact (ha.add hb).const_smul (1 + cos θ)⁻¹

/-- `(1 + c)⁻¹ = τ/s` when `sin θ > 0` and `1 + cos θ > 0` (e.g. `0 < θ < π`). -/
theorem lem711_inv_one_add_cos (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) :
    (1 + cos θ)⁻¹ = tan (θ / 2) / sin θ := by
  have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have h3 : 1 + cos θ = 2 * cos (θ / 2) ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, cos_two_mul]; ring_nf
  have hcos : cos (θ / 2) ≠ 0 := by
    intro h0; rw [h3, h0] at hc; norm_num at hc
  have hsin : sin (θ / 2) ≠ 0 := by
    intro h0; rw [h2, h0] at hs; norm_num at hs
  rw [tan_eq_sin_div_cos, h2, h3]
  field_simp

theorem lem711_sin_pos (h0 : 0 < θ) (hπ : θ < π) : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ

theorem lem711_one_add_cos_pos (h0 : 0 < θ) (hπ : θ < π) : 0 < 1 + cos θ := by
  have : -1 < cos θ := by
    rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
  linarith

/-- The algebra behind Lemma 7.1.1: differentiating `y = (b v_α − a v_β)/s` with tangential
contact coordinates `a' = c_α · v_α`, `b' = c_β · v_β` gives `(g v_α + f v_β)/s` with
`f = (y − c_α) · v_α`, `g = (c_β − y) · v_β`. -/
theorem lem711_alg (hs : sin θ ≠ 0) (cα cβ : ℝ²) (t : ℝ) :
    (sin θ)⁻¹ • ((supportFn K (be t) • -u (al θ t) + ⟪cβ, v (be t)⟫ • v (al θ t)) -
        (supportFn K (al θ t) • -u (be t) + ⟪cα, v (al θ t)⟫ • v (be t))) =
      (sin θ)⁻¹ • (⟪cβ - outerC θ K t, v (be t)⟫ • v (al θ t) +
        ⟪outerC θ K t - cα, v (al θ t)⟫ • v (be t)) := by
  congr 1
  refine eq_of_inner_u_eq_two (a := al θ t) (b := be t)
    (by rw [show be t - al θ t = θ by simp only [al, be]; ring]; exact hs) ?_ ?_
  · simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left,
      inner_outerC_v_al hs, inner_outerC_v_be hs,
      inner_u_u, inner_v_u, inner_v_be_u_al, inner_u_be_u_al, RCLike.conj_to_real]
    field_simp
    ring
  · simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left,
      inner_outerC_v_al hs, inner_outerC_v_be hs,
      inner_u_u, inner_v_u, inner_v_al_u_be, inner_u_al_u_be, RCLike.conj_to_real]
    field_simp
    ring

/-- The support data have right derivatives `v⁺ · v` (Corollary 2.3.3), along `φ = t + c`. -/
theorem lem711_right_supp (hK : IsCompact K) (hne : K.Nonempty) (c t : ℝ) :
    HasDerivWithinAt (fun s => supportFn K (s + c)) ⟪vtxP K (t + c), v (t + c)⟫ (Ici t) t := by
  have hR := hasDerivWithinAt_Ioi_iff_Ici.1 (hasDerivWithinAt_supportFn_Ioi hK hne (t + c))
  have hcomp : HasDerivWithinAt (fun s => s + c) 1 (Ici t) t :=
    ((hasDerivAt_id t).add_const c).hasDerivWithinAt
  rw [inner_vtxP_v]
  simpa [Function.comp_def] using
    hR.comp t hcomp (fun s hs => by simp only [mem_Ici] at hs ⊢; linarith)

/-- The support data have left derivatives `v⁻ · v` (Corollary 2.3.3), along `φ = t + c`. -/
theorem lem711_left_supp (hK : IsCompact K) (hne : K.Nonempty) (c t : ℝ) :
    HasDerivWithinAt (fun s => supportFn K (s + c)) ⟪vtxM K (t + c), v (t + c)⟫ (Iic t) t := by
  have hL := hasDerivWithinAt_Iio_iff_Iic.1 (hasDerivWithinAt_supportFn_Iio hK hne (t + c))
  have hcomp : HasDerivWithinAt (fun s => s + c) 1 (Iic t) t :=
    ((hasDerivAt_id t).add_const c).hasDerivWithinAt
  rw [inner_vtxM_v]
  simpa [Function.comp_def] using
    hL.comp t hcomp (fun s hs => by simp only [mem_Iic] at hs ⊢; linarith)

/-- The derivative of `y` from one-sided derivatives `a'`, `b'` of the support data. -/
theorem lem711_outerC_of {s : Set ℝ} {t : ℝ} {a' b' : ℝ}
    (ha : HasDerivWithinAt (fun r => supportFn K (al θ r)) a' s t)
    (hb : HasDerivWithinAt (fun r => supportFn K (be r)) b' s t) :
    HasDerivWithinAt (outerC θ K)
      ((sin θ)⁻¹ • ((supportFn K (be t) • -u (al θ t) + b' • v (al θ t)) -
        (supportFn K (al θ t) • -u (be t) + a' • v (be t)))) s t := by
  have hva : HasDerivWithinAt (fun r => v (al θ r)) (-u (al θ t)) s t :=
    ((hasDerivAt_v (al θ t)).comp_add_const t (π / 2 - θ)).hasDerivWithinAt
  have hvb : HasDerivWithinAt (fun r => v (be r)) (-u (be t)) s t :=
    ((hasDerivAt_v (be t)).comp_add_const t (π / 2)).hasDerivWithinAt
  exact ((hb.smul hva).sub (ha.smul hvb)).const_smul (sin θ)⁻¹

/-- **Lemma 7.1.1**: the right derivative `∂⁺y = (g⁺ v_α + f⁺ v_β)/s`. -/
theorem lem711_right_outerC (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivWithinAt (outerC θ K)
      ((sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFp θ K t • v (be t))) (Ici t) t := by
  have h : HasDerivWithinAt (outerC θ K)
      ((sin θ)⁻¹ • ((supportFn K (be t) • -u (al θ t) + ⟪vtxP K (be t), v (be t)⟫ • v (al θ t)) -
        (supportFn K (al θ t) • -u (be t) + ⟪vtxP K (al θ t), v (al θ t)⟫ • v (be t)))) (Ici t) t :=
    lem711_outerC_of (θ := θ) (lem711_right_supp hK hne (π / 2 - θ) t)
      (lem711_right_supp hK hne (π / 2) t)
  rw [lem711_alg hs] at h
  exact h

/-- **Lemma 7.1.1**: the left derivative `∂⁻y = (g⁻ v_α + f⁻ v_β)/s`. -/
theorem lem711_left_outerC (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivWithinAt (outerC θ K)
      ((sin θ)⁻¹ • (armGm θ K t • v (al θ t) + armFm θ K t • v (be t))) (Iic t) t := by
  have h : HasDerivWithinAt (outerC θ K)
      ((sin θ)⁻¹ • ((supportFn K (be t) • -u (al θ t) + ⟪vtxM K (be t), v (be t)⟫ • v (al θ t)) -
        (supportFn K (al θ t) • -u (be t) + ⟪vtxM K (al θ t), v (al θ t)⟫ • v (be t)))) (Iic t) t :=
    lem711_outerC_of (θ := θ) (lem711_left_supp hK hne (π / 2 - θ) t)
      (lem711_left_supp hK hne (π / 2) t)
  rw [lem711_alg hs] at h
  exact h

/-- From `y' = (g v_α + f v_β)/s` to `q' = ((g − τ) v_α + (f − τ) v_β)/s`. -/
theorem lem711_innerC_of (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) {s : Set ℝ} {t f g : ℝ}
    (hy : HasDerivWithinAt (outerC θ K) ((sin θ)⁻¹ • (g • v (al θ t) + f • v (be t))) s t) :
    HasDerivWithinAt (innerC θ K)
      ((sin θ)⁻¹ • ((g - tan (θ / 2)) • v (al θ t) + (f - tan (θ / 2)) • v (be t))) s t := by
  have h1 := hy.sub (lem711_hasDerivAt_wθ θ t).hasDerivWithinAt
  refine h1.congr_deriv ?_
  rw [lem711_inv_one_add_cos hs hc, div_eq_mul_inv, mul_comm, mul_smul]
  simp only [smul_add, sub_smul, smul_sub]
  abel

/-- **Lemma 7.1.1**: the right derivative `∂⁺q = ((g⁺ − τ) v_α + (f⁺ − τ) v_β)/s`. -/
theorem lem711_right_innerC (hK : IsCompact K) (hne : K.Nonempty) (h0 : 0 < θ) (hπ : θ < π)
    (t : ℝ) :
    HasDerivWithinAt (innerC θ K)
      ((sin θ)⁻¹ • ((armGp θ K t - tan (θ / 2)) • v (al θ t) +
        (armFp θ K t - tan (θ / 2)) • v (be t))) (Ici t) t :=
  lem711_innerC_of (lem711_sin_pos h0 hπ) (lem711_one_add_cos_pos h0 hπ)
    (lem711_right_outerC hK hne (lem711_sin_pos h0 hπ).ne' t)

/-- **Lemma 7.1.1**: the left derivative `∂⁻q = ((g⁻ − τ) v_α + (f⁻ − τ) v_β)/s`. -/
theorem lem711_left_innerC (hK : IsCompact K) (hne : K.Nonempty) (h0 : 0 < θ) (hπ : θ < π)
    (t : ℝ) :
    HasDerivWithinAt (innerC θ K)
      ((sin θ)⁻¹ • ((armGm θ K t - tan (θ / 2)) • v (al θ t) +
        (armFm θ K t - tan (θ / 2)) • v (be t))) (Iic t) t :=
  lem711_innerC_of (lem711_sin_pos h0 hπ) (lem711_one_add_cos_pos h0 hπ)
    (lem711_left_outerC hK hne (lem711_sin_pos h0 hπ).ne' t)

/-- **Lemma 7.1.1** (Corners), as printed: for a compact nonempty `K` and `0 < θ < π`, `y_K` and
`q_K` have right derivatives on `[0, ω)` and left derivatives on `(0, ω]`, given by
`∂^± y = (g^± v_α + f^± v_β)/s` and `∂^± q = ((g^± − τ) v_α + (f^± − τ) v_β)/s`. (The
hypothesis `ω ≤ θ` of Section 7.1 is not needed.) -/
theorem lem711 (hK : IsCompact K) (hne : K.Nonempty) (h0 : 0 < θ) (hπ : θ < π) :
    (∀ t ∈ Ico 0 ω,
      HasDerivWithinAt (outerC θ K)
        ((sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFp θ K t • v (be t))) (Ici t) t ∧
      HasDerivWithinAt (innerC θ K)
        ((sin θ)⁻¹ • ((armGp θ K t - tan (θ / 2)) • v (al θ t) +
          (armFp θ K t - tan (θ / 2)) • v (be t))) (Ici t) t) ∧
    (∀ t ∈ Ioc 0 ω,
      HasDerivWithinAt (outerC θ K)
        ((sin θ)⁻¹ • (armGm θ K t • v (al θ t) + armFm θ K t • v (be t))) (Iic t) t ∧
      HasDerivWithinAt (innerC θ K)
        ((sin θ)⁻¹ • ((armGm θ K t - tan (θ / 2)) • v (al θ t) +
          (armFm θ K t - tan (θ / 2)) • v (be t))) (Iic t) t) :=
  ⟨fun t _ => ⟨lem711_right_outerC hK hne (lem711_sin_pos h0 hπ).ne' t,
      lem711_right_innerC hK hne h0 hπ t⟩,
    fun t _ => ⟨lem711_left_outerC hK hne (lem711_sin_pos h0 hπ).ne' t,
      lem711_left_innerC hK hne h0 hπ t⟩⟩

end AngledSofa.Paper
