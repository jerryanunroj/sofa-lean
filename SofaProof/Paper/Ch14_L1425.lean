import SofaProof.Paper.Ch14_D1412

/-!
# Lemma 14.2.5 (Convexity of the teardrop)

**Lemma 14.2.5.** "The teardrop is a convex body with the supporting normals of Lemma 14.2.4."

The teardrop is the region enclosed by the curve of Definition 14.1.2 (`D1412.tearEnclosed θ`),
which equals the specification's `teardrop θ` (`D1412.teardrop_eq_tearEnclosed`). The supporting
normals of Lemma 14.2.4 are the outward normals `e₁(t)` at `A(t)`, `e₂(t)` at `C(t)` and
`−(ϱ_A e₁ + ϱ_C e₂)(t)` at `q(t)`, for `t ∈ [0, γ]`.

Standing range: `π/2 ≤ θ < π` (`Teardrop.Angle θ`), as in Section 14.1.

## Proof

As printed: take `κ = γ` in Lemma 14.2.4 (`L1424B.lemma_14_2_4_full`) with `P^±` the midpoints
of the horizontal edges; its hypotheses hold by `D1412.hyp_teardrop` (Lemmas 14.1.6, 14.1.7,
14.2.3 and `ϱ_A + ϱ_C ≥ 2/(2 + c)`).
-/

noncomputable section

namespace AngledSofa.Paper.L1425

open Real Set Sofa AngledSofa.Obtuse AngledSofa.Teardrop AngledSofa.Paper.D1412
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-- The normal `−(ϱ_A e₁ + ϱ_C e₂)(t)` at `q(t)` is nonzero for `t ∈ [0, γ]`: its first
coordinate is `−(ϱ_A sin(θ + t) + ϱ_C sin t) < 0`. -/
theorem qNormal_ne_zero (h : Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    -(ρA θ t • e1 θ t + ρC θ t • e2 t) ≠ 0 := by
  have H := hyp_teardrop h
  intro h0
  have hc := congrArg (fun z : ℝ² => z 0) h0
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_zero, e2_zero,
    PiLp.zero_apply, neg_eq_zero] at hc
  have hA := H.posA t ht
  have hC := H.posC t ht
  have h1 := H.sin_theta_add_nonneg ht
  have h2 := H.sin_nonneg' ht
  rcases eq_or_lt_of_le ht.1 with h3 | h3
  · subst h3
    simp only [add_zero, sin_zero, mul_zero] at hc
    nlinarith [h.sin_pos]
  · have h4 : 0 < sin t := sin_pos_of_pos_of_lt_pi h3 (by linarith [ht.2, h.ge, pi_pos])
    nlinarith [mul_nonneg hA.le h1, mul_pos hC h4]

/-- **Lemma 14.2.5** (Convexity of the teardrop), as printed. For `π/2 ≤ θ < π`, the teardrop
`T_θ` (the region enclosed by the curve of Definition 14.1.2, `tearEnclosed θ`) is a convex body
(compact, convex, with nonempty interior), bounded by that curve (`∂T_θ = Γ`), with the
supporting normals of Lemma 14.2.4: for every `t ∈ [0, γ]`, the points `A(t)`, `C(t)`, `q(t)`
lie in `T_θ` and the nonzero vectors `e₁(t)`, `e₂(t)`, `−(ϱ_A e₁ + ϱ_C e₂)(t)` are outward
normals of supporting lines there. -/
theorem lemma_14_2_5 (h : Angle θ) :
    IsCompact (tearEnclosed θ) ∧ Convex ℝ (tearEnclosed θ) ∧
      (interior (tearEnclosed θ)).Nonempty ∧ frontier (tearEnclosed θ) = tearBoundary θ ∧
      (∀ t ∈ Icc 0 (π - θ), e1 θ t ≠ 0 ∧ A θ t ∈ tearEnclosed θ ∧
        ∀ z ∈ tearEnclosed θ, ⟪z - A θ t, e1 θ t⟫ ≤ 0) ∧
      (∀ t ∈ Icc 0 (π - θ), e2 t ≠ 0 ∧ C θ t ∈ tearEnclosed θ ∧
        ∀ z ∈ tearEnclosed θ, ⟪z - C θ t, e2 t⟫ ≤ 0) ∧
      (∀ t ∈ Icc 0 (π - θ), -(ρA θ t • e1 θ t + ρC θ t • e2 t) ≠ 0 ∧ q θ t ∈ tearEnclosed θ ∧
        ∀ z ∈ tearEnclosed θ, ⟪z - q θ t, -(ρA θ t • e1 θ t + ρC θ t • e2 t)⟫ ≤ 0) := by
  obtain ⟨hfr, hK, hcv, hint, hA, hC, hq⟩ := L1424B.lemma_14_2_4_full (hyp_teardrop h)
  rw [← tearBoundary_eq_curve] at hfr
  rw [← teardrop_eq_tearEnclosed h, teardrop_eq_body h]
  have mem : ∀ {z}, z ∈ L1424.curve (π - θ) (A θ) (C θ) (q θ) (tearPm θ) (tearPp θ) →
      z ∈ L1424.body (π - θ) (A θ) (C θ) (q θ) (tearPm θ) (tearPp θ) :=
    fun hz => subset_convexHull ℝ _ hz
  refine ⟨hK, hcv, hint, hfr,
    fun t ht => ⟨L1424.e1_ne_zero θ t, mem (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))), hA t ht⟩,
    fun t ht => ⟨L1424.e2_ne_zero t, mem (Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)))),
      hC t ht⟩,
    fun t ht => ⟨qNormal_ne_zero h ht, mem ?_, hq t ht⟩⟩
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩)))))

/-- **Lemma 14.2.5** for the specification's `teardrop θ` (the same set,
`D1412.teardrop_eq_tearEnclosed`). -/
theorem lemma_14_2_5_teardrop (h : Angle θ) :
    IsCompact (teardrop θ) ∧ Convex ℝ (teardrop θ) ∧
      (interior (teardrop θ)).Nonempty ∧ frontier (teardrop θ) = tearBoundary θ ∧
      (∀ t ∈ Icc 0 (π - θ), e1 θ t ≠ 0 ∧ A θ t ∈ teardrop θ ∧
        ∀ z ∈ teardrop θ, ⟪z - A θ t, e1 θ t⟫ ≤ 0) ∧
      (∀ t ∈ Icc 0 (π - θ), e2 t ≠ 0 ∧ C θ t ∈ teardrop θ ∧
        ∀ z ∈ teardrop θ, ⟪z - C θ t, e2 t⟫ ≤ 0) ∧
      (∀ t ∈ Icc 0 (π - θ), -(ρA θ t • e1 θ t + ρC θ t • e2 t) ≠ 0 ∧ q θ t ∈ teardrop θ ∧
        ∀ z ∈ teardrop θ, ⟪z - q θ t, -(ρA θ t • e1 θ t + ρC θ t • e2 t)⟫ ≤ 0) := by
  rw [teardrop_eq_tearEnclosed h]; exact lemma_14_2_5 h

end AngledSofa.Paper.L1425
