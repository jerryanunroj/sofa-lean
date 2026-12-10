import SofaProof.Obtuse.PatternI.C2076Len1

/-!
# The length–measure identity, part 3: the lower bound on a short closed piece

For `s ≤ t < s + π/2`, the piece `C = ⋃_{φ ∈ [s, t]} e_K(φ)` of the boundary of a convex body
satisfies

  `H¹(C) ≥ (cos δ − δ tan δ) (σ_K((s, t]) + |e(s)|)`,   `δ = t − s`

(`hausdorffMeasure_normSet_Icc_ge`). The projection `p ↦ ⟪p, v_t⟫` is `1`-Lipschitz and maps `C`
onto an interval containing `[⟪v⁻(s), v_t⟫, ⟪v⁺(t), v_t⟫]`: the function `φ ↦ ⟪v⁺(φ), v_t⟫` is
nondecreasing on `[s, t]` and the edges fill its jumps. The length of that interval is
`⟪v⁺(t) − v⁺(s), v_t⟫ + |e(s)| cos δ`, which the two-sided estimates of Baek's Chapter 5
(`arcFn_sub_le`) bound below.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Filter Topology MeasureTheory Sofa
open scoped EuclideanGeometry RealInnerProductSpace ENNReal NNReal

variable {K : Set ℝ²}

/-- The projection `p ↦ ⟪p, v_t⟫`. -/
def projV (t : ℝ) (p : ℝ²) : ℝ := ⟪p, v t⟫

theorem lipschitz_projV (t : ℝ) : LipschitzWith 1 (projV t) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, projV, projV, ← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_v, mul_one]

section
variable (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K) {s t : ℝ} (hst : s ≤ t)
  (hδ : t - s < π / 2)
include hK hne hcv hst hδ

theorem projV_vtxP_mono {φ₁ φ₂ : ℝ} (h1 : s ≤ φ₁) (h12 : φ₁ ≤ φ₂) (h2 : φ₂ ≤ t) :
    projV t (vtxP K φ₁) ≤ projV t (vtxP K φ₂) := by
  have := inner_vtxP_mono hK hne (ψ := t + π / 2) h12 (by linarith) (by linarith [pi_pos])
  rwa [u_add_pi_div_two] at this

/-- The projection of the piece contains `[⟪v⁻(s), v_t⟫, ⟪v⁺(t), v_t⟫]`. -/
theorem Icc_subset_projV_image :
    Icc (projV t (vtxM K s)) (projV t (vtxP K t)) ⊆ projV t '' normSet K (Icc s t) := by
  intro x hx
  set S : Set ℝ := {φ ∈ Icc s t | x ≤ projV t (vtxP K φ)}
  have htS : t ∈ S := ⟨⟨hst, le_rfl⟩, hx.2⟩
  have hbdd : BddBelow S := ⟨s, fun _ h => h.1.1⟩
  set φ := sInf S
  have hφ : φ ∈ Icc s t := ⟨le_csInf ⟨t, htS⟩ fun _ h => h.1.1, csInf_le hbdd htS⟩
  -- `x ≤ ⟪v⁺(φ), v_t⟫`
  have hF : x ≤ projV t (vtxP K φ) := by
    rcases eq_or_lt_of_le hφ.2 with h | h
    · rw [h]; exact hx.2
    have hev : ∀ᶠ r in 𝓝[>] φ, x ≤ projV t (vtxP K r) := by
      filter_upwards [Ioo_mem_nhdsGT h] with r hr
      obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hr.1
      exact hy.2.trans
        (projV_vtxP_mono hK hne hcv hst hδ hy.1.1 hyr.le hr.2.le)
    exact ge_of_tendsto ((tendsto_vtxP_right hK hne φ).inner tendsto_const_nhds) hev
  -- `⟪v⁻(φ), v_t⟫ ≤ x`
  have hG : projV t (vtxM K φ) ≤ x := by
    rcases eq_or_lt_of_le hφ.1 with h | h
    · rw [← h]; exact hx.1
    have hev : ∀ᶠ r in 𝓝[<] φ, projV t (vtxP K r) ≤ x := by
      filter_upwards [Ioo_mem_nhdsLT h] with r hr
      by_contra hn
      push Not at hn
      have := csInf_le hbdd ⟨⟨hr.1.le, hr.2.le.trans hφ.2⟩, hn.le⟩
      linarith [hr.2]
    exact le_of_tendsto ((tendsto_vtxP_left hK hne φ).inner tendsto_const_nhds) hev
  -- a point of the edge `e(φ)` with projection `x`
  have hseg : segment ℝ (vtxM K φ) (vtxP K φ) ⊆ normSet K (Icc s t) := by
    intro p hp
    rw [← edge_eq_segment hK hne hcv] at hp
    exact mem_normSet.2 ⟨φ, hφ, hp⟩
  rcases eq_or_lt_of_le (hG.trans hF) with he | hlt
  · refine ⟨vtxP K φ, hseg (right_mem_segment _ _ _), ?_⟩
    linarith
  · set g := projV t (vtxM K φ)
    set f := projV t (vtxP K φ)
    set c := (x - g) / (f - g)
    have hfg : 0 < f - g := by linarith
    have hc0 : 0 ≤ c := div_nonneg (by linarith) hfg.le
    have hc1 : c ≤ 1 := (div_le_one hfg).2 (by linarith)
    refine ⟨(1 - c) • vtxM K φ + c • vtxP K φ,
      hseg ⟨1 - c, c, by linarith, hc0, by ring, rfl⟩, ?_⟩
    have e : projV t ((1 - c) • vtxM K φ + c • vtxP K φ) = (1 - c) * g + c * f := by
      simp only [projV, inner_add_left, inner_smul_left, conj_trivial, g, f]
    rw [e]
    have : c * (f - g) = x - g := div_mul_cancel₀ _ hfg.ne'
    linarith

/-- The length of the projected interval. -/
theorem projV_sub_ge :
    (cos (t - s) - (t - s) * tan (t - s)) * (arcFn K t - arcFn K s + edgeLength K s) ≤
      projV t (vtxP K t) - projV t (vtxM K s) := by
  have hle := arcFn_sub_le hK hne hst hδ
  have hσ : 0 ≤ arcFn K t - arcFn K s := by linarith [arcFn_mono hK hne hst]
  have hℓ := edgeLength_nonneg hK hne s
  have hM : vtxM K s = vtxP K s - edgeLength K s • v s := by
    rw [← vtxP_sub_vtxM]; abel
  have e : projV t (vtxP K t) - projV t (vtxM K s) =
      ⟪vtxP K t - vtxP K s, v t⟫ + edgeLength K s * cos (t - s) := by
    simp only [projV, hM, inner_sub_left, inner_smul_left, conj_trivial, inner_v_v_eq_cos]
    ring
  rw [e]
  have htan : 0 ≤ tan (t - s) :=
    tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  have hcos : cos (t - s) ≤ 1 := cos_le_one _
  have hdt : 0 ≤ (t - s) * tan (t - s) := mul_nonneg (by linarith) htan
  nlinarith

/-- **The lower bound on a short closed piece.** -/
theorem hausdorffMeasure_normSet_Icc_ge :
    ENNReal.ofReal ((cos (t - s) - (t - s) * tan (t - s)) *
        (arcFn K t - arcFn K s + edgeLength K s)) ≤
      Measure.hausdorffMeasure 1 (normSet K (Icc s t)) := by
  calc ENNReal.ofReal ((cos (t - s) - (t - s) * tan (t - s)) *
        (arcFn K t - arcFn K s + edgeLength K s))
      ≤ ENNReal.ofReal (projV t (vtxP K t) - projV t (vtxM K s)) :=
        ENNReal.ofReal_le_ofReal (projV_sub_ge hK hne hcv hst hδ)
    _ = volume (Icc (projV t (vtxM K s)) (projV t (vtxP K t))) := (Real.volume_Icc).symm
    _ ≤ volume (projV t '' normSet K (Icc s t)) :=
        measure_mono (Icc_subset_projV_image hK hne hcv hst hδ)
    _ = Measure.hausdorffMeasure 1 (projV t '' normSet K (Icc s t)) := by
        rw [hausdorffMeasure_real]
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * Measure.hausdorffMeasure 1 (normSet K (Icc s t)) :=
        (lipschitz_projV t).hausdorffMeasure_image_le zero_le_one _
    _ = Measure.hausdorffMeasure 1 (normSet K (Icc s t)) := by
        rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul]

end

end AngledSofa.Obtuse.PatternI.C2076
