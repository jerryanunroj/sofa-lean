import SofaProof.Paper.Ch17Lem1751

/-!
# Lemma 17.5.1: non-vacuity and the exact boundary of `K_d`

Two supplements to `Ch17Lem1751.lean`.

* `isSmoothCap_const`: for every `π/2 < θ < π` the constant data `a = b = 1/2` form a smooth
  cap (Section 17.5.1). Here `ρ₁ = ρ₂ = 1/2`, `A(t) = e₁(t)/2`, `C(t) = e₂(t)/2`,
  `V = (1/(2s), 0)`, and both tip multiples equal `−c/(2s) > 0`. So the hypotheses of
  Lemma 17.5.1 are satisfiable.
* `frontier_capD`: the boundary of `K_d` is exactly the curve of Lemma 17.5.1, that is, the
  lower half-line, the arc `C`, the segments `[C(γ), V]` and `[V, A(0)]`, the arc `A`, and
  the upper half-line. `K_d` contains the half-strip `H ∩ {z₁ ≤ x₀}` for very negative `x₀`
  (`capD_eq`), so it has no left boundary and nothing beyond the paper's curve is needed.
  The inclusion of the curve in the boundary is `curve_subset_frontier`. For the reverse,
  a point strictly between the two lines and strictly left of the right boundary is
  interior (`mem_interior_capD`): it lies inside a triangle spanned by a right-boundary point
  and two far-left points on the two lines.

## Main results

* `AngledSofa.Obtuse.Lem1751.isSmoothCap_const`
* `AngledSofa.Obtuse.Lem1751.frontier_capD`
* `AngledSofa.Obtuse.Lem1751.mem_interior_capD`
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Obtuse.Lem1751

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace

/-- **Non-vacuity of Lemma 17.5.1.** For `π/2 < θ < π`, the constant data `a = b = 1/2` form a
smooth cap. -/
theorem isSmoothCap_const {θ : ℝ} (hθ0 : π / 2 < θ) (hθ1 : θ < π) :
    IsSmoothCap θ (fun _ => 1 / 2) (fun _ => 1 / 2) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ0 (by linarith [pi_pos])
  have h1 : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hl : 0 ≤ -cos θ / (2 * sin θ) := div_nonneg (by linarith) (by linarith)
  refine ⟨contDiff_const, contDiff_const, rfl, rfl, fun t _ => by simp, fun t _ => by simp,
    ⟨-cos θ / (2 * sin θ), hl, ?_⟩, ⟨-cos θ / (2 * sin θ), hl, ?_⟩⟩
  · ext i; fin_cases i
    · simp [Tip.AH, Tip.Av, tipV, v1]
      field_simp
      linear_combination (2 : ℝ) * h1
    · simp [Tip.AH, Tip.Av, tipV, v1]
      field_simp
  · ext i; fin_cases i
    · simp [Tip.CH, Tip.Cv, tipV, v2, sin_pi_sub, cos_pi_sub]
      field_simp
      linear_combination (-2 : ℝ) * h1
    · simp [Tip.CH, Tip.Cv, tipV, v2, sin_pi_sub, cos_pi_sub]
      field_simp


/-- A coordinate difference is at most the Euclidean distance. -/
theorem abs_coord_le_dist (w z : ℝ²) (i : Fin 2) : |w i - z i| ≤ dist w z := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  fin_cases i
  · exact Real.abs_le_sqrt (by simp; nlinarith [sq_nonneg (w 1 - z 1)])
  · exact Real.abs_le_sqrt (by simp; nlinarith [sq_nonneg (w 0 - z 0)])

section Frontier

variable {θ : ℝ} {a b : ℝ → ℝ} (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hd : IsSmoothCap θ a b)
include hθ0 hθ1 hd

/-- Moving a point of `K_d` to the left within `H` stays in `K_d`. -/
theorem mem_capD_of_le {Q w : ℝ²} (hQ : Q ∈ capD θ a b) (hw : w ∈ Hc) (h1 : w 1 = Q 1)
    (h0 : w 0 ≤ Q 0) : w ∈ capD θ a b := by
  have hQ' := (Set.ext_iff.1 (capD_eq hθ0 hθ1 hd) Q).1 hQ
  refine (Set.ext_iff.1 (capD_eq hθ0 hθ1 hd) w).2 ⟨hw, ?_⟩
  rw [h1]; exact h0.trans hQ'.2

/-- A point of `H` strictly between the two lines and strictly to the left of the right
boundary is an interior point of `K_d`. -/
theorem mem_interior_capD {z : ℝ²} (hz : |z 1| < 1 / 2) (hx : z 0 < xK (capD θ a b) (z 1)) :
    z ∈ interior (capD θ a b) := by
  obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
  obtain ⟨P, hP, e⟩ := exists_rightBdry hθ0 hθ1 hd (h := z 1) ⟨hz1.le, hz2.le⟩
  have hPx := xK_rightBdry hθ0 hθ1 hd hP
  rw [e] at hPx
  rw [hPx] at hx
  have hPK := rightBdry_subset_capD hθ0 hθ1 hd hP
  set L := min (z 0) (min (Tip.AH θ a (π - θ) 0) (Tip.CH b 0 0)) with hL
  have hLz : L ≤ z 0 := min_le_left _ _
  have hLA : L ≤ Tip.AH θ a (π - θ) 0 := (min_le_right _ _).trans (min_le_left _ _)
  have hLC : L ≤ Tip.CH b 0 0 := (min_le_right _ _).trans (min_le_right _ _)
  have hU : (!₂[L, 1 / 2] : ℝ²) ∈ capD θ a b := by
    have : (!₂[L, 1 / 2] : ℝ²) ∈ upperRay θ a := ⟨by simp, by simpa using hLA⟩
    rw [← capD_inter_upper hθ0 hθ1 hd] at this; exact this.1
  have hD : (!₂[L, -(1 / 2)] : ℝ²) ∈ capD θ a b := by
    have : (!₂[L, -(1 / 2)] : ℝ²) ∈ lowerRay b := ⟨by simp, by simpa using hLC⟩
    rw [← capD_inter_lower hθ0 hθ1 hd] at this; exact this.1
  set δ := P 0 - z 0 with hδ
  set M := P 0 - L with hM
  set m := min (1 / 2 - z 1) (z 1 + 1 / 2) with hm
  have hδ0 : 0 < δ := by linarith
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hm1 : m ≤ 1 / 2 - z 1 := min_le_left _ _
  have hm2 : m ≤ z 1 + 1 / 2 := min_le_right _ _
  set ε := min (m / 2) (δ * m / (m + M)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (div_pos (mul_pos hδ0 hm0) (by linarith))
  have hεm : ε ≤ m / 2 := min_le_left _ _
  have hεδ : ε * (m + M) ≤ δ * m := by
    have := min_le_right (m / 2) (δ * m / (m + M))
    rw [← hε, le_div_iff₀ (by linarith)] at this; exact this
  -- the key step: a convex combination of `P` and a far-left point `Y` on a line
  have key : ∀ (Y : ℝ²) (lam : ℝ) (w : ℝ²), Y ∈ capD θ a b → Y 0 = L → 0 ≤ lam →
      lam ≤ 1 → lam * m ≤ ε → w ∈ Hc → w 1 = (1 - lam) * z 1 + lam * Y 1 →
      w 0 < z 0 + ε → w 0 ∈ Set.Iic ((1 - lam) * P 0 + lam * L) → w ∈ capD θ a b := by
    intro Y lam w hY hY0 h0 h1 _ hw hw1 _ hw0
    have hQ : (1 - lam) • P + lam • Y ∈ capD θ a b :=
      convex_capD θ a b hPK hY (by linarith) h0 (by ring)
    refine mem_capD_of_le hθ0 hθ1 hd hQ hw ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e]; exact hw1
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hY0]; exact hw0
  refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ε, hε0, fun w hw => ?_⟩)
  have hdw := Metric.mem_ball.1 hw
  have h0 := abs_lt.1 ((abs_coord_le_dist w z 0).trans_lt hdw)
  have h1 := abs_lt.1 ((abs_coord_le_dist w z 1).trans_lt hdw)
  have hwH : w ∈ Hc := ⟨by linarith [h1.1], by linarith [h1.2]⟩
  -- the bound `lam * M ≤ δ − ε` from `lam * m ≤ ε`
  have hbd : ∀ lam : ℝ, 0 ≤ lam → lam * m ≤ ε → lam * M ≤ δ - ε := by
    intro lam hl hlm
    have : lam * M * m ≤ (δ - ε) * m := by nlinarith
    exact le_of_mul_le_mul_right this hm0
  rcases le_total (z 1) (w 1) with hh | hh
  · set lam := (w 1 - z 1) / (1 / 2 - z 1) with hlam
    have hden : 0 < 1 / 2 - z 1 := by linarith
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
    have hlm' : lam * (1 / 2 - z 1) = w 1 - z 1 := div_mul_cancel₀ _ hden.ne'
    have hlm : lam * m ≤ ε := by nlinarith
    have hl1 : lam ≤ 1 := by nlinarith
    have hb := hbd lam hl0 hlm
    have hLM : lam * M = lam * P 0 - lam * L := by rw [hM]; ring
    refine key _ lam w hU (by simp) hl0 hl1 hlm hwH ?_ (by linarith) ?_
    · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination (-1 : ℝ) * hlm'
    · show w 0 ≤ _; linarith
  · set lam := (z 1 - w 1) / (z 1 + 1 / 2) with hlam
    have hden : 0 < z 1 + 1 / 2 := by linarith
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
    have hlm' : lam * (z 1 + 1 / 2) = z 1 - w 1 := div_mul_cancel₀ _ hden.ne'
    have hlm : lam * m ≤ ε := by nlinarith
    have hl1 : lam ≤ 1 := by nlinarith
    have hb := hbd lam hl0 hlm
    have hLM : lam * M = lam * P 0 - lam * L := by rw [hM]; ring
    refine key _ lam w hD (by simp) hl0 hl1 hlm hwH ?_ (by linarith) ?_
    · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination hlm'
    · show w 0 ≤ _; linarith

/-- **The boundary of `K_d` is exactly the curve of Lemma 17.5.1**: the lower half-line
`{z₂ = −1/2, z₁ ≤ C(0)₁}`, the right boundary `C ∪ [C(γ), V] ∪ [V, A(0)] ∪ A`, and the upper
half-line `{z₂ = 1/2, z₁ ≤ A(γ)₁}`. -/
theorem frontier_capD :
    frontier (capD θ a b) = lowerRay b ∪ rightBdry θ a b ∪ upperRay θ a := by
  refine Subset.antisymm (fun z hz => ?_) (curve_subset_frontier hθ0 hθ1 hd)
  have hzK : z ∈ capD θ a b := (isClosed_capD θ a b).closure_eq ▸ hz.1
  have hzH := hzK.1
  rcases hzH.1.eq_or_lt with h1 | h1
  · left; left
    rw [← capD_inter_lower hθ0 hθ1 hd]; exact ⟨hzK, h1.symm⟩
  rcases hzH.2.eq_or_lt with h2 | h2
  · right
    rw [← capD_inter_upper hθ0 hθ1 hd]; exact ⟨hzK, h2⟩
  have hle := ((Set.ext_iff.1 (capD_eq hθ0 hθ1 hd) z).1 hzK).2
  rcases hle.eq_or_lt with heq | hlt
  · obtain ⟨P, hP, e⟩ := exists_rightBdry hθ0 hθ1 hd (h := z 1) ⟨h1.le, h2.le⟩
    have hPx := xK_rightBdry hθ0 hθ1 hd hP
    rw [e, ← heq] at hPx
    have : z = P := by rw [← eta2 z, ← eta2 P, hPx, e]
    left; right; rw [this]; exact hP
  · exact absurd (mem_interior_capD hθ0 hθ1 hd (abs_lt.2 ⟨h1, h2⟩) hlt) hz.2

end Frontier

end AngledSofa.Obtuse.Lem1751
