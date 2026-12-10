import SofaProof.Obtuse.PartialII.PsiKMode

/-!
# Lemma 17.7.2: signs of the endpoint coefficients

Lemma 17.7.2 states that for `θ ∈ (π/2, π)` and `0 ≤ ε < γ` (`γ = π − θ`) the coefficients
(17.20) satisfy `D₁, D₂, N₂ > 0` and `N₁ > χ N₂ tan(ε/2)`.

The coefficients are `D1K`, `D2K`, `N1K`, `N2K` (`Obtuse/PartialII/PsiKMode.lean`). The existing
sign lemmas there assume `0 < ε`. Here we prove the whole printed statement on the closed
range `0 ≤ ε < γ`, including `ε = 0`, together with the printed comparison
`N₁ > χ N₂ tan(ε/2)`. The comparison comes from `N₁ = s ϱ_A(0) · χ N₂` (Remark 17.7.4(i)) and
the end-radius bound `s ϱ_A(0) > tan(ε/2)` (`endRadius_gt`, the computation in the printed
proof).
-/

noncomputable section

namespace AngledSofa.Obtuse.PartialQ.L1772

open Real Set

variable {θ ε : ℝ}

/-- `D₁ > 0` for `0 ≤ ε < γ`. -/
theorem D1K_pos' (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    0 < D1K θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hpi := pi_pos
  obtain ⟨hX0, hX1⟩ := XkII_mem h0 h1 hε0 hε1
  have hcX : 0 ≤ cos (XkII θ ε) := cos_nonneg_of_mem_Icc ⟨by linarith, hX1⟩
  have hsX : 0 < sin (XkII θ ε) := sin_pos_of_pos_of_lt_pi hX0 (by linarith)
  have hχ := h.χ_pos
  have e : D1K θ ε = cos (XkII θ ε) * (cos (ε / 2) - cos (gbarII θ ε)) +
      sin (XkII θ ε) / Teardrop.χ θ * (cos (ε / 2) + cos (gbarII θ ε)) := by
    unfold D1K FpK GpK; ring
  have hle : cos (gbarII θ ε) ≤ cos (ε / 2) := by
    unfold gbarII
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have b1 : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have b2 : 0 < cos (gbarII θ ε) := by
    unfold gbarII; exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have a1 := mul_nonneg hcX (sub_nonneg.2 hle)
  have a2 : 0 < sin (XkII θ ε) / Teardrop.χ θ * (cos (ε / 2) + cos (gbarII θ ε)) :=
    mul_pos (div_pos hsX hχ) (by linarith)
  rw [e]; linarith

/-- `D₂ > 0` for `0 ≤ ε < γ`. -/
theorem D2K_pos' (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    0 < D2K θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hpi := pi_pos
  obtain ⟨hX0, hX1⟩ := XkII_mem h0 h1 hε0 hε1
  have hcX : 0 ≤ cos (XkII θ ε) := cos_nonneg_of_mem_Icc ⟨by linarith, hX1⟩
  have hsX : 0 < sin (XkII θ ε) := sin_pos_of_pos_of_lt_pi hX0 (by linarith)
  have hχ := h.χ_pos
  have e : D2K θ ε = cos (XkII θ ε) / Teardrop.χ θ * (sin (gbarII θ ε) - sin (ε / 2)) +
      sin (XkII θ ε) * (sin (gbarII θ ε) + sin (ε / 2)) := by
    unfold D2K HpK HmK; ring
  have hle : sin (ε / 2) ≤ sin (gbarII θ ε) := by
    unfold gbarII
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have b1 : 0 ≤ sin (ε / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have b2 : 0 < sin (gbarII θ ε) := by
    unfold gbarII; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have a1 := mul_nonneg (div_nonneg hcX hχ.le) (sub_nonneg.2 hle)
  have a2 : 0 < sin (XkII θ ε) * (sin (gbarII θ ε) + sin (ε / 2)) := mul_pos hsX (by linarith)
  rw [e]; linarith

/-- `N₂ > 0` for `0 ≤ ε < γ`. -/
theorem N2K_pos' (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    0 < N2K θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hN := chiN2II_pos h0 h1 hε0 hε1
  rw [← N2K_eq (ε := ε) h0 h1] at hN
  exact pos_of_mul_pos_right hN h.χ_pos.le

/-- `N₁ = s ϱ_A(0) · χ N₂` for `0 ≤ ε < γ`. -/
theorem N1K_eq' (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    N1K θ ε = sin θ * rhoA0II θ ε * chiN2II θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hχ := h.χ_pos.ne'
  have hN := (chiN2II_pos h0 h1 hε0 hε1).ne'
  have hs := h.sin_ne
  have h2 := (Teardrop.two_add_cos_pos θ).ne'
  have hsc : cos θ ^ 2 + sin θ ^ 2 = 1 := by linear_combination sin_sq_add_cos_sq θ
  have hhc : cos (ε / 2) ^ 2 + sin (ε / 2) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (ε / 2)
  exact (alg_N1 (rA := rhoA0II θ ε) (r0 := 1 / (2 + cos θ)) (m := mII θ ε)
    (Pm := PhiMinusII θ ε) (Pp := PhiPlusII θ ε) (N := chiN2II θ ε) (D1 := D1K θ ε)
    (Fp := FpK θ ε) (Gp := GpK θ ε) (cg := cos (gbarII θ ε)) (sg := sin (gbarII θ ε))
    (iSN := (sin θ * chiN2II θ ε)⁻¹) (ich := (Teardrop.χ θ)⁻¹) (chi := Teardrop.χ θ)
    (cX := cos (XkII θ ε)) (sX := sin (XkII θ ε)) (s := sin θ) (c := cos θ)
    (ch := cos (ε / 2)) (sh := sin (ε / 2)) rfl (by rw [mII]; ring) rfl
    (by rw [FpK]; ring) (by rw [GpK]; ring) (by field_simp) (inv_mul_cancel₀ (mul_ne_zero hs hN))
    (inv_mul_cancel₀ hχ) rfl rfl rfl cos_gbarII sin_gbarII hsc hhc (chi_rel θ)).symm

/-- **Lemma 17.7.2** (signs of the endpoint coefficients): for `θ ∈ (π/2, π)` and
`0 ≤ ε < γ = π − θ`, `D₁, D₂, N₂ > 0` and `N₁ > χ N₂ tan(ε/2)`. In particular `N₁ > 0`. -/
theorem lem1772 (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    0 < D1K θ ε ∧ 0 < D2K θ ε ∧ 0 < N2K θ ε ∧
      Teardrop.χ θ * N2K θ ε * tan (ε / 2) < N1K θ ε ∧ 0 < N1K θ ε := by
  have hpi := pi_pos
  have hcmp : Teardrop.χ θ * N2K θ ε * tan (ε / 2) < N1K θ ε := by
    rw [N1K_eq' h0 h1 hε0 hε1, N2K_eq h0 h1]
    have := endRadius_gt h0 h1 hε0 hε1
    have hN := chiN2II_pos h0 h1 hε0 hε1
    nlinarith
  have ht : 0 ≤ tan (ε / 2) := by
    rw [tan_eq_sin_div_cos]
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hN2 := N2K_pos' h0 h1 hε0 hε1
  have hχ := (Teardrop.Angle.χ_pos (θ := θ) ⟨h0.le, h1⟩)
  refine ⟨D1K_pos' h0 h1 hε0 hε1, D2K_pos' h0 h1 hε0 hε1, hN2, hcmp, ?_⟩
  have := mul_nonneg (mul_pos hχ hN2).le ht
  linarith

end AngledSofa.Obtuse.PartialQ.L1772
