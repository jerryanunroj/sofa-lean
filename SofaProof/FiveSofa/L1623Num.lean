import SofaProof.ObtuseFive.PivotCrossNum

/-!
# A numeric inequality for the loss along the diagonal (proof of Lemma 16.3.1)

`loss_numeric`: for `0 < L ≤ 1`, `117/125 ≤ s ≤ 1`, `0 ≤ t ≤ 3/8`, `0 ≤ σ ≤ 411/500` and
`57/100 ≤ γ`,
`s r₂(L, s) + (σ cos L - γ sin L) κ_B(L, s, t) ≤ s`.
At the interface `σ = sin(θ/2)`, `γ = cos(θ/2)`, so `σ cos L - γ sin L = sin φ`. The proof
splits `[0, 1]` into ten cells and uses the monotonicity of `r₂` and `κ_B`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1623

open Real Set AngledSofa.PivotNum

/-- One cell `[L0, L1]`. -/
theorem loss_cell {L0 L1 L s t σ γ : ℝ} (hL0 : 0 ≤ L0) (hL : L0 ≤ L) (hL' : L ≤ L1)
    (hL1 : L1 ≤ 1) (hs : 117 / 125 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ 3 / 8)
    (_hσ0 : 0 ≤ σ) (hσ : σ ≤ 411 / 500) (hγ : 57 / 100 ≤ γ)
    (hP0 : 0 ≤ 411 / 500 * (1 - L0 ^ 2 / 2 + 5 * L0 ^ 4 / 96) - 57 / 100 * (L0 - L0 ^ 3 / 6))
    (hD : 0 < Dr L1 (117 / 125)) (hr : r2B L1 (117 / 125) ≤ 1)
    (hcell : 117 / 125 * r2B L1 (117 / 125) +
      (411 / 500 * (1 - L0 ^ 2 / 2 + 5 * L0 ^ 4 / 96) - 57 / 100 * (L0 - L0 ^ 3 / 6)) *
        kBB L1 (117 / 125) (3 / 8) ≤ 117 / 125) :
    s * r2B L s + (σ * cos L - γ * sin L) * kBB L s t ≤ s := by
  set P0 := 411 / 500 * (1 - L0 ^ 2 / 2 + 5 * L0 ^ 4 / 96) - 57 / 100 * (L0 - L0 ^ 3 / 6) with hP0d
  have hL0' : 0 ≤ L := hL0.trans hL
  have hLpi : L ≤ π := by linarith [pi_gt_three]
  -- the trigonometric part
  have hcos0 : 0 ≤ cos L := cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three], by
    linarith [pi_gt_three]⟩
  have hcosL : cos L ≤ cos L0 := cos_le_cos_of_nonneg_of_le_pi hL0 hLpi hL
  have hcosB : cos L0 ≤ 1 - L0 ^ 2 / 2 + 5 * L0 ^ 4 / 96 := by
    have h := Real.cos_bound (x := L0) (by rw [abs_of_nonneg hL0]; linarith)
    rw [abs_le, abs_of_nonneg hL0] at h
    linarith [h.2]
  have hsinL : sin L0 ≤ sin L := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three])
    (by linarith [pi_gt_three]) hL
  have hsinB : L0 - L0 ^ 3 / 6 ≤ sin L0 := sin_ge_sub_cube hL0
  have hsin0 : 0 ≤ sin L := sin_nonneg_of_nonneg_of_le_pi hL0' hLpi
  have htrig : σ * cos L - γ * sin L ≤ P0 := by
    have k1 : σ * cos L ≤ 411 / 500 * cos L := mul_le_mul_of_nonneg_right hσ hcos0
    have k2 : 411 / 500 * cos L ≤ 411 / 500 * (1 - L0 ^ 2 / 2 + 5 * L0 ^ 4 / 96) := by
      have := hcosL.trans hcosB; linarith
    have k3 : 57 / 100 * sin L ≤ γ * sin L := mul_le_mul_of_nonneg_right hγ hsin0
    have k4 : 57 / 100 * (L0 - L0 ^ 3 / 6) ≤ 57 / 100 * sin L := by
      have := hsinB.trans hsinL; linarith
    rw [hP0d]; linarith
  -- the monotone parts
  have hsl : (0 : ℝ) < 117 / 125 := by norm_num
  have hr2 := r2B_le hL0' hL' hsl hs hs1 hL1 hD
  have hk := kBB_le (th := 3 / 8) hL0' hL' hsl hs hs1 hL1 hD ht0 ht
  have hk0 := kBB_nonneg (t := t) hL0' hL' hsl hs hs1 hL1 hD
  have k5 : (σ * cos L - γ * sin L) * kBB L s t ≤ P0 * kBB L1 (117 / 125) (3 / 8) :=
    (mul_le_mul_of_nonneg_right htrig hk0).trans (mul_le_mul_of_nonneg_left hk hP0)
  have k6 : s * r2B L s ≤ s * r2B L1 (117 / 125) :=
    mul_le_mul_of_nonneg_left hr2 (by linarith)
  have k7 : 117 / 125 * (1 - r2B L1 (117 / 125)) ≤ s * (1 - r2B L1 (117 / 125)) :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  nlinarith

theorem loss_numeric {L s t σ γ : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) (hs : 117 / 125 ≤ s)
    (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ 3 / 8) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 411 / 500)
    (hγ : 57 / 100 ≤ γ) :
    s * r2B L s + (σ * cos L - γ * sin L) * kBB L s t ≤ s := by
  have c : ∀ i : ℕ, i < 10 → (i : ℝ) / 10 ≤ L → L ≤ ((i : ℝ) + 1) / 10 →
      s * r2B L s + (σ * cos L - γ * sin L) * kBB L s t ≤ s := by
    intro i hi h1 h2
    interval_cases i <;>
      exact loss_cell (by norm_num) h1 h2 (by norm_num) hs hs1 ht0 ht hσ0 hσ hγ
        (by norm_num) (by norm_num [Dr]) (by norm_num [r2B, Dr])
        (by norm_num [r2B, kBB, Dr, MB])
  -- choose the cell
  set i := ⌊L * 10⌋₊ with hi
  have h1 : (i : ℝ) ≤ L * 10 := Nat.floor_le (by linarith)
  have h2 : L * 10 < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  rcases lt_or_ge i 10 with hlt | hge
  · exact c i hlt (by rw [div_le_iff₀ (by norm_num)]; linarith)
      (by rw [le_div_iff₀ (by norm_num)]; linarith)
  · have : (10 : ℝ) ≤ i := by exact_mod_cast hge
    have hL : L = 1 := by linarith
    exact c 9 (by norm_num) (by rw [hL]; norm_num) (by rw [hL]; norm_num)

end AngledSofa.FiveSofa.L1623
