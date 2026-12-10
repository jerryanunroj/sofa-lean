import SofaProof.FiveSofa.L1621Defs

/-!
# The kernel bound (16.8): `k_L ≤ L m_L/2`

With `h = L/2`, `S = sin h` and `C = cos h`, we have `k_L = 2 - L C/S` and
`m_L = (L - 2SC)/(2S²)`, so the bound reads `4(1 - cos L) ≤ L² + L sin L`. This follows from the
Taylor bounds `cos L ≥ 1 - L²/2 + L⁴/24 - L⁶/720` and `sin L ≥ L - L³/6 + L⁵/120 - L⁷/5040`
(the difference is at least `L⁶/360 - L⁸/5040 ≥ 0`).
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real

theorem kLmL1608 : KLmL1608 := by
  intro L hL0 hL1
  have hS : 0 < sin (L / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
  have hc2 := cos_two_mul (L / 2)
  have hs2 := sin_two_mul (L / 2)
  have hsc := sin_sq_add_cos_sq (L / 2)
  rw [show 2 * (L / 2) = L by ring] at hc2 hs2
  set S := sin (L / 2) with hSdef
  set C := cos (L / 2) with hCdef
  have hc : cos L = 1 - 2 * S ^ 2 := by rw [hc2]; linarith
  have hcos := ObtuseFive.cos_ge_six hL0.le (x := L)
  have hsin := ObtuseFive.sin_ge_seven hL0.le (x := L)
  have key : 4 * (1 - cos L) ≤ L ^ 2 + L * sin L := by
    have k1 := mul_le_mul_of_nonneg_left hsin hL0.le
    have k2 : 0 ≤ L ^ 6 * (1 / 360 - L ^ 2 / 5040) :=
      mul_nonneg (by positivity) (by nlinarith)
    nlinarith
  rw [hc, hs2] at key
  unfold Moments.kL Moments.mL
  rw [hc, hs2, ← hSdef, ← hCdef]
  have hS2 : 0 < 4 * S ^ 2 := by positivity
  have e1 : 2 - L * (C / S) = (8 * S ^ 2 - 4 * L * S * C) / (4 * S ^ 2) := by
    field_simp; ring
  have e2 : L * ((L - 2 * S * C) / (1 - (1 - 2 * S ^ 2))) / 2 =
      (L ^ 2 - 2 * L * S * C) / (4 * S ^ 2) := by
    field_simp; ring
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hS2.le
  nlinarith

end AngledSofa.FiveSofa.L1621
