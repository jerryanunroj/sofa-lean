import SofaProof.ObtuseFive.PivotCrossNum

/-!
# `W > 0` (the end of the proof of Lemma 16.4.1)

At a root, `crossK = -s W` (`PivotCrossAlg.cross_identity`), with
`W = (P/C) Φ + (s C - e S) g_* - (s C + e S)(e^{kL} u_L + Z/(2s))`, where `e = c + 1/2`,
`P = 1 + e(U + V)`, `C = C₀(ξ)`, `S = S₁(ξ)`, `ξ = ψ - θ/2`, `Z = 1 - V` and
`Φ = (sin(θ - φ) u_L - sin φ v_L)/λ`. Here we prove `W > 0` from the explicit bounds of
`PivotCrossBound.lin_bounds` and the numerical core `PivotNum.numeric_core` (`W_pos`).

With `ρ = r₂ + q₂/(2s)`, `κ_B = 1 + M r₂/(2s)` and `X = π/4 + t/2 - L ≥ φ + ξ`:
`P Φ ≥ g_* (A₀ - (1 - a) φ κ_B)`, so `W ≥ g_* H` with
`H = (A₀ - (1-a) φ κ_B)/C + s C - e ξ - (s + e ξ) ρ`, and
`C H ≥ G₀ + ξ B_r > 0` by `1 - ω² ξ²/2 ≤ C ≤ 1` and `0 ≤ S ≤ ξ`.
-/

noncomputable section

namespace AngledSofa.PivotNum

/-- The phase term: `P Φ ≥ (14/55) u_L - (1 - a) φ v_L`. -/
theorem W_phase {a φ lam sA sP P Φ uL vL : ℝ} (ha1 : a ≤ 7 / 20) (hP1 : 1 ≤ P)
    (hP2 : P ≤ 2 - 2 * a) (hΦ : Φ * lam = sA * uL - sP * vL) (hlam : 2 ≤ lam)
    (hlam' : lam ≤ 11 / 4) (hsA : 7 / 10 ≤ sA) (hsP0 : 0 ≤ sP) (hsP : sP ≤ φ) (hφ0 : 0 ≤ φ)
    (hu0 : 0 ≤ uL) (hv0 : 0 ≤ vL) :
    14 / 55 * uL - (1 - a) * φ * vL ≤ P * Φ := by
  have hlam0 : 0 < lam := by linarith
  have e1 : 7 / 10 * uL ≤ P * sA * uL := by
    have h := mul_le_mul hP1 hsA (by norm_num) (by linarith)
    rw [one_mul] at h
    exact mul_le_mul_of_nonneg_right h hu0
  have e2 : P * sP * vL ≤ (2 - 2 * a) * φ * vL := by
    have : P * sP ≤ (2 - 2 * a) * φ := mul_le_mul hP2 hsP hsP0 (by linarith)
    exact mul_le_mul_of_nonneg_right this hv0
  have e3 : 14 / 55 * lam * uL ≤ 7 / 10 * uL := by
    have : 14 / 55 * lam ≤ 7 / 10 := by linarith
    exact mul_le_mul_of_nonneg_right this hu0
  have e4 : (1 - a) * φ * vL * 2 ≤ (1 - a) * φ * vL * lam := by
    have : 0 ≤ (1 - a) * φ * vL := mul_nonneg (mul_nonneg (by linarith) hφ0) hv0
    exact mul_le_mul_of_nonneg_left hlam this
  have key : (14 / 55 * uL - (1 - a) * φ * vL) * lam ≤ P * Φ * lam := by
    have : P * Φ * lam = P * sA * uL - P * sP * vL := by rw [mul_assoc, hΦ]; ring
    rw [this]
    linarith
  exact le_of_mul_le_mul_right key hlam0

/-- The last step: `C H ≥ G₀ + ξ B_r > 0`. -/
theorem W_last {a s C ξ φ e ρ K A0 X ω2 G Br : ℝ} (hs0 : 0 < s) (ha1 : a ≤ 7 / 20)
    (he : e = 1 / 2 - a) (hC1 : C ≤ 1) (hCl : 1 - ω2 * ξ ^ 2 / 2 ≤ C) (hξ : 0 ≤ ξ)
    (hφ0 : 0 ≤ φ) (hXξ : φ + ξ ≤ X) (hω0 : 0 ≤ ω2) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hK1 : 1 ≤ K)
    (hG : 0 < G) (hB : 0 ≤ Br) (hG' : G = A0 - (1 - a) * X * K + s * (1 - ρ))
    (hB' : Br = 1 / 2 - e * ρ - ω2 * s * X) :
    0 < A0 - (1 - a) * φ * K + s * C ^ 2 - e * ξ * C - (s + e * ξ) * ρ * C := by
  have he0 : 0 ≤ e := by rw [he]; linarith
  have hξX : ξ ≤ X := by linarith
  have k1 : -((1 - a) * X * K) + (1 - a) * ξ * K ≤ -((1 - a) * φ * K) := by
    have : (1 - a) * φ * K ≤ (1 - a) * (X - ξ) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        (by linarith)
    linarith
  have k2 : (1 - a) * ξ ≤ (1 - a) * ξ * K := le_mul_of_one_le_right (mul_nonneg (by linarith) hξ) hK1
  have k3 : s * (1 - ρ) - s * (ω2 * ξ * X) ≤ s * C ^ 2 - s * ρ * C := by
    have m1 : (1 - C) * (1 + C - ρ) ≤ (1 - C) * (2 - ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have m2 : (1 - C) * (2 - ρ) ≤ ω2 * ξ ^ 2 / 2 * (2 - ρ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have m3 : ω2 * ξ ^ 2 / 2 * (2 - ρ) ≤ ω2 * ξ * X := by
      have q0 : 0 ≤ ω2 * ξ ^ 2 := mul_nonneg hω0 (sq_nonneg ξ)
      have q1 : ω2 * ξ ^ 2 / 2 * (2 - ρ) ≤ ω2 * ξ ^ 2 := by
        have : ω2 * ξ ^ 2 / 2 * (2 - ρ) = ω2 * ξ ^ 2 - ω2 * ξ ^ 2 / 2 * ρ := by ring
        rw [this]
        have : 0 ≤ ω2 * ξ ^ 2 / 2 * ρ := mul_nonneg (by linarith) hρ0
        linarith
      have q2 : ω2 * ξ * ξ ≤ ω2 * ξ * X := mul_le_mul_of_nonneg_left hξX (mul_nonneg hω0 hξ)
      have : ω2 * ξ ^ 2 = ω2 * ξ * ξ := by ring
      linarith
    have e : s * C ^ 2 - s * ρ * C = s * (1 - ρ) - s * ((1 - C) * (1 + C - ρ)) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (m1.trans (m2.trans m3)) hs0.le
    linarith
  have k4 : e * ξ * (1 + ρ) * C ≤ e * ξ * (1 + ρ) :=
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg he0 hξ) (by linarith)) hC1
  have hsum : G + ξ * Br ≤ A0 - (1 - a) * φ * K + s * C ^ 2 - e * ξ * C - (s + e * ξ) * ρ * C := by
    rw [hG', hB']
    have : (1 - a) - e = 1 / 2 := by rw [he]; ring
    have e5 : ξ * (1 / 2 - e * ρ - ω2 * s * X) =
        (1 - a) * ξ - e * ξ * (1 + ρ) - s * (ω2 * ξ * X) := by rw [he]; ring
    rw [e5]
    have e6 : (s + e * ξ) * ρ * C = s * ρ * C + e * ξ * ρ * C := by ring
    rw [e6]
    have e7 : e * ξ * (1 + ρ) * C = e * ξ * C + e * ξ * ρ * C := by ring
    linarith
  have : 0 ≤ ξ * Br := mul_nonneg hξ hB
  linarith

theorem W_pos {a s C S ξ φ L lam sA sP P Φ uL vL gs Z eL e : ℝ} (hs0 : 0 < s)
    (hsa : s ^ 2 = 1 - a ^ 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 7 / 20) (he : e = 1 / 2 - a)
    (hC0 : 0 < C) (hC1 : C ≤ 1) (hCl : 1 - (1 - 4 * a ^ 2) / (4 * s ^ 2) * ξ ^ 2 / 2 ≤ C)
    (hS0 : 0 ≤ S) (hS1 : S ≤ ξ) (hξ : 0 ≤ ξ) (hP1 : 1 ≤ P) (hP2 : P ≤ 2 - 2 * a)
    (hΦ : Φ * lam = sA * uL - sP * vL) (hlam : 2 ≤ lam) (hlam' : lam ≤ 11 / 4)
    (hsA : 7 / 10 ≤ sA) (hsP0 : 0 ≤ sP) (hsP : sP ≤ φ) (hgs : 0 < gs) (hu0 : 0 ≤ uL)
    (hr1 : (1 - a / s * L) * (L / 2 - 5 * L ^ 3 / 96) / s * gs ≤ uL)
    (hr2 : uL ≤ r2B L s * gs) (hZ0 : 0 ≤ Z) (hZ : Z ≤ q2B L s * gs) (hv0 : 0 ≤ vL)
    (hv : vL ≤ kBB L s (a / s) * gs) (heL0 : 0 ≤ eL) (heL1 : eL ≤ 1)
    (hgeo : φ + L + ξ ≤ TB (a / s)) (hφ : 4 * a / (11 * s) ≤ φ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    0 < P / C * Φ + (s * C - e * S) * gs - (s * C + e * S) * (eL * uL + Z / (2 * s)) := by
  have hs1 : s ≤ 1 := by nlinarith
  obtain ⟨hG, hB, hD, hρ1⟩ := numeric_core ha0 ha1 hL0 hs0 hsa (by linarith)
  have hr20 : 0 ≤ r2B L s := r2B_nonneg hL0 le_rfl hs0 le_rfl hs1 hL1 hD
  have hρ0 : 0 ≤ rhoB L s := rhoB_nonneg hL0 le_rfl hs0 le_rfl hs1 hL1 hD
  have hK1 : 1 ≤ kBB L s (a / s) := by
    unfold kBB
    have : 0 ≤ MB L (a / s) := by unfold MB; positivity
    have : 0 ≤ MB L (a / s) * r2B L s / (2 * s) := by positivity
    linarith
  have he0 : 0 ≤ e := by rw [he]; linarith
  have hφ0 : 0 ≤ φ := le_trans (div_nonneg (by linarith) (by positivity)) hφ
  have hPΦ := W_phase ha1 hP1 hP2 hΦ hlam hlam' hsA hsP0 hsP hφ0 hu0 hv0
  have hA0u : A0B L s (a / s) * gs ≤ 14 / 55 * uL := by
    have : A0B L s (a / s) * gs =
        14 / 55 * ((1 - a / s * L) * (L / 2 - 5 * L ^ 3 / 96) / s * gs) := by
      unfold A0B; ring
    rw [this]
    linarith
  have hvK : (1 - a) * φ * vL ≤ (1 - a) * φ * (kBB L s (a / s) * gs) :=
    mul_le_mul_of_nonneg_left hv (mul_nonneg (by linarith) hφ0)
  have hPΦ' : (A0B L s (a / s) - (1 - a) * φ * kBB L s (a / s)) * gs ≤ P * Φ := by
    have : (A0B L s (a / s) - (1 - a) * φ * kBB L s (a / s)) * gs =
        A0B L s (a / s) * gs - (1 - a) * φ * (kBB L s (a / s) * gs) := by ring
    linarith
  -- `W ≥ g_* H`
  have h2 : (s * C - e * ξ) * gs ≤ (s * C - e * S) * gs :=
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hS1 he0]) hgs.le
  have h3 : (s * C + e * S) * (eL * uL + Z / (2 * s)) ≤ (s + e * ξ) * (rhoB L s * gs) := by
    have f1 : 0 ≤ s * C + e * S := by positivity
    have f2 : s * C + e * S ≤ s + e * ξ := by
      have := mul_le_mul_of_nonneg_left hC1 hs0.le
      have := mul_le_mul_of_nonneg_left hS1 he0
      linarith
    have f3 : 0 ≤ eL * uL + Z / (2 * s) := by positivity
    have f4 : eL * uL + Z / (2 * s) ≤ rhoB L s * gs := by
      have g1 : eL * uL ≤ uL := mul_le_of_le_one_left hu0 heL1
      have g2 : Z / (2 * s) ≤ q2B L s * gs / (2 * s) :=
        div_le_div_of_nonneg_right hZ (by positivity)
      have g3 : rhoB L s * gs = r2B L s * gs + q2B L s * gs / (2 * s) := by unfold rhoB; ring
      linarith
    exact mul_le_mul f2 f4 f3 (by positivity)
  have h1 : (A0B L s (a / s) - (1 - a) * φ * kBB L s (a / s)) * gs / C ≤ P / C * Φ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hPΦ' hC0.le
  have hlast := W_last (G := G0B a L s (a / s)) (Br := BrB a L s (a / s)) (A0 := A0B L s (a / s))
    (X := TB (a / s) - L) (ω2 := (1 - 4 * a ^ 2) / (4 * s ^ 2)) hs0 ha1 he hC1 hCl hξ hφ0
    (by linarith) (by
      have : a ^ 2 ≤ (7 / 20) ^ 2 := pow_le_pow_left₀ ha0 ha1 2
      exact div_nonneg (by linarith) (by positivity)) hρ0 hρ1 hK1 hG hB
    (by unfold G0B; ring) (by rw [he]; unfold BrB; ring)
  set H := (A0B L s (a / s) - (1 - a) * φ * kBB L s (a / s)) / C + s * C - e * ξ -
    (s + e * ξ) * rhoB L s with hH
  have hCH : C * H = A0B L s (a / s) - (1 - a) * φ * kBB L s (a / s) + s * C ^ 2 - e * ξ * C -
      (s + e * ξ) * rhoB L s * C := by
    rw [hH]; field_simp
  have hHpos : 0 < H := pos_of_mul_pos_right (hCH ▸ hlast) hC0.le
  have hWH : gs * H ≤
      P / C * Φ + (s * C - e * S) * gs - (s * C + e * S) * (eL * uL + Z / (2 * s)) := by
    have : gs * H = (A0B L s (a / s) - (1 - a) * φ * kBB L s (a / s)) * gs / C +
        (s * C - e * ξ) * gs - (s + e * ξ) * (rhoB L s * gs) := by
      rw [hH]; field_simp; ring
    rw [this]
    linarith
  exact lt_of_lt_of_le (mul_pos hgs hHpos) hWH

end AngledSofa.PivotNum
