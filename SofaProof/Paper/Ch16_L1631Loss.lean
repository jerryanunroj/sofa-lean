import SofaProof.Paper.Ch16_L1631Gain

/-!
# Lemma 16.3.1, the moving cut: the loss along the cut

The second inequality of (16.21) for the moving cut at fixed `L` (proof of Lemma 16.3.1,
"Motion along the constraint"): at fixed angle, the gap `𝒟 = V − X(d)` has cut derivative
`𝒟_d = V_d − E u_d − X'(d)` with `X'(d) = (1 − a X(d))/s = rE(1 − a u)`, and if `X(d) ≤ 1`,

`0 < −𝒟_d ≤ rE (1 + p_d) ≤ rE (1 + 2Φ_d)`.

The setting is Section 16.2: `θ ∈ [π/2, θ₂]`, `0 < L ≤ H_max`, `0 ≤ d ≤ L`, `a = −cos θ`,
`s = sin θ`, `E = e^{-kd}`, `r = 1/s`. The ingredients are the joint response (16.14)
(`Paper.L1622.Prm.bounds_1614`), the signs `u_d ≤ 0`, `v_d ≤ 0 ≤ V_d` for `X(d) ≤ 1`, and the
phase variation formula of Lemma 16.2.2 (`Paper.L1622.phi_deriv_1622`) with
`sλ ≥ 2 sin(θ − Φ)` (from `A ≥ 2a`, `B ≥ 2s`).

## Main results

* `hasDerivAt_gap_d`: `d ↦ V − X(d)` has derivative `DdA` at fixed angle.
* `loss_theta`: `0 < −𝒟_d ≤ rE(1 + 2Φ_d)` for every cut derivative `Φ_d` of the phase angle.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AngledSofa.Paper.L1631G

open Real Set Filter Topology intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.FiveSofa.Moments AngledSofa.Paper.L1622 AngledSofa.Paper.L1621G

variable {L d : ℝ}

/-- The cut derivative of the gap `𝒟 = V − X(d)` at fixed angle:
`𝒟_d = V_d − (u_d E + X'(d))`, `X'(d) = (1 − a X(d))/s`. -/
def DdA (L d θ : ℝ) : ℝ :=
  VD (-cos θ) (sin θ) L d -
    (uD (-cos θ) (sin θ) L d * EA L d θ + (1 - -cos θ * XA L d θ d) / sin θ)

theorem hasDerivAt_Xdiag {a s L d : ℝ} (hs : s ≠ 0) (hM : Mden a s L d ≠ 0) :
    HasDerivAt (fun d' => Xs a s L d' d')
      (uD a s L d * ee a s d + (1 - a * Xs a s L d d) / s) d := by
  have h1 : HasDerivAt (ee a s) (ee a s d * (-(a / s) * 1)) d :=
    ((hasDerivAt_id d).const_mul _).exp
  have h := ((hasDerivAt_uSol (L := L) hs hM).mul h1).add (hasDerivAt_X0 (a := a) hs d)
  refine h.congr_deriv ?_
  simp only [Xs, Xu]
  field_simp
  ring

/-- **The cut derivative of the gap** at fixed angle. -/
theorem hasDerivAt_gap_d {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) :
    HasDerivAt (fun d' => VSol (-cos θ) (sin θ) L d' - Xs (-cos θ) (sin θ) L d' d')
      (DdA L d θ) d := by
  have h := prm_of hθ hL0 hL
  have hM := (h.Mden_pos hd).ne'
  exact (hasDerivAt_VSol h.s_ne hM).sub (hasDerivAt_Xdiag h.s_ne hM)

/-- **The loss along the moving cut** (second inequality of (16.21) at fixed `L`): if
`X(d) ≤ 1`, then `0 < −𝒟_d`, and `−𝒟_d ≤ rE(1 + 2Φ_d)` for the cut derivative `Φ_d` of the
phase angle (taken within `[0, L]`). -/
theorem loss_theta {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) (hX : XA L d θ d ≤ 1) :
    0 < -DdA L d θ ∧ ∀ Φ' : ℝ, HasDerivWithinAt (fun d' => PhT L d' θ) Φ' (Icc 0 L) d →
      -DdA L d θ ≤ EA L d θ / sin θ * (1 + 2 * Φ') := by
  have h := prm_of hθ hL0 hL
  have hM := h.setup hd
  have hs := h.s_pos
  have hs1 := h.s_le
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  have hMd := h.Mden_pos hd
  set a := -cos θ with ha
  set s := sin θ with hsdef
  set w := Xs a s L d d with hw
  have hX' : w ≤ 1 := hX
  have hw0 : 0 < w := (h.X_cut hd).1
  set E := ee a s d with hE
  have hEA : EA L d θ = E := rfl
  have hE0 : 0 < E := ee_pos _ _ _
  have hE1 : E ≤ 1 := h.ee_le_one hd.1
  -- the signs of the cut derivatives
  have hK0 := h.Kk_nonneg hd
  set c := Kk (a / s) L d / (2 * s * Mden a s L d) with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have huD : uD a s L d = -((1 - w) * c) := by simp only [uD, hc, hw]; ring
  have huD0 : uD a s L d ≤ 0 := by rw [huD]; have := mul_nonneg (sub_nonneg.mpr hX') hc0; linarith
  have hVD0 : 0 ≤ VD a s L d := by
    have hP0 := h.Pk_nonneg hd
    have hIP : 0 ≤ ∫ x in (0 : ℝ)..d, Pk (a / s) L x * ee a s x :=
      h.int_q_ee_nonneg hd fun x hx => h.Pk_nonneg hx
    have e : VD a s L d = Pk (a / s) L d * (1 - w) / (2 * s) +
        (-uD a s L d) / (2 * s) * ∫ x in (0 : ℝ)..d, Pk (a / s) L x * ee a s x := by
      simp only [VD, hw]; ring
    rw [e]
    have : 0 ≤ -uD a s L d := by linarith
    have : 0 ≤ 1 - w := by linarith
    positivity
  have hvD0 : vD a s L d ≤ 0 := by
    have hW0 := h.Wk_nonneg hd
    have hIW : 0 ≤ ∫ x in (0 : ℝ)..d, Wk (a / s) L x * ee a s x :=
      h.int_q_ee_nonneg hd fun x hx => h.Wk_nonneg hx
    have e : vD a s L d = -(Wk (a / s) L d * (1 - w) / (2 * s) +
        (-uD a s L d) / (2 * s) * ∫ x in (0 : ℝ)..d, Wk (a / s) L x * ee a s x) := by
      simp only [vD, hw]; ring
    rw [e]
    have : 0 ≤ -uD a s L d := by linarith
    have : 0 ≤ 1 - w := by linarith
    have : 0 ≤ Wk (a / s) L d * (1 - w) / (2 * s) +
        (-uD a s L d) / (2 * s) * ∫ x in (0 : ℝ)..d, Wk (a / s) L x * ee a s x := by positivity
    linarith
  have hDd : -DdA L d θ = (1 - a * w) / s + E * uD a s L d - VD a s L d := by
    simp only [DdA, hEA]; rw [show XA L d θ d = w from rfl]; ring
  -- the lower bound: `V_d − E u_d ≤ J ≤ s(1 − w) < (1 − a w)/s = X'(d)`
  obtain ⟨b1, -, b3⟩ := h.bounds_1614 hd
  have hJ : VD a s L d - E * uD a s L d ≤ s * (1 - w) := by
    have k1 : -(E * uD a s L d) ≤ |uD a s L d| := by
      rw [abs_of_nonpos huD0]
      have := mul_le_mul_of_nonneg_right hE1 (by linarith : (0 : ℝ) ≤ -uD a s L d)
      linarith
    have k2 : VD a s L d ≤ |VD a s L d| := le_abs_self _
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - w)] at b3
    linarith
  have hlow : s * (1 - w) < (1 - a * w) / s := by
    rw [lt_div_iff₀ hs]
    have h1 : s * (1 - w) * s ≤ 1 - w := by
      have : s * s ≤ 1 := by nlinarith
      nlinarith
    have : a * w < w := by nlinarith
    linarith
  refine ⟨by rw [hDd]; linarith, fun Φ' hΦ' => ?_⟩
  -- the upper bound
  set Φf : ℝ → ℝ := fun d' => PhT L d' θ with hΦf
  have hΦ : ∀ d' ∈ Icc 0 L, Φf d' ∈ Ico 0 (π / 2) ∧
      Aph (-cos θ) (sin θ) L d' * cos (Φf d') - Bph (-cos θ) (sin θ) L d' * sin (Φf d') =
        1 / 2 := fun d' hd' =>
    phiOf_spec (h.Aph_gt hd').le (by
      have h1 := h.Bph_ge hd'
      have h2 : 0 < Bph a s L d' := by linarith
      exact h2)
  obtain ⟨hlam2, hder⟩ := phi_deriv_1622 hθ hL0 hL hΦ hd
  have heq := (uniqueDiffOn_Icc hL0 d hd).eq_deriv _ hΦ' hder
  set Φ := Φf d with hΦdef
  set lam := (Aph (-cos θ) (sin θ) L d * sin Φ + Bph (-cos θ) (sin θ) L d * cos Φ) / sin θ
    with hlam
  have hΦr := (hΦ d hd).1
  have hsΦ : 0 ≤ sin Φ := sin_nonneg_of_nonneg_of_le_pi hΦr.1 (by linarith [pi_pos, hΦr.2])
  have hcΦ : 0 ≤ cos Φ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hΦr.1], hΦr.2.le⟩
  -- `sλ ≥ 2 sin(θ − Φ)` from `A ≥ 2a`, `B ≥ 2s`
  have hA2 : 2 * a ≤ Aph a s L d := by
    have := h.uSol_pos hd
    have : 0 ≤ s * (s * uSol a s L d) := by positivity
    simp only [Aph]; linarith
  have hB2 := h.Bph_ge hd
  have hsl : 2 * sin (θ - Φ) ≤ s * lam := by
    rw [hlam, mul_div_cancel₀ _ hs.ne', sin_sub]
    have e : 2 * (sin θ * cos Φ - cos θ * sin Φ) = 2 * a * sin Φ + 2 * s * cos Φ := by
      rw [ha, hsdef]; ring
    rw [e]
    have k1 := mul_le_mul_of_nonneg_right hA2 hsΦ
    have k2 := mul_le_mul_of_nonneg_right hB2 hcΦ
    linarith
  have hlam0 : 0 < lam := by linarith
  -- `s u_d ≤ 2Φ_d`
  have hpd : s * uD a s L d ≤ 2 * Φ' := by
    rw [heq]
    rw [show (2 : ℝ) * ((sin (θ - Φ) * uD (-cos θ) (sin θ) L d -
        sin Φ * vD (-cos θ) (sin θ) L d) / lam) =
        (2 * sin (θ - Φ) * uD a s L d + 2 * (sin Φ * (-vD a s L d))) / lam by ring]
    rw [le_div_iff₀ hlam0]
    have k1 : 0 ≤ sin Φ * (-vD a s L d) := mul_nonneg hsΦ (by linarith)
    have k2 : s * lam * uD a s L d ≤ 2 * sin (θ - Φ) * uD a s L d :=
      mul_le_mul_of_nonpos_right hsl huD0
    linarith only [k1, k2]
  have hX'd : (1 - a * w) / s = (1 - a * uSol a s L d) * E / s := by
    rw [one_sub_aX hM d]; rfl
  have hau : 0 ≤ a * uSol a s L d := mul_nonneg ha0 (h.uSol_pos hd).le
  rw [hDd, hEA, hX'd]
  have k1 : (1 - a * uSol a s L d) * E / s ≤ E / s := by
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith
  have k2 : E * uD a s L d ≤ E / s * (2 * Φ') := by
    have : E * uD a s L d = E / s * (s * uD a s L d) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hpd (div_nonneg hE0.le hs.le)
  have e : E / s * (1 + 2 * Φ') = E / s + E / s * (2 * Φ') := by ring
  rw [e]
  linarith only [k1, k2, hVD0]

end AngledSofa.Paper.L1631G
