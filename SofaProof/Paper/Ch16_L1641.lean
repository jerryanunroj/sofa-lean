import SofaProof.Paper.Ch16_L1641Deriv
import SofaProof.Paper.Ch16_L1641Num

/-!
# Lemma 16.4.1 (Monotonicity of the meeting time)

**Lemma 16.4.1.** *For `0 < L ≤ M` the excess time satisfies `S_L > 0`.*

Here, at fixed `θ ∈ [π/2, θ₂]` and along `d = L`, `S = Φ + L + h - H∗` with `h = s J₃(Z)`,
`Z = 1 + (V - U)/(1 + 2eU)`, `e = 1/2 - a`, `H∗ = θ/2` (`SDiag`, `Ch16_L1641Deriv.lean`), and `M`
is the interface length of Section 16.3: `M + Φ(M) = H∗`.

* `lemma_16_4_1`: for `0 < L ≤ θ₂/2` with `L + Φ(L) ≤ θ/2`, `S` is differentiable at `L` and
  `S_L > 0`.
* `lemma_16_4_1_M`: for any `M ∈ (0, θ₂/2]` with `M + Φ(M) = θ/2` and every `L ∈ (0, M]`,
  `S_L > 0`. Since `L + Φ` increases strictly along the diagonal (`Φ_L > -1/2`, Lemma 16.2.3),
  `L ≤ M` gives `L + Φ(L) ≤ θ/2`.

The dictionary of `Ch16_L1623.lean` applies (`UDiag`, `VDiag`, `PhiDiag`, ...).

## Proof

By the flow identity (`flow_identity`),
`S_L = Φ_L + h_V [g∗ - ρ (e^{-kL} u_L + (1 - V)/(2s))]`, with `h_V = s/((1 + 2eU) Q(Z))` and
`ρ = (1 + 2eV)/(1 + 2eU)`. With `λ Φ_L = sin(θ - Φ) u_L - sin Φ v_L` and
`v_L = e^{-kL} g∗ + u_L e^{-kL}E(L)/(2s)`:

* `λ Φ_L ≥ g∗ (A ℓ - Ē σ)`, from `u_L ≥ ℓ g∗` (16.15), `sin Φ ≤ σ`, `e^{-kL}E(L) ≤ L`;
* the bracket is at least `β g∗`, from `u_L ≤ r₂ g∗`, `1 - V ≤ q₂ g∗`, `V < 1` and `U ≥ L(1 - kL)`;
* `h_V ≥ s/(1 + 3e)` since `(1 + 2eU) Q(Z) = 1 + 2eV + e(V - U)²/(1 + 2eU)` and
  `|V - U| ≤ 1`, and `λ ≥ 2`.

So `λ S_L ≥ g∗ (A ℓ - Ē σ + 2 h β) > 0` by the numeric core `mcore`, which needs
`L < 0.7854 + 0.3 a/s`. That follows from `L + Φ ≤ θ/2 ≤ π/4 + k/2` and `Φ ≥ sin Φ ≥ k/5`
(from `s λ sin Φ ≥ A - 1/2 ≥ a` and `s λ ≤ A + B ≤ 5s`). The paper's own estimates for this step
(the convex combination with `L ≤ π/4`) are replaced by this bound on `L` and a cell-by-cell
check.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Paper.L1641

open Real Set Filter Topology AngledSofa.Paper.L1622 AngledSofa.Paper.L1623 AngledSofa.PivotNum

section Bounds

variable {θ L uL vL : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
  (hu : HasDerivAt (uDiag θ) uL L) (hv : HasDerivAt (vDiag θ) vL L)
include hθ hL0 hL hu hv

/-- The bounds of `lin_bounds` on the diagonal. -/
theorem lin_all :
    0 < gsD θ L uL vL ∧ mEll (-cos θ) (sin θ) L * gsD θ L uL vL ≤ uL ∧
      uL ≤ r2B L (sin θ) * gsD θ L uL vL ∧ 1 - VDiag θ L ≤ q2B L (sin θ) * gsD θ L uL vL := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, hk0, hk1, hs2⟩ := trig_Icc hθ
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hLle := hP.L_le
  have hL1 : L ≤ 1 := hLle.trans (by norm_num)
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  obtain ⟨h1, h2⟩ := lin_eqs hθ hL0 hL hu hv
  have hM := hP.setup hd
  have hV1 : VDiag θ L < 1 := by
    have := hM.V_lt_one
    simp only [FiveSofa.Moments.pw, le_refl, if_true] at this
    rw [VDiag_eq hP]; exact this
  have hD : 0 < Dr L (sin θ) := by
    unfold Dr
    have hL2 : L ^ 2 ≤ 94 / 100 := by nlinarith
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hgs0, -, hr1, hr2, hZ, -, -⟩ := ObtuseFive.lin_bounds (k := cos θ / sin θ)
    (gs := gsD θ L uL vL) hs0 rfl (by linarith) hk1 hL0 hL1 hD (by linarith) h1 h2 rfl
  refine ⟨hgs0, ?_, hr2, hZ⟩
  have e : mEll (-cos θ) (sin θ) L = (1 + cos θ / sin θ * L) * (L / 2 - 5 * L ^ 3 / 96) / sin θ := by
    unfold mEll; ring
  rw [e]; exact hr1

/-- `v_L = e^{-kL} g∗ + u_L e^{-kL} E(L)/(2s)` (Lean's `-k = cos θ/sin θ`). -/
theorem vL_eq : vL = exp (cos θ / sin θ * L) * gsD θ L uL vL +
    uL / (2 * sin θ) * (exp (cos θ / sin θ * L) * ObtuseFive.Ew θ L) := by
  have e1 : exp (cos θ / sin θ * L) * exp (-(cos θ / sin θ) * L) = 1 := by
    rw [← exp_add]; simp
  unfold gsD
  linear_combination (-vL) * e1

end Bounds

/-- `e^{-tL} ≤ 1/(1 + tL)` and `1 - tL ≤ e^{-tL}` (`t = a/s`). -/
theorem exp_bounds {θ L : ℝ} (htL : 0 ≤ -cos θ / sin θ * L) :
    exp (cos θ / sin θ * L) ≤ mEh (-cos θ) (sin θ) L ∧
      1 - -cos θ / sin θ * L ≤ exp (cos θ / sin θ * L) ∧ 0 < exp (cos θ / sin θ * L) := by
  have e : cos θ / sin θ * L = -(-cos θ / sin θ * L) := by ring
  have h1 := add_one_le_exp (-cos θ / sin θ * L)
  have h2 := add_one_le_exp (-(-cos θ / sin θ * L))
  refine ⟨?_, by rw [e]; linarith, exp_pos _⟩
  unfold mEh
  rw [e, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

section Phase

variable {θ L uL vL ΦL : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
  (hu : HasDerivAt (uDiag θ) uL L) (hv : HasDerivAt (vDiag θ) vL L)
include hθ hL0 hL hu hv

/-- The phase bounds: `0 ≤ sin Φ ≤ σ`, `0 ≤ cos Φ`, `λ ≥ 2` and, when `L + Φ ≤ θ/2`,
`L < 0.7854 + 0.3 a/s`. -/
theorem phase_bounds :
    0 ≤ sin (PhiDiag θ L) ∧ sin (PhiDiag θ L) ≤ mSig (-cos θ) (sin θ) ∧ 0 ≤ cos (PhiDiag θ L) ∧
      2 ≤ (Aph (-cos θ) (sin θ) L L * sin (PhiDiag θ L) +
          Bph (-cos θ) (sin θ) L L * cos (PhiDiag θ L)) / sin θ ∧
      (L + PhiDiag θ L ≤ θ / 2 → L < 7854 / 10000 + 3 / 10 * (-cos θ / sin θ)) := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, -, -, hs2⟩ := trig_Icc hθ
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hsg : 117 / 125 ≤ sin θ := by nlinarith
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  have hM := hP.setup hd
  have ha0 := hP.a_nonneg
  have ha1 := hP.a_lt
  have hLle := hP.L_le
  obtain ⟨hΦm, hΦe, -⟩ := PhiDiag_spec hθ hL0 hL
  have hA := hP.Aph_gt hd
  have hB := hP.Bph_ge hd
  obtain ⟨hlam2, hBs, hAl, hAB⟩ := phase_facts hs0 hA.le hB hΦm hΦe
  set Φ := PhiDiag θ L
  set A := Aph (-cos θ) (sin θ) L L with hAdef
  set B := Bph (-cos θ) (sin θ) L L with hBdef
  have hsΦ0 : 0 ≤ sin Φ := sin_nonneg_of_nonneg_of_le_pi hΦm.1 (by linarith [pi_pos, hΦm.2])
  have hcΦ0 : 0 ≤ cos Φ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hΦm.1], hΦm.2.le⟩
  have hu6 := hM.u_lt
  have hu0 := hP.uSol_pos hd
  set u := uSol (-cos θ) (sin θ) L L with hudef
  have hA' : A - 1 / 2 = -cos θ + sin θ * (sin θ * u) := by rw [hAdef, Aph, ← hudef]; ring
  have h3a : sin θ * u ≤ u := mul_le_of_le_one_left hu0.le hs1
  have hσ : sin Φ ≤ mSig (-cos θ) (sin θ) := by
    unfold mSig
    have h4 : 2 * sin θ * sin Φ ≤ B * sin Φ := mul_le_mul_of_nonneg_right hB hsΦ0
    have h5 : sin Φ * (2 * sin θ) ≤ -cos θ + sin θ * (sin θ * u) := by linarith
    have h6 : sin θ * (sin θ * u) ≤ sin θ ^ 2 / 6 := by
      have h8 : sin θ * u ≤ sin θ * (1 / 6) := mul_le_mul_of_nonneg_left hu6.le hs0.le
      have := mul_le_mul_of_nonneg_left h8 hs0.le
      nlinarith
    have h7 : sin Φ ≤ (-cos θ + sin θ ^ 2 / 6) / (2 * sin θ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc sin Φ ≤ (-cos θ + sin θ ^ 2 / 6) / (2 * sin θ) := h7
      _ = -cos θ / (2 * sin θ) + sin θ / 12 := by field_simp; ring
  refine ⟨hsΦ0, hσ, hcΦ0, hlam2, fun hLM => ?_⟩
  -- `s λ ≤ A + B ≤ 5 s`
  have hv := hM.v_sharp
  rw [L1622.Y1_zero] at hv
  have hB5 : B ≤ sin θ * (2 + 2 / 3 * L * ((1 - -cos θ) / sin θ)) := by
    rw [hBdef, Bph]
    have := mul_nonneg ha0 (mul_nonneg hs0.le hu0.le)
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + vSol (-cos θ) (sin θ) L L ≤
      2 + 2 / 3 * L * ((1 - -cos θ) / sin θ)) hs0.le
    linarith
  have hB5' : sin θ * (2 + 2 / 3 * L * ((1 - -cos θ) / sin θ)) = 2 * sin θ + 2 / 3 * L * (1 - -cos θ) := by
    field_simp
  have hAB5 : A + B ≤ 5 * sin θ := by
    have : A ≤ 1 / 2 + 7 / 20 + 1 / 6 := by
      have h6 : sin θ * (sin θ * u) ≤ 1 / 6 := by
        have := mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ sin θ * u) hs1
        linarith
      linarith
    have : 2 / 3 * L * (1 - -cos θ) ≤ 2 / 3 * L := by nlinarith
    nlinarith
  -- `Φ ≥ a/(5s)`
  have hlamΦ : -cos θ ≤ 5 * sin θ * sin Φ := by
    have h1 : (A * sin Φ + B * cos Φ) * sin Φ ≤ 5 * sin θ * sin Φ :=
      mul_le_mul_of_nonneg_right (hAB.trans hAB5) hsΦ0
    have : 0 ≤ sin θ * (sin θ * u) := by positivity
    linarith
  have hΦt : -cos θ / sin θ / 5 ≤ Φ := by
    have : -cos θ / sin θ / 5 ≤ sin Φ := by
      rw [div_div, div_le_iff₀ (by positivity)]; linarith
    exact this.trans (sin_le hΦm.1)
  have hθπ : θ < π := hθ.2.trans_lt (ObtuseFive.θ₂_lt_two_pi_div_three.trans (by linarith [pi_pos]))
  have hθt := ObtuseFive.sub_pi_div_two_le hθ.1 hθπ
  have hpi := pi_lt_d4
  linarith

/-- **`λ Φ_L ≥ g∗ (A ℓ - Ē σ)`.** -/
theorem lamPhi_ge
    (hlam : (Aph (-cos θ) (sin θ) L L * sin (PhiDiag θ L) +
          Bph (-cos θ) (sin θ) L L * cos (PhiDiag θ L)) / sin θ * ΦL =
        (sin θ * cos (PhiDiag θ L) + -cos θ * sin (PhiDiag θ L)) * uL -
          sin (PhiDiag θ L) * vL)
    (hA0 : 0 ≤ mAq (-cos θ) (sin θ) L) :
    gsD θ L uL vL * (mAq (-cos θ) (sin θ) L * mEll (-cos θ) (sin θ) L -
        mEh (-cos θ) (sin θ) L * mSig (-cos θ) (sin θ)) ≤
      (Aph (-cos θ) (sin θ) L L * sin (PhiDiag θ L) +
          Bph (-cos θ) (sin θ) L L * cos (PhiDiag θ L)) / sin θ * ΦL := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, hk0, -, -⟩ := trig_Icc hθ
  have ha0 := hP.a_nonneg
  obtain ⟨hsΦ0, hσ, hcΦ0, -, -⟩ := phase_bounds hθ hL0 hL hu hv
  obtain ⟨hgs0, hr1, -, -⟩ := lin_all hθ hL0 hL hu hv
  obtain ⟨-, huL, -, -⟩ := lin_signs hθ hL0 hL hu hv
  obtain ⟨hEh, -, hE0⟩ := exp_bounds (θ := θ) (L := L) (mul_nonneg (by rw [neg_div]; linarith) hL0.le)
  have hve := vL_eq hθ hL0 hL hu hv
  set Φ := PhiDiag θ L
  set E := exp (cos θ / sin θ * L)
  set W := E * ObtuseFive.Ew θ L
  set gs := gsD θ L uL vL
  set σ := mSig (-cos θ) (sin θ)
  have hW : W ≤ L := expEw_le (by linarith) hL0.le
  have hW0 : 0 ≤ W := mul_nonneg hE0.le (ObtuseFive.Ew_nonneg θ hL0.le)
  rw [hlam, hve]
  -- the coefficient of `u_L`
  have hc1 : cos Φ ^ 2 ≤ cos Φ := by nlinarith [cos_le_one Φ]
  have hsc := sin_sq_add_cos_sq Φ
  have hsσ : sin Φ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hsΦ0 hσ 2
  have hcoef : mAq (-cos θ) (sin θ) L ≤
      sin θ * cos Φ + -cos θ * sin Φ - sin Φ * W / (2 * sin θ) := by
    unfold mAq
    have h1 : sin θ * (1 - σ ^ 2) ≤ sin θ * cos Φ := by
      apply mul_le_mul_of_nonneg_left _ hs0.le; nlinarith
    have h2 : sin Φ * W / (2 * sin θ) ≤ σ * L / (2 * sin θ) :=
      div_le_div_of_nonneg_right (mul_le_mul hσ hW hW0 (hsΦ0.trans hσ)) (by positivity)
    have h3 : 0 ≤ -cos θ * sin Φ := mul_nonneg ha0 hsΦ0
    linarith
  have hk1 : mAq (-cos θ) (sin θ) L * (mEll (-cos θ) (sin θ) L * gs) ≤
      mAq (-cos θ) (sin θ) L * uL := mul_le_mul_of_nonneg_left hr1 hA0
  have hk2 : mAq (-cos θ) (sin θ) L * uL ≤
      (sin θ * cos Φ + -cos θ * sin Φ - sin Φ * W / (2 * sin θ)) * uL :=
    mul_le_mul_of_nonneg_right hcoef huL.le
  have hk3 : sin Φ * E * gs ≤ σ * mEh (-cos θ) (sin θ) L * gs :=
    mul_le_mul_of_nonneg_right (mul_le_mul hσ hEh hE0.le (hsΦ0.trans hσ)) hgs0.le
  have e : (sin θ * cos Φ + -cos θ * sin Φ) * uL - sin Φ * (E * gs + uL / (2 * sin θ) * W) =
      (sin θ * cos Φ + -cos θ * sin Φ - sin Φ * W / (2 * sin θ)) * uL - sin Φ * E * gs := by
    field_simp
    ring
  rw [e]
  nlinarith

/-- **The bracket is at least `β g∗`.** -/
theorem brk_ge :
    gsD θ L uL vL * mBeta (-cos θ) (sin θ) L ≤
      gsD θ L uL vL - (1 + 2 * eD θ * VDiag θ L) / (1 + 2 * eD θ * UDiag θ L) *
        (uL * exp (-(-cos θ / sin θ) * L) + (1 - VDiag θ L) / (2 * sin θ)) := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, hk0, hk1, hs2⟩ := trig_Icc hθ
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  have hM := hP.setup hd
  have ha0 := hP.a_nonneg
  have ha1 := hP.a_lt
  have hLle := hP.L_le
  have hL1 : L ≤ 1 := hLle.trans (by norm_num)
  obtain ⟨hgs0, -, hr2, hZ⟩ := lin_all hθ hL0 hL hu hv
  obtain ⟨-, huL, -, -⟩ := lin_signs hθ hL0 hL hu hv
  obtain ⟨hEh, hEl, hE0⟩ := exp_bounds (θ := θ) (L := L) (mul_nonneg (by rw [neg_div]; linarith) hL0.le)
  have hV1 : VDiag θ L < 1 := by
    have := hM.V_lt_one
    simp only [FiveSofa.Moments.pw, le_refl, if_true] at this
    rw [VDiag_eq hP]; exact this
  have hUeq : UDiag θ L = Xs (-cos θ) (sin θ) L L L := rfl
  have he : eD θ = 1 / 2 - -cos θ := by unfold eD; ring
  have he0 : 0 ≤ eD θ := by rw [he]; linarith
  -- `U ≥ L(1 - tL)`
  have hXb := (hM.X_bounds hL0.le).1
  have hU0 : 0 ≤ UDiag θ L := (hP.X_cut hd).1.le
  have hEeq : exp (-(-cos θ / sin θ) * L) = exp (cos θ / sin θ * L) := by ring_nf
  have hUW : L * (1 - -cos θ / sin θ * L) ≤ UDiag θ L := by
    rw [hUeq]
    have hu0 := hP.uSol_pos hd
    have h1 : exp (-(-cos θ / sin θ) * L) * (L / sin θ) ≤
        exp (-(-cos θ / sin θ) * L) * (uSol (-cos θ) (sin θ) L L + L / sin θ) :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have h2 : L ≤ L / sin θ := by rw [le_div_iff₀ hs0]; nlinarith
    have h3 : exp (cos θ / sin θ * L) * L ≤ exp (cos θ / sin θ * L) * (L / sin θ) :=
      mul_le_mul_of_nonneg_left h2 hE0.le
    have h4 : (1 - -cos θ / sin θ * L) * L ≤ exp (cos θ / sin θ * L) * L :=
      mul_le_mul_of_nonneg_right hEl hL0.le
    rw [hEeq] at h1 hXb
    linarith
  have h1tL : 0 ≤ 1 - -cos θ / sin θ * L := by
    have : -cos θ / sin θ * L ≤ 3 / 8 * 1 :=
      mul_le_mul (by rw [neg_div]; linarith) hL1 hL0.le (by norm_num)
    linarith
  -- `ρ ≤ mRho`
  have hDp : 0 < 1 + 2 * eD θ * UDiag θ L := by have := mul_nonneg he0 hU0; linarith
  have hW0 : 0 ≤ L * (1 - -cos θ / sin θ * L) := mul_nonneg hL0.le h1tL
  have hρ : (1 + 2 * eD θ * VDiag θ L) / (1 + 2 * eD θ * UDiag θ L) ≤ mRho (-cos θ) (sin θ) L := by
    unfold mRho
    rw [← he]
    have s1 : (1 + 2 * eD θ * VDiag θ L) / (1 + 2 * eD θ * UDiag θ L) ≤
        (1 + 2 * eD θ) / (1 + 2 * eD θ * UDiag θ L) :=
      div_le_div_of_nonneg_right (by nlinarith) hDp.le
    have s2 : (1 + 2 * eD θ) / (1 + 2 * eD θ * UDiag θ L) ≤
        (1 + 2 * eD θ) / (1 + 2 * eD θ * (L * (1 - -cos θ / sin θ * L))) :=
      div_le_div_of_nonneg_left (by linarith) (by have := mul_nonneg he0 hW0; linarith)
        (by nlinarith [mul_le_mul_of_nonneg_left hUW he0])
    exact s1.trans s2
  have hρ0 : 0 ≤ (1 + 2 * eD θ * VDiag θ L) / (1 + 2 * eD θ * UDiag θ L) := by
    have hV0 : 0 ≤ VDiag θ L := by
      have := hM.V_gt
      simp only [FiveSofa.Moments.pw, le_refl, if_true] at this
      rw [VDiag_eq hP]; linarith
    have := mul_nonneg he0 hV0
    exact div_nonneg (by linarith) hDp.le
  -- the inner bound
  rw [hEeq]
  have hin : exp (cos θ / sin θ * L) * uL + (1 - VDiag θ L) / (2 * sin θ) ≤
      gsD θ L uL vL * (mEh (-cos θ) (sin θ) L * r2B L (sin θ) + q2B L (sin θ) / (2 * sin θ)) := by
    have hD : 0 < Dr L (sin θ) := by
      unfold Dr
      have hL2 : L ^ 2 ≤ 94 / 100 := by nlinarith
      rw [sub_pos, div_lt_iff₀ (by positivity)]
      nlinarith
    have hr0 : 0 ≤ r2B L (sin θ) := r2B_nonneg hL0.le le_rfl hs0 le_rfl hs1 hL1 hD
    have k1 : exp (cos θ / sin θ * L) * uL ≤ mEh (-cos θ) (sin θ) L * (r2B L (sin θ) * gsD θ L uL vL) :=
      mul_le_mul hEh hr2 huL.le (hE0.le.trans hEh)
    have k2 : (1 - VDiag θ L) / (2 * sin θ) ≤ q2B L (sin θ) * gsD θ L uL vL / (2 * sin θ) :=
      div_le_div_of_nonneg_right hZ (by positivity)
    have e : gsD θ L uL vL * (mEh (-cos θ) (sin θ) L * r2B L (sin θ) + q2B L (sin θ) / (2 * sin θ)) =
        mEh (-cos θ) (sin θ) L * (r2B L (sin θ) * gsD θ L uL vL) +
          q2B L (sin θ) * gsD θ L uL vL / (2 * sin θ) := by ring
    rw [e]; linarith
  have hin0 : 0 ≤ exp (cos θ / sin θ * L) * uL + (1 - VDiag θ L) / (2 * sin θ) := by
    have : 0 ≤ (1 - VDiag θ L) / (2 * sin θ) := div_nonneg (by linarith) (by positivity)
    have := mul_nonneg hE0.le huL.le
    linarith
  have hfin := mul_le_mul hρ hin hin0 (hρ0.trans hρ)
  unfold mBeta
  nlinarith

/-- **`h_V ≥ s/(1 + 3e)`.** -/
theorem hV_ge :
    mHV (-cos θ) (sin θ) ≤
      sin θ / ((1 + 2 * eD θ * UDiag θ L) * Theta3.Q3 θ (ZDiag θ L)) := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, -, -, hs2⟩ := trig_Icc hθ
  have hsg : 117 / 125 ≤ sin θ := by nlinarith
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  have hM := hP.setup hd
  have ha0 := hP.a_nonneg
  have ha1 := hP.a_lt
  have hLle := hP.L_le
  have he : eD θ = 1 / 2 - -cos θ := by unfold eD; ring
  have he0 : 0 ≤ eD θ := by rw [he]; linarith
  have hUeq : UDiag θ L = Xs (-cos θ) (sin θ) L L L := rfl
  have hU0 : 0 ≤ UDiag θ L := (hP.X_cut hd).1.le
  have hU53 : UDiag θ L ≤ 5 / 3 := by
    rw [hUeq]
    have := hM.X_le hL0.le
    have hu6 := hM.u_lt
    have : L / sin θ ≤ 3 / 2 := by rw [div_le_iff₀ hs0]; nlinarith
    linarith
  have hVb : 2 / 3 < VDiag θ L ∧ VDiag θ L < 1 := by
    have h1 := hM.V_gt
    have h2 := hM.V_lt_one
    simp only [FiveSofa.Moments.pw, le_refl, if_true] at h1 h2
    rw [VDiag_eq hP]; exact ⟨h1, h2⟩
  have hDp : 1 ≤ 1 + 2 * eD θ * UDiag θ L := by have := mul_nonneg he0 hU0; linarith
  have hDQ : (1 + 2 * eD θ * UDiag θ L) * Theta3.Q3 θ (ZDiag θ L) =
      1 + 2 * eD θ * VDiag θ L + eD θ * (VDiag θ L - UDiag θ L) ^ 2 / (1 + 2 * eD θ * UDiag θ L) := by
    rw [Q3_eq, ZDiag]
    exact DQ_eq he (by linarith)
  have hsq : (VDiag θ L - UDiag θ L) ^ 2 ≤ 1 := by nlinarith
  have hfrac : eD θ * (VDiag θ L - UDiag θ L) ^ 2 / (1 + 2 * eD θ * UDiag θ L) ≤ eD θ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hsq he0]
  have hpos : 0 < (1 + 2 * eD θ * UDiag θ L) * Theta3.Q3 θ (ZDiag θ L) :=
    mul_pos (by linarith) (Q3_pos he0 ha0 _)
  unfold mHV
  rw [← he]
  apply div_le_div_of_nonneg_left hs0.le hpos
  rw [hDQ]
  nlinarith [mul_le_mul_of_nonneg_left hVb.2.le he0]

end Phase

/-- **Lemma 16.4.1 (Monotonicity of the meeting time).** For `θ ∈ [π/2, θ₂]` and
`0 < L ≤ θ₂/2` with `L + Φ(L) ≤ θ/2` (that is, `L ≤ M`), the excess time `S` is differentiable
at `L` and `S_L > 0`. -/
theorem lemma_16_4_1 {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {L : ℝ} (hL0 : 0 < L)
    (hL : L ≤ θ₂ / 2) (hLM : L + PhiDiag θ L ≤ θ / 2) :
    ∃ SL : ℝ, HasDerivAt (SDiag θ) SL L ∧ 0 < SL := by
  have hP := prm_at hθ hL0 hL
  obtain ⟨hs0, -, -, -⟩ := trig_Icc hθ
  have hs := hs0.ne'
  have hd : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  have ha0 := hP.a_nonneg
  have ha1 := hP.a_lt
  have he : eD θ = 1 / 2 - -cos θ := by unfold eD; ring
  have he0 : 0 ≤ eD θ := by rw [he]; linarith
  have hU0 : 0 ≤ UDiag θ L := (hP.X_cut hd).1.le
  have hDp : 0 < 1 + 2 * eD θ * UDiag θ L := by have := mul_nonneg he0 hU0; linarith
  obtain ⟨uL, hu⟩ := hasDerivAt_uDiag hθ hL0 hL
  obtain ⟨vL, hv⟩ := hasDerivAt_vDiag hθ hL0 hL
  obtain ⟨ΦL, hΦ, hlam⟩ := hasDerivAt_PhiDiag hθ hL0 hL hu hv
  have hU := hasDerivAt_UDiag hθ hL0 hL hu hv
  have hV := hasDerivAt_VDiag hθ hL0 hL hu hv
  have hS := hasDerivAt_SDiag he0 ha0 hDp.ne' hU hV hΦ
  refine ⟨_, hS, ?_⟩
  -- the formula for `S_L`
  have hQ0 := Q3_pos he0 ha0 (ZDiag θ L)
  have hfl := flow_identity (s := sin θ) (a := -cos θ) (e := eD θ) (U := UDiag θ L)
    (V := VDiag θ L) (EuL := uL * exp (-(-cos θ / sin θ) * L)) (gs := gsD θ L uL vL)
    (Q := Theta3.Q3 θ (ZDiag θ L)) hs he hDp.ne' (by rw [Q3_eq, ZDiag]) hQ0.ne'
  have hS' : ΦL + 1 + sin θ * (1 / Theta3.Q3 θ (ZDiag θ L) *
      (((gsD θ L uL vL + (-cos θ * VDiag θ L - (1 + UDiag θ L) / 2) / sin θ) -
          (uL * exp (-(-cos θ / sin θ) * L) + (1 - -cos θ * UDiag θ L) / sin θ)) /
          (1 + 2 * eD θ * UDiag θ L) -
        (VDiag θ L - UDiag θ L) * (2 * eD θ * (uL * exp (-(-cos θ / sin θ) * L) +
          (1 - -cos θ * UDiag θ L) / sin θ)) / (1 + 2 * eD θ * UDiag θ L) ^ 2)) =
      ΦL + sin θ / ((1 + 2 * eD θ * UDiag θ L) * Theta3.Q3 θ (ZDiag θ L)) *
        (gsD θ L uL vL - (1 + 2 * eD θ * VDiag θ L) / (1 + 2 * eD θ * UDiag θ L) *
          (uL * exp (-(-cos θ / sin θ) * L) + (1 - VDiag θ L) / (2 * sin θ))) := by
    rw [← hfl]; unfold gsD; ring
  -- the estimates
  have hLlt := (phase_bounds hθ hL0 hL hu hv).2.2.2.2 hLM
  obtain ⟨-, -, -, hlam2, -⟩ := phase_bounds hθ hL0 hL hu hv
  have hsa : sin θ ^ 2 + (-cos θ) ^ 2 = 1 := by rw [neg_sq]; exact sin_sq_add_cos_sq θ
  obtain ⟨hA0, -, hβ0, hch⟩ := mcore hsa hs0 ha0 ha1 hL0 hLlt
  have hlp := lamPhi_ge hθ hL0 hL hu hv hlam hA0
  have hbr := brk_ge hθ hL0 hL hu hv
  have hhv := hV_ge hθ hL0 hL hu hv
  obtain ⟨hgs0, -, -, -⟩ := lin_all hθ hL0 hL hu hv
  set lam := (Aph (-cos θ) (sin θ) L L * sin (PhiDiag θ L) +
    Bph (-cos θ) (sin θ) L L * cos (PhiDiag θ L)) / sin θ
  set hVt := sin θ / ((1 + 2 * eD θ * UDiag θ L) * Theta3.Q3 θ (ZDiag θ L))
  set brk := gsD θ L uL vL - (1 + 2 * eD θ * VDiag θ L) / (1 + 2 * eD θ * UDiag θ L) *
    (uL * exp (-(-cos θ / sin θ) * L) + (1 - VDiag θ L) / (2 * sin θ))
  set gs := gsD θ L uL vL
  have hHV0 : 0 ≤ mHV (-cos θ) (sin θ) := by unfold mHV; exact div_nonneg hs0.le (by linarith)
  have hb0 : 0 ≤ gs * mBeta (-cos θ) (sin θ) L := mul_nonneg hgs0.le hβ0
  have k1 : mHV (-cos θ) (sin θ) * (gs * mBeta (-cos θ) (sin θ) L) ≤ hVt * brk :=
    mul_le_mul hhv hbr hb0 (hHV0.trans hhv)
  have k2 : 2 * (hVt * brk) ≤ lam * (hVt * brk) :=
    mul_le_mul_of_nonneg_right hlam2 ((mul_nonneg hHV0 hb0).trans k1)
  have hsum : 0 < lam * (ΦL + hVt * brk) := by
    have e : gs * mChain (-cos θ) (sin θ) L =
        gs * (mAq (-cos θ) (sin θ) L * mEll (-cos θ) (sin θ) L -
          mEh (-cos θ) (sin θ) L * mSig (-cos θ) (sin θ)) +
        2 * (mHV (-cos θ) (sin θ) * (gs * mBeta (-cos θ) (sin θ) L)) := by unfold mChain; ring
    have := mul_pos hgs0 hch
    nlinarith
  have hfin : 0 < ΦL + hVt * brk := pos_of_mul_pos_right hsum (by linarith)
  rw [← hS'] at hfin
  exact hfin

/-- **Lemma 16.4.1, in terms of `M`.** If `0 < M ≤ θ₂/2` and `M + Φ(M) = θ/2`, then `S_L > 0` for
every `0 < L ≤ M`. -/
theorem lemma_16_4_1_M {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {M : ℝ} (hM : M ≤ θ₂ / 2)
    (hMeq : M + PhiDiag θ M = θ / 2) {L : ℝ} (hL0 : 0 < L) (hLM : L ≤ M) :
    ∃ SL : ℝ, HasDerivAt (SDiag θ) SL L ∧ 0 < SL := by
  refine lemma_16_4_1 hθ hL0 (hLM.trans hM) ?_
  have hd : ∀ y ∈ Icc L M, ∃ D, HasDerivAt (fun y => y + PhiDiag θ y) D y ∧ 0 < D := by
    intro y hy
    obtain ⟨-, -, -, -, ΦL, -, -, -, -, hΦ, -, -, -, -, h5⟩ :=
      lemma_16_2_3 hθ (hL0.trans_le hy.1) (hy.2.trans hM)
    exact ⟨1 + ΦL, (hasDerivAt_id y).add hΦ, by linarith⟩
  have hmono : MonotoneOn (fun y => y + PhiDiag θ y) (Icc L M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc L M) ?_ ?_ ?_
    · intro y hy
      obtain ⟨D, hD, -⟩ := hd y hy
      exact hD.continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      obtain ⟨D, hD, -⟩ := hd y (Ioo_subset_Icc_self hy)
      exact hD.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      obtain ⟨D, hD, hD0⟩ := hd y (Ioo_subset_Icc_self hy)
      rw [hD.deriv]; exact hD0.le
  have := hmono ⟨le_rfl, hLM⟩ ⟨hLM, le_rfl⟩ hLM
  simp only at this
  linarith

end AngledSofa.Paper.L1641
