import SofaProof.ObtuseFive.PivotIface5

/-!
# The slope at the switch, reduced to the arm gap (Section 16.4.3)

"Regularity at the switch": `d(L - M)/dk = -(dΔ∗/dk)/∂_L R_O < 0`. We reduce the last conjunct
of `InterfaceTransversal'` (`InterfaceSlopeO`) to the sign of the variation of the arm gap
`Δ = f_mid(θ - ψ) - g_II(ψ)` along the interface (`InterfaceGapCrossingO`, the first statement
of Lemma 16.3.1).

* `slopeO_signs`: at every obtuse-type root, the crossing derivative is negative,
  `crossK = -s W < 0`, and `1 + Φ_L > 0` (Lemma 16.2.3, `Φ_L > -1/2`, in the weaker form we need).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set AngledSofa.PivotNum

local notation "E3" => ℝ × ℝ × ℝ

theorem slopeO_cos_ge {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) : 43 / 96 * L ^ 2 ≤ 1 - cos L := by
  have h := Real.cos_bound (x := L) (by rw [abs_of_pos hL0]; exact hL1)
  rw [abs_le, abs_of_pos hL0] at h
  have : L ^ 4 ≤ L ^ 2 := pow_le_pow_of_le_one hL0.le hL1 (by norm_num)
  nlinarith [h.2]

theorem slopeO_Ivw_ge {θ L : ℝ} (_hs : 0 < sin θ) (ht0 : 0 ≤ -(cos θ / sin θ)) (hL0 : 0 < L)
    (hL1 : L ≤ 1) :
    1 - cos L ≤ Ivw θ L := by
  have hIs : (∫ x in (0 : ℝ)..L, sin x) = 1 - cos L := by rw [integral_sin, cos_zero]
  rw [← hIs, Ivw]
  refine intervalIntegral.integral_mono_on hL0.le
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
  have h1 : 1 ≤ exp (-(cos θ / sin θ) * x) := one_le_exp (mul_nonneg ht0 hx.1)
  have h2 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [pi_gt_three, hx.2, hL1])
  nlinarith

theorem slopeO_Iuw_le {θ L : ℝ} (hs : 0 < sin θ) (ht0 : 0 ≤ -(cos θ / sin θ))
    (ht1 : -(cos θ / sin θ) ≤ 3 / 8) (hL0 : 0 < L) (hL1 : L ≤ 1) :
    0 ≤ Iuw θ L ∧ Iuw θ L ≤ MB L (-(cos θ / sin θ)) * (1 - cos L) := by
  have hIs : (∫ x in (0 : ℝ)..L, sin x) = 1 - cos L := by rw [integral_sin, cos_zero]
  have hE : Continuous (Ew θ) := continuous_Ew hs.ne'
  have hsin : ∀ x, 0 ≤ x → x ≤ L → 0 ≤ sin x := fun x hx hxL =>
    sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_gt_three])
  constructor
  · rw [Iuw]
    exact intervalIntegral.integral_nonneg hL0.le fun x hx =>
      mul_nonneg (Ew_nonneg θ hx.1) (hsin x hx.1 hx.2)
  rw [← hIs, ← intervalIntegral.integral_const_mul, Iuw]
  refine intervalIntegral.integral_mono_on hL0.le
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
  have h1 := Ew_le rfl ht0 (by linarith) hx.1 (hx.2.trans hL1)
  have h2 := hsin x hx.1 hx.2
  have h3 : x + (-(cos θ / sin θ)) ^ 2 * x ^ 3 / 3 ≤ MB L (-(cos θ / sin θ)) := by
    unfold MB
    have : x ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hx.1 hx.2 3
    have := mul_le_mul_of_nonneg_left this (sq_nonneg (-(cos θ / sin θ)))
    linarith [hx.2]
  exact mul_le_mul_of_nonneg_right (h1.trans h3) h2

theorem slopeO_mL_mul {L : ℝ} (h : 0 < 1 - cos L) : FiveSofa.Moments.mL L * (1 - cos L) = L - sin L := by
  unfold FiveSofa.Moments.mL; field_simp

theorem slopeO_s_gt {s : ℝ} (hs : 0 < s) (h : 351 / 400 < s ^ 2) : 93 / 100 < s := by
  nlinarith

theorem slopeO_MB_le {t L : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 8) (hL0 : 0 < L) (hL1 : L ≤ 1) :
    MB L t ≤ 1 + 3 / 64 := by
  unfold MB
  have h1 : L ^ 3 ≤ 1 := pow_le_one₀ hL0.le hL1
  have h2 : t ^ 2 ≤ 9 / 64 := by nlinarith
  have := mul_le_mul h2 h1 (by positivity) (by norm_num)
  linarith

/-- The algebra of `1 + Φ_L > 0`. -/
theorem slopeO_phi_alg {s L lam uL vL Z Iv Iu M sφ sA sL cL : ℝ} (hs : 93 / 100 < s)
    (hL0 : 0 < L) (_hL1 : L ≤ 1) (hC : 43 / 96 * L ^ 2 ≤ 1 - cL) (hsL : sL ≤ L)
    (hIv : 1 - cL ≤ Iv) (hIu0 : 0 ≤ Iu) (hIu : Iu ≤ M * (1 - cL)) (hM : M ≤ 1 + 3 / 64)
    (hZC : Z * (1 - cL) ≤ L ^ 3 / 6) (hZ0 : 0 < Z) (hsφ0 : 0 ≤ sφ) (hsφ1 : sφ ≤ 1)
    (hsA : 7 / 10 ≤ sA) (hlam : 2 ≤ lam) (huL : 0 ≤ uL)
    (hv : vL * Iv = Z * sL + uL * Iu / (2 * s)) :
    0 < lam * Iv + sA * uL * Iv - sφ * (vL * Iv) := by
  have hCpos : 0 < 1 - cL := lt_of_lt_of_le (by positivity) hC
  have hs0 : 0 < s := by linarith
  rw [hv]
  -- the term in `Z`
  have hA : sφ * (Z * sL) < lam * Iv := by
    have e1 : sφ * (Z * sL) ≤ Z * L := by
      rcases le_or_gt 0 sL with h | h
      · have : Z * sL ≤ Z * L := mul_le_mul_of_nonneg_left hsL hZ0.le
        have : sφ * (Z * sL) ≤ 1 * (Z * sL) :=
          mul_le_mul_of_nonneg_right hsφ1 (mul_nonneg hZ0.le h)
        linarith
      · have : sφ * (Z * sL) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hsφ0 (mul_nonpos_of_nonneg_of_nonpos hZ0.le h.le)
        have : 0 ≤ Z * L := mul_nonneg hZ0.le hL0.le
        linarith
    have e2 : Z * L < 2 * (1 - cL) := by
      have hL4 : Z * L * (1 - cL) ≤ L ^ 4 / 6 := by
        have := mul_le_mul_of_nonneg_left hZC hL0.le
        nlinarith
      have hC2 : 43 / 96 * L ^ 2 * (43 / 96 * L ^ 2) ≤ (1 - cL) * (1 - cL) :=
        mul_le_mul hC hC (by positivity) hCpos.le
      have hpos : 0 < L ^ 4 := by positivity
      by_contra hcon
      have hcon' : 2 * (1 - cL) ≤ Z * L := not_lt.mp hcon
      have := mul_le_mul_of_nonneg_right hcon' hCpos.le
      nlinarith
    have e3 : 2 * (1 - cL) ≤ lam * Iv := mul_le_mul hlam hIv hCpos.le (by linarith)
    linarith
  -- the term in `u_L`
  have hB : sφ * (uL * Iu / (2 * s)) ≤ sA * uL * Iv := by
    have e1 : Iu / (2 * s) ≤ 7 / 10 * (1 - cL) := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hM hCpos.le
      nlinarith
    have hIu0' : 0 ≤ Iu / (2 * s) := by positivity
    have e : uL * Iu / (2 * s) = uL * (Iu / (2 * s)) := by ring
    rw [e]
    have k1 : uL * (Iu / (2 * s)) ≤ uL * (7 / 10 * (1 - cL)) := mul_le_mul_of_nonneg_left e1 huL
    have k2 : sφ * (uL * (Iu / (2 * s))) ≤ 1 * (uL * (Iu / (2 * s))) :=
      mul_le_mul_of_nonneg_right hsφ1 (mul_nonneg huL hIu0')
    have k3 : 7 / 10 * (1 - cL) ≤ sA * Iv := mul_le_mul hsA hIv hCpos.le (by linarith)
    have k4 : uL * (7 / 10 * (1 - cL)) ≤ uL * (sA * Iv) := mul_le_mul_of_nonneg_left k3 huL
    linarith
  nlinarith

/-- **Signs at an obtuse-type root**: `crossK < 0` (Lemma 16.4.1, `S_L > 0`, with the sign) and
`1 + Φ_L > 0` (Lemma 16.2.3). The proof of the first is that of `crossingO_root`. For the second,
`v_L Iv = Z sin L + u_L Iu/(2s)` by the sine moment, with `Iv ≥ 1 - cos L`, `Iu ≤ M_L (1 - cos L)`,
`Z (1 - cos L) ≤ L - sin L` (`Z ≤ m_L`) and `λ ≥ 2`. -/
theorem slopeO_signs {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) {c : E3}
    (hc : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) :
    crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
      (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)) < 0 ∧
    0 < 1 + phiResp θ c (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.1
      (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.2 := by
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at hc
  have hW := Ico_sub_W hθ
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_bounds_Ico hθ
  have hsne : sin θ ≠ 0 := hs.ne'
  have hθ2 : θ < 2 := hθ.2.trans FiveSofa.θ₂_lt_two
  have hcos0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_gt_three])
  have ha1 : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2.le
  have hsc := sin_sq_add_cos_sq θ
  obtain ⟨hφ0, hψ1, hψ2, hmatch⟩ := hc
  set L := θ - ψ - φ with hLdef
  have hL0 : 0 < L := by rw [hLdef]; linarith
  have hL1 : L ≤ 1 := by rw [hLdef]; linarith
  set ξ := θ / 2 - φ - L with hξdef
  have hξ0 : 0 ≤ ξ := by rw [hξdef, hLdef]; linarith
  have hξ1 : ξ ≤ 1 := by rw [hξdef]; linarith
  set u := uOf θ φ lam with hu
  set v := vOf θ φ lam with hv
  have hsig : sig θ (φ, ψ, lam) = (L, u, v) := rfl
  set f := fw θ u L with hf
  set g := gw θ u v L with hg
  set τ := tan (θ / 2) with hτdef
  have hτ : τ * sin θ = 1 - cos θ := FiveSofa.tau_eq hsne
  -- the root data
  obtain ⟨hM, -⟩ := FiveSofa.momentSetup_obtuse hθ ⟨hφ0, hψ1, hψ2, hmatch⟩
  obtain ⟨hlam2, hlam3⟩ := lamBounds_obtuse hθ ⟨hφ0, hψ1, hψ2, hmatch⟩
  have hXL : FiveSofa.Xa θ φ lam L = (f - τ) / sin θ := by
    simp only [FiveSofa.Xa, fMid_shift hsne]; rfl
  have hYL : FiveSofa.Moments.pw L (FiveSofa.Y₁a θ φ lam) (FiveSofa.Y₂o θ φ ψ lam) L =
      (g - τ) / sin θ := by
    rw [FiveSofa.Moments.MomentSetup.pw_of_le le_rfl]
    simp only [FiveSofa.Y₁a, gII_shift hsne]; rfl
  have hU0 : 0 ≤ (f - τ) / sin θ := hXL ▸ hM.X_nonneg hL0.le
  have hV1 : (g - τ) / sin θ < 1 := hYL ▸ hM.V_lt_one
  have hV0 : 2 / 3 < (g - τ) / sin θ := hYL ▸ hM.V_gt
  have hu0 : 0 < u := hM.u_pos
  -- the junction
  have hroot : (f - g) * sin θ * C₀ θ ξ +
      S₁ θ ξ * ((cos θ + 1 / 2) * (f + g) + τ - sin θ) = 0 := by
    have e1 : θ - ψ = φ + L := by rw [hLdef]; ring
    have e2 : ψ - θ / 2 = ξ := by rw [hξdef, hLdef]; ring
    have h := hmatch.1
    rw [e1, e2, fMid_shift hsne, gII_shift hsne] at h
    exact h
  obtain ⟨hC0, hC1, hCl, hS0, hS1⟩ := C₀_S₁_bounds hW hξ0 hξ1
  have hP0 : 0 < 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) := by
    have : 0 ≤ (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hUV : (f - τ) / sin θ ≤ (g - τ) / sin θ :=
    U_le_V hs hC0 hS0 hP0 hτ (by linarith) (by
      have e1 : sin θ * ((f - τ) / sin θ) + τ = f := by field_simp; ring
      have e2 : sin θ * ((g - τ) / sin θ) + τ = g := by field_simp; ring
      rw [e1, e2]; exact hroot)
  -- the phase angle
  have hφ2 : φ < θ / 2 := by linarith
  have hsφ0 : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_gt_three])
  have hlamsin : sin θ * lam * sin φ = sin θ ^ 2 * u + (1 - cos φ) / 2 - cos θ := by
    rw [hu]
    unfold uOf fI
    have := FiveSofa.tau_eq hsne
    field_simp
    linear_combination 2 * this
  have hφa : 4 * -cos θ / (11 * sin θ) ≤ φ := by
    have h1 : -cos θ ≤ sin θ * lam * sin φ := by
      rw [hlamsin]
      have := mul_pos (pow_pos hs 2) hu0
      linarith [cos_le_one φ]
    have h2 : sin θ * lam * sin φ ≤ sin θ * (11 / 4) * sin φ := by
      have := mul_le_mul_of_nonneg_left hlam3.le hs.le
      exact mul_le_mul_of_nonneg_right this hsφ0.le
    have h3 : 4 * -cos θ / (11 * sin θ) ≤ sin φ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact h3.trans (sin_le hφ0.le)
  have hsA : 7 / 10 ≤ sin (θ - φ) := sin_ge_seven_tenths (by linarith [hθ.1]) (by linarith)
  have hgeo : φ + L + ξ ≤ TB (-cos θ / sin θ) := by
    have := sub_pi_div_two_le hθ.1 (by linarith [pi_gt_three])
    have e : φ + L + ξ = θ / 2 := by rw [hξdef]; ring
    rw [e, TB]
    linarith
  have hsa : sin θ ^ 2 = 1 - (-cos θ) ^ 2 := by linarith
  obtain ⟨-, -, hD, -⟩ := numeric_core (by linarith) ha1.le hL0.le hs hsa
    (by linarith)
  -- the linearized moment equations
  have hdet : momDet (fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam))) (fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam))) ≠ 0 :=
    (momDet_pos hs ht0 ht1 hs2 hL0 hL1).ne'
  have hl : (φ, ψ, lam).2.2 ≠ 0 := by simp only; linarith
  have hφs : sin (φ, ψ, lam).1 ≠ 0 := hsφ0.ne'
  obtain ⟨e1, e2⟩ := momDir_eqs hdet
  rw [crossK_eq hW hl hφs]
  set DI := fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) with hDI
  set DR := fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) with hDR
  set uL := (momDir DI DR).2.1 with huL
  set vL := (momDir DI DR).2.2 with hvL
  have hI1 : DI (1, 0, 0) = Yw θ u v L * sin L := by rw [hDI, hsig]; exact fderiv_MIw_L θ _
  have hI2 : DI (0, 1, 0) = -(Iuw θ L / (2 * sin θ)) := by
    rw [hDI, hsig]; exact fderiv_MIw_u hsne _
  have hI3 : DI (0, 0, 1) = Ivw θ L := by rw [hDI, hsig]; exact fderiv_MIw_v hsne _
  have hR1 : DR (1, 0, 0) = Yw θ u v L * cos L := by rw [hDR, hsig]; exact fderiv_MRw_L θ _
  have hR2 : DR (0, 1, 0) = -(Juw θ L / (2 * sin θ)) - sin θ := by
    rw [hDR, hsig]; exact fderiv_MRw_u hsne _
  have hR3 : DR (0, 0, 1) = Jvw θ L := by rw [hDR, hsig]; exact fderiv_MRw_v hsne _
  have hYw : Yw θ u v L = (g - τ) / sin θ - 1 := rfl
  rw [hI1, hI2, hI3, hYw] at e1
  rw [hR1, hR2, hR3, hYw] at e2
  have h1 : vL * Ivw θ L - uL / (2 * sin θ) * Iuw θ L = (1 - (g - τ) / sin θ) * sin L := by
    linear_combination e1
  have h2 : vL * Jvw θ L - uL / (2 * sin θ) * Juw θ L =
      (1 - (g - τ) / sin θ) * cos L + sin θ * uL := by
    linear_combination e2
  obtain ⟨hgs0, huL0, hr1, hr2, hZ, hvL0, hvb⟩ := lin_bounds (k := cos θ / sin θ)
    (gs := vL * exp (-(cos θ / sin θ) * L) - uL * Ew θ L / (2 * sin θ)) hs rfl (by linarith)
    ht1 hL0 hL1 hD (by linarith) h1 h2 rfl
  -- the phase response: `1 + Φ_L > 0`
  have hPhi : 0 < 1 + phiResp θ (φ, ψ, lam) uL vL := by
    have hCpos : 0 < 1 - cos L := by
      have := slopeO_cos_ge hL0 hL1
      have : 0 < L ^ 2 := by positivity
      linarith
    have hZm : 1 - (g - τ) / sin θ ≤ FiveSofa.Moments.mL L := hYL ▸ hM.one_sub_V_le
    have hmL : FiveSofa.Moments.mL L * (1 - cos L) = L - sin L := slopeO_mL_mul hCpos
    have hZC : (1 - (g - τ) / sin θ) * (1 - cos L) ≤ L ^ 3 / 6 := by
      have := mul_le_mul_of_nonneg_right hZm hCpos.le
      linarith [sin_ge_sub_cube hL0.le]
    have hIv := slopeO_Ivw_ge hs ht0 hL0 hL1
    have hIvpos : 0 < Ivw θ L := lt_of_lt_of_le hCpos hIv
    obtain ⟨hIu0, hIu⟩ := slopeO_Iuw_le hs ht0 ht1 hL0 hL1
    have hlam0 : 0 < lam := by linarith
    have key := slopeO_phi_alg (s := sin θ) (vL := vL) (lam := lam) (slopeO_s_gt hs hs2) hL0 hL1 (slopeO_cos_ge hL0 hL1)
      (sin_le hL0.le) hIv hIu0 hIu (slopeO_MB_le ht0 ht1 hL0 hL1) hZC (by linarith)
      hsφ0.le (sin_le_one φ) hsA hlam2 huL0 (by linear_combination h1)
    have e : 1 + phiResp θ (φ, ψ, lam) uL vL =
        (lam * Ivw θ L + sin (θ - φ) * uL * Ivw θ L - sin φ * (vL * Ivw θ L)) /
          (lam * Ivw θ L) := by
      unfold phiResp; simp only; field_simp; ring
    rw [e]
    exact div_pos key (mul_pos hlam0 hIvpos)
  refine ⟨?_, hPhi⟩
  -- the crossing derivative
  rw [fderiv_Jw_φ hW, fderiv_Jw_L hW, fderiv_Jw_u hW, fderiv_Jw_v hW]
  simp only [jder_eq_jdA]
  rw [hsig]
  dsimp only
  have hκ : kappa3Sq θ * (4 * sin θ ^ 2) = 4 * cos θ ^ 2 - 1 := by
    unfold kappa3Sq; field_simp
  rw [cross_identity (s := sin θ) (c := cos θ) (τ := tan (θ / 2)) (κ := kappa3Sq θ)
    (C := C₀ θ (θ / 2 - φ - L)) (S := S₁ θ (θ / 2 - φ - L)) (f := fw θ u L) (g := gw θ u v L)
    hsne hC0.ne' hτ (by linarith) hκ (ThreePhaseMatch.C₀_sq_sub θ _) hroot]
  refine mul_neg_of_neg_of_pos (neg_neg_of_pos hs) ?_
  unfold WA
  -- the bounds in the form of `W_pos`
  have hgseq : rexp (-(cos θ / sin θ) * L) * vL - Ew θ L * uL / (2 * sin θ) =
      vL * rexp (-(cos θ / sin θ) * L) - uL * Ew θ L / (2 * sin θ) := by ring
  rw [← hgseq] at hgs0 hr1 hr2 hZ hvb
  have e3 : 1 + cos θ / sin θ * L = 1 - -cos θ / sin θ * L := by ring
  rw [e3] at hr1
  have hCl' : 1 - (1 - 4 * (-cos θ) ^ 2) / (4 * sin θ ^ 2) * ξ ^ 2 / 2 ≤ C₀ θ ξ := by
    have : -kappa3Sq θ = (1 - 4 * (-cos θ) ^ 2) / (4 * sin θ ^ 2) := by unfold kappa3Sq; ring
    rw [← this]; exact hCl
  have hΦ : phiResp θ (φ, ψ, lam) uL vL * lam = sin (θ - φ) * uL - sin φ * vL := by
    unfold phiResp
    simp only
    field_simp
  have he0 : 0 ≤ cos θ + 1 / 2 := by linarith
  have hP1 : 1 ≤ 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) := by
    have : 0 ≤ (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) :=
      mul_nonneg he0 (by linarith)
    linarith
  have hP2 : 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) ≤ 2 - 2 * -cos θ := by
    have : (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) ≤ (cos θ + 1 / 2) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    linarith
  have heL1 : rexp (cos θ / sin θ * L) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le)
  exact W_pos (a := -cos θ) (e := cos θ + 1 / 2) hs hsa (by linarith) ha1.le (by ring) hC0 hC1
    hCl' hS0 hS1 hξ0 hP1 hP2 hΦ hlam2 hlam3.le hsA hsφ0.le (sin_le hφ0.le) hgs0 huL0 hr1
    hr2 (by linarith) hZ hvL0 (by rw [neg_div]; exact hvb) (exp_pos _).le heL1 hgeo hφa hL0.le hL1


end AngledSofa.ObtuseFive
