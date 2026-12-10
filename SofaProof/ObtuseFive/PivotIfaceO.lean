import SofaProof.ObtuseFive.PivotCrossing

/-!
# The obtuse Jacobian on the closed range `ψ ≥ θ/2`

`ObtuseSimple` (Section 16.4) asks for `ψ > θ/2`. The proofs of the three pivots use only
`ψ ≥ θ/2`, which is part of `ObtuseTypeRoot`, so they cover the interface `ψ = θ/2` as well. We
record this here (`obtuseDet_root`): the partial Jacobian of the obtuse system is invertible
at every obtuse-type root on `[π/2, θ₂)`, including the roots on the interface, which is used
for "regularity at the switch" in Section 16.4.3. The proof of the crossing step is that of
`crossingO`, with `ξ = ψ - θ/2 ≥ 0` in place of `ξ > 0`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set AngledSofa.PivotNum

local notation "E3" => ℝ × ℝ × ℝ

/-- The crossing derivative is nonzero at every obtuse-type root on `[π/2, θ₂)`
(Lemma 16.4.1, on the closed range `ψ ≥ θ/2`). -/
theorem crossingO_root {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) {c : E3}
    (hc : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) :
    crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
      (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)) ≠ 0 := by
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
  refine mul_ne_zero (neg_ne_zero.mpr hsne) (ne_of_gt ?_)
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

/-- **The obtuse Jacobian is invertible at every obtuse-type root on `[π/2, θ₂)`**, including
`ψ = θ/2`. -/
theorem obtuseDet_root {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) {c : E3}
    (hc : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) :
    LinearMap.det (partialC PhiO (θ, c) : E3 →ₗ[ℝ] E3) ≠ 0 := by
  have hW := Ico_sub_W hθ
  have hs := (sin_pos_W hW).ne'
  have hl : c.2.2 ≠ 0 := by linarith [(lamBounds_obtuse hθ hc).1]
  have hφ : sin c.1 ≠ 0 := by
    have h1 := hc.1
    have h2 : c.1 < π := by
      linarith [hc.2.1, hc.2.2.1, hθ.2.trans FiveSofa.θ₂_lt_two, pi_gt_three]
    exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  obtain ⟨hs0, ht0, ht1, hs2⟩ := trig_bounds_Ico hθ
  have hL0 : 0 < (sig θ c).1 := by simp only [sig]; linarith [hc.2.2.1]
  have hL1 : (sig θ c).1 ≤ 1 := by
    simp only [sig]; linarith [hc.1, hc.2.1, hθ.2, FiveSofa.θ₂_lt_two]
  exact det_ne_zero_of_pivots (partialC_PhiO_apply hW c)
    (det_ne_zero_of_injective (sig_injective hs hl hφ)) (momDet_pos hs0 ht0 ht1 hs2 hL0 hL1).ne'
    (crossingO_root hθ hc)

end AngledSofa.ObtuseFive
