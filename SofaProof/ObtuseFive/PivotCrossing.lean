import SofaProof.ObtuseFive.PivotCrossAlg
import SofaProof.ObtuseFive.PivotCrossBound
import SofaProof.ObtuseFive.PivotCrossW

/-!
# The crossing derivative is nonzero (Lemma 16.4.1, `S_L > 0`)

We prove `CrossingO` (`JacobianO.lean`) with no hypothesis. At an obtuse-type root with
`ψ > θ/2` on `[π/2, θ₂)`:

* `crossK = -s W` (`crossK_eq`, the partials of the junction, `cross_identity`);
* the direction `(1, u_L, v_L)` solves the linearized moment equations (`momDir_eqs`), so
  `lin_bounds` applies;
* the root gives `0 ≤ U ≤ V < 1` (the junction and Lemma 16.1.1), `2 ≤ λ < 11/4`
  (`lamBounds_obtuse`), `4a/(11 s) ≤ sin φ ≤ φ`, `sin(θ - φ) ≥ 7/10`, `θ/2 ≤ π/4 + t/2`,
  and `1 - ω² ξ²/2 ≤ C₀(ξ) ≤ 1`, `0 ≤ S₁(ξ) ≤ ξ`;
* so `W > 0` (`W_pos`).

Together with `phasePivotO` and `momentPivotO` this gives `ObtuseSimple` with no hypothesis
(`obtuseSimple`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set AngledSofa.PivotNum

local notation "E3" => ℝ × ℝ × ℝ

/-- The direction `momDir` solves the two linearized moment equations. -/
theorem momDir_eqs {DI DR : E3 →L[ℝ] ℝ} (h : momDet DI DR ≠ 0) :
    DI (1, 0, 0) + (momDir DI DR).2.1 * DI (0, 1, 0) + (momDir DI DR).2.2 * DI (0, 0, 1) = 0 ∧
      DR (1, 0, 0) + (momDir DI DR).2.1 * DR (0, 1, 0) + (momDir DI DR).2.2 * DR (0, 0, 1) = 0 := by
  simp only [momDir]
  constructor
  · field_simp
    simp only [momDet]
    ring
  · field_simp
    simp only [momDet]
    ring

/-- From the junction: `U ≤ V`. -/
theorem U_le_V {s c τ C S U V : ℝ} (hs : 0 < s) (hC : 0 < C) (hS : 0 ≤ S)
    (hP : 0 < 1 + (c + 1 / 2) * (U + V)) (hτ : τ * s = 1 - c) (hsc : s ^ 2 + c ^ 2 = 1)
    (hroot : ((s * U + τ) - (s * V + τ)) * s * C +
      S * ((c + 1 / 2) * ((s * U + τ) + (s * V + τ)) + τ - s) = 0) : U ≤ V := by
  have hτ2 : τ * (1 + c) = s := by
    have h : s * (τ * (1 + c) - s) = 0 := by linear_combination (1 + c) * hτ - hsc
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hs.ne'
    · linarith
  have e : s * (s * (U - V) * C + S * (1 + (c + 1 / 2) * (U + V))) = 0 := by
    linear_combination hroot - 2 * S * hτ2
  rcases mul_eq_zero.mp e with h | h
  · exact absurd h hs.ne'
  · by_contra hn
    have hn := not_le.mp hn
    have : 0 < s * (U - V) * C := mul_pos (mul_pos hs (by linarith)) hC
    have : 0 ≤ S * (1 + (c + 1 / 2) * (U + V)) := mul_nonneg hS hP.le
    linarith

/-- `sin x ≥ 7/10` on `[π/4, 2]`. -/
theorem sin_ge_seven_tenths {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ 2) : 7 / 10 ≤ sin x := by
  have hq : 7 / 10 ≤ sin (π / 4) := by
    rw [sin_pi_div_four]
    have : (7 / 5 : ℝ) ≤ √2 := by
      rw [show (7 / 5 : ℝ) = √((7 / 5) ^ 2) by rw [sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by norm_num)
    linarith
  rcases le_total x (π / 2) with h | h
  · exact hq.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h h0)
  · rw [← sin_pi_sub]
    exact hq.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith) (by linarith [pi_gt_d2]))

/-- `θ - π/2 ≤ -cot θ` on `[π/2, π)`. -/
theorem sub_pi_div_two_le {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ < π) :
    θ - π / 2 ≤ -cos θ / sin θ := by
  have h := Real.le_tan (x := θ - π / 2) (by linarith) (by linarith)
  rw [tan_eq_sin_div_cos, sin_sub_pi_div_two, cos_sub_pi_div_two] at h
  exact h

/-- The functions `C₀` and `S₁` on `[0, 1]` for `θ ∈ AngW`. -/
theorem C₀_S₁_bounds {θ ξ : ℝ} (hW : θ ∈ AngW) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    0 < C₀ θ ξ ∧ C₀ θ ξ ≤ 1 ∧ 1 - (-kappa3Sq θ) * ξ ^ 2 / 2 ≤ C₀ θ ξ ∧ 0 ≤ S₁ θ ξ ∧
      S₁ θ ξ ≤ ξ := by
  have hk := kappa_neg_W hW
  set ω := sqrt (-kappa3Sq θ) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.mpr (by linarith)
  have hω2 : ω ^ 2 = -kappa3Sq θ := sq_sqrt (by linarith)
  have hω1 : ω ≤ 1 := by
    -- `-κ = (1 - 4c²)/(4s²) ≤ 1` on `AngW`
    have hs := sin_pos_W hW
    have h1 : -kappa3Sq θ ≤ 1 := by
      have hc1 : cos θ < 1 / 2 := by
        have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos, hW.2])
          hW.1
        rwa [cos_pi_div_three] at this
      have hc2 : -(1 / 2) < cos θ := by
        have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos, hW.1]) (by linarith [pi_pos])
          hW.2
        rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
        linarith
      have hsc := sin_sq_add_cos_sq θ
      unfold kappa3Sq
      rw [neg_div', div_le_one (by positivity)]
      nlinarith
    nlinarith
  rw [C₀_W hW, S₁_W hW, ← hω]
  have hx0 : 0 ≤ ω * ξ := mul_nonneg hω0.le hξ0
  have hlow : 1 - ω ^ 2 * ξ ^ 2 / 2 ≤ cos (ω * ξ) := by
    have := one_sub_sq_div_two_le_cos (x := ω * ξ)
    rw [mul_pow] at this
    exact this
  have hωξ : ω ^ 2 * ξ ^ 2 ≤ 1 := by
    have : ω * ξ ≤ 1 := by nlinarith
    nlinarith
  refine ⟨by linarith, cos_le_one _, ?_, ?_, ?_⟩
  · rw [← hω2]; exact hlow
  · exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx0 (by nlinarith [pi_gt_three])) hω0.le
  · rw [div_le_iff₀ hω0]
    have := sin_le hx0
    linarith

/-- **`CrossingO`**: the crossing derivative is nonzero at every obtuse-type root with
`ψ > θ/2` on `[π/2, θ₂)` (Lemma 16.4.1). -/
theorem crossingO : CrossingO := by
  intro θ hθ c hc hψ
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at hc hψ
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
  have hξ0 : 0 < ξ := by rw [hξdef, hLdef]; linarith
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
  obtain ⟨hC0, hC1, hCl, hS0, hS1⟩ := C₀_S₁_bounds hW hξ0.le hξ1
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
  have hdet := momentPivotO θ hθ (φ, ψ, lam) ⟨hφ0, hψ1, hψ2, hmatch⟩ hψ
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
    hCl' hS0 hS1 hξ0.le hP1 hP2 hΦ hlam2 hlam3.le hsA hsφ0.le (sin_le hφ0.le) hgs0 huL0 hr1
    hr2 (by linarith) hZ hvL0 (by rw [neg_div]; exact hvb) (exp_pos _).le heL1 hgeo hφa hL0.le hL1

/-- **`ObtuseSimple`, with no hypothesis**: the Jacobian of the obtuse system is invertible at
every obtuse-type root with `ψ > θ/2` on `[π/2, θ₂)` (Section 16.4). -/
theorem obtuseSimple : ObtuseSimple :=
  obtuseSimple_of phasePivotO momentPivotO crossingO

end AngledSofa.ObtuseFive
