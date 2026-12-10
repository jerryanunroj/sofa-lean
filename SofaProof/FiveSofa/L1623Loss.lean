import SofaProof.FiveSofa.L1623Alg

/-!
# The loss along the diagonal at the interface (proof of Lemma 16.3.1, second half of (16.21))

`lossAtInterface : L1631.LossAtInterface`. At an interface root (`ψ = θ/2`, so `f = g` at `L`)
and along the direction `w` with `δθ = 0`, `δL = 1` that keeps both moments at zero, the variation
of the arm gap is `D_L = -Q₀/s - E u_L + g∗` (`E = e^{-kL}`, the paper's `k`), and

* `D_L ≤ 0` (`loss_claim1`, from `u_L ≥ r₁ g∗` and the upper bound on `g∗` of `lin_gs_upper`);
* `-D_L ≤ (E/s) · 2(1 + Φ_L)` (`loss_claim2`, from `u_L ≤ r₂ g∗`, `v_L ≤ κ g∗` and
  `loss_numeric`).

`loss_core` does the work in the coordinates `(L, u, v) = sig θ c`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1623

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631

local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- `r₂ ≤ 1` on the whole range. -/
theorem loss_r2B_le_one {L s : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hs : 117 / 125 ≤ s)
    (hs1 : s ≤ 1) : r2B L s ≤ 1 := by
  have hD : 0 < Dr 1 (117 / 125) := by norm_num [Dr]
  have := r2B_le hL0 hL1 (by norm_num) hs hs1 le_rfl hD
  refine this.trans ?_
  norm_num [r2B, Dr]

/-- The trigonometric bounds at the half angle: `sin(θ/2) ≤ 411/500`, `cos(θ/2) ≥ 57/100`. -/
theorem loss_half_bounds {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) :
    0 ≤ sin (θ / 2) ∧ sin (θ / 2) ≤ 411 / 500 ∧ 57 / 100 ≤ cos (θ / 2) := by
  have hθ2 : θ < 2 := hθ.2.trans FiveSofa.θ₂_lt_two
  have ha1 : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2.le
  have hp := pi_gt_three
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hσ0 : 0 ≤ sin (θ / 2) := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hγ0 : 0 ≤ cos (θ / 2) :=
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_gt_three]⟩).le
  have hc2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    have := cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  have hsc := sin_sq_add_cos_sq (θ / 2)
  refine ⟨hσ0, ?_, ?_⟩
  · nlinarith
  · nlinarith

theorem loss_s_ge {s : ℝ} (hs : 0 < s) (h : 351 / 400 < s ^ 2) : 117 / 125 ≤ s := by
  nlinarith

theorem loss_Q_ge {U A : ℝ} (hU0 : 0 ≤ U) (hU1 : U ≤ 1) (hA : A ≤ 7 / 20) :
    17 / 15 ≤ 3 / 2 + U / 2 - 2 * A * U := by
  nlinarith [mul_nonneg hU0 (by linarith : (0 : ℝ) ≤ 7 / 20 - A)]

theorem loss_m_nonneg {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) : 0 ≤ L / 2 - 5 * L ^ 3 / 96 := by
  nlinarith [pow_pos hL0 2, pow_pos hL0 3]

theorem loss_gc {gs β c Z sL L : ℝ} (hc : 0 ≤ c) (hsL : 0 ≤ sL) (hsL1 : sL ≤ L)
    (hL0 : 0 ≤ L) (hI : gs * (β * c) ≤ Z * sL) (hZC : Z * c ≤ L ^ 3 / 6) :
    gs * β * c ^ 2 ≤ L ^ 4 / 6 := by
  have k1 := mul_le_mul_of_nonneg_right hI hc
  have k3 := mul_le_mul_of_nonneg_right hZC hsL
  have k4 : L ^ 3 / 6 * sL ≤ L ^ 3 / 6 * L := mul_le_mul_of_nonneg_left hsL1 (by positivity)
  calc gs * β * c ^ 2 = gs * (β * c) * c := by ring
    _ ≤ Z * sL * c := k1
    _ = Z * c * sL := by ring
    _ ≤ L ^ 3 / 6 * L := k3.trans k4
    _ = L ^ 4 / 6 := by ring

/-- The core of the loss estimate, in the coordinates `(L, u, v) = sig θ c`. -/
theorem loss_core {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) {φ ψ lam : ℝ}
    (hc : ObtuseTypeRoot θ φ ψ lam) (he : ψ = θ / 2) {uL vL : ℝ}
    (e1 : fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) (1, 0, 0) +
      uL * fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) (0, 1, 0) +
      vL * fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) (0, 0, 1) = 0)
    (e2 : fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) (1, 0, 0) +
      uL * fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) (0, 1, 0) +
      vL * fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) (0, 0, 1) = 0) :
    fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (1, 0, 0) +
        uL * fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (0, 1, 0) +
        vL * fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (0, 0, 1) ≤ 0 ∧
      -(fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (1, 0, 0) +
        uL * fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (0, 1, 0) +
        vL * fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (0, 0, 1)) ≤
      exp (cos θ / sin θ * (θ - ψ - φ)) / sin θ * (2 * (1 + phiResp θ (φ, ψ, lam) uL vL)) := by
  have hW := Ico_sub_W hθ
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_bounds_Ico hθ
  have hsne : sin θ ≠ 0 := hs.ne'
  have hθ2 : θ < 2 := hθ.2.trans FiveSofa.θ₂_lt_two
  have hcos0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_gt_three])
  have ha1 : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2.le
  have hsc := sin_sq_add_cos_sq θ
  have hc' := hc
  obtain ⟨hφ0, hψ1, hψ2, hmatch⟩ := hc'
  set L := θ - ψ - φ with hLdef
  have hL0 : 0 < L := by rw [hLdef]; linarith
  have hL1 : L ≤ 1 := by rw [hLdef]; linarith
  set ξ := θ / 2 - φ - L with hξdef
  have hξ0 : ξ = 0 := by rw [hξdef, hLdef, he]; ring
  set u := uOf θ φ lam with hu
  set v := vOf θ φ lam with hv
  have hsig : sig θ (φ, ψ, lam) = (L, u, v) := rfl
  set f := fw θ u L with hf
  set g := gw θ u v L with hg
  set τ := tan (θ / 2) with hτdef
  have hτ : τ * sin θ = 1 - cos θ := FiveSofa.tau_eq hsne
  -- the root data
  obtain ⟨hM, -⟩ := FiveSofa.momentSetup_obtuse hθ hc
  obtain ⟨hlam2, hlam3⟩ := lamBounds_obtuse hθ hc
  have hYL : FiveSofa.Moments.pw L (FiveSofa.Y₁a θ φ lam) (FiveSofa.Y₂o θ φ ψ lam) L =
      (g - τ) / sin θ := by
    rw [FiveSofa.Moments.MomentSetup.pw_of_le le_rfl]
    simp only [FiveSofa.Y₁a, gII_shift hsne]; rfl
  have hV1 : (g - τ) / sin θ < 1 := hYL ▸ hM.V_lt_one
  have hV0 : 2 / 3 < (g - τ) / sin θ := hYL ▸ hM.V_gt
  have hu0 : 0 < u := hM.u_pos
  -- the junction: `f = g`
  have hroot : (f - g) * sin θ * C₀ θ ξ +
      S₁ θ ξ * ((cos θ + 1 / 2) * (f + g) + τ - sin θ) = 0 := by
    have e1 : θ - ψ = φ + L := by rw [hLdef]; ring
    have e2 : ψ - θ / 2 = ξ := by rw [hξdef, hLdef]; ring
    have h := hmatch.1
    rw [e1, e2, fMid_shift hsne, gII_shift hsne] at h
    exact h
  rw [hξ0, C₀_zero, S₁_zero, mul_one, zero_mul, add_zero] at hroot
  have hfg : f = g := by
    have := (mul_eq_zero.mp hroot).resolve_right hsne
    linarith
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
    (by rw [hξ0] at hgeo; linarith)
  -- the linearized moment equations
  set DI := fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) with hDI
  set DR := fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) with hDR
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
  set gs := vL * exp (-(cos θ / sin θ) * L) - uL * Ew θ L / (2 * sin θ) with hgsdef
  obtain ⟨hgs0, huL0, hr1, hr2, -, hvL0, hvb⟩ := lin_bounds (k := cos θ / sin θ)
    (gs := gs) hs rfl (by linarith) ht1 hL0 hL1 hD (by linarith) h1 h2 rfl
  obtain ⟨hgI, hIβ⟩ := lin_gs_upper (k := cos θ / sin θ) (gs := gs) hs rfl (by linarith)
    hL0 hL1 huL0 h1 h2 rfl
  -- the variation of the gap
  rw [hsig, fderiv_Gw_L, fderiv_Gw_u hsne, fderiv_Gw_v hsne]
  dsimp only
  rw [← hf, ← hg, ← hτdef, ← hfg]
  set k := cos θ / sin θ with hk
  set s := sin θ with hsdef
  set A := -cos θ with hA
  set U := (f - τ) / s with hU
  set E := exp (k * L) with hE
  have hQ := loss_Q0 (k := k) (f := f) (A := A) (U := U) hs
    (by rw [hk, hA]; field_simp) (by rw [hA]; linarith) (by rw [hA]; linarith) rfl
  set Q0 := (k * f + τ / s) - (-k * f + (1 / 2 - τ / (2 * s) - f / (2 * s))) with hQ0
  have hDeq : ((-k * f + (1 / 2 - τ / (2 * s) - f / (2 * s))) - (k * f + τ / s)) / s +
      uL * ((-(Ew θ L / 2) - s * E) / s) + vL * exp (-k * L) =
      -(Q0 + uL * s * E - s * gs) / s := by
    rw [hQ0, hgsdef]
    field_simp
    ring
  rw [hDeq]
  have hU1 : U < 1 := by rw [hU, hfg]; exact hV1
  have hU0 : 2 / 3 < U := by rw [hU, hfg]; exact hV0
  have hE0 : 0 < E := exp_pos _
  have hkL : k * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le
  have hE1 : E ≤ 1 := by rw [hE]; exact exp_le_one_iff.mpr hkL
  have hs1 : s ≤ 1 := sin_le_one θ
  have hs117 : 117 / 125 ≤ s := loss_s_ge hs hs2
  refine ⟨?_, ?_⟩
  · -- claim 1
    rw [div_nonpos_iff]
    refine Or.inr ⟨?_, hs.le⟩
    rw [neg_nonneg.symm, neg_neg]
    set β := 1 + k * L with hβ
    have hβ0 : 1 - 3 / 8 * L ≤ β := by
      have := mul_le_mul_of_nonneg_right (show -3 / 8 ≤ k by linarith) hL0.le
      rw [hβ]; linarith
    have hQ17 : 17 / 15 ≤ Q0 := by
      rw [hQ]; exact loss_Q_ge (by linarith) hU1.le (by rw [hA]; linarith)
    have hcb : L ^ 2 / 2 - 5 * L ^ 4 / 96 ≤ 1 - cos L := by
      have := Real.cos_bound (x := L) (by rw [abs_of_pos hL0]; exact hL1)
      rw [abs_of_pos hL0] at this
      have := (abs_le.mp this).2
      linarith
    have hCpos : 0 ≤ 1 - cos L := by linarith [cos_le_one L]
    have hZm : 1 - (g - τ) / sin θ ≤ FiveSofa.Moments.mL L := hYL ▸ hM.one_sub_V_le
    have hCpos' : 0 < 1 - cos L := by
      have := slopeO_cos_ge hL0 hL1
      have : 0 < L ^ 2 := by positivity
      linarith
    have hmL : FiveSofa.Moments.mL L * (1 - cos L) = L - sin L := slopeO_mL_mul hCpos'
    have hZC : (1 - (g - τ) / sin θ) * (1 - cos L) ≤ L ^ 3 / 6 := by
      have := mul_le_mul_of_nonneg_right hZm hCpos
      linarith [sin_ge_sub_cube hL0.le]
    have hZ0 : 0 ≤ 1 - (g - τ) / sin θ := by linarith
    have hsinL0 : 0 ≤ sin L := sin_nonneg_of_nonneg_of_le_pi hL0.le (by linarith [pi_gt_three])
    have hgc : gs * β * (1 - cos L) ^ 2 ≤ L ^ 4 / 6 :=
      loss_gc hCpos hsinL0 (sin_le hL0.le) hL0.le
        ((mul_le_mul_of_nonneg_left hIβ hgs0.le).trans hgI) hZC
    have hnum := gs_numeric hL0 hL1 hβ0 hgs0 hcb hgc
    exact loss_claim1 hs hs1 hQ17 hr1 (by rw [hβ, hE]; linarith [add_one_le_exp (k * L)])
      (by linarith) (loss_m_nonneg hL0 hL1) hgs0 hnum
  · -- claim 2
    obtain ⟨hσ0, hσ1, hγ⟩ := loss_half_bounds hθ
    have hφeq : φ = θ / 2 - L := by rw [hLdef, he]; ring
    have hsφ : sin φ = sin (θ / 2) * cos L - cos (θ / 2) * sin L := by rw [hφeq, sin_sub]
    have hnum : s * r2B L s + sin φ * kBB L s (-k) ≤ s := by
      rw [hsφ]
      exact loss_numeric hL0 hL1 hs117 hs1 ht0 ht1 hσ0 hσ1 hγ
    have hEeq : 1 - A * U = (1 - A * u) * E := by
      have := one_add_cos_fw hsne u L
      rw [hA, hU, hE, hk, hsdef]
      linear_combination this
    have key := loss_claim2 (r := r2B L s) (κ := kBB L s (-k)) (sφ := sin φ)
      (sA := sin (θ - φ)) (lam := lam) hs hQ hU1.le hEeq (by rw [hA]; linarith) hu0.le hE0 hE1
      huL0 hr2 hvL0 hvb hgs0 (loss_r2B_le_one hL0.le hL1 hs117 hs1) hnum
      (mul_nonneg (by linarith) huL0) hlam2
    have e : phiResp θ (φ, ψ, lam) uL vL = (sin (θ - φ) * uL - sin φ * vL) / lam := rfl
    rw [e, neg_div, neg_neg, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs]
    linarith

/-- **The loss along the diagonal at the interface** (proof of Lemma 16.3.1, second inequality
of (16.21)). -/
theorem lossAtInterface : LossAtInterface := by
  intro θ hθ c₀ hr he w hw1 hwL hmI hmR
  obtain ⟨w1, δ⟩ := w
  simp only at hw1
  subst hw1
  obtain ⟨φ, ψ, lam⟩ := c₀
  simp only at hr he
  have hW := Ico_sub_W hθ
  have hs := sin_pos_W hW
  have hsne := hs.ne'
  have hl : (φ, ψ, lam).2.2 ≠ 0 := by
    simp only; linarith [(lamBounds_obtuse hθ hr).1]
  have hφ : sin (φ, ψ, lam).1 ≠ 0 := by
    have h1 := hr.1
    have h2 : φ < π := by
      linarith [hr.2.1, hr.2.2.1, hθ.2.trans FiveSofa.θ₂_lt_two, pi_gt_three]
    exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  set c : E3 := (φ, ψ, lam) with hcdef
  set q := fderiv ℝ (sig θ) c δ with hqdef
  have hq1 : q.1 = 1 := by
    rw [hqdef, fderiv_sig_apply]
    simp only at hwL ⊢
    linarith
  have hq : q = (1, q.2.1, q.2.2) := Prod.ext hq1 rfl
  -- the moments
  have hdI : DifferentiableAt ℝ momI (θ, c) := diffAt_of_SP (p0 := (θ, c)) contDiffOn_MIO hW
  have hdR : DifferentiableAt ℝ momR (θ, c) := diffAt_of_SP (p0 := (θ, c)) contDiffOn_MRO hW
  have hdG : DifferentiableAt ℝ gapD (θ, c) := diffAt_of_SP (p0 := (θ, c)) contDiffOn_gapD hW
  have hIeq : ∀ c' : E3, momI (θ, c') = MIw θ (sig θ c') := fun c' =>
    congrArg (fun x : E3 => x.2.1) (phiO_eq_sig hsne c')
  have hReq : ∀ c' : E3, momR (θ, c') = MRw θ (sig θ c') := fun c' =>
    congrArg (fun x : E3 => x.2.2) (phiO_eq_sig hsne c')
  have hI := partial_sig hdI ((contDiff_MIw θ).differentiable (by norm_num) _) hIeq δ
  have hR := partial_sig hdR ((contDiff_MRw θ).differentiable (by norm_num) _) hReq δ
  have hG := partial_sig hdG ((contDiff_Gw θ).differentiable (by norm_num) _)
    (gapD_eq_Gw hsne) δ
  rw [hI, ← hqdef, hq, clm_apply3, one_mul] at hmI
  rw [hR, ← hqdef, hq, clm_apply3, one_mul] at hmR
  rw [hG, ← hqdef, hq, clm_apply3, one_mul]
  -- the phase response
  have ha := isInvertible_of_det_ne (det_ne_zero_of_injective (sig_injective hsne hl hφ))
  have hδ1 : δ.1 = phiResp θ c q.2.1 q.2.2 := by
    have : (fderiv ℝ (sig θ) c).inverse q = δ := ha.inverse_apply_self δ
    rw [← this, hq, inverse_sig_apply_fst hsne hl hφ]
  simp only
  rw [hδ1]
  exact loss_core hθ hr he hmI hmR

/-- `InterfaceGapCrossingO` with only the gain half of (16.21) left open. -/
theorem interfaceGapCrossingO_of_gain (hG : GainAtInterface) : InterfaceGapCrossingO :=
  interfaceGapCrossingO_of hG lossAtInterface

end AngledSofa.FiveSofa.L1623
