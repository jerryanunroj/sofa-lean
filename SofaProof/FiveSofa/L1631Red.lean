import SofaProof.ObtuseFive.PivotSlope2

/-!
# Lemma 16.3.1 at the interface: the chain rule

Proof of Lemma 16.3.1, first statement (the interface, `ν = (1, 1)`): along the interface,
`dD/dk = Ḋ + (D_ν D / D_ν 𝓛) ℓ̇∗`, and (16.21) gives `Ḋ > rE max(0, ℓ̇∗)` and
`0 < -D_ν D ≤ rE D_ν 𝓛`.

Here we state the two halves of (16.21) at the interface in the coordinates
`p = (θ, φ, ψ, λ)`, with the obtuse system (`d = L`):

* `GainAtInterface` (the fixed-length gain): along every direction `v` with `δθ = 1`,
  `δL = 0` that keeps both moments at zero to first order, `Ḋ = dD(v)` exceeds
  `rE · max(0, 1 - 2 Φ̇)`, where `Φ̇ = δφ` and `ℓ̇∗ = 1 - 2Φ̇` (in units of `θ`; the paper's dots
  are `k`-derivatives, `dk/dθ = r²`).
* `LossAtInterface` (the motion along the diagonal): along every direction `w` with `δθ = 0`,
  `δL = 1` that keeps both moments at zero to first order, `D_L = dD(w) ≤ 0` and
  `-D_L ≤ rE · 2(1 + Φ_L)`, where `Φ_L = δφ` and `D_ν 𝓛 = 2(1 + Φ_L)`.

Here `D = V - U = (g_II(θ - ψ) - f_mid(θ - ψ))/s` is the arm gap on the diagonal (16.20),
`r = 1/s` and `E = e^{-kL}` (the paper's `k = -cos θ/sin θ`).

`interfaceGapCrossingO_of` derives `InterfaceGapCrossingO` from the two: the chain rule plus
`1 + Φ_L > 0` (`slopeO_signs`).
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1631

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum

local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- The arm gap `D = V - U` on the diagonal `d = L` (16.20). -/
def gapD (p : P) : ℝ :=
  (gII p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1) - fMid p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1)) / sin p.1

/-- The scale `rE = e^{-kL}/s` of Lemma 16.3.1 (`k = -cos θ/sin θ`, `L = θ - ψ - φ`). -/
def rE (p : P) : ℝ := exp (cos p.1 / sin p.1 * (p.1 - p.2.2.1 - p.2.1)) / sin p.1

/-- The sine moment of the obtuse system. -/
def momI (p : P) : ℝ := momentIO p.1 p.2.1 p.2.2.1 p.2.2.2

/-- The cosine moment of the obtuse system. -/
def momR (p : P) : ℝ := momentRO p.1 p.2.1 p.2.2.1 p.2.2.2

/-- **The fixed-length gain at the interface** (proof of Lemma 16.3.1, first inequality of
(16.21), `Ḋ > rE max(0, ℓ̇∗)`). -/
def GainAtInterface : Prop :=
  ∀ θ₀ ∈ Ico (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    ∀ v : P, v.1 = 1 → v.1 - v.2.2.1 - v.2.1 = 0 →
      fderiv ℝ momI (θ₀, c₀) v = 0 → fderiv ℝ momR (θ₀, c₀) v = 0 →
      rE (θ₀, c₀) * max 0 (1 - 2 * v.2.1) < fderiv ℝ gapD (θ₀, c₀) v

/-- **The loss along the diagonal at the interface** (proof of Lemma 16.3.1, second inequality
of (16.21), `0 < -D_ν D ≤ rE D_ν 𝓛`, with `D_ν 𝓛 = 2(1 + Φ_L)`; only `D_ν D ≤ 0` is used). -/
def LossAtInterface : Prop :=
  ∀ θ₀ ∈ Ico (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    ∀ w : P, w.1 = 0 → w.1 - w.2.2.1 - w.2.1 = 1 →
      fderiv ℝ momI (θ₀, c₀) w = 0 → fderiv ℝ momR (θ₀, c₀) w = 0 →
      fderiv ℝ gapD (θ₀, c₀) w ≤ 0 ∧ -fderiv ℝ gapD (θ₀, c₀) w ≤ rE (θ₀, c₀) * (2 * (1 + w.2.1))

theorem contDiffOn_gapD : ContDiffOn ℝ 1 gapD SP := by
  unfold gapD
  exact ((cd_gII isOpen_SP cdP1 SP_W cdP2 cdP4 (cdP1.sub cdP3)).sub
    (cd_fMid isOpen_SP cdP1 SP_W cdP2 cdP4 (cdP1.sub cdP3))).div (cd_sin cdP1)
    fun p hp => (sin_pos_W (SP_W p hp)).ne'

/-- The crossing direction of `slopeO_dir`, with both components of `δφ, δψ`. -/
theorem l1631_dir {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) {c : E3}
    (hc : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) :
    ∃ δ : E3, partialC PhiO (θ, c) δ =
        (crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
          (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)), 0, 0) ∧
      δ.1 = phiResp θ c
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.1
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.2 ∧
      -δ.2.1 - δ.1 = 1 := by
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
  have hdet := (momDet_pos hs0 ht0 ht1 hs2 hL0 hL1).ne'
  have ha := isInvertible_of_det_ne (det_ne_zero_of_injective (sig_injective hs hl hφ))
  set DI := fderiv ℝ (MIw θ) (sig θ c) with hDI
  set DR := fderiv ℝ (MRw θ) (sig θ c) with hDR
  set m := momDir DI DR with hm
  have hm3 : m = (1, m.2.1, m.2.2) := rfl
  set δ := (fderiv ℝ (sig θ) c).inverse m with hδ
  have hsd : fderiv ℝ (sig θ) c δ = m := ha.self_apply_inverse m
  obtain ⟨e1, e2⟩ := momDir_eqs hdet
  refine ⟨δ, ?_, ?_, ?_⟩
  · rw [partialC_PhiO_apply hW c δ, hsd]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      rw [hm3, clm_apply3, one_mul]
      exact e1
    · simp only
      rw [hm3, clm_apply3, one_mul]
      exact e2
  · rw [hδ, hm3]
    exact inverse_sig_apply_fst hs hl hφ _ _
  · have h1 := congrArg Prod.fst hsd
    rw [fderiv_sig_apply] at h1
    exact h1

/-- At an interface root, `dΔ = -s dD` along directions tangent to the interface. -/
theorem fderiv_DeltaI_eq_gapD {p0 : P} (hW : p0.1 ∈ AngW) (hψ : p0.2.2.1 = p0.1 / 2)
    (h0 : DeltaI p0 = 0) (v : P) (hv : v.2.2.1 = v.1 / 2) :
    fderiv ℝ DeltaI p0 v = -sin p0.1 * fderiv ℝ gapD p0 v := by
  have eθ : p0.1 - p0.2.2.1 = p0.2.2.1 := by rw [hψ]; ring
  have hs := (sin_pos_W hW).ne'
  have hD := (diffAt_of_SP contDiffOn_DeltaI hW).hasFDerivAt
  have hX := hD.add (hasFDerivAt_G2 hW hψ)
  have hg := (diffAt_of_SP contDiffOn_gapD hW).hasFDerivAt
  have hg0 : gapD p0 = 0 := by
    have : fMid p0.1 p0.2.1 p0.2.2.2 p0.2.2.1 = gII p0.1 p0.2.1 p0.2.2.2 p0.2.2.1 := by
      have := h0; simp only [DeltaI, eθ] at this; linarith
    simp only [gapD, eθ, this, sub_self, zero_div]
  have hc : ContinuousAt (fun p : P => -sin p.1) p0 := by fun_prop
  have hY := hasFDerivAt_mul_vanish hg hg0 hc
  have hev : (fun p : P => DeltaI p + (gII p.1 p.2.1 p.2.2.2 p.2.2.1 -
      gII p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1))) =ᶠ[𝓝 p0] fun p => gapD p * -sin p.1 := by
    filter_upwards [isOpen_SP.mem_nhds hW] with p hp
    have hsp := (sin_pos_W (SP_W p hp)).ne'
    simp only [DeltaI, gapD]
    field_simp
    ring
  have hU := (hX.congr_of_eventuallyEq hev.symm).unique hY
  have hv' := congrArg (fun L : P →L[ℝ] ℝ => L v) hU
  simp only [add_apply, smul_apply, smul_eq_mul] at hv'
  rw [dXi_apply, hv, sub_self, mul_zero, add_zero] at hv'
  rw [hv']

/-- **Lemma 16.3.1, first statement, from (16.21) at the interface** (the chain rule
`dD/dk = Ḋ + (D_ν D/D_ν 𝓛) ℓ̇∗`). -/
theorem interfaceGapCrossingO_of (hG : GainAtInterface) (hL : LossAtInterface) :
    InterfaceGapCrossingO := by
  intro θ₀ hθ c₀ hr he v hv1 hvψ hmI hmR
  have hW := Ico_sub_W hθ
  have hs := sin_pos_W hW
  have h0 := deltaI_of_interface hθ hr he
  obtain ⟨-, hΦ⟩ := slopeO_signs hθ hr
  obtain ⟨δ, hδA, hδ1, hδL⟩ := l1631_dir hθ hr
  rw [← hδ1] at hΦ
  -- the derivative of the obtuse system
  have hJ := hasFDerivAt_JOf (p0 := (θ₀, c₀)) hW he h0
  have hPO : HasFDerivAt PhiO _ (θ₀, c₀) := hJ.prodMk
    ((diffAt_of_SP contDiffOn_MIO hW).hasFDerivAt.prodMk
      (diffAt_of_SP contDiffOn_MRO hW).hasFDerivAt)
  have hA : ∀ z : E3, partialC PhiO (θ₀, c₀) z =
      (sin θ₀ * fderiv ℝ DeltaI (θ₀, c₀) (0, z), fderiv ℝ momI (θ₀, c₀) (0, z),
        fderiv ℝ momR (θ₀, c₀) (0, z)) := by
    intro z
    show fderiv ℝ PhiO (θ₀, c₀) (0, z) = _
    rw [hPO.fderiv]
    simp only [ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul]
    rfl
  have hwI : fderiv ℝ momI (θ₀, c₀) (0, δ) = 0 := by
    have := congrArg (fun x : E3 => x.2.1) ((hA δ).symm.trans hδA); exact this
  have hwR : fderiv ℝ momR (θ₀, c₀) (0, δ) = 0 := by
    have := congrArg (fun x : E3 => x.2.2) ((hA δ).symm.trans hδA); exact this
  -- the decomposition `v = v̇ + α w`
  set w : P := (0, δ) with hw
  set α := v.1 - v.2.2.1 - v.2.1 with hα
  set vd : P := v - α • w with hvd
  have hvd1 : vd.1 = 1 := by simp [hvd, hw, hv1]
  have hvdφ : vd.2.1 = v.2.1 - α * δ.1 := by simp [hvd, hw]
  have hvdψ : vd.2.2.1 = v.2.2.1 - α * δ.2.1 := by simp [hvd, hw]
  have hvdL : vd.1 - vd.2.2.1 - vd.2.1 = 0 := by
    rw [hvd1, hvdφ, hvdψ, hα, hv1]
    linear_combination (-(1 - v.2.2.1 - v.2.1)) * hδL
  have hmIvd : fderiv ℝ momI (θ₀, c₀) vd = 0 := by
    have hmI' : fderiv ℝ momI (θ₀, c₀) v = 0 := hmI
    rw [hvd, map_sub, map_smul, hmI', hwI, smul_zero, sub_zero]
  have hmRvd : fderiv ℝ momR (θ₀, c₀) vd = 0 := by
    have hmR' : fderiv ℝ momR (θ₀, c₀) v = 0 := hmR
    rw [hvd, map_sub, map_smul, hmR', hwR, smul_zero, sub_zero]
  have hgain := hG θ₀ hθ c₀ hr he vd hvd1 hvdL hmIvd hmRvd
  have hloss := hL θ₀ hθ c₀ hr he w rfl (by simp only [hw]; linarith) hwI hwR
  simp only [hw] at hloss
  -- the chain rule
  have hsplit : fderiv ℝ gapD (θ₀, c₀) v =
      fderiv ℝ gapD (θ₀, c₀) vd + α * fderiv ℝ gapD (θ₀, c₀) w := by
    have : v = vd + α • w := by simp [hvd]
    conv_lhs => rw [this]
    rw [map_add, map_smul, smul_eq_mul]
  -- `α = (1 - 2 Φ̇)/(2 (1 + Φ_L))`
  have hαeq : α * (2 * (1 + δ.1)) = 1 - 2 * vd.2.1 := by
    rw [hvdφ, hα, hv1, hvψ]
    have : δ.2.1 = -1 - δ.1 := by linarith
    nlinarith
  set rr := rE (θ₀, c₀) with hrr
  have hr0 : 0 < rr := by rw [hrr, rE]; exact div_pos (exp_pos _) hs
  set Dw := fderiv ℝ gapD (θ₀, c₀) w with hDw
  have hpos : 0 < fderiv ℝ gapD (θ₀, c₀) v := by
    rw [hsplit]
    rcases le_or_gt 0 (1 - 2 * vd.2.1) with hm | hm
    · have hα0 : 0 ≤ α := by
        by_contra hc
        have : α * (2 * (1 + δ.1)) < 0 := mul_neg_of_neg_of_pos (not_le.mp hc) (by linarith)
        linarith
      have k1 : α * (-Dw) ≤ α * (rr * (2 * (1 + δ.1))) := mul_le_mul_of_nonneg_left hloss.2 hα0
      have k2 : α * (rr * (2 * (1 + δ.1))) = rr * (1 - 2 * vd.2.1) := by
        rw [← hαeq]; ring
      rw [max_eq_right hm] at hgain
      nlinarith
    · have hα0 : α < 0 := by
        by_contra hc
        have : 0 ≤ α * (2 * (1 + δ.1)) := mul_nonneg (not_lt.mp hc) (by linarith)
        linarith
      have k1 : 0 ≤ α * Dw := mul_nonneg_of_nonpos_of_nonpos hα0.le hloss.1
      rw [max_eq_left hm.le, mul_zero] at hgain
      linarith
  rw [fderiv_DeltaI_eq_gapD hW he h0 v (by rw [hvψ, hv1])]
  have : 0 < sin θ₀ * fderiv ℝ gapD (θ₀, c₀) v := mul_pos hs hpos
  simp only
  linarith

end AngledSofa.FiveSofa.L1631
