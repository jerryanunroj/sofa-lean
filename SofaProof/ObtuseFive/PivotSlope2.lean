import SofaProof.ObtuseFive.PivotSlope1

/-!
# The slope at the switch from the crossing of the arm gap (Section 16.4.3)

Section 16.4.3, "Regularity at the switch": "the implicit function theorem applied to the
analytic extensions gives `d(L - M)/dk = -(dΔ∗/dk)/∂_L R_O < 0` at the switch".

At an interface root `p₀ = (θ₀, c₀)` (`ψ₀ = θ₀/2`), let `K` be the kernel of the two linearized
moment equations. It contains the implicit tangent `v_O = (1, y)` of the obtuse system
(`ψ`-slope `y_ψ = psiSlope PhiO p₀`) and the crossing direction `w = (0, δ)` of `slopeO_dir`,
with `dJ_O(w) = crossK < 0` and `δ_ψ = -(1 + Φ_L) < 0` (`slopeO_signs`). The interface tangent
`v_I = v_O + t w` with `t = (y_ψ - 1/2)/(1 + Φ_L)` has `ψ`-component `1/2` and lies in `K`, and
`sin θ₀ · dΔ(v_I) = dJ_O(v_I) = t · crossK` (`hasFDerivAt_JOf`). So `dΔ(v_I) < 0` forces `t > 0`,
that is `y_ψ > 1/2` (`interfaceSlopeO_of_gap`).

The remaining hypothesis `InterfaceGapCrossingO` is the first statement of Lemma 16.3.1 at the
interface: the arm gap decreases along the interface. In the paper's notation
`Δ∗ = V - U = -Δ/s` at the interface, and `dk/dθ = 1/sin² θ > 0`, so `dΔ∗/dk > 0` is `dΔ < 0`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.PivotNum

local notation "E3" => ℝ × ℝ × ℝ

/-- **The crossing of the arm gap at the interface** (Lemma 16.3.1, first statement: "At every
zero of `Δ∗` its derivative with respect to `k` is positive"). At every root on the interface
`ψ = θ/2` over `[π/2, θ₂)`, the arm gap `Δ = f_mid(θ - ψ) - g_II(ψ)` (`DeltaI`) has negative
first variation along every direction `v = (1, δφ, 1/2, δλ)` tangent to the interface along which
both moments of the obtuse system vanish to first order. (`Δ∗ = -Δ/s`, `dk/dθ > 0`.) -/
def InterfaceGapCrossingO : Prop :=
  ∀ θ₀ ∈ Ico (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    ∀ v : ℝ × E3, v.1 = 1 → v.2.2.1 = 1 / 2 →
      fderiv ℝ (fun p : ℝ × E3 => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2) (θ₀, c₀) v = 0 →
      fderiv ℝ (fun p : ℝ × E3 => momentRO p.1 p.2.1 p.2.2.1 p.2.2.2) (θ₀, c₀) v = 0 →
      fderiv ℝ DeltaI (θ₀, c₀) v < 0

/-- **The crossing direction**: at an obtuse-type root, the direction `δ` with
`dsig δ = (1, u_L, v_L)` has `∂_c Φ_O δ = (crossK, 0, 0)` and `δ_ψ = -1 - Φ_L`. -/
theorem slopeO_dir {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) {c : E3}
    (hc : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) :
    ∃ δ : E3, partialC PhiO (θ, c) δ =
        (crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
          (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)), 0, 0) ∧
      δ.2.1 = -1 - phiResp θ c
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.1
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.2 := by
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
  refine ⟨δ, ?_, ?_⟩
  · rw [partialC_PhiO_apply hW c δ, hsd]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      rw [hm3, clm_apply3, one_mul]
      exact e1
    · simp only
      rw [hm3, clm_apply3, one_mul]
      exact e2
  · have h1 := congrArg Prod.fst hsd
    rw [fderiv_sig_apply] at h1
    have h2 : δ.1 = phiResp θ c m.2.1 m.2.2 := by
      rw [hδ, hm3]
      exact inverse_sig_apply_fst hs hl hφ _ _
    have h3 : m.1 = 1 := rfl
    rw [h3] at h1
    simp only at h1
    linarith

/-- **`InterfaceSlopeO` from the crossing of the arm gap** (Section 16.4.3,
`d(L - M)/dk = -(dΔ∗/dk)/∂_L R_O < 0`). -/
theorem interfaceSlopeO_of_gap (h : InterfaceGapCrossingO) : InterfaceSlopeO := by
  intro θ₀ hθ c₀ hr he
  have hW := Ico_sub_W hθ
  have hs := sin_pos_W hW
  have h0 := deltaI_of_interface hθ hr he
  have hOi := isInvertible_of_det_ne (obtuseDet_root hθ hr)
  obtain ⟨hK, hΦ⟩ := slopeO_signs hθ hr
  obtain ⟨δ, hδA, hδψ⟩ := slopeO_dir hθ hr
  set K := crossK (fderiv ℝ (sig θ₀) c₀) (fderiv ℝ (Jw θ₀) (c₀.1, sig θ₀ c₀))
    (fderiv ℝ (MIw θ₀) (sig θ₀ c₀)) (fderiv ℝ (MRw θ₀) (sig θ₀ c₀)) with hKdef
  set Φ := phiResp θ₀ c₀
    (momDir (fderiv ℝ (MIw θ₀) (sig θ₀ c₀)) (fderiv ℝ (MRw θ₀) (sig θ₀ c₀))).2.1
    (momDir (fderiv ℝ (MIw θ₀) (sig θ₀ c₀)) (fderiv ℝ (MRw θ₀) (sig θ₀ c₀))).2.2 with hΦdef
  -- the derivative of the obtuse system
  have hJ := hasFDerivAt_JOf (p0 := (θ₀, c₀)) hW he h0
  have hPO : HasFDerivAt PhiO _ (θ₀, c₀) := hJ.prodMk ((diffAt_of_SP contDiffOn_MIO hW).hasFDerivAt.prodMk
    (diffAt_of_SP contDiffOn_MRO hW).hasFDerivAt)
  set D := fderiv ℝ PhiO (θ₀, c₀) with hDdef
  have hD : ∀ v : ℝ × E3, D v = (sin θ₀ * fderiv ℝ DeltaI (θ₀, c₀) v,
      fderiv ℝ (fun p : ℝ × E3 => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2) (θ₀, c₀) v,
      fderiv ℝ (fun p : ℝ × E3 => momentRO p.1 p.2.1 p.2.2.1 p.2.2.2) (θ₀, c₀) v) := by
    intro v
    rw [hDdef, hPO.fderiv]
    simp only [ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul]
  have hA : ∀ z : E3, partialC PhiO (θ₀, c₀) z = D (0, z) := fun z => rfl
  unfold psiSlope
  set y := -((partialC PhiO (θ₀, c₀)).inverse
    ((fderiv ℝ PhiO (θ₀, c₀) ∘L ContinuousLinearMap.inl ℝ ℝ E3) 1)) with hy
  -- `(1, y)` is the implicit tangent
  have hDy : D (1, y) = 0 := by
    have e : ((1 : ℝ), y) = ((1 : ℝ), (0 : E3)) + ((0 : ℝ), y) := by simp
    rw [e, map_add, ← hA, hy, map_neg, hOi.self_apply_inverse]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hDdef]
    exact add_neg_cancel _
  -- the interface tangent
  have hΦ0 : (1 + Φ) ≠ 0 := hΦ.ne'
  set t := (y.2.1 - 1 / 2) / (1 + Φ) with ht
  set vI : ℝ × E3 := (1, y + t • δ) with hvI
  have hDv : D vI = t • ((K, 0, 0) : E3) := by
    have e : vI = ((1 : ℝ), y) + t • ((0 : ℝ), δ) := by
      rw [hvI]; ext <;> simp
    rw [e, map_add, map_smul, hDy, ← hA, hδA, zero_add]
  have hvψ : vI.2.2.1 = 1 / 2 := by
    rw [hvI]
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hδψ, ht]
    field_simp
    ring
  have hmI := congrArg (fun x : E3 => x.2.1) (hD vI)
  have hmR := congrArg (fun x : E3 => x.2.2) (hD vI)
  have hjJ := congrArg (fun x : E3 => x.1) (hD vI)
  rw [hDv] at hmI hmR hjJ
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero] at hmI hmR hjJ
  have hneg := h θ₀ hθ c₀ hr he vI rfl hvψ hmI.symm hmR.symm
  have htK : t * K < 0 := by rw [hjJ]; exact mul_neg_of_pos_of_neg hs hneg
  have ht0 : 0 < t := by
    by_contra hc
    have : 0 ≤ t * K := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hc) hK.le
    linarith
  have e : y.2.1 - 1 / 2 = t * (1 + Φ) := by rw [ht]; field_simp
  have := mul_pos ht0 hΦ
  linarith

/-- **`InterfaceTransversal'` from the crossing of the arm gap**: the single open input is
`InterfaceGapCrossingO` (Lemma 16.3.1, first statement). -/
theorem interfaceTransversal'_of_gap (h : InterfaceGapCrossingO) : InterfaceTransversal' :=
  interfaceTransversal'_of_slope (interfaceSlopeO_of_gap h)

end AngledSofa.ObtuseFive
