import SofaProof.Assembly
import SofaProof.Obtuse.PatternI.C2076Area2052
import SofaProof.Paper.Ch03Strips

/-!
# Lemma 21.1.1: `G_θ` has width one only vertically

**Lemma 21.1.1** (`G_θ` has width 1 only vertically). Let `π/2 < θ ≤ θc`. The width of `G_θ`
in the direction `(sin d, cos d)` is greater than `1` for every `d ∈ (0, π)`.

The statement is `Obtuse.Lem2111` (`Obtuse/Interfaces.lean`); its directions `u r`,
`r ∈ [0, π] ∖ {π/2}`, are the same lines as the printed `(sin d, cos d)`, `0 < d < π`.

## Proof (as printed)

Put `L = ℓ_bot(K*)` and `x = −cot θ`, where `K*` is the cap of `G_θ`.

* `K*` is a grounded cap with `A(K*) = |G_θ|` (Proposition 19.3.2, here `GobtuseFacts`), and
  `|G_θ| ≥ M₀ = T(θc) > √(2√3)` by Corollary 16.6.2 and (15.27).
* The floor bound of Proposition 20.5.2 gives `L > 1/s`, so `L² − x² > 1`.
* The slice bound of Lemma 20.5.1 gives `|K*| ≤ ∫₀¹ (L + 2xy) dy = L + x` (Cavalieri), so
  `L + x > √3`.
* Eliminating `x`: `2L > (L + x) + 1/(L + x) > √3 + 1/√3`, that is `L > 2/√3`.
* The floor vertices and the whole top edge belong to `G_θ` (Proposition 13.3.5), and the
  symmetry (G1) puts the midpoint of the top edge above the midpoint of the base. The triangle
  with base `L > 2/√3` and height one then has width greater than one in every non-vertical
  direction (Lemma 3.4.1(b)).

## Main statements

* `Obtuse.lem2111 : Obtuse.Lem2111`, with no hypotheses.
* `Obtuse.Ch21.floorLen_sq_gt`: `ℓ_bot(K*)² > 4/3`.
* The last step is Lemma 3.4.1(b), `Paper.lem341b` (`Paper/Ch03Strips.lean`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Obtuse.PatternI AngledSofa.Obtuse.PatternI.C2076
open scoped RealInnerProductSpace ENNReal

namespace Ch21

/-! ## Closed inputs (all proved elsewhere; assembled here without hypotheses) -/

theorem po' : ObtuseParametersRest := obtuseParametersRest_of obtuseFiveInputs

theorem po : ObtuseParameters := obtuseParameters_of po'

theorem sigma : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ :=
  FiveSofa.obtuseSigma_of_bounds obtuseFiveInputs.unique obtuseFiveInputs.fiveBoundsAll

theorem valid : FiveSofa.FiveValidity := FiveSofa.fiveValidity_of obtuseFiveInputs.fiveBoundsAll

/-- Theorem 13.6.5(a). -/
theorem fiveAnti : StrictAntiOn (fun θ => volume (Gobtuse θ)) (Set.Ioc (π / 2) θ₂) :=
  ObtuseMono.fiveAnti_of po valid (ObtuseMono.obtuseFiveAreaVariation_of_split
        (ObtuseMono.obtuseConstDiff po obtuseFiveInputs.gerverSimple obtuseFiveInputs.obtuseSimple)
          (ObtuseMono.obtuseFiveAreaFormula po valid sigma)
          (ObtuseMono.obtuseFiveAreaDeriv_proved po valid obtuseFiveInputs.gerverSimple
            obtuseFiveInputs.obtuseSimple sigma))
      (ObtuseMono.obtuseFiveAreaContinuousθ₁ po valid)
      (ObtuseMono.obtuseFiveAreaLeftLimitθ₂ po valid
        (ObtuseFive.obtuseBranchEndθ₂_of_regEnd obtuseFiveInputs.unique ObtuseFive.regularizedEndθ₂))

/-- Theorem 13.4.5 on `[θ₂, θc]`. -/
theorem threeMoves : ∀ θ t₁ : ℝ, θ₂ ≤ θ → θ ≤ θc → ThreePhaseSpec θ t₁ →
      (∃ m, IsMovingSofa θ (threePhaseSofa θ t₁) m) ∧
      volume (threePhaseSofa θ t₁) = ENNReal.ofReal (threePhaseArea θ t₁) :=
  fun θ t₁ h₀ h₁ hs =>
    ThreeSofa.three_of_assembly (mem_threePhaseRange_of_mem_Icc po h₀ h₁)
      hs (ThreeSofa.T1_on (θc_le_β po') θ t₁ h₀ h₁ hs)
      (ThreeSofa.T2_on (θc_le_β po') θ t₁ h₀ h₁ hs)
      (ThreeSofa.assemblyConclusion_on (θc_le_β po') θ t₁ h₀ h₁ hs
        (ThreeSofa.sweptNiche_on' θ t₁ h₀ h₁ hs))

theorem volume_Gobtuse_eq {θ : ℝ} (h₀ : θ₂ ≤ θ) (h₁ : θ ≤ θc) :
    volume (Gobtuse θ) = ENNReal.ofReal (ThreePhaseMatch.G3 θ) := by
  rw [Gobtuse_of_le h₀]
  exact (threeMoves θ _ h₀ h₁
    (threePhaseSpec_threePhaseAngle po (mem_threePhaseRange_of_mem_Icc po h₀ h₁))).2

/-- The inputs of Corollary 16.6.2 (`ObtuseLower`), without hypotheses. -/
theorem obtuseLower : ObtuseLower := by
  have h₂ : θ₂ ≤ θc := (θ₂_lt_θc po).le
  have hc0 : π / 2 ≤ θc := (pi_div_two_lt_θc po).le
  have hc1 : θc < π := θc_lt_pi po
  refine ⟨Obtuse.gobtuseMem, ?_, ?_⟩
  · refine Monotonicity.strictAntiOn_Ioc_of_Ioc_Icc fiveAnti ?_
    intro x hx y hy hxy
    have hxr := mem_threePhaseRange_of_mem_Icc po hx.1 hx.2
    have hyr := mem_threePhaseRange_of_mem_Icc po hy.1 hy.2
    have hlt := ThreePhaseMatch.g3StrictAnti hxr hyr hxy
    have hpos : 0 < ThreePhaseMatch.G3 x := by
      have := ThreePhaseMatch.g3StrictAnti hxr (mem_threePhaseRange_of_mem_Icc po h₂ le_rfl)
        (hxy.trans_le hy.2)
      rw [G3_θc ThreePhaseMatch.g3StrictAnti] at this
      exact (Monotonicity.Tarea_pos hc0 hc1).trans this
    simp only
    rw [volume_Gobtuse_eq hx.1 hx.2, volume_Gobtuse_eq hy.1 hy.2]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt
  · rw [volume_Gobtuse_eq h₂ le_rfl, G3_θc ThreePhaseMatch.g3StrictAnti,
      Teardrop.obtuseBounds_tearArea' θc hc0 hc1]

/-- Proposition 20.5.2 (floor width), without hypotheses. -/
theorem prop2052 : Prop2052 := prop2052_of po obtuseLower bounds1527 area2052

/-- The facts on `G_θ` (Propositions 13.3.5, 19.3.2, 20.9.1), without hypotheses. -/
theorem gobtuseFacts : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → GobtuseFacts θ :=
  gobtuseFacts_of po valid sigma (reg2091_of po valid sigma)

/-! ## The floor length of the cap of `G_θ` -/

variable {θ : ℝ}

theorem θ_lt_pi (h1 : θ ≤ θc) : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)

theorem Gobtuse_subset (F : GobtuseFacts θ) : Gobtuse θ ⊆ capOf θ (Gobtuse θ) := by
  intro p hp
  rw [F.eq_sdiff] at hp
  exact hp.1

/-- The area bound from the slices of Lemma 20.5.1:
`|K| ≤ ∫₀¹ (ℓ_bot − 2y cot θ) dy = ℓ_bot − cot θ`. -/
theorem volume_le_floorLen (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsCapI θ K)
    (hg : IsGrounded K) :
    volume K ≤ ENNReal.ofReal (floorLen K - cos θ / sin θ) := by
  set k := cos θ / sin θ with hk
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [pi_pos])
  have hk0 : k < 0 := div_neg_of_neg_of_pos hc hs
  have hfl0 : 0 ≤ floorLen K := by
    have hne := P2052.sliceX_nonempty hK hg (y := 0) ⟨le_rfl, zero_le_one⟩
    obtain ⟨x, hx⟩ := hne
    have := P2052.sliceL_le hK.isCompact hx
    have := P2052.le_sliceR hK.isCompact hx
    show 0 ≤ sliceR K 0 - sliceL K 0
    linarith
  set G : ℝ → ℝ := fun y => floorLen K - 2 * y * k with hG
  have hslice : ∀ y, volume {x : ℝ | (!₂[x, y] : ℝ²) ∈ K} ≤
      (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (G y)) y := by
    intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      obtain ⟨hR, hL⟩ := P2052.slice_bounds h0 h1 hK hg hy
      have hsub : {x : ℝ | (!₂[x, y] : ℝ²) ∈ K} ⊆
          Icc (floorL K + y * k) (floorR K - y * k) := fun x hx =>
        ⟨hL.trans (P2052.sliceL_le hK.isCompact hx), (P2052.le_sliceR hK.isCompact hx).trans hR⟩
      refine (measure_mono hsub).trans (le_of_eq ?_)
      rw [Real.volume_Icc]
      congr 1
      simp only [hG, floorLen]; ring
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | (!₂[x, y] : ℝ²) ∈ K} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => hy ?_
        have := hK.subset hx
        rw [mem_Hstrip_iff] at this
        simpa using this
      rw [this, measure_empty]
  have hG0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ G y := by
    intro y hy
    have : y * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.1 hk0.le
    simp only [hG]; linarith
  have hGc : Continuous G := by fun_prop
  rw [volume_eq_lintegral_horizontal hK.isCompact.isClosed.measurableSet]
  calc ∫⁻ y, volume {x : ℝ | (!₂[x, y] : ℝ²) ∈ K}
      ≤ ∫⁻ y, (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (G y)) y :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (∫ y in (0 : ℝ)..1, G y) := by
        rw [lintegral_indicator measurableSet_Icc,
          ← ofReal_integral_eq_lintegral_ofReal (hGc.integrableOn_Icc)
            (ae_restrict_of_forall_mem measurableSet_Icc hG0),
          integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    _ = ENNReal.ofReal (floorLen K - k) := by
        congr 1
        simp only [hG]
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun y : ℝ => 2 * y * k).intervalIntegrable 0 1)]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        have : ∫ y in (0 : ℝ)..1, 2 * y * k = k := by
          have e : (fun y : ℝ => 2 * y * k) = fun y => (2 * k) * y := by ext y; ring
          rw [e, intervalIntegral.integral_const_mul, integral_id]; ring
        rw [this]; ring

/-- The computation of the printed proof: `ℓ_bot(K*) > 2/√3`, in the form `ℓ_bot² > 4/3`. -/
theorem floorLen_sq_gt (h0 : π / 2 < θ) (h1 : θ ≤ θc) :
    4 / 3 < floorLen (capOf θ (Gobtuse θ)) ^ 2 ∧ 0 < floorLen (capOf θ (Gobtuse θ)) := by
  have hπ := θ_lt_pi h1
  have F := gobtuseFacts θ h0 h1
  set K := capOf θ (Gobtuse θ) with hKdef
  have hK : IsCapI θ K := F.isCap
  obtain ⟨VL, hVL, -, -, hVL1, -, -⟩ := F.floor
  have hg : IsGrounded K := ⟨VL, Gobtuse_subset F hVL, hVL1⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [pi_pos])
  -- `A(K*) = |G_θ| ≥ M₀ = T(θc)`
  have hA : areaI θ K = volume (Gobtuse θ) := by
    unfold areaI; rw [← F.eq_sdiff]
  have hM0 : ENNReal.ofReal (Tarea θc) ≤ volume (Gobtuse θ) := by
    have := tear_θc_le_Mlb po obtuseLower h0 hπ
    rwa [Mlb_of_le h1] at this
  -- the floor bound (Proposition 20.5.2)
  obtain ⟨hfloor, hQ, -⟩ := prop2052 θ h0 h1
  have hT0 : 0 < Tarea θc := lt_of_le_of_lt (sqrt_nonneg _) bounds1527.2.2.1
  have hLs : 1 / sin θ < floorLen K := by
    refine hfloor K hK hg ?_
    rw [hA]
    exact ((ENNReal.ofReal_lt_ofReal_iff hT0).2 hQ).trans_le hM0
  -- the slice bound (Lemma 20.5.1)
  have hvol : volume (Gobtuse θ) ≤ ENNReal.ofReal (floorLen K - cos θ / sin θ) :=
    (measure_mono (Gobtuse_subset F)).trans (volume_le_floorLen h0 hπ hK hg)
  have hTL : Tarea θc ≤ floorLen K - cos θ / sin θ := by
    have := hM0.trans hvol
    by_contra hn
    push Not at hn
    exact absurd this (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hT0).2 hn))
  -- `√(2√3) > √3`
  have h3 : √3 < √(2 * √3) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    have : (1 : ℝ) < √3 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set L := floorLen K
  set x := -(cos θ / sin θ) with hx
  have hx0 : 0 < x := by rw [hx]; exact neg_pos.2 (div_neg_of_neg_of_pos hc hs)
  have hA3 : √3 < L + x := by
    have := bounds1527.2.2.1
    linarith
  -- `L² − x² > 1`: `L s > 1` and `1/s² = 1 + x²`
  have hLx : 1 < L ^ 2 - x ^ 2 := by
    have hsc : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
    have hLs' : 1 < L * sin θ := by have := (div_lt_iff₀ hs).1 hLs; linarith
    have hxs : x * sin θ = -cos θ := by rw [hx]; field_simp
    have h2 : 1 < (L * sin θ) ^ 2 := by nlinarith
    have e : (L ^ 2 - x ^ 2 - 1) * sin θ ^ 2 = (L * sin θ) ^ 2 - 1 := by
      have : x ^ 2 * sin θ ^ 2 = cos θ ^ 2 := by rw [← mul_pow, hxs]; ring
      linear_combination -this - hsc
    have hpos : 0 < (L ^ 2 - x ^ 2 - 1) * sin θ ^ 2 := by rw [e]; linarith
    have := pos_of_mul_pos_left hpos (by positivity)
    linarith
  have hL0 : 0 < L := by nlinarith
  -- eliminate `x`: with `A = L + x > √3` and `(L − x) A > 1`
  set A := L + x with hAdef
  have hA0 : 0 < A := lt_trans (by positivity) hA3
  have hLx' : 1 < (L - x) * A := by rw [hAdef]; nlinarith
  -- `2L = A + (L − x) > A + 1/A ≥ ...`; square: `4L² > (A + 1/A)² > 16/3`
  have hLxA : 1 / A < L - x := by rw [div_lt_iff₀ hA0]; linarith
  have h2L : A + 1 / A < 2 * L := by rw [hAdef]; linarith
  have hA2 : 3 < A ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hA3) (add_pos hA0 (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)))]
  have hAA : 16 / 3 < (A + 1 / A) ^ 2 := by
    have e : (A + 1 / A) ^ 2 = A ^ 2 + 2 + 1 / A ^ 2 := by field_simp; ring
    rw [e]
    have hA2' : 0 < A ^ 2 := by positivity
    have : 10 / 3 < A ^ 2 + 1 / A ^ 2 := by
      rw [← sub_pos]
      have e2 : A ^ 2 + 1 / A ^ 2 - 10 / 3 = (A ^ 2 - 3) * (3 * A ^ 2 - 1) / (3 * A ^ 2) := by
        field_simp; ring
      rw [e2]; apply div_pos _ (by positivity)
      exact mul_pos (by linarith) (by linarith)
    linarith
  have hApos : 0 < A + 1 / A := by positivity
  refine ⟨?_, hL0⟩
  nlinarith [mul_lt_mul h2L h2L.le hApos (by positivity)]

end Ch21

open Ch21 in
/-- **Lemma 21.1.1** (`G_θ` has width 1 only vertically). For `π/2 < θ ≤ θc`, the width of
`G_θ` in every direction `u r`, `r ∈ [0, π]`, `r ≠ π/2`, exceeds one. -/
theorem lem2111 : Lem2111 := by
  intro θ h0 h1 r hr hr2
  have hπ := θ_lt_pi h1
  have F := gobtuseFacts θ h0 h1
  set K := capOf θ (Gobtuse θ) with hKdef
  have hK : IsCapI θ K := F.isCap
  have hsub := Gobtuse_subset F
  have hGc : IsCompact (Gobtuse θ) := (Obtuse.gobtuseMem θ h0 h1).1
  obtain ⟨VL, hVL, VR, hVR, hVL1, hVR1, hfl⟩ := F.floor
  have hg : IsGrounded K := ⟨VL, hsub hVL, hVL1⟩
  have eta : ∀ p : ℝ², (!₂[p 0, p 1] : ℝ²) = p := A2052.pt_eta
  -- the floor vertices of `K*` are `VL` and `VR`
  have hVLK : (!₂[VL 0, 0] : ℝ²) ∈ K := by rw [← hVL1, eta]; exact hsub hVL
  have hVRK : (!₂[VR 0, 0] : ℝ²) ∈ K := by rw [← hVR1, eta]; exact hsub hVR
  have hfR : floorR K = VR 0 := by
    refine le_antisymm ?_ (P2052.le_sliceR hK.isCompact hVRK)
    refine csSup_le ⟨_, hVRK⟩ fun x hx => ?_
    have := (hfl _ hx (by simp)).2
    simpa using this
  have hfL : floorL K = VL 0 := by
    refine le_antisymm (P2052.sliceL_le hK.isCompact hVLK) ?_
    refine le_csInf ⟨_, hVLK⟩ fun x hx => ?_
    have := (hfl _ hx (by simp)).1
    simpa using this
  obtain ⟨hLsq, hL0⟩ := floorLen_sq_gt h0 h1
  rw [← hKdef] at hLsq hL0
  have hLdef : floorLen K = VR 0 - VL 0 := by rw [floorLen, hfR, hfL]
  -- the symmetry (G1) centers the base
  obtain ⟨x₀, hsym⟩ := F.symm
  have hmirR : (!₂[2 * x₀ - VR 0, 0] : ℝ²) ∈ K := by
    have := (hsym VR).1 hVR; rw [hVR1] at this; exact hsub this
  have hmirL : (!₂[2 * x₀ - VL 0, 0] : ℝ²) ∈ K := by
    have := (hsym VL).1 hVL; rw [hVL1] at this; exact hsub this
  have hc1 := (hfl _ hmirR (by simp)).1
  have hc2 := (hfl _ hmirL (by simp)).2
  simp only [Matrix.cons_val_zero] at hc1 hc2
  -- the midpoint of the top edge
  obtain ⟨xt, hxt⟩ := P2052.sliceX_nonempty hK hg (y := 1) ⟨zero_le_one, le_rfl⟩
  have hT : (!₂[xt, 1] : ℝ²) ∈ Gobtuse θ := F.top _ hxt (by simp)
  have hT' : (!₂[2 * x₀ - xt, 1] : ℝ²) ∈ Gobtuse θ := by
    have := (hsym _).1 hT; simpa using this
  have hmid : (!₂[x₀, 1] : ℝ²) ∈ Gobtuse θ := by
    have hcv := hK.convex (hsub hT) (hsub hT') (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have e : (1 / 2 : ℝ) • (!₂[xt, 1] : ℝ²) + (1 / 2 : ℝ) • !₂[2 * x₀ - xt, 1] = !₂[x₀, 1] := by
      ext i; fin_cases i <;> simp <;> ring
    rw [e] at hcv
    exact F.top _ hcv (by simp)
  -- the triangle, and Lemma 3.4.1(b)
  have hVLe : (!₂[VL 0, 0] : ℝ²) = VL := by rw [← hVL1, eta]
  have hVRe : (!₂[VR 0, 0] : ℝ²) = VR := by rw [← hVR1, eta]
  have hx₀ : 2 * x₀ = VL 0 + VR 0 := by linarith
  have hL2 : 2 / √3 < floorLen K := by
    have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
    refine lt_of_pow_lt_pow_left₀ 2 hL0.le ?_
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  have mem : ∀ {p}, p ∈ Gobtuse θ → p ∈ convexHull ℝ (Gobtuse θ) := fun hp =>
    subset_convexHull ℝ _ hp
  refine Paper.lem341b hGc (hsub.trans hK.subset) (m := x₀) hL2 ?_ ?_ (mem hmid) r hr hr2
  · convert mem hVL using 1
    rw [← hVLe, hLdef]; congr 2; linarith
  · convert mem hVR using 1
    rw [← hVRe, hLdef]; congr 2; linarith

end AngledSofa.Obtuse
