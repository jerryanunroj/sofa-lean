import SofaProof.Acute.AleQ
import Sofa.TangentCap

/-!
# Lemma 9.5.2: the tails

For `K ∈ K^i_θ` with `N(K) ⊆ K`, write `B = B_K`, `D = D_K` (Definition 9.4.6) and let
`W = W^R_K`, `Z = Z^L_K` be the floor points of the cut lines (Section 9.4).

* `vtx2_Bcut_eq_WR`, `vtx2_Dcut_eq_ZL`: `W` is the meeting point of the support lines of `B` with
  normals `α(φ) + π` and `3π/2`; likewise `Z` for `D`, with normals `3π/2` and `β(χ) + π`.
* `convexHull_insert_WR_sdiff_subset`, `convexHull_insert_ZL_sdiff_subset`: the tangent caps
  `conv(B ∪ {W}) ∖ B` and `conv(D ∪ {Z}) ∖ D` lie in `N(K) ∩ H̆^R` and `N(K) ∩ H̆^L`.
* `lemma952R`, `lemma952L`: **Lemma 9.5.2**.

The area of a tangent cap is computed by the tangent-cap formula of `Sofa.TangentCap`
(`volumeReal_convexHull_insert_vtx2`), which is the form of Theorem 9.3.1 used in the proof of
Lemma 9.5.2: the region between the convex arc `u^{a,b}_B` and its two tangent segments has area
`J(v⁺_B(a), W) + J(W, v⁻_B(b)) − J(u^{a,b}_B)`, with `J(u^{a,b}_B) = ½ ∫_{(a,b)} h_B dσ_B`.
-/

noncomputable section

namespace AngledSofa.Acute.Tails

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {θ φ : ℝ} {K : Set ℝ²}

/-! ## Conversions between the two `J` conventions -/

theorem segJ_eq_sofa (p q : ℝ²) : Acute.segJ p q = Sofa.segJ p q := by
  simp only [Acute.segJ, Sofa.segJ, Acute.cross, Sofa.cross]; ring

theorem arcJ_eq_convJ (B : Set ℝ²) (a b : ℝ) : arcJ B a b = convJ B a b := by
  simp only [arcJ, convJ]; ring

/-! ## The floor points as tangent vertices -/

theorem inner_u_three_pi_div_two (p : ℝ²) : ⟪p, u (3 * π / 2)⟫ = -p 1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, u_add_pi, inner_neg_right, inner_u_pi_div_two]

theorem WR_one (θ φ : ℝ) (K : Set ℝ²) : WR θ φ K 1 = 0 := by simp [WR]

theorem ZL_one (θ φ : ℝ) (K : Set ℝ²) : ZL θ φ K 1 = 0 := by simp [ZL]

/-- `W^R_K = v_B(α(φ) + π, 3π/2)` (Section 9.4). -/
theorem vtx2_Bcut_eq_WR (hθφ : sin (θ - φ) ≠ 0) {B : Set ℝ²}
    (hl : supportFn K (al θ φ) + supportFn B (al θ φ + π) = 1)
    (hr : supportFn K (al θ θ) + supportFn B (al θ θ + π) = 1)
    (htop : supportFn K (π / 2) = 1) :
    vtx2 B (al θ φ + π) (3 * π / 2) = WR θ φ K := by
  have hs : sin (3 * π / 2 - (al θ φ + π)) ≠ 0 := by
    rwa [show 3 * π / 2 - (al θ φ + π) = θ - φ by simp only [al]; ring]
  refine eq_of_inner_u_eq_two hs ?_ ?_
  · rw [inner_vtx2_u_left, u_add_pi, inner_neg_right, inner_WR_u_al hθφ]; linarith
  · rw [inner_vtx2_u_right _ hs, inner_u_three_pi_div_two, WR_one]
    rw [al_self, show π / 2 + π = 3 * π / 2 by ring, htop] at hr
    linarith

/-- `Z^L_K = v_D(3π/2, β(χ) + π)` (Section 9.4). -/
theorem vtx2_Dcut_eq_ZL (hθφ : sin (θ - φ) ≠ 0) {D : Set ℝ²}
    (hl : supportFn K (be 0) + supportFn D (be 0 + π) = 1)
    (hr : supportFn K (be (θ - φ)) + supportFn D (be (θ - φ) + π) = 1)
    (htop : supportFn K (π / 2) = 1) :
    vtx2 D (3 * π / 2) (be (θ - φ) + π) = ZL θ φ K := by
  have hs : sin (be (θ - φ) + π - 3 * π / 2) ≠ 0 := by
    rwa [show be (θ - φ) + π - 3 * π / 2 = θ - φ by simp only [be]; ring]
  refine eq_of_inner_u_eq_two hs ?_ ?_
  · rw [inner_vtx2_u_left, inner_u_three_pi_div_two, ZL_one]
    rw [be_zero, show π / 2 + π = 3 * π / 2 by ring, htop] at hl
    linarith
  · rw [inner_vtx2_u_right _ hs, u_add_pi, inner_neg_right, inner_ZL_u_be hθφ]; linarith

/-! ## The floor points lie in `K` -/

/-- `W^R_K ∈ K`: it lies on the floor strictly between `V_L` and `V_R`. -/
theorem WR_mem (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hK : IsInjCapθ θ φ K) : WR θ φ K ∈ K := by
  have hS := Setup.self hθ0 hθ1
  have hC := hK.isCap
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hW := hK.width
  unfold WidthCond at hW
  have hb := hC.supportFn_be_le' hS (t := θ - φ) ⟨by linarith, by linarith⟩
  have ha := hC.supportFn_al_le hS (t := φ) ⟨hφ0.le, by linarith⟩
  have hc1 : cos (θ - φ) < 1 := by
    nlinarith [sin_sq_add_cos_sq (θ - φ), cos_le_one (θ - φ)]
  have hcχ : 0 ≤ cos (θ - φ) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have h0 : WR θ φ K 0 = (supportFn K (al θ φ) - 1) / sin (θ - φ) := by simp [WR]
  refine hC.convex.segment_subset (hC.cornerL_mem hS) (hC.cornerR_mem hS)
    (mem_segment_of_floor (cornerL_one_self θ K) (cornerR_one θ K) (WR_one θ φ K) ?_ ?_)
  · rw [h0, le_div_iff₀ hsχ]; nlinarith
  · rw [h0, div_le_iff₀ hsχ]; nlinarith

/-- `Z^L_K ∈ K`: it lies on the floor strictly between `V_L` and `V_R`. -/
theorem ZL_mem (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hK : IsInjCapθ θ φ K) : ZL θ φ K ∈ K := by
  have hS := Setup.self hθ0 hθ1
  have hC := hK.isCap
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hW := hK.width
  unfold WidthCond at hW
  have hb := hC.supportFn_be_le' hS (t := θ - φ) ⟨by linarith, by linarith⟩
  have ha := hC.supportFn_al_le hS (t := φ) ⟨hφ0.le, by linarith⟩
  have hc1 : cos (θ - φ) < 1 := by
    nlinarith [sin_sq_add_cos_sq (θ - φ), cos_le_one (θ - φ)]
  have hcχ : 0 ≤ cos (θ - φ) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have h0 : ZL θ φ K 0 = -(supportFn K (be (θ - φ)) - 1) / sin (θ - φ) := by simp [ZL]
  refine hC.convex.segment_subset (hC.cornerL_mem hS) (hC.cornerR_mem hS)
    (mem_segment_of_floor (cornerL_one_self θ K) (cornerR_one θ K) (ZL_one θ φ K) ?_ ?_)
  · rw [h0, le_div_iff₀ hsχ]; nlinarith
  · rw [h0, div_le_iff₀ hsχ]; nlinarith

/-! ## The tangent caps lie in the niche -/

theorem convex_hpB (θ : ℝ) (K : Set ℝ²) (t : ℝ) : Convex ℝ (hpB θ K t) :=
  convex_le_inner _ _

theorem convex_hpD (K : Set ℝ²) (t : ℝ) : Convex ℝ (hpD K t) :=
  convex_le_inner _ _

theorem convex_floor : Convex ℝ {p : ℝ² | 0 ≤ p 1} := by
  have h := convex_le_inner (u (π / 2)) 0
  simpa only [inner_u_pi_div_two] using h

/-- The right tangent cap `conv(B_K ∪ {W^R_K}) ∖ B_K` lies in `N(K) ∩ H̆^R`. -/
theorem convexHull_insert_WR_sdiff_subset (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ)
    (hφθ : φ < θ / 2) (hK : IsInjCapθ θ φ K) :
    convexHull ℝ (insert (WR θ φ K) (Bcut θ φ K)) \ Bcut θ φ K ⊆
      nicheθ θ θ K ∩ hpB θ K φ := by
  have hS := Setup.self hθ0 hθ1
  have hC := hK.isCap
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hcθ : 1 + cos θ ≠ 0 :=
    by linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hS.θ_pos], hS.θ_le⟩]
  set T : Set ℝ² := K ∩ hpB θ K φ ∩ {p : ℝ² | 0 ≤ p 1}
  have hT : Convex ℝ T := (hC.convex.inter (convex_hpB θ K φ)).inter convex_floor
  have hsub : insert (WR θ φ K) (Bcut θ φ K) ⊆ T := by
    refine insert_subset ⟨⟨WR_mem hθ0 hθ1 hφ0 hφθ hK, ?_⟩, ?_⟩ ?_
    · show supportFn K (al θ φ) - 1 ≤ ⟪WR θ φ K, u (al θ φ)⟫
      rw [inner_WR_u_al hsχ.ne']
    · show 0 ≤ WR θ φ K 1
      rw [WR_one]
    · intro p hp
      have hp' := mem_iInter₂.1 hp.2
      have hθ := hp' θ ⟨by linarith, le_rfl⟩
      refine ⟨⟨hp.1, hp' φ ⟨le_rfl, by linarith⟩⟩, ?_⟩
      have : supportFn K (al θ θ) - 1 ≤ ⟪p, u (al θ θ)⟫ := hθ
      rw [al_self, hC.supp_top, inner_u_pi_div_two] at this
      show 0 ≤ p 1
      linarith
  intro p ⟨hpC, hpB'⟩
  obtain ⟨⟨hpK, hpφ⟩, hp1⟩ := convexHull_min hsub hT hpC
  have hp1' : 0 ≤ p 1 := hp1
  refine ⟨?_, hpφ⟩
  have : ¬ ∀ t ∈ Icc φ θ, p ∈ hpB θ K t := fun h => hpB' ⟨hpK, mem_iInter₂.2 h⟩
  push Not at this
  obtain ⟨t, ht, hpt⟩ := this
  have hlt : ⟪p, u (al θ t)⟫ < supportFn K (al θ t) - 1 := not_le.1 hpt
  have hφt : φ < t := by
    rcases ht.1.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hpφ) hpt
  have htθ : t < θ := by
    rcases ht.2.lt_or_eq with h | h
    · exact h
    · rw [h, al_self, hC.supp_top, inner_u_pi_div_two] at hlt; linarith
  have hbt : ⟪p, u (be t)⟫ < supportFn K (be t) - 1 := by
    by_contra hbt
    have h1 := inner_le_of_cone_al (K := K) hS hφ0.le hφt.le htθ.le (not_lt.1 hbt) hlt
    have h2 := hK.inj.strictAntiOn_innerC_al hC hS hφ0 (by linarith) ⟨le_rfl, by linarith⟩
      ⟨hφt.le, htθ.le⟩ hφt
    have h3 := inner_innerC_u_al hS.sin_pos.ne' hcθ K φ
    have h4 : supportFn K (al θ φ) - 1 ≤ ⟪p, u (al θ φ)⟫ := hpφ
    simp only at h2
    linarith
  exact ⟨⟨hp1', by rw [al_self, inner_u_pi_div_two]; exact hp1'⟩,
    mem_iUnion₂.2 ⟨t, ⟨hφ0.trans hφt, htθ⟩, hlt, hbt⟩⟩

/-- The left tangent cap `conv(D_K ∪ {Z^L_K}) ∖ D_K` lies in `N(K) ∩ H̆^L`. -/
theorem convexHull_insert_ZL_sdiff_subset (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ)
    (hφθ : φ < θ / 2) (hK : IsInjCapθ θ φ K) :
    convexHull ℝ (insert (ZL θ φ K) (Dcut θ φ K)) \ Dcut θ φ K ⊆
      nicheθ θ θ K ∩ hpD K (θ - φ) := by
  have hS := Setup.self hθ0 hθ1
  have hC := hK.isCap
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hcθ : 1 + cos θ ≠ 0 :=
    by linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hS.θ_pos], hS.θ_le⟩]
  set T : Set ℝ² := K ∩ hpD K (θ - φ) ∩ {p : ℝ² | 0 ≤ p 1}
  have hT : Convex ℝ T := (hC.convex.inter (convex_hpD K (θ - φ))).inter convex_floor
  have hsub : insert (ZL θ φ K) (Dcut θ φ K) ⊆ T := by
    refine insert_subset ⟨⟨ZL_mem hθ0 hθ1 hφ0 hφθ hK, ?_⟩, ?_⟩ ?_
    · show supportFn K (be (θ - φ)) - 1 ≤ ⟪ZL θ φ K, u (be (θ - φ))⟫
      rw [inner_ZL_u_be hsχ.ne']
    · show 0 ≤ ZL θ φ K 1
      rw [ZL_one]
    · intro p hp
      have hp' := mem_iInter₂.1 hp.2
      have h0 := hp' 0 ⟨le_rfl, by linarith⟩
      refine ⟨⟨hp.1, hp' (θ - φ) ⟨by linarith, le_rfl⟩⟩, ?_⟩
      have : supportFn K (be 0) - 1 ≤ ⟪p, u (be 0)⟫ := h0
      rw [be_zero, hC.supp_top, inner_u_pi_div_two] at this
      show 0 ≤ p 1
      linarith
  intro p ⟨hpC, hpD'⟩
  obtain ⟨⟨hpK, hpχ⟩, hp1⟩ := convexHull_min hsub hT hpC
  have hp1' : 0 ≤ p 1 := hp1
  refine ⟨?_, hpχ⟩
  have : ¬ ∀ t ∈ Icc 0 (θ - φ), p ∈ hpD K t := fun h => hpD' ⟨hpK, mem_iInter₂.2 h⟩
  push Not at this
  obtain ⟨t, ht, hpt⟩ := this
  have hlt : ⟪p, u (be t)⟫ < supportFn K (be t) - 1 := not_le.1 hpt
  have htχ : t < θ - φ := by
    rcases ht.2.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hpχ) hpt
  have ht0 : 0 < t := by
    rcases ht.1.lt_or_eq with h | h
    · exact h
    · rw [← h, be_zero, hC.supp_top, inner_u_pi_div_two] at hlt; linarith
  have hat : ⟪p, u (al θ t)⟫ < supportFn K (al θ t) - 1 := by
    by_contra hat
    have h1 := inner_le_of_cone_be (K := K) hS ht0.le htχ.le (by linarith) (not_lt.1 hat) hlt
    have h2 := hK.inj.strictMonoOn_innerC_be hC hS hφ0 (by linarith) ⟨ht0.le, htχ.le⟩
      ⟨by linarith, le_rfl⟩ htχ
    have h3 := inner_innerC_u_be hS.sin_pos.ne' hcθ K (θ - φ)
    have h4 : supportFn K (be (θ - φ)) - 1 ≤ ⟪p, u (be (θ - φ))⟫ := hpχ
    simp only at h2
    linarith
  exact ⟨⟨hp1', by rw [al_self, inner_u_pi_div_two]; exact hp1'⟩,
    mem_iUnion₂.2 ⟨t, ⟨ht0, by linarith⟩, hat, hlt⟩⟩

/-! ## Lemma 9.5.2 -/

/-- **Lemma 9.5.2** (tails, right): `|N(K) ∩ H̆^R| ≥ J(X_B, W^R_K) − J(b_B)`. -/
theorem lemma952R : Lemma952R := by
  intro θ φ K hθ0 hθ1 hφ0 hφθ hK hN
  have hC := hK.isCap
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hTr := thm947 θ φ K hθ0 hθ1 hφ0 hφθ hK hN
  set B := Bcut θ φ K
  have hBc := hTr.body_B.isCompact
  have hBconv := hTr.body_B.convex
  have hBne := hTr.body_B.nonempty
  have hW := vtx2_Bcut_eq_WR (K := K) hsχ.ne' hTr.wallB_left hTr.wallB_right hC.supp_top
  have hTc := volumeReal_convexHull_insert_vtx2 hBc hBconv hBne (a := al θ φ + π)
    (b := 3 * π / 2) (by simp only [al]; linarith) (by simp only [al]; linarith [pi_pos])
  rw [hW] at hTc
  have hBb : ⟪vtxM B (3 * π / 2), u (3 * π / 2)⟫ = 0 := by
    rw [inner_vtxM_u]
    have := hTr.wallB_right
    rw [al_self, show π / 2 + π = 3 * π / 2 by ring, hC.supp_top] at this
    linarith
  have hWb : ⟪WR θ φ K, u (3 * π / 2)⟫ = 0 := by
    rw [inner_u_three_pi_div_two, WR_one, neg_zero]
  have hzero : Sofa.segJ (WR θ φ K) (vtxM B (3 * π / 2)) = 0 :=
    segJ_eq_zero_of_line_zero hWb hBb
  have hCc := isCompact_convexHull_insert hBc hBconv hBne (WR θ φ K)
  have hdiff := measureReal_sdiff (μ := volume)
    ((subset_insert _ _).trans (subset_convexHull ℝ _)) hBc.isClosed.measurableSet
    hCc.measure_lt_top.ne
  have hsub := convexHull_insert_WR_sdiff_subset hθ0 hθ1 hφ0 hφθ hK
  have hfin : volume (nicheθ θ θ K ∩ hpB θ K φ) ≠ ⊤ :=
    (measure_mono (inter_subset_left.trans hN)).trans_lt hC.isCompact.measure_lt_top |>.ne
  have hle : volume.real (convexHull ℝ (insert (WR θ φ K) B) \ B) ≤
      (volume (nicheθ θ θ K ∩ hpB θ K φ)).toReal :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  rw [hdiff, hTc, hzero] at hle
  rw [segJ_eq_sofa, arcJ_eq_convJ]
  linarith

/-- **Lemma 9.5.2** (tails, left): `|N(K) ∩ H̆^L| ≥ J(Z^L_K, Y_D) − J(d_D)`. -/
theorem lemma952L : Lemma952L := by
  intro θ φ K hθ0 hθ1 hφ0 hφθ hK hN
  have hC := hK.isCap
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hTr := thm947 θ φ K hθ0 hθ1 hφ0 hφθ hK hN
  set D := Dcut θ φ K
  have hDc := hTr.body_D.isCompact
  have hDconv := hTr.body_D.convex
  have hDne := hTr.body_D.nonempty
  have hZ := vtx2_Dcut_eq_ZL (K := K) hsχ.ne' hTr.wallD_left hTr.wallD_right hC.supp_top
  have hTc := volumeReal_convexHull_insert_vtx2 hDc hDconv hDne (a := 3 * π / 2)
    (b := be (θ - φ) + π) (by simp only [be]; linarith) (by simp only [be]; linarith [pi_pos])
  rw [hZ] at hTc
  have hDa : ⟪vtxP D (3 * π / 2), u (3 * π / 2)⟫ = 0 := by
    rw [inner_vtxP_u]
    have := hTr.wallD_left
    rw [be_zero, show π / 2 + π = 3 * π / 2 by ring, hC.supp_top] at this
    linarith
  have hZa : ⟪ZL θ φ K, u (3 * π / 2)⟫ = 0 := by
    rw [inner_u_three_pi_div_two, ZL_one, neg_zero]
  have hzero : Sofa.segJ (vtxP D (3 * π / 2)) (ZL θ φ K) = 0 :=
    segJ_eq_zero_of_line_zero hDa hZa
  have hCc := isCompact_convexHull_insert hDc hDconv hDne (ZL θ φ K)
  have hdiff := measureReal_sdiff (μ := volume)
    ((subset_insert _ _).trans (subset_convexHull ℝ _)) hDc.isClosed.measurableSet
    hCc.measure_lt_top.ne
  have hsub := convexHull_insert_ZL_sdiff_subset hθ0 hθ1 hφ0 hφθ hK
  have hfin : volume (nicheθ θ θ K ∩ hpD K (θ - φ)) ≠ ⊤ :=
    (measure_mono (inter_subset_left.trans hN)).trans_lt hC.isCompact.measure_lt_top |>.ne
  have hle : volume.real (convexHull ℝ (insert (ZL θ φ K) D) \ D) ≤
      (volume (nicheθ θ θ K ∩ hpD K (θ - φ))).toReal :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  rw [hdiff, hTc, hzero] at hle
  rw [segJ_eq_sofa, arcJ_eq_convJ]
  linarith

end AngledSofa.Acute.Tails
