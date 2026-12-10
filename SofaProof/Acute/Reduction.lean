import SofaProof.Acute.CapNiche

/-!
# The monotone reduction: Proposition 5.5.4 and Theorem 5.5.5

This file finishes track T1 of Part II. It proves the connectedness criterion for ω-caps
(Proposition 5.5.4, `prop554`) and the two halves of Theorem 5.5.5 (`thm555a`, `thm555b`).

The proofs port sofa-formal's `Sofa.IsCap.tfae_niche_subset` (Baek's Theorem 2.5.8) with the
angle changes of §2.1 of the plan. The corners `V_L`, `V_R` (Lemma 5.5.2) and the niche
inclusion of Lemma 5.5.3 come from `SofaProof.Acute.CapNiche`.

## Main statements

* `prop554 : Prop554` (Proposition 5.5.4).
* `thm555a : Thm555a` (Theorem 5.5.5(a)).
* `thm555b : Thm555b` (Theorem 5.5.5(b)).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-! ## The upper boundary -/

theorem edge_subset_upperBdryθ {φ : ℝ} (hφ : φ ∈ Icc (al θ 0) (be ω)) :
    edge K φ ⊆ upperBdryθ θ ω K := fun _ hz => mem_iUnion₂.2 ⟨φ, hφ, hz⟩

theorem upperBdryθ_subset (θ ω : ℝ) (K : Set ℝ²) : upperBdryθ θ ω K ⊆ K := by
  intro z hz
  obtain ⟨φ, -, hz⟩ := mem_iUnion₂.1 hz
  exact hz.1

theorem Setup.pi_div_two_mem_Icc (hs : Setup θ ω) : π / 2 ∈ Icc (al θ 0) (be ω) :=
  ⟨by simp only [al]; linarith [hs.θ_pos], by simp only [be]; linarith [hs.ω_pos]⟩

theorem Setup.al_mem_Icc (hs : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    al θ t ∈ Icc (al θ 0) (be ω) :=
  ⟨by simp only [al]; linarith [ht.1], by simp only [al, be]; linarith [ht.2, hs.θ_pos]⟩

theorem Setup.be_mem_Icc (hs : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    be t ∈ Icc (al θ 0) (be ω) :=
  ⟨by simp only [al, be]; linarith [ht.1, hs.θ_pos], by simp only [be]; linarith [ht.2]⟩

/-- Moving from a point of the fan along an upper normal `u_φ`, `φ ∈ [α(0), β(ω)]`, stays in
the fan. -/
theorem Setup.add_smul_u_mem_fanθ (hs : Setup θ ω) {z : ℝ²} (hz : z ∈ fanθ θ ω) {φ : ℝ}
    (hφ : φ ∈ Icc (al θ 0) (be ω)) {ε : ℝ} (hε : 0 ≤ ε) : z + ε • u φ ∈ fanθ θ ω := by
  have hsn := hs.sin_al_nonneg_of_mem_Icc hφ
  have hc : 0 ≤ cos (φ - al θ ω) := by
    simp only [al, be, mem_Icc] at hφ
    apply cos_nonneg_of_mem_Icc
    simp only [al]
    constructor <;> linarith [hs.ω_le_pi_div_two, hs.θ_le, hφ.1, hφ.2]
  refine mem_fanθ_iff.2 ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, u_coord_one, smul_eq_mul]
    nlinarith [hz.1]
  · rw [inner_add_left, real_inner_smul_left, inner_u_u_eq_cos]
    nlinarith [hz.2]

theorem isOpen_wedgeS (θ : ℝ) (S : Set ℝ²) (t : ℝ) : IsOpen (wedgeS θ S t) :=
  (isOpen_hpLt _ _).inter (isOpen_hpLt _ _)

theorem isOpen_iUnion_wedgeS (θ ω : ℝ) (S : Set ℝ²) :
    IsOpen (⋃ t ∈ Ioo 0 ω, wedgeS θ S t) :=
  isOpen_biUnion fun t _ => isOpen_wedgeS θ S t

theorem measurableSet_nicheθ (θ ω : ℝ) (S : Set ℝ²) : MeasurableSet (nicheθ θ ω S) :=
  (isClosed_fanθ θ ω).measurableSet.inter (isOpen_iUnion_wedgeS θ ω S).measurableSet

/-- If `p ∈ Υ` and a point straight above `p` is in `N(K)`, then so is `p`: the wedges are
closed under moving down (Lemma 5.1.1). -/
theorem Setup.mem_nicheθ_of_add_smul (hs : Setup θ ω) {p : ℝ²} (hp : p ∈ fanθ θ ω) {r : ℝ}
    (hr : 0 ≤ r) (h : p + r • u (π / 2) ∈ nicheθ θ ω K) : p ∈ nicheθ θ ω K := by
  obtain ⟨-, hU⟩ := h
  obtain ⟨t, ht, hW⟩ := mem_iUnion₂.1 hU
  refine ⟨hp, mem_iUnion₂.2 ⟨t, ht, ?_⟩⟩
  have ht' : t ∈ Icc 0 ω := Ioo_subset_Icc_self ht
  have h₁ : ⟪-u (π / 2), u (al θ t)⟫ ≤ 0 := by
    rw [inner_neg_left, inner_e2_u, neg_nonpos]
    exact hs.sin_al_nonneg_of_mem_Icc (hs.al_mem_Icc ht')
  have h₂ : ⟪-u (π / 2), u (be t)⟫ ≤ 0 := by
    rw [inner_neg_left, inner_e2_u, neg_nonpos]
    exact hs.sin_al_nonneg_of_mem_Icc (hs.be_mem_Icc ht')
  have := add_smul_mem_wedgeS h₁ h₂ hW hr
  have e : p + r • u (π / 2) + r • -u (π / 2) = p := by rw [smul_neg]; abel
  rwa [e] at this

/-- `K \ N(K)` is `K` minus an open set. -/
theorem IsCapθ.sdiff_nicheθ_eq (hK : IsCapθ θ ω K) :
    K \ nicheθ θ ω K = K \ ⋃ t ∈ Ioo 0 ω, wedgeS θ K t := by
  ext p
  simp only [nicheθ, mem_sdiff, mem_inter_iff, not_and]
  exact ⟨fun h => ⟨h.1, h.2 (hK.subset_fanθ h.1)⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

theorem IsCapθ.isCompact_sdiff_nicheθ (hK : IsCapθ θ ω K) : IsCompact (K \ nicheθ θ ω K) := by
  rw [hK.sdiff_nicheθ_eq]
  exact hK.isCompact.diff (isOpen_iUnion_wedgeS θ ω K)

/-- `|K \ N(K)| = A(K)` when `N(K) ⊆ K`. -/
theorem IsCapθ.volume_sdiff_nicheθ (hK : IsCapθ θ ω K) (hN : nicheθ θ ω K ⊆ K) :
    (volume (K \ nicheθ θ ω K)).toReal = areaθ θ ω K := by
  have hfin : volume K ≠ ⊤ := hK.isCompact.measure_lt_top.ne
  rw [measure_sdiff hN (measurableSet_nicheθ θ ω K).nullMeasurableSet
      (measure_ne_top_of_subset hN hfin),
    ENNReal.toReal_sub_of_le (measure_mono hN) hfin, areaθ]

namespace IsCapθ

variable (hs : Setup θ ω) (hK : IsCapθ θ ω K)
include hs hK

/-- If `z ∈ K` is on no edge `e_K(φ)`, `φ ∈ J`, then a neighborhood of `z` in `Υ` lies in
`K`. -/
theorem exists_ball_of_not_mem_edges {z : ℝ²} (hz : z ∈ K)
    (hne : ∀ φ ∈ capJ θ ω, z ∉ edge K φ) :
    ∃ m > 0, ∀ q ∈ fanθ θ ω, dist q z < m → q ∈ K := by
  have hcont : ContinuousOn (fun s => supportFn K s - ⟪z, u s⟫) (capJ θ ω) :=
    ((continuous_supportFn hK.isCompact hK.nonempty).sub
      ((continuous_const.inner continuous_u))).continuousOn
  have hJne : (capJ θ ω).Nonempty := ⟨_, Or.inl ⟨0, ⟨le_rfl, hs.ω_pos.le⟩, rfl⟩⟩
  obtain ⟨s₀, hs₀, hmin⟩ := (isCompact_capJ θ ω).exists_isMinOn hJne hcont
  have hmin' := isMinOn_iff.1 hmin
  have hm : 0 < supportFn K s₀ - ⟪z, u s₀⟫ := by
    have h1 : ⟪z, u s₀⟫ ≤ supportFn K s₀ := hK.inner_le hz s₀
    have h2 : ⟪z, u s₀⟫ ≠ supportFn K s₀ := fun h => hne s₀ hs₀ ⟨hz, h⟩
    exact sub_pos.2 (lt_of_le_of_ne h1 h2)
  refine ⟨_, hm, fun q hq hqd => ?_⟩
  by_contra hqK
  obtain ⟨s, hs', hlt⟩ := hK.exists_J_of_not_mem hq hqK
  have h1 : supportFn K s₀ - ⟪z, u s₀⟫ ≤ supportFn K s - ⟪z, u s⟫ := hmin' s hs'
  have h2 : ⟪q, u s⟫ - ⟪z, u s⟫ ≤ ‖q - z‖ := by
    rw [← inner_sub_left]
    calc ⟪q - z, u s⟫ ≤ ‖q - z‖ * ‖u s‖ := real_inner_le_norm _ _
      _ = ‖q - z‖ := by rw [norm_u, mul_one]
  have h3 : ‖q - z‖ < supportFn K s₀ - ⟪z, u s₀⟫ := by rwa [← dist_eq_norm]
  linarith

/-- Every point of a cap lies below a point of the upper boundary `δK`. -/
theorem exists_top {p : ℝ²} (hp : p ∈ K) :
    ∃ r : ℝ, 0 ≤ r ∧ p + r • u (π / 2) ∈ upperBdryθ θ ω K := by
  have hcont : Continuous fun r : ℝ => p + r • u (π / 2) := by fun_prop
  set R : Set ℝ := Ici 0 ∩ (fun r : ℝ => p + r • u (π / 2)) ⁻¹' K with hR
  have hRmem : ∀ r, r ∈ R ↔ 0 ≤ r ∧ p + r • u (π / 2) ∈ K := fun r => Iff.rfl
  have hRc : IsClosed R := isClosed_Ici.inter (hK.isCompact.isClosed.preimage hcont)
  have h0R : (0 : ℝ) ∈ R := (hRmem 0).2 ⟨le_rfl, by simpa using hp⟩
  have hRb : BddAbove R := by
    refine ⟨1 - p 1, fun r hr => ?_⟩
    have hr' := (hRmem r).1 hr
    have h1 := hK.inner_le hr'.2 (π / 2)
    rw [hK.supp_top, inner_add_left, real_inner_smul_left, inner_u_u, inner_u_pi_div_two]
      at h1
    linarith
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = sSup R := ⟨_, rfl⟩
  have hmem : r₀ ∈ R := hr₀ ▸ hRc.csSup_mem ⟨0, h0R⟩ hRb
  have hmem' := (hRmem r₀).1 hmem
  refine ⟨r₀, hmem'.1, ?_⟩
  by_contra hδ
  have hne : ∀ φ ∈ capJ θ ω, p + r₀ • u (π / 2) ∉ edge K φ := fun φ hφ hzt =>
    hδ (edge_subset_upperBdryθ (capJ_subset_Icc hs hφ) hzt)
  obtain ⟨m, hm, hball⟩ := hK.exists_ball_of_not_mem_edges hs hmem'.2 hne
  have hq : p + (r₀ + m / 2) • u (π / 2) ∈ K := by
    apply hball
    · have := hs.add_smul_u_mem_fanθ (hK.subset_fanθ hmem'.2) hs.pi_div_two_mem_Icc
        (ε := m / 2) (by positivity)
      convert this using 1
      rw [add_smul, add_assoc]
    · rw [dist_eq_norm, add_smul, ← add_assoc, add_sub_cancel_left, norm_smul, norm_u, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
  have hle : r₀ + m / 2 ≤ r₀ := by
    rw [hr₀]
    apply le_csSup hRb
    rw [← hr₀]
    exact (hRmem _).2 ⟨by linarith [hmem'.1], hq⟩
  linarith

end IsCapθ

/-! ## Proposition 5.5.4 -/

/-- **Proposition 5.5.4** (connectedness criterion), for a fixed cap. -/
theorem IsCapθ.tfae_nicheθ_subset (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    List.TFAE [nicheθ θ ω K ⊆ K,
      nicheθ θ ω K ⊆ K \ upperBdryθ θ ω K,
      ∀ t ∈ Ioo 0 ω, innerC θ K t ∉ interior (fanθ θ ω) ∨ innerC θ K t ∈ K,
      IsConnected (K \ nicheθ θ ω K)] := by
  have hθ := hs.sin_pos.ne'
  have hc := hs.one_add_cos_pos.ne'
  tfae_have 2 → 1 := fun h2 => h2.trans sdiff_subset
  tfae_have 1 → 2 := by
    intro h1 z hz
    refine ⟨h1 hz, fun hzδ => ?_⟩
    obtain ⟨hzF, hzU⟩ := hz
    obtain ⟨s, hs', hzW⟩ := mem_iUnion₂.1 hzU
    obtain ⟨φ, hφ, hzφ⟩ := mem_iUnion₂.1 hzδ
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_wedgeS θ K s) z hzW
    have hq : z + (δ / 2) • u φ ∈ wedgeS θ K s := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    exact add_smul_u_not_mem hK.isCompact hzφ (by positivity)
      (h1 ⟨hs.add_smul_u_mem_fanθ hzF hφ (by positivity), mem_iUnion₂.2 ⟨s, hs', hq⟩⟩)
  tfae_have 3 → 1 := by
    rintro h3 p ⟨hpF, hpU⟩
    obtain ⟨t, ht, hpW⟩ := mem_iUnion₂.1 hpU
    rcases h3 t ht with hx | hx
    · exfalso
      rw [interior_fanθ] at hx
      obtain ⟨d1, d2⟩ := hs.wedgeS_dir K ht hpW
      simp only [inner_sub_left, inner_u_pi_div_two] at d1 d2
      exact hx ⟨by linarith [hpF.1], by linarith [hpF.2]⟩
    · exact hK.wedgeS_subset hs ht hx ⟨hpF, hpW⟩
  tfae_have 1 → 3 := by
    intro h1 t ht
    rw [interior_fanθ, or_iff_not_imp_left, not_not]
    rintro ⟨hx1, hxω⟩
    by_contra hxK
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isCompact.isClosed.isOpen_compl _ hxK
    have hm : 0 < min (min (innerC θ K t 1) ⟪innerC θ K t, u (al θ ω)⟫) δ :=
      lt_min (lt_min hx1 hxω) hδ
    obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < innerC θ K t 1 ∧
        ε < ⟪innerC θ K t, u (al θ ω)⟫ ∧ ε < δ := by
      refine ⟨_, half_pos hm, ?_, ?_, ?_⟩
      · linarith [min_le_left (min (innerC θ K t 1) ⟪innerC θ K t, u (al θ ω)⟫) δ,
          min_le_left (innerC θ K t 1) ⟪innerC θ K t, u (al θ ω)⟫]
      · linarith [min_le_left (min (innerC θ K t 1) ⟪innerC θ K t, u (al θ ω)⟫) δ,
          min_le_right (innerC θ K t 1) ⟪innerC θ K t, u (al θ ω)⟫]
      · linarith [min_le_right (min (innerC θ K t 1) ⟪innerC θ K t, u (al θ ω)⟫) δ]
    have hpK : innerC θ K t - ε • u (π / 2) ∉ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_u,
        mul_one, Real.norm_eq_abs, abs_of_pos hε]
      exact hε3
    apply hpK
    apply h1
    refine ⟨mem_fanθ_iff.2 ⟨?_, ?_⟩, mem_iUnion₂.2 ⟨t, ht, hs.innerC_sub_mem_wedgeS K ht hε⟩⟩
    · simp only [PiLp.sub_apply, PiLp.smul_apply, u_coord_one, sin_pi_div_two, smul_eq_mul]
      linarith
    · rw [inner_sub_left, real_inner_smul_left, inner_e2_u]
      have : sin (al θ ω) ≤ 1 := sin_le_one _
      nlinarith
  tfae_have 2 → 4 := by
    intro h2
    have hδS : upperBdryθ θ ω K ⊆ K \ nicheθ θ ω K := fun z hz =>
      ⟨upperBdryθ_subset θ ω K hz, fun hzN => (h2 hzN).2 hz⟩
    have hδp : IsPreconnected (upperBdryθ θ ω K) :=
      isPreconnected_biUnion_edge hK.isCompact hK.convex hK.nonempty _ _
    obtain ⟨x₀, hx₀⟩ : (upperBdryθ θ ω K).Nonempty := by
      obtain ⟨z, hz⟩ := edge_nonempty hK.isCompact hK.nonempty (π / 2)
      exact ⟨z, edge_subset_upperBdryθ hs.pi_div_two_mem_Icc hz⟩
    refine ⟨⟨x₀, hδS hx₀⟩, isPreconnected_of_forall x₀ fun y hy => ?_⟩
    obtain ⟨r, hr, hzδ⟩ := hK.exists_top hs hy.1
    refine ⟨segment ℝ y (y + r • u (π / 2)) ∪ upperBdryθ θ ω K, union_subset ?_ hδS,
      Or.inr hx₀, Or.inl (left_mem_segment _ _ _),
      (convex_segment _ _).isPreconnected.union (y + r • u (π / 2)) (right_mem_segment _ _ _)
        hzδ hδp⟩
    intro q hq
    have hqK : q ∈ K := hK.convex.segment_subset hy.1 (upperBdryθ_subset θ ω K hzδ) hq
    refine ⟨hqK, fun hqN => hy.2 ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
    obtain rfl : a = 1 - b := by linarith
    have e : (1 - b) • y + b • (y + r • u (π / 2)) = y + (b * r) • u (π / 2) := by module
    rw [e] at hqN
    exact hs.mem_nicheθ_of_add_smul (hK.subset_fanθ hy.1) (mul_nonneg hb hr) hqN
  tfae_have 4 → 3 := by
    intro h4 t ht
    rw [interior_fanθ, or_iff_not_imp_left, not_not]
    rintro ⟨hx1, hxω⟩
    by_contra hxK
    have ht' : t ∈ Icc 0 ω := Ioo_subset_Icc_self ht
    -- no point of `K \ N(K)` on the vertical line through `q_K(t)`
    have hline : ∀ p ∈ K \ nicheθ θ ω K, p 0 ≠ innerC θ K t 0 := by
      rintro p ⟨hpK, hpN⟩ hp0
      have hpe : p = innerC θ K t + (p 1 - innerC θ K t 1) • u (π / 2) := by
        ext i
        fin_cases i
        · simp [u_coord_zero, hp0]
        · simp [u_coord_one]
      rcases le_or_gt (innerC θ K t 1) (p 1) with hle | hlt
      · apply hxK
        have e : p - (p 1 - innerC θ K t 1) • u (π / 2) = innerC θ K t :=
          sub_eq_iff_eq_add.2 hpe
        have hF : p - (p 1 - innerC θ K t 1) • u (π / 2) ∈ fanθ θ ω := by
          rw [e]; exact ⟨hx1.le, hxω.le⟩
        have := hK.sub_smul_mem hs hpK (sub_nonneg.2 hle) hF
        rwa [e] at this
      · apply hpN
        refine ⟨hK.subset_fanθ hpK, mem_iUnion₂.2 ⟨t, ht, ?_⟩⟩
        have hW := hs.innerC_sub_mem_wedgeS K ht (l := innerC θ K t 1 - p 1) (by linarith)
        have e : innerC θ K t - (innerC θ K t 1 - p 1) • u (π / 2) =
            innerC θ K t + (p 1 - innerC θ K t 1) • u (π / 2) := by module
        rw [e, ← hpe] at hW
        exact hW
    -- the corners are on opposite sides of that line
    have hR0 : innerC θ K t 0 < cornerR θ K 0 :=
      hK.lt_cornerR hs ht' (by linarith [ht.2, hs.ω_le]) hx1 (inner_innerC_u_al hθ hc K t).le
    have hL0 : cornerL θ ω K 0 < innerC θ K t 0 :=
      hK.cornerL_lt hs ht' ht.1 hxω (inner_innerC_u_be hθ hc K t).le
    obtain ⟨-, hpre⟩ := h4
    obtain ⟨z, -, hz1, hz2⟩ := hpre {p | p 0 < innerC θ K t 0} {p | innerC θ K t 0 < p 0}
      (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt continuous_const (by fun_prop))
      (fun p hp => lt_or_gt_of_ne (hline p hp))
      ⟨cornerL θ ω K, ⟨hK.cornerL_mem hs, hK.cornerL_not_mem_nicheθ hs⟩, hL0⟩
      ⟨cornerR θ K, ⟨hK.cornerR_mem hs, hK.cornerR_not_mem_nicheθ hs⟩, hR0⟩
    have h1' : z 0 < innerC θ K t 0 := hz1
    have h2' : innerC θ K t 0 < z 0 := hz2
    exact lt_asymm h1' h2'
  tfae_finish

/-- **Proposition 5.5.4** (connectedness criterion). -/
theorem prop554 : Prop554 := fun _ _ _ hs hK => hK.tfae_nicheθ_subset hs

/-! ## Theorem 5.5.5 -/

namespace IsCapθ

variable (hs : Setup θ ω) (hK : IsCapθ θ ω K)
include hs hK

theorem nicheθ_subset_iff_isConnected :
    nicheθ θ ω K ⊆ K ↔ IsConnected (K \ nicheθ θ ω K) :=
  (hK.tfae_nicheθ_subset hs).out 0 3

/-- If `N(K) ⊆ K`, then `δK ⊆ K \ N(K)`. -/
theorem upperBdryθ_subset_sdiff (hN : nicheθ θ ω K ⊆ K) :
    upperBdryθ θ ω K ⊆ K \ nicheθ θ ω K := by
  have h2 := ((hK.tfae_nicheθ_subset hs).out 0 1).1 hN
  exact fun z hz => ⟨upperBdryθ_subset θ ω K hz, fun hzN => (h2 hzN).2 hz⟩

/-- If `N(K) ⊆ K`, then `K \ N(K)` has the same upper supports as `K`. -/
theorem supportFn_sdiff (hN : nicheθ θ ω K ⊆ K) {φ : ℝ} (hφ : φ ∈ Icc (al θ 0) (be ω)) :
    supportFn (K \ nicheθ θ ω K) φ = supportFn K φ := by
  have hδ := hK.upperBdryθ_subset_sdiff hs hN
  obtain ⟨z, hz⟩ := edge_nonempty hK.isCompact hK.nonempty φ
  have hzT := hδ (edge_subset_upperBdryθ hφ hz)
  apply le_antisymm (supportFn_mono hK.isCompact ⟨z, hzT⟩ sdiff_subset φ)
  rw [← hz.2]
  exact le_supportFn (hK.isCompact_sdiff_nicheθ) hzT φ

end IsCapθ

/-- **Theorem 5.5.5(a).** -/
theorem thm555a : Thm555a := by
  intro θ ω K hs hK hN
  have hθ := hs.sin_pos.ne'
  have hsupp := fun φ (hφ : φ ∈ Icc (al θ 0) (be ω)) => hK.supportFn_sdiff hs hN hφ
  have hTc := hK.isCompact_sdiff_nicheθ
  have hTsub : K \ nicheθ θ ω K ⊆ Pθ θ ω := sdiff_subset.trans hK.subset_Pθ
  have hstd : IsStdSofa θ ω (K \ nicheθ θ ω K) := by
    refine ⟨hTc, (hK.nicheθ_subset_iff_isConnected hs).1 hN, hTsub, ?_, ?_, ?_⟩
    · rw [hsupp _ hs.pi_div_two_mem_Icc, hK.supp_top]
    · rw [hsupp _ (hs.al_mem_Icc ⟨hs.ω_pos.le, le_rfl⟩), hK.supp_end]
    · intro t ht
      rw [exists_subset_hallAt_iff hθ hTc,
        wedgeS_congr (hsupp _ (hs.al_mem_Icc ht)) (hsupp _ (hs.be_mem_Icc ht))]
      refine Set.disjoint_left.2 fun p hpT hpW => ?_
      have hpP := hTsub hpT
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · subst h0
        have := hpW.2
        simp only [hpLt, mem_ofPred_eq, be, zero_add, inner_u_pi_div_two, hK.supp_top,
          sub_self] at this
        linarith [hpP.1.1]
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · subst h1
        have := hpW.1
        simp only [hpLt, mem_ofPred_eq, hK.supp_end, sub_self] at this
        linarith [hpP.2.1]
      exact hpT.2 ⟨Pθ_subset_fanθ θ ω hpP, mem_iUnion₂.2 ⟨t, ⟨h0, h1⟩, hpW⟩⟩
  have hcap : capOf θ ω (K \ nicheθ θ ω K) = K := by
    rw [capOf_congr fun φ hφ => hsupp φ (capJ_subset_Icc hs hφ), capOf_eq]
    exact (((isCapθ_iff hs).1 hK).2.2.2.2.2.2).symm
  refine ⟨hstd, hcap, ?_, hK.volume_sdiff_nicheθ hN⟩
  rw [hstd.monoHull_eq hs, hcap]

/-- **Theorem 5.5.5(b).** -/
theorem thm555b : Thm555b := by
  intro θ ω S hs h
  have hK := h.isCapθ_capOf hs
  have hconn : IsConnected (capOf θ ω S \ nicheθ θ ω (capOf θ ω S)) := by
    rw [← h.monoHull_eq hs]; exact h.isConnected_monoHull hs
  have hN := (hK.nicheθ_subset_iff_isConnected hs).2 hconn
  have hSsub : S ⊆ capOf θ ω S \ nicheθ θ ω (capOf θ ω S) := by
    rw [← h.monoHull_eq hs]; exact h.subset_monoHull
  refine ⟨hN, hSsub, ?_⟩
  rw [← hK.volume_sdiff_nicheθ hN]
  exact ENNReal.toReal_mono hK.isCompact_sdiff_nicheθ.measure_lt_top.ne (measure_mono hSsub)

end AngledSofa.Acute
