import SofaProof.Obtuse.PatternI.C2076Thm2075

/-!
# Proposition 20.6.7 (no interior atoms): the reduction

`prop2067_of` proves Proposition 20.6.7 from Theorem 20.2.3, Proposition 20.5.2, Lemma 20.6.6,
Theorem 20.6.3, Theorem 20.4.2(a) and (15.27). It follows the printed proof:

* "A face meeting an open wedge would give exactly the excluded separation by Lemma 20.6.6. Thus
  `Γ°_K` avoids the open niche."
* "Except for the two floor vertices its contact with the closed niche is marginal, so it has
  length zero by Theorem 20.6.3." We show `Γ°_K ∩ cl N ⊆ Z ∪ {V_L, V_R}` (`gammaO_inter_subset`),
  where `Z = Γ* ∩ (cl N ∖ N)` is the marginal contact of Theorem 20.6.3. A face with normal
  interior to `J` lies in `∂K`, and on the floor it can meet `K` only at `V_L` or `V_R`.
* "Now Theorem 20.4.2(a) gives all the assertions." The faces are singletons because `σ_K` is
  absolutely continuous on the open arcs and `σ_K({ψ}) = |e_K(ψ)|` (`sigmaK_singleton`).

## Main statements

* `P2067.edge_disjoint`: the faces with normal interior to the arcs avoid `N(K)`.
* `P2067.gammaO_inter_subset`, `P2067.hausdorff_gammaO_inter`: `H¹(Γ°_K ∩ cl N(K)) = 0`.
* `P2067.edgeLength_eq_zero_of_ac`: no atoms where `σ_K ≪ dt`.
* `prop2067_of`: **Proposition 20.6.7**.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

namespace P2067

variable {θ : ℝ} {K : Set ℝ²}

/-- A point on a supporting line is not interior. -/
theorem not_mem_interior_of_edge (hK : IsCompact K) {p : ℝ²} {ψ : ℝ} (hp : p ∈ edge K ψ) :
    p ∉ interior K := by
  intro hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hq : p + (ε / 2) • u ψ ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith)
  have := le_supportFn hK hq ψ
  rw [inner_add_left, real_inner_smul_left, inner_u_u, hp.2] at this
  linarith

theorem edge_subset_frontier (hK : IsCompact K) {p : ℝ²} {ψ : ℝ} (hp : p ∈ edge K ψ) :
    p ∈ frontier K := by
  rw [frontier, hK.isClosed.closure_eq]
  exact ⟨hp.1, not_mem_interior_of_edge hK hp⟩

/-- On the floor, a face with normal in the open arc `(π/2 − θ, π/2 + θ)` meets `K` only at the
floor vertices. -/
theorem floor_eq_vertex (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
    {p : ℝ²} {ψ : ℝ} (hψ0 : π / 2 - θ < ψ) (hψ1 : ψ < π / 2 + θ) (hp : p ∈ edge K ψ)
    (hp1 : p 1 = 0) : p = VL K ∨ p = VR K := by
  have hpK := hp.1
  have hpt : (!₂[p 0, 0] : ℝ²) = p := by ext i; fin_cases i <;> simp [hp1]
  have hpK' : (!₂[p 0, 0] : ℝ²) ∈ K := by rw [hpt]; exact hpK
  have hL := P2052.sliceL_le hK.isCompact hpK'
  have hR := P2052.le_sliceR hK.isCompact hpK'
  have hVL := P2052.VL_mem hK hg
  have hVR := P2052.VR_mem hK hg
  rcases hL.lt_or_eq with hL' | hL'
  · rcases hR.lt_or_eq with hR' | hR'
    · exfalso
      -- `p` lies strictly between the floor vertices.
      have h1' := le_supportFn hK.isCompact hVL ψ
      have h2' := le_supportFn hK.isCompact hVR ψ
      have hpe : ⟪p, u ψ⟫ = supportFn K ψ := hp.2
      simp only [inner_u_decomp] at h1' h2' hpe
      simp only [VL, VR, vec_coord_zero, vec_coord_one, zero_mul, add_zero, hp1] at h1' h2' hpe
      change sliceL K 0 * cos ψ ≤ _ at h1'
      change sliceR K 0 * cos ψ ≤ _ at h2'
      rcases lt_trichotomy ψ (π / 2) with h | h | h
      · have hc : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
        nlinarith [mul_lt_mul_of_pos_right hR' hc]
      · have := hK.supp_top
        rw [← h] at this
        have hpe' : ⟪p, u ψ⟫ = supportFn K ψ := hp.2
        rw [h, inner_u_pi_div_two, hK.supp_top, hp1] at hpe'
        norm_num at hpe'
      · have hc : cos ψ < 0 :=
          cos_neg_of_pi_div_two_lt_of_lt h (by linarith)
        nlinarith [mul_lt_mul_of_neg_right hL' hc]
    · right; rw [← hpt]; ext i; fin_cases i
      · simp [VR, floorR, hR']
      · simp [VR]
  · left; rw [← hpt]; ext i; fin_cases i
    · simp [VL, floorL, hL']
    · simp [VL]

theorem mem_arcs {θ ψ : ℝ} (hψ : ψ ∈ al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ) :
    π / 2 - θ < ψ ∧ ψ < π / 2 + θ := by
  rcases hψ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · simp only [al]; constructor <;> linarith [ht.1, ht.2]
  · simp only [be]; constructor <;> linarith [ht.1, ht.2]

/-- `Γ°_K ∩ cl N ⊆ Z ∪ {V_L, V_R}` once `Γ°_K` avoids `N`. -/
theorem gammaO_inter_subset (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
    (hdis : ∀ ψ ∈ al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ, Disjoint (edge K ψ) (nicheI θ K)) :
    GammaO θ K ∩ closure (nicheI θ K) ⊆ Zset θ K ∪ {VL K, VR K} := by
  rintro p ⟨hp, hcl⟩
  simp only [GammaO, normPre, mem_iUnion₂] at hp
  obtain ⟨ψ, hψ, hpe⟩ := hp
  have hpN : p ∉ nicheI θ K := fun h => (hdis ψ hψ).le_bot ⟨hpe, h⟩
  have hS := hK.subset hpe.1
  rcases hS.1.lt_or_eq with h | h
  · exact Or.inl ⟨⟨edge_subset_frontier hK.isCompact hpe, h⟩, hcl, hpN⟩
  · obtain ⟨ha, hb⟩ := mem_arcs hψ
    rcases floor_eq_vertex h0 h1 hK hg ha hb hpe h.symm with e | e
    · exact Or.inr (by rw [e]; exact mem_insert _ _)
    · exact Or.inr (by rw [e]; exact mem_insert_of_mem _ rfl)

theorem hausdorff_gammaO_inter (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K)
    (hg : IsGrounded K)
    (hdis : ∀ ψ ∈ al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ, Disjoint (edge K ψ) (nicheI θ K))
    (hZ : Measure.hausdorffMeasure 1 (Zset θ K) = 0) :
    Measure.hausdorffMeasure 1 (GammaO θ K ∩ closure (nicheI θ K)) = 0 := by
  haveI := Measure.nullSingletonClass_hausdorff ℝ² (d := 1) one_pos
  refine le_antisymm ?_ zero_le
  calc Measure.hausdorffMeasure 1 (GammaO θ K ∩ closure (nicheI θ K))
      ≤ Measure.hausdorffMeasure 1 (Zset θ K ∪ {VL K, VR K}) :=
        measure_mono (gammaO_inter_subset h0 h1 hK hg hdis)
    _ ≤ Measure.hausdorffMeasure 1 (Zset θ K) + Measure.hausdorffMeasure 1 {VL K, VR K} :=
        measure_union_le _ _
    _ = 0 := by
        rw [hZ, ((Set.toFinite {VL K, VR K}).measure_zero _), add_zero]

/-- Where `σ_K` is absolutely continuous it has no atoms, so the faces are singletons. -/
theorem edgeLength_eq_zero_of_ac {A : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (hac : (sigmaK K).restrict A ≪ volume) {ψ : ℝ} (hψ : ψ ∈ A) : edgeLength K ψ = 0 := by
  have h0 : (sigmaK K).restrict A {ψ} = 0 := hac (measure_singleton ψ)
  rw [Measure.restrict_apply (measurableSet_singleton ψ),
    singleton_inter_of_mem hψ, sigmaK_singleton hK hne, ENNReal.ofReal_eq_zero] at h0
  exact le_antisymm h0 (sub_nonneg.2 (edgeMin_le_edgeMax hK hne ψ))

end P2067

open P2067 in
/-- **Proposition 20.6.7** (no interior atoms), from Theorem 20.2.3, Proposition 20.5.2,
Lemma 20.6.6, Theorem 20.6.3, Theorem 20.4.2(a) and (15.27). -/
theorem prop2067_of (hb : Bounds1527) (h2023 : Thm2023) (h2052 : Prop2052) (h2066 : Lem2066)
    (h2063 : Thm2063) (h2042a : Thm2042a) : Prop2067 := by
  intro θ h0 h1 K S hU hseq
  have hπ := T2075.lt_pi hb h1
  obtain ⟨hcap, hg, harea, hexp⟩ := h2023 θ h0 h1 K hseq
  have hw := ((h2052 θ h0 h1).2.2 K hcap hg harea).1
  have hdis : ∀ t ∈ Ioo 0 θ, Disjoint (edge K (al θ t)) (nicheI θ K) ∧
      Disjoint (edge K (be t)) (nicheI θ K) := by
    intro t ht
    have key := fun w hw' => h2066 θ h0 h1 K S (UnsepMax.genSet hU) hg hw t ht w hw'
    constructor
    · rw [Set.disjoint_left]
      intro z hz hzN
      simp only [nicheI, mem_iUnion₂] at hzN
      obtain ⟨w, hw', hzw⟩ := hzN
      exact hU.nsep ((key w hw').1 ⟨z, hz, hzw⟩)
    · rw [Set.disjoint_left]
      intro z hz hzN
      simp only [nicheI, mem_iUnion₂] at hzN
      obtain ⟨w, hw', hzw⟩ := hzN
      exact hU.nsep_refl ((key w hw').2 ⟨z, hz, hzw⟩)
  have hdis' : ∀ ψ ∈ al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ, Disjoint (edge K ψ) (nicheI θ K) := by
    rintro ψ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (hdis t ht).1
    · exact (hdis t ht).2
  have hZ := (h2063 θ h0 h1 K hcap hg harea hw).1
  have hnull := hausdorff_gammaO_inter h0 hπ hcap hg hdis' hZ
  have hsec := h2042a θ h0 h1 K hcap hg hexp hnull
  refine ⟨hdis, fun t ht => ⟨?_, ?_⟩, hnull⟩
  · exact edgeLength_eq_zero_of_ac hcap.isCompact hcap.nonempty hsec.ac
      (Or.inl ⟨t, ht, rfl⟩)
  · exact edgeLength_eq_zero_of_ac hcap.isCompact hcap.nonempty hsec.ac
      (Or.inr ⟨t, ht, rfl⟩)

end AngledSofa.Obtuse.PatternI.C2076
