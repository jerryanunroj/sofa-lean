import SofaProof.Obtuse.PatternII.AreaXiPath

/-!
# Pattern II: Theorem 17.4.2 for general `ξ ≥ 0`

## Main results

* `area_bound`: `A_ξ(K) ≤ ∫ x_K + ∫_{−1}^{γ+1} P₁ P₂′` for the completed corner path `P` of
  `AreaXiPath`. The proof is that of Lemma 17.4.1 (pairing crossings across the strip) applied to
  `P`: inside the strip only `Q` itself crosses, condition (i) comes from `(C_ξ)` and
  Lemma 17.3.2(a), (ii) from Lemma 17.3.4(d); above and below the strip (iii) comes from
  Lemma 17.3.4(c) for two visits of `Q` and from Lemma 17.3.5 (`band_top`, `band_bot`) for a
  visit of `Q` and one of a wall segment.
* `integral_qXi_eq`: `∫₀^γ Q₁ Q₂′ + ξ (Q₁(0) + Q₁(γ)) + ξ² cot γ = ∫₀^γ q₁ q₂′ − ξ ∫ w × q′ + ξ² N₀`
  (the boundary term of the integration by parts cancels, as `w(0) = (τ, −1)` and
  `w(γ) = (τ, 1)`).
* `thm1742Xi`: **Theorem 17.4.2** for `ξ ≥ 0` (`LossRescale.Thm1742Xi`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace CrossingsXi

open Crossings Concavity

variable {θ : ℝ}

theorem measurableSet_sdiff_nicheXi {K : Set ℝ²} (hK : IsCapII θ K) (ξ : ℝ) :
    MeasurableSet (K \ nicheXi K θ ξ) := by
  have hH : IsClosed Hc := by
    have : Hc = {z : ℝ² | -(1 / 2) ≤ z 1} ∩ {z : ℝ² | z 1 ≤ 1 / 2} := rfl
    rw [this]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  exact hK.isClosed.measurableSet.diff (hH.measurableSet.inter
    (isOpen_biUnion fun t _ => isOpen_WII θ t _).measurableSet)

section Main

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
  {ξ : ℝ} (hξ : 0 ≤ ξ)
include h0 h1 hK hFH hξ

/-! ## The wall segments -/

theorem seg1_height {c : ℝ} (hc : c ∈ Icc (-1) 0) : 1 / 2 ≤ pathP K θ ξ c := by
  rw [pathP_of_nonpos (by linarith) hc.2, qXi_one_zero h0 h1 hK hFH]
  nlinarith [hc.1]

theorem seg2_height {c : ℝ} (hc : c ∈ Icc (π - θ) (π - θ + 1)) : pathP K θ ξ c ≤ -(1 / 2) := by
  rw [pathP_of_ge (by linarith) hc.1, qXi_one_gamma h0 h1 hK hFH]
  nlinarith [hc.2]

theorem seg1_x {c : ℝ} (hc : c ≤ 0) :
    pathX K θ ξ c = qXi K θ ξ 0 0 + (1 / 2 + ξ - pathP K θ ξ c) * (-cos θ / sin θ) := by
  rw [pathX_of_nonpos (by linarith) hc, pathP_of_nonpos (by linarith) hc,
    qXi_one_zero h0 h1 hK hFH, cotG]
  ring

theorem seg2_x {c : ℝ} (hc : π - θ ≤ c) :
    pathX K θ ξ c = qXi K θ ξ (π - θ) 0 + (pathP K θ ξ c + 1 / 2 + ξ) * (-cos θ / sin θ) := by
  rw [pathX_of_ge (by linarith) hc, pathP_of_ge (by linarith) hc, qXi_one_gamma h0 h1 hK hFH,
    cotG]
  ring

/-! ## Condition (iii) above and below the strip -/

/-- Above the strip the abscissae of the crossings of the completed path do not increase. -/
theorem above_pair {h : ℝ} (hh : 1 / 2 < h) {c c' : ℝ}
    (hc : c ∈ crossings (pathP K θ ξ) (-1) (π - θ + 1) h)
    (hc' : c' ∈ crossings (pathP K θ ξ) (-1) (π - θ + 1) h) (hcc' : c < c') :
    pathX K θ ξ c' ≤ pathX K θ ξ c := by
  obtain ⟨hcI, hpc⟩ := hc
  obtain ⟨hcI', hpc'⟩ := hc'
  by_cases hc'g : π - θ < c'
  · exfalso
    have := seg2_height h0 h1 hK hFH hξ ⟨hc'g.le, hcI'.2⟩
    linarith
  push Not at hc'g
  by_cases hc'0 : c' < 0
  · rw [seg1_x h0 h1 hK hFH hξ hc'0.le, seg1_x h0 h1 hK hFH hξ (by linarith), hpc, hpc']
  push Not at hc'0
  have hc'I : c' ∈ Icc 0 (π - θ) := ⟨hc'0, hc'g⟩
  have hq' : qXi K θ ξ c' 1 = h := by rw [← pathP_of_mem hc'I]; exact hpc'
  rw [pathX_of_mem hc'I]
  by_cases hc0 : c < 0
  · rw [seg1_x h0 h1 hK hFH hξ hc0.le, hpc, ← hq']
    exact band_top h0 h1 hK hFH hξ hc'I (by rw [hq']; linarith)
  push Not at hc0
  have hcI2 : c ∈ Icc 0 (π - θ) := ⟨hc0, by linarith⟩
  have hq : qXi K θ ξ c 1 = h := by rw [← pathP_of_mem hcI2]; exact hpc
  rw [pathX_of_mem hcI2]
  exact lem1734c_top h0 h1 hK hFH hξ hcI2 hc'I hcc' (hq.trans hq'.symm) (by rw [hq']; linarith)

/-- Below the strip the abscissae of the crossings of the completed path do not decrease. -/
theorem below_pair {h : ℝ} (hh : h < -(1 / 2)) {c c' : ℝ}
    (hc : c ∈ crossings (pathP K θ ξ) (-1) (π - θ + 1) h)
    (hc' : c' ∈ crossings (pathP K θ ξ) (-1) (π - θ + 1) h) (hcc' : c < c') :
    pathX K θ ξ c ≤ pathX K θ ξ c' := by
  obtain ⟨hcI, hpc⟩ := hc
  obtain ⟨hcI', hpc'⟩ := hc'
  by_cases hc0 : c ≤ 0
  · exfalso
    have := seg1_height h0 h1 hK hFH hξ ⟨hcI.1, hc0⟩
    linarith
  push Not at hc0
  by_cases hcg : π - θ < c
  · rw [seg2_x h0 h1 hK hFH hξ hcg.le, seg2_x h0 h1 hK hFH hξ (by linarith), hpc, hpc']
  push Not at hcg
  have hcI2 : c ∈ Icc 0 (π - θ) := ⟨hc0.le, hcg⟩
  have hq : qXi K θ ξ c 1 = h := by rw [← pathP_of_mem hcI2]; exact hpc
  rw [pathX_of_mem hcI2]
  by_cases hc'g : π - θ < c'
  · rw [seg2_x h0 h1 hK hFH hξ hc'g.le, hpc', ← hq]
    exact band_bot h0 h1 hK hFH hξ hcI2 (by rw [hq]; linarith)
  push Not at hc'g
  have hc'I : c' ∈ Icc 0 (π - θ) := ⟨by linarith, hc'g⟩
  have hq' : qXi K θ ξ c' 1 = h := by rw [← pathP_of_mem hc'I]; exact hpc'
  rw [pathX_of_mem hc'I]
  exact lem1734c_bot h0 h1 hK hFH hξ hcI2 hc'I hcc' (hq.trans hq'.symm) (by rw [hq]; linarith)

/-- Inside the strip every crossing of the completed path is a visit of `Q` at a time in
`(0, γ)`. -/
theorem mem_Ioo_of_strip {h : ℝ} (hh : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) {c : ℝ}
    (hc : c ∈ crossings (pathP K θ ξ) (-1) (π - θ + 1) h) : c ∈ Ioo 0 (π - θ) := by
  obtain ⟨hcI, hpc⟩ := hc
  by_cases hc0 : c ≤ 0
  · exfalso
    have := seg1_height h0 h1 hK hFH hξ ⟨hcI.1, hc0⟩
    linarith [hh.2]
  by_cases hcg : π - θ ≤ c
  · exfalso
    have := seg2_height h0 h1 hK hFH hξ ⟨hcg, hcI.2⟩
    linarith [hh.1]
  push Not at hc0 hcg
  exact ⟨hc0, hcg⟩

/-! ## The area bound -/

/-- The area bound of Theorem 17.4.2 along the completed path:
`A_ξ(K) ≤ ∫ x_K + ∫_{−1}^{γ+1} P₁ P₂′`. -/
theorem area_bound (hC : CondCXi K θ ξ) :
    areaXi K θ ξ ≤ ENNReal.ofReal ((∫ h in (-(1 / 2))..(1 / 2), xK K h) +
      ∫ t in (-1 : ℝ)..(π - θ + 1), pathX K θ ξ t * deriv (pathP K θ ξ) t) := by
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hγ : 0 ≤ π - θ := by linarith
  have hab : (-1 : ℝ) ≤ π - θ + 1 := by linarith
  set p : ℝ → ℝ := pathP K θ ξ with hp
  set x : ℝ → ℝ := pathX K θ ξ with hx
  obtain ⟨LP, hLP⟩ := lip_pathP hγ (lipI_qXi h0 h1 hK hFH ξ 1)
  obtain ⟨LX, hLX⟩ := lip_pathX hγ (lipI_qXi h0 h1 hK hFH ξ 0)
  set Z := {t | t ∈ Ioo (-1) (π - θ + 1) ∧ ¬DifferentiableAt ℝ x t}
  have hZ : volume Z = 0 := by
    have := hLX.ae_differentiableAt (μ := volume)
    rw [ae_iff] at this
    exact measure_mono_null (fun t ht => ht.2) this
  have hxint : IntegrableOn x (Icc (-1) (π - θ + 1)) :=
    hLX.continuous.continuousOn.integrableOn_Icc
  obtain ⟨hreg, hint, heq⟩ := Banach.indicatrix hLP.lipschitzOnWith hab hxint hZ
  set σ : ℝ → ℝ := fun h => -∑ᶠ t ∈ crossings p (-1) (π - θ + 1) h,
    x t * (SignType.sign (deriv p t) : ℝ) with hσ
  have hpa : p (-1) = 1 / 2 := by
    simp only [hp]
    rw [pathP_of_nonpos hγ (by norm_num), qXi_one_zero h0 h1 hK hFH]; ring
  have hpb : p (π - θ + 1) = -(1 / 2) := by
    simp only [hp]
    rw [pathP_of_ge hγ (by linarith), qXi_one_gamma h0 h1 hK hFH]; ring
  have hpc : ContinuousOn p (Icc (-1) (π - θ + 1)) := hLP.continuous.continuousOn
  set S := K \ nicheXi K θ ξ
  set f : ℝ → ℝ := fun h => xK K h - σ h with hf
  -- the section bound inside the strip, and `σ ≤ 0` outside it
  have hin : ∀ᵐ h, h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      volume {z : ℝ | !₂[z, h] ∈ S} ≤ ENNReal.ofReal (f h) ∧ 0 ≤ f h := by
    filter_upwards [hreg] with h hh
    obtain ⟨⟨hfin, hreg'⟩, hZ'⟩ := hh
    intro hstrip
    have hR : Pairing.Regular p (-1) (π - θ + 1) h := ⟨hpc, hreg'⟩
    have hmid := fun c hc => mem_Ioo_of_strip h0 h1 hK hFH hξ hstrip (c := c) hc
    have hval : ∀ c ∈ crossings p (-1) (π - θ + 1) h,
        x c = qXi K θ ξ c 0 ∧ qXi K θ ξ c 1 = h := by
      intro c hc
      have hcI := Ioo_subset_Icc_self (hmid c hc)
      refine ⟨pathX_of_mem hcI, ?_⟩
      rw [← pathP_of_mem hcI]; exact hc.2
    -- condition (ii)
    have hii : ∀ u ∈ crossings p (-1) (π - θ + 1) h, 0 < deriv p u →
        (∀ c ∈ crossings p (-1) (π - θ + 1) h, c < u → x c ≤ x u) ∨
          (∀ c ∈ crossings p (-1) (π - θ + 1) h, u < c → x c ≤ x u) := by
      intro u hu hpos
      have huI := hmid u hu
      obtain ⟨hu0, hud, -⟩ := hreg' u hu
      have hdx : DifferentiableAt ℝ x u := by
        by_contra hnd; exact hZ' u hu ⟨hu0, hnd⟩
      have hd1 : HasDerivAt (fun t => qXi K θ ξ t 1) (deriv p u) u :=
        hud.congr_of_eventuallyEq (pathP_eventuallyEq huI).symm
      have hd0 : HasDerivAt (fun t => qXi K θ ξ t 0) (deriv x u) u :=
        hdx.hasDerivAt.congr_of_eventuallyEq (pathX_eventuallyEq huI).symm
      obtain ⟨hxu, hpu⟩ := hval u hu
      rcases up_crossing h0 h1 hK hFH hξ huI hd0 hd1 hpos with
        ⟨A, hA, hAe, hα⟩ | ⟨C, hCK, hCe, hβ⟩
      · refine Or.inl fun c hc hcu => ?_
        obtain ⟨hxc, hpc2⟩ := hval c hc
        rw [hxc, hxu]
        exact lem1734d_A h0 h1 hK hFH hξ (Ioo_subset_Icc_self (hmid c hc))
          (Ioo_subset_Icc_self huI) hcu (hpc2.trans hpu.symm) hA hAe hα
      · refine Or.inr fun c hc huc => ?_
        obtain ⟨hxc, hpc2⟩ := hval c hc
        rw [hxc, hxu]
        exact lem1734d_C h0 h1 hK hFH hξ (Ioo_subset_Icc_self huI)
          (Ioo_subset_Icc_self (hmid c hc)) huc (hpu.trans hpc2.symm) hCK hCe hβ
    obtain ⟨c, hc, hσc⟩ := Pairing.pairing_strip hR hfin hab (by rw [hpa]; exact hstrip.2)
      (by rw [hpb]; exact hstrip.1) x hii
    have hσc' : σ h ≤ x c := hσc
    have hcI := hmid c hc
    obtain ⟨hxc, hpc'⟩ := hval c hc
    have hqK : qXi K θ ξ c ∈ K := hC c (Ioo_subset_Icc_self hcI) (by
      rw [hpc', abs_lt]; exact ⟨hstrip.1, hstrip.2⟩)
    have hxcK : x c ≤ xK K h := by
      have := le_xK hK hqK; rw [hpc'] at this; rwa [hxc]
    have hsub : {z : ℝ | !₂[z, h] ∈ S} ⊆ Icc (x c) (xK K h) := by
      intro z hz
      obtain ⟨hzK, hzN⟩ := hz
      refine ⟨?_, by simpa using le_xK hK hzK⟩
      by_contra hlt
      rw [not_le, hxc] at hlt
      exact hzN (mem_nicheXi_of_lt h0 h1 hcI (hK.subset hzK) (by simpa using hpc'.symm)
        (by simpa using hlt))
    refine ⟨(measure_mono hsub).trans ?_, by simp only [hf]; linarith⟩
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by simp only [hf]; linarith)
  have hout : ∀ᵐ h, h ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → σ h ≤ 0 := by
    filter_upwards [hreg] with h hh
    obtain ⟨⟨hfin, hreg'⟩, -⟩ := hh
    intro hnot
    have hR : Pairing.Regular p (-1) (π - θ + 1) h := ⟨hpc, hreg'⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlo | hhi
    · exact Pairing.pairing_below hR hfin (by rw [hpa]; linarith) (by rw [hpb]; exact hlo) x
        fun c hc c' hc' hcc' => below_pair h0 h1 hK hFH hξ hlo hc hc' hcc'
    · exact Pairing.pairing_above hR hfin (by rw [hpa]; exact hhi) (by rw [hpb]; linarith) x
        fun c hc c' hc' hcc' => above_pair h0 h1 hK hFH hξ hhi hc hc' hcc'
  -- sections outside the open strip are empty or of null height
  have hedge : ∀ᵐ h : ℝ, h ≠ 1 / 2 ∧ h ≠ -(1 / 2) := by
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ), Measure.ae_ne volume (-(1 / 2) : ℝ)]
      with h h1' h2' using ⟨h1', h2'⟩
  have hsec : ∀ᵐ h, volume {z : ℝ | !₂[z, h] ∈ S} ≤
      (Ioo (-(1 / 2) : ℝ) (1 / 2)).indicator (fun h => ENNReal.ofReal (f h)) h := by
    filter_upwards [hin, hedge] with h hh he
    by_cases hstrip : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
    · rw [indicator_of_mem hstrip]; exact (hh hstrip).1
    · rw [indicator_of_notMem hstrip]
      have : {z : ℝ | !₂[z, h] ∈ S} = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => hstrip ?_
        have := hK.subset hz.1
        simp only [Hc, mem_ofPred_eq] at this
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
        exact ⟨lt_of_le_of_ne this.1 (Ne.symm he.2), lt_of_le_of_ne this.2 he.1⟩
      rw [this, measure_empty]
  -- integrability
  have hσint : Integrable σ := hint.neg
  have hxKint := integrableOn_xK hK hθ0 hFH
  have hfint : IntegrableOn f (Ioo (-(1 / 2) : ℝ) (1 / 2)) := hxKint.sub hσint.integrableOn
  have hfnn : 0 ≤ᵐ[volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))] f :=
    (ae_restrict_iff' measurableSet_Ioo).2 (hin.mono fun h hh hs => (hh hs).2)
  -- the area
  have hA : areaXi K θ ξ ≤ ENNReal.ofReal (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h) := by
    rw [areaXi, volume_eq_lintegral_horizontal (measurableSet_sdiff_nicheXi hK ξ),
      ofReal_integral_eq_lintegral_ofReal hfint hfnn, ← lintegral_indicator measurableSet_Ioo]
    exact lintegral_mono_ae hsec
  refine hA.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcompl : ∫ h in (Ioo (-(1 / 2) : ℝ) (1 / 2))ᶜ, σ h ≤ 0 := by
    refine setIntegral_nonpos_ae measurableSet_Ioo.compl ?_
    filter_upwards [hout, hedge] with h hh he hnot
    refine hh fun hI => hnot ⟨lt_of_le_of_ne hI.1 (Ne.symm he.2), lt_of_le_of_ne hI.2 he.1⟩
  have hsplit := integral_add_compl (measurableSet_Ioo (a := -(1 / 2 : ℝ)) (b := 1 / 2)) hσint
  have hQ : ∫ h, σ h = -∫ t in (-1 : ℝ)..(π - θ + 1), x t * deriv p t := by
    rw [hσ, integral_neg, heq]
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, hf,
    integral_sub hxKint hσint.integrableOn]
  linarith

end Main

/-! ## The integral along the corner path -/

theorem hasDerivAt_w1 (θ t : ℝ) : HasDerivAt (fun t => wII θ t 1) (wII θ t 0) t := by
  have e : (fun t => wII θ t 1) = fun t => (-cos (θ + t) - cos t) / (1 + cos θ) :=
    funext (LossRescale.wII_one' θ)
  rw [e, LossRescale.wII_zero']
  have := (((hasDerivAt_id t).const_add θ).cos.neg.sub (hasDerivAt_cos t)).div_const (1 + cos θ)
  refine this.congr_deriv ?_
  simp only [id]
  ring

/-- `∫₀^γ w₁² = (γ + s)/(1 + c)`. -/
theorem integral_w0_sq (h0 : π / 2 < θ) (h1 : θ < π) :
    ∫ t in (0 : ℝ)..(π - θ), wII θ t 0 ^ 2 = (π - θ + sin θ) / (1 + cos θ) := by
  have hc := (onePlusCos_pos h0 h1).ne'
  simp_rw [LossRescale.wII_zero', div_pow]
  rw [intervalIntegral.integral_div]
  have hF : ∀ t ∈ uIcc 0 (π - θ), HasDerivAt
      (fun t => (1 + cos θ) * t - (sin (2 * θ + 2 * t) + sin (2 * t)) / 4 - sin (θ + 2 * t) / 2)
      ((sin (θ + t) + sin t) ^ 2) t := by
    intro t _
    have d1 : HasDerivAt (fun t => 2 * θ + 2 * t) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add (2 * θ)
    have d2 : HasDerivAt (fun t => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have d3 : HasDerivAt (fun t => θ + 2 * t) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add θ
    have := (((hasDerivAt_id t).const_mul (1 + cos θ)).sub
      ((d1.sin.add d2.sin).div_const 4)).sub (d3.sin.div_const 2)
    refine this.congr_deriv ?_
    have e1 : cos (2 * θ + 2 * t) = 1 - 2 * sin (θ + t) ^ 2 := by
      rw [show 2 * θ + 2 * t = 2 * (θ + t) by ring, cos_two_mul, cos_sq']; ring
    have e2 : cos (2 * t) = 1 - 2 * sin t ^ 2 := by rw [cos_two_mul, cos_sq']; ring
    have e3 : cos (θ + 2 * t) = cos (θ + t) * cos t - sin (θ + t) * sin t := by
      rw [← cos_add]; ring_nf
    have e4 : cos θ = cos (θ + t) * cos t + sin (θ + t) * sin t := by
      rw [← cos_sub]; ring_nf
    simp only [mul_one]
    rw [e1, e2, e3, e4]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
    apply Continuous.intervalIntegrable; fun_prop)]
  have k1 : sin (2 * θ + 2 * (π - θ)) = 0 := by
    rw [show 2 * θ + 2 * (π - θ) = 2 * π by ring]; exact sin_two_pi
  have k2 : sin (2 * (π - θ)) = -(2 * sin θ * cos θ) := by
    rw [show 2 * (π - θ) = 2 * π - 2 * θ by ring, sin_two_pi_sub, sin_two_mul]
  have k3 : sin (θ + 2 * (π - θ)) = -sin θ := by
    rw [show θ + 2 * (π - θ) = 2 * π - θ by ring, sin_two_pi_sub]
  rw [k1, k2, k3]
  simp only [mul_zero, add_zero, sin_zero, sin_two_mul]
  field_simp
  ring

/-- `∫₀^γ Q₁ Q₂′ + ξ (Q₁(0) + Q₁(γ)) + ξ² cot γ = ∫₀^γ q₁ q₂′ − ξ ∫ w × q′ + ξ² N₀`. -/
theorem integral_qXi_eq {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K)
    (hFH : IsFullHeight K) (ξ : ℝ) :
    (∫ t in (0 : ℝ)..(π - θ), qXi K θ ξ t 0 * deriv (fun t => qXi K θ ξ t 1) t) +
        ξ * (qXi K θ ξ 0 0 + qXi K θ ξ (π - θ) 0) + ξ ^ 2 * cotG θ =
      (∫ t in (0 : ℝ)..(π - θ), qII K θ t 0 * deriv (fun t => qII K θ t 1) t) -
        ξ * LossRescale.armInt K θ + ξ ^ 2 * LossRescale.N0 θ := by
  have hγ : 0 ≤ π - θ := by linarith
  have hc := (onePlusCos_pos h0 h1).ne'
  have hs := (sinθ_pos h0 h1).ne'
  have l0 := LossRescale.lipI_q h0 h1 hK hFH 0
  have l1 := LossRescale.lipI_q h0 h1 hK hFH 1
  have bw0 := LossRescale.bm_w θ 0
  have bw1 := LossRescale.bm_w θ 1
  -- the integrand
  have ha : ∫ t in (0 : ℝ)..(π - θ), qXi K θ ξ t 0 * deriv (fun t => qXi K θ ξ t 1) t =
      ∫ t in (0 : ℝ)..(π - θ), ((qII K θ t 0 * deriv (fun t => qII K θ t 1) t +
        ξ ^ 2 * wII θ t 0 ^ 2) - ξ * (qII K θ t 0 * wII θ t 0 +
          wII θ t 0 * deriv (fun t => qII K θ t 1) t)) := by
    refine integral_congr_ioo hγ ?_
    filter_upwards [l1.ae_diff hγ] with t hd ht
    have e : (fun t => qXi K θ ξ t 1) = fun t => qII K θ t 1 - ξ * wII θ t 1 :=
      funext fun t => qXi_apply K θ ξ t 1
    have hder : deriv (fun t => qXi K θ ξ t 1) t =
        deriv (fun t => qII K θ t 1) t - ξ * wII θ t 0 := by
      rw [e]
      exact ((hd ht).hasDerivAt.sub ((hasDerivAt_w1 θ t).const_mul ξ)).deriv
    rw [hder, qXi_apply]
    ring
  have i1 := ((BM.of_lip l0).mul (BM.deriv l1)).ii hγ
  have i2 := ((bw0.pow 2).const_mul (ξ ^ 2)).ii hγ
  have i3 := ((BM.of_lip l0).mul bw0).ii hγ
  have i4 := (bw0.mul (BM.deriv l1)).ii hγ
  have i5 := (bw1.mul (BM.deriv l0)).ii hγ
  rw [intervalIntegral.integral_sub (i1.add i2) ((i3.add i4).const_mul ξ),
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add i3 i4,
    integral_w0_sq h0 h1] at ha
  -- the integration by parts `∫ (w₂ q₁′ + q₁ w₁) = q₁(γ) w₂(γ) − q₁(0) w₂(0)`
  have hG : LipI (π - θ) fun t => qII K θ t 0 * wII θ t 1 := l0.mul (lipI_w θ 1)
  have hftc := ftc hγ hG (g := fun t => wII θ t 1 * deriv (fun t => qII K θ t 0) t +
      qII K θ t 0 * wII θ t 0) (by
    filter_upwards [l0.ae_diff hγ] with t hd ht
    refine ((hd ht).hasDerivAt.mul (hasDerivAt_w1 θ t)).congr_deriv ?_
    ring)
  rw [intervalIntegral.integral_add i5 i3, wII_one_gamma h1 (by linarith [pi_pos]),
    wII_one_zero h1 (by linarith [pi_pos])] at hftc
  -- the arm integral
  have hD : LossRescale.armInt K θ =
      (∫ t in (0 : ℝ)..(π - θ), wII θ t 0 * deriv (fun t => qII K θ t 1) t) -
        ∫ t in (0 : ℝ)..(π - θ), wII θ t 1 * deriv (fun t => qII K θ t 0) t := by
    rw [LossRescale.armInt, LossRescale.Bw, intervalIntegral.integral_sub i4 i5]
  -- the quadratic coefficient
  have hτ : sin θ / (1 + cos θ) = (1 - cos θ) / sin θ := by
    rw [div_eq_div_iff hc hs]; nlinarith [sin_sq_add_cos_sq θ]
  have hN : (π - θ + sin θ) / (1 + cos θ) - 2 * (sin θ / (1 + cos θ)) + -cos θ / sin θ =
      LossRescale.N0 θ := by
    rw [LossRescale.N0, add_div, hτ]; ring
  rw [ha, hD, qXi_apply, qXi_apply, wII_zero_zero, wII_zero_gamma, cotG]
  linear_combination (-ξ) * hftc + ξ ^ 2 * hN

/-! ## Theorem 17.4.2 -/

/-- **Theorem 17.4.2** for `ξ ≥ 0`: every cap of full height satisfying `(C_ξ)` has
`A_ξ(K) ≤ Q_II(K) − ξ ∫ w × q′ + ξ² N₀`, `N₀ = γ/(1 + c) − 1/s`. -/
theorem thm1742Xi : LossRescale.Thm1742Xi := by
  intro θ h0 h1 ξ hξ K hK hFH hC
  refine (area_bound h0 h1 hK hFH hξ hC).trans (le_of_eq ?_)
  congr 1
  rw [integral_path (by linarith) (lipI_qXi h0 h1 hK hFH ξ 0) (lipI_qXi h0 h1 hK hFH ξ 1),
    integral_qXi_eq h0 h1 hK hFH ξ, QII]
  ring

end CrossingsXi

end AngledSofa.Obtuse
