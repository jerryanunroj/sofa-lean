import SofaProof.Obtuse.PatternII.AreaXi

/-!
# Theorem 17.4.2 (The area bound), real form

`CrossingsXi.thm1742Xi` (and `Crossings.thm1742` for `ξ = 0`) concludes
`A_ξ(K) ≤ ENNReal.ofReal RHS`. When `RHS < 0` that only says `A_ξ(K) = 0`, whereas the printed
(17.11) is an inequality of real numbers, which also gives `RHS ≥ 0`. Here we prove the printed
real form: for `π/2 < θ < π` (the range of Chapter 17), every cap `K` of full height and every
`ξ ≥ 0` such that `K` satisfies `(C_ξ)`, `A_ξ(K)` is finite and

  `A_ξ(K) ≤ Q_II(K) − (ξ/s) ∫₀^γ (F + G) dt + ξ² N₀`,  `N₀ = γ/(1 + c) − 1/s`,

as real numbers (so the right-hand side is nonnegative). Here `(1/s) ∫ (F + G) = ∫ w × q′` is
`LossRescale.armInt` (see (17.3)). The "in particular" (`A(K) ≤ Q_II(K)` under (C)) is
`thm1742_real`.

The proof repeats `CrossingsXi.area_bound` (the bound `0 ≤ ∫_{strip} (x_K − σ)` is internal to
it) and then rewrites the right-hand side exactly as `thm1742Xi` does.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace CrossingsXi

open Crossings Concavity

variable {θ : ℝ}

section Main

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
  {ξ : ℝ} (hξ : 0 ≤ ξ)
include h0 h1 hK hFH hξ

/-- The real form of `area_bound`: `A_ξ(K)` is finite and is at most
`∫ x_K + ∫ x dp` over the completed path, as real numbers. -/
theorem area_bound_real (hC : CondCXi K θ ξ) :
    areaXi K θ ξ ≠ ⊤ ∧ (areaXi K θ ξ).toReal ≤ (∫ h in (-(1 / 2))..(1 / 2), xK K h) +
      ∫ t in (-1 : ℝ)..(π - θ + 1), pathX K θ ξ t * deriv (pathP K θ ξ) t := by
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
  have hfI : 0 ≤ ∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h := integral_nonneg_of_ae hfnn
  have hle : (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h) ≤ (∫ h in (-(1 / 2))..(1 / 2), xK K h) +
      ∫ t in (-1 : ℝ)..(π - θ + 1), x t * deriv p t := by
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
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA,
    (ENNReal.toReal_le_of_le_ofReal hfI hA).trans hle⟩

end Main

/-- **Theorem 17.4.2 (The area bound)**, as printed, in real form (`π/2 < θ < π`): let `K` be a
cap of full height and `ξ ≥ 0`, and suppose that `K` satisfies `(C_ξ)`. Then `A_ξ(K)` is finite
and, as real numbers,
`A_ξ(K) ≤ Q_II(K) − (ξ/s) ∫₀^γ (F + G) dt + ξ² N₀`, `N₀ = γ/(1 + c) − 1/s`
(`(1/s) ∫ (F + G) = armInt K θ`). In particular the right-hand side is nonnegative. -/
theorem thm1742Xi_real {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {K : Set ℝ²} (hK : IsCapII θ K) (hFH : IsFullHeight K) (hC : CondCXi K θ ξ) :
    areaXi K θ ξ ≠ ⊤ ∧
      (areaXi K θ ξ).toReal ≤ QII K θ - ξ * LossRescale.armInt K θ + ξ ^ 2 * LossRescale.N0 θ ∧
      0 ≤ QII K θ - ξ * LossRescale.armInt K θ + ξ ^ 2 * LossRescale.N0 θ := by
  obtain ⟨hfin, hle⟩ := area_bound_real h0 h1 hK hFH hξ hC
  have heq : (∫ h in (-(1 / 2))..(1 / 2), xK K h) +
      ∫ t in (-1 : ℝ)..(π - θ + 1), pathX K θ ξ t * deriv (pathP K θ ξ) t =
      QII K θ - ξ * LossRescale.armInt K θ + ξ ^ 2 * LossRescale.N0 θ := by
    rw [integral_path (by linarith) (lipI_qXi h0 h1 hK hFH ξ 0) (lipI_qXi h0 h1 hK hFH ξ 1),
      integral_qXi_eq h0 h1 hK hFH ξ, QII]
    ring
  rw [heq] at hle
  exact ⟨hfin, hle, ENNReal.toReal_nonneg.trans hle⟩

/-- `A_0(K) = A(K)`: at `ξ = 0` the reduced niche is the niche. -/
theorem areaXi_zero_eq (K : Set ℝ²) (θ : ℝ) : areaXi K θ 0 = areaII K θ := by
  simp only [areaXi, areaII, nicheXi, nicheII, qXi_zero]

/-- `(C_0)` is condition (C). -/
theorem condCXi_zero_iff (K : Set ℝ²) (θ : ℝ) : CondCXi K θ 0 ↔ CondC K θ := by
  simp only [CondCXi, CondC, qXi_zero]

/-- **Theorem 17.4.2**, "in particular", in real form (`π/2 < θ < π`): every cap `K` of full
height that satisfies (C) has `A(K)` finite and `A(K) ≤ Q_II(K)` as real numbers; in particular
`Q_II(K) ≥ 0`. -/
theorem thm1742_real {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsCapII θ K)
    (hFH : IsFullHeight K) (hC : CondC K θ) :
    areaII K θ ≠ ⊤ ∧ (areaII K θ).toReal ≤ QII K θ ∧ 0 ≤ QII K θ := by
  have h := thm1742Xi_real h0 h1 le_rfl hK hFH ((condCXi_zero_iff K θ).2 hC)
  rw [areaXi_zero_eq] at h
  simpa using h

end CrossingsXi

end AngledSofa.Obtuse
