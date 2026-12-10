import SofaProof.Obtuse.PartialII.Thm1834
import SofaProof.Paper.Ch18_T1834

/-!
# Theorem 18.3.4 (The area bound), real form

`thm1834 : Thm1834` and `thm1834_full` conclude `|K ∖ N^κ(K)| ≤ ENNReal.ofReal (Q_κ(K))`. When
`Q_κ(K) < 0` that only says the area is zero, whereas the printed bound is an inequality of real
numbers, which also gives `Q_κ(K) ≥ 0`. Here we prove the printed real form: under the
hypotheses of Theorem 18.3.4 (`π/2 < θ < π`, `0 < κ < γ = π − θ`), `|K ∖ N^κ(K)|` is finite and
`|K ∖ N^κ(K)| ≤ Q_κ(K)` as real numbers; and, "in particular", `|S|` is finite and
`|S| ≤ Q_κ(K_κ(S))` for every full `S ∈ U_κ`.

The proof repeats that of `thm1834` (the bound `0 ≤ ∫_{strip} (x_K − σ)` is internal to it) and
only changes the last step.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

/-- **Theorem 18.3.4 (The area bound)**, as printed, in real form (`π/2 < θ < π`,
`0 < κ < γ`): let `K` be a `κ`-cap such that `K ∖ N^κ(K)` contains a point of each of the three
lines `z₂ = 1/2`, `z₂ = −1/2` and `Π⁻` (`e₁(κ) · z = a_K(κ) − 1`). Then `|K ∖ N^κ(K)|` is finite
and `|K ∖ N^κ(K)| ≤ Q_κ(K)` as real numbers. -/
theorem thm1834_real : ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ κ : ℝ, 0 < κ → κ < π - θ →
    ∀ K : Set ℝ², IsCapK θ κ K →
    (∃ z ∈ K \ nicheK K θ κ, z 1 = 1 / 2) → (∃ z ∈ K \ nicheK K θ κ, z 1 = -(1 / 2)) →
    (∃ z ∈ K \ nicheK K θ κ, ⟪z, e1 θ κ⟫ = dataA K θ κ - 1) →
    areaK K θ κ ≠ ⊤ ∧ (areaK K θ κ).toReal ≤ QK K θ κ := by
  intro θ h0 h1 κ hκ0 hκ1 K hK ⟨u, hu, eu⟩ ⟨l, hl, el⟩ ⟨lam, hlam, elam⟩
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hsθ : 0 < sin θ := Crossings.sinθ_pos h0 h1
  have hs := hsθ.ne'
  have hc := (one_add_cos_pos hθ0 h1).ne'
  have hsk' : 0 < sin (θ + κ) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hsk := hsk'.ne'
  have hI := hK.isCapII h1 hθ0 hκ1.le
  have hFH := hK.fullHeight
  have hκγ : κ ∈ Icc 0 (π - θ) := ⟨hκ0.le, hκ1.le⟩
  set b := κ + 1 with hb
  have hb0 : (0 : ℝ) ≤ b := by linarith
  set p : ℝ → ℝ := fun t => qExt K θ κ t 1 with hp
  set x : ℝ → ℝ := fun t => qExt K θ κ t 0 with hx
  set a₀ := dataA K θ κ
  -- Lipschitz bounds
  obtain ⟨L1, hL1⟩ := Crossings.lip_q1 h0 h1 hI hFH
  obtain ⟨L0, hL0⟩ := Crossings.lip_q0 h0 h1 hI hFH
  have hl1 : Concavity.LipI κ fun t => qII K θ t 1 :=
    ⟨L1, hL1.mono (Icc_subset_Icc le_rfl hκ1.le)⟩
  have hl0 : Concavity.LipI κ fun t => qII K θ t 0 :=
    ⟨L0, hL0.mono (Icc_subset_Icc le_rfl hκ1.le)⟩
  obtain ⟨Lp, hLp⟩ := lipI_qExt hκ0.le 1 hl1
  obtain ⟨Lx, hLx⟩ := lipI_qExt hκ0.le 0 hl0
  -- the times where `q₁` is not differentiable form a null set
  set Z := {t | t ∈ Ioo 0 (π - θ) ∧ ¬DifferentiableAt ℝ (fun t => qII K θ t 0) t}
  have hZ : volume Z = 0 := by
    have := hL0.ae_differentiableWithinAt_of_mem_real
    rw [ae_iff] at this
    refine measure_mono_null (fun t ht => ?_) this
    intro hw
    exact ht.2 ((hw (Ioo_subset_Icc_self ht.1)).differentiableAt (Icc_mem_nhds ht.1.1 ht.1.2))
  have hxint : IntegrableOn x (Icc 0 b) := hLx.continuousOn.integrableOn_Icc
  obtain ⟨hreg, hint, heq⟩ := Banach.indicatrix hLp hb0 hxint hZ
  set σ : ℝ → ℝ := fun h => -∑ᶠ t ∈ crossings p 0 b h,
    x t * (SignType.sign (deriv p t) : ℝ) with hσ
  have hp0 : p 0 = 1 / 2 := by
    simp only [hp]; rw [qExt_zero K hκ0.le, qII_zero_one hs hc hK.subset hFH]
  have hpb : p b = -(1 / 2) := by
    simp only [hp, hb]; rw [qExt_end, PminusK_one]
  have hpc : ContinuousOn p (Icc 0 b) := hLp.continuousOn
  set S := K \ nicheK K θ κ
  set f : ℝ → ℝ := fun h => xK K h - σ h with hf
  -- the surviving points avoid the wedges and the half-plane below `Π⁻`
  have hW : ∀ z ∈ S, ∀ t ∈ Ioo 0 κ, z ∈ K \ WII θ t (qII K θ t) := fun z hz t ht =>
    ⟨hz.1, fun hzW => hz.2 ⟨hK.subset hz.1, Or.inl (mem_iUnion₂.2 ⟨t, ht, hzW⟩)⟩⟩
  have hPi : ∀ z ∈ S, a₀ - 1 ≤ ⟪z, e1 θ κ⟫ := fun z hz => not_lt.1 fun hlt =>
    hz.2 ⟨hK.subset hz.1, Or.inr hlt⟩
  -- the rotating part and the slide
  have hrot : ∀ {t}, t ≤ κ → x t = qII K θ t 0 ∧ p t = qII K θ t 1 := fun ht => by
    simp only [hx, hp, qExt_of_le ht, and_self]
  have hsl : ∀ {t}, κ ≤ t → x t * sin (θ + κ) - p t * cos (θ + κ) = a₀ - 1 := fun ht =>
    qExt_on_PiMinus hs hc hsk ht
  have hslp : ∀ {t}, κ ≤ t → p t = qII K θ κ 1 + (t - κ) * (-(1 / 2) - qII K θ κ 1) :=
    fun ht => qExt_one_of_ge ht
  have hderR : ∀ {t}, κ < t → deriv p t = -(1 / 2) - qII K θ κ 1 := fun ht => by
    rw [(hasDerivAt_qExt_right ht 1).deriv]; simp [slideD, PminusK_one]
  -- two crossings on the slide at the same height coincide
  have hsl2 : ∀ {c c' : ℝ}, κ < c → κ < c' → c < c' → p c = p c' → deriv p c = 0 := by
    intro c c' hc hc' hcc' he
    rw [hslp hc.le, hslp hc'.le] at he
    rw [hderR hc]
    have : (c - c') * (-(1 / 2) - qII K θ κ 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  -- crossings at a good height avoid the junction
  have hsplit : ∀ {h c}, h ≠ qII K θ κ 1 → c ∈ crossings p 0 b h → c ∈ Ioo 0 b → c ≠ κ :=
    fun hh hc _ hck => hh (by rw [← hc.2, hck, (hrot le_rfl).2])
  -- the derivatives of `q` at a crossing of the rotating part
  have hdq1 : ∀ {t}, t ∈ Ioo 0 κ → HasDerivAt p (deriv p t) t →
      HasDerivAt (fun t => qII K θ t 1) (deriv p t) t := fun ht hd =>
    hd.congr_of_eventuallyEq (qExt_eventuallyEq_left ht.2 1).symm
  have hIoo : ∀ {t}, t ∈ Ioo 0 κ → t ∈ Ioo 0 (π - θ) := fun ht => ⟨ht.1, ht.2.trans hκ1⟩
  have hIcc : ∀ {t}, t ∈ Ioo 0 κ → t ∈ Icc 0 (π - θ) := fun ht => Ioo_subset_Icc_self (hIoo ht)
  -- the sorting of crossings: rotating part or slide
  have hcases : ∀ {h c}, h ≠ qII K θ κ 1 → c ∈ crossings p 0 b h → c ∈ Ioo 0 b →
      c ∈ Ioo 0 κ ∨ κ < c := by
    intro h c hh hc hcI
    rcases lt_or_gt_of_ne (hsplit hh hc hcI) with h' | h'
    · exact Or.inl ⟨hcI.1, h'⟩
    · exact Or.inr h'
  -- the section bound inside the strip, and `σ ≤ 0` outside it
  have hgood : ∀ᵐ h : ℝ, h ≠ qII K θ κ 1 := Measure.ae_ne volume _
  have hin : ∀ᵐ h, h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      volume {z : ℝ | !₂[z, h] ∈ S} ≤ ENNReal.ofReal (f h) ∧ 0 ≤ f h := by
    filter_upwards [hreg, hgood] with h hh hjun
    obtain ⟨⟨hfin, hreg'⟩, hZ'⟩ := hh
    intro hstrip
    have hR : Pairing.Regular p 0 b h := ⟨hpc, hreg'⟩
    -- condition (ii)
    have hii : ∀ v ∈ crossings p 0 b h, 0 < deriv p v →
        (∀ c ∈ crossings p 0 b h, c < v → x c ≤ x v) ∨
          (∀ c ∈ crossings p 0 b h, v < c → x c ≤ x v) := by
      intro v hv hpos
      obtain ⟨hvI, hvd, -⟩ := hreg' v hv
      rcases hcases hjun hv hvI with hvr | hvs
      · -- an up-crossing of the rotating part
        have hdx : DifferentiableAt ℝ (fun t => qII K θ t 0) v := by
          by_contra hnd; exact hZ' v hv ⟨hIoo hvr, hnd⟩
        obtain ⟨hxv, hpv⟩ := hrot hvr.2.le
        rcases Crossings.up_crossing h0 h1 hI hFH (hIoo hvr) hdx.hasDerivAt (hdq1 hvr hvd) hpos
          with ⟨A, hA, hAe, hα⟩ | ⟨C, hCK, hCe, hβ⟩
        · refine Or.inl fun c hc hcv => ?_
          have hcr : c ∈ Ioo 0 κ := ⟨(hreg' c hc).1.1, hcv.trans hvr.2⟩
          obtain ⟨hxc, hpc'⟩ := hrot hcr.2.le
          rw [hxc, hxv]
          exact Crossings.lem1734d_A h0 h1 hI hFH (hIcc hcr) (hIcc hvr) hcv
            (by rw [← hpc', ← hpv, hc.2, hv.2]) hA hAe hα
        · refine Or.inr fun c hc hvc => ?_
          rcases hcases hjun hc (hreg' c hc).1 with hcr | hcs
          · obtain ⟨hxc, hpc'⟩ := hrot hcr.2.le
            rw [hxc, hxv]
            exact Crossings.lem1734d_C h0 h1 hI hFH (hIcc hvr) (hIcc hcr) hvc
              (by rw [← hpc', ← hpv, hc.2, hv.2]) hCK hCe hβ
          · rw [hxv]
            exact Crossings.lem1734d_C_pt h0 h1 hI hFH (hIcc hvr) hκγ hvr.2
              (P := qExt K θ κ c) (hsl hcs.le) (by rw [← hpv]; exact hv.2.trans hc.2.symm)
              hCK hCe hβ
      · -- the slide has no up-crossing inside the strip
        exfalso
        rw [hderR hvs] at hpos
        have h1' := hslp hvs.le
        have hv1 : v - κ ≤ 1 := by linarith [hvI.2]
        have : p v ≤ -(1 / 2) := by
          rw [h1']; nlinarith [mul_le_mul_of_nonneg_right hv1 hpos.le]
        linarith [hv.2, hstrip.1]
    obtain ⟨c, hc, hσc⟩ := Pairing.pairing_strip hR hfin hb0 (by rw [hp0]; exact hstrip.2)
      (by rw [hpb]; exact hstrip.1) x hii
    have hσc' : σ h ≤ x c := hσc
    have hcI := (hreg' c hc).1
    -- the crossing lies in `K` and the open ray to its left in the niche
    have key : x c ≤ xK K h ∧ ∀ z : ℝ, !₂[z, h] ∈ K → z < x c → !₂[z, h] ∈ nicheK K θ κ := by
      rcases hcases hjun hc hcI with hcr | hcs
      · obtain ⟨hxc, hpc'⟩ := hrot hcr.2.le
        have hq1 : qII K θ c 1 = h := by rw [← hpc']; exact hc.2
        have hqK : qII K θ c ∈ K := condC_at h0 h1 hI (hIoo hcr)
          (by rw [hq1, abs_lt]; exact ⟨hstrip.1, hstrip.2⟩) (hW u hu c hcr) eu (hW l hl c hcr) el
        refine ⟨?_, fun z hz hlt => ?_⟩
        · have := Crossings.le_xK hI hqK; rwa [hq1, ← hxc] at this
        · exact mem_nicheK_of_lt h0 h1 hκ1.le hcr (hK.subset hz) (by simp [hq1])
            (by simp only [Matrix.cons_val_zero]; rw [← hxc]; simpa using hlt)
      · have hpch : p c = h := hc.2
        have hxc : x c = (a₀ - 1 + h * cos (θ + κ)) / sin (θ + κ) := by
          rw [eq_div_iff hsk]; have := hsl hcs.le; rw [hpch] at this; linarith
        have hm := lem1833d h0 h1 hκ0 hκ1 hK hu.1 (hPi u hu) eu hl.1 (hPi l hl) el
          (h := h) ⟨hstrip.1.le, hstrip.2.le⟩
        refine ⟨?_, fun z hz hlt => mem_nicheK_of_inner_lt (hK.subset hz) ?_⟩
        · have := Crossings.le_xK hI hm
          simp only [PiMinusAt] at this
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
          rw [hxc]; simpa using this
        · rw [inner_e1]
          have := hsl hcs.le
          rw [hpch] at this
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have := mul_lt_mul_of_pos_right hlt hsk'
          linarith
    have hsub : {z : ℝ | !₂[z, h] ∈ S} ⊆ Icc (x c) (xK K h) := by
      intro z hz
      obtain ⟨hzK, hzN⟩ := hz
      refine ⟨?_, by simpa using Crossings.le_xK hI hzK⟩
      by_contra hlt
      rw [not_le] at hlt
      exact hzN (key.2 z hzK hlt)
    refine ⟨(measure_mono hsub).trans ?_, by simp only [hf]; linarith [key.1]⟩
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by simp only [hf]; linarith)
  have hout : ∀ᵐ h, h ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → σ h ≤ 0 := by
    filter_upwards [hreg, hgood] with h hh hjun
    obtain ⟨⟨hfin, hreg'⟩, -⟩ := hh
    intro hnot
    have hR : Pairing.Regular p 0 b h := ⟨hpc, hreg'⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlo | hhi
    · refine Pairing.pairing_below hR hfin (by rw [hp0]; linarith) (by rw [hpb]; exact hlo) x
        fun c hc c' hc' hcc' => ?_
      rcases hcases hjun hc (hreg' c hc).1 with hcr | hcs
      · obtain ⟨hxc, hpc'⟩ := hrot hcr.2.le
        have hq1 : qII K θ c 1 = h := by rw [← hpc']; exact hc.2
        rcases hcases hjun hc' (hreg' c' hc').1 with hcr' | hcs'
        · obtain ⟨hxc', hpc''⟩ := hrot hcr'.2.le
          rw [hxc, hxc']
          exact Crossings.lem1734c_bot h0 h1 hI hFH (hIcc hcr) (hIcc hcr') hcc'
            (by rw [← hpc', ← hpc'', hc.2, hc'.2]) (by rw [hq1]; linarith)
        · -- a final slide crossing below the strip: Lemma 18.3.3(c)
          have h3 := lem1833c h0 h1 hκ1 hK.subset hcr (by rw [hq1]; linarith) (hW lam hlam c hcr)
            elam
          rw [inner_e1, hq1] at h3
          have h4 := hsl hcs'.le
          rw [hc'.2] at h4
          rw [hxc]
          nlinarith
      · exfalso
        exact (hreg' c hc).2.2 (hsl2 hcs (hcs.trans hcc') hcc' (hc.2.trans hc'.2.symm))
    · refine Pairing.pairing_above hR hfin (by rw [hp0]; exact hhi) (by rw [hpb]; linarith) x
        fun c hc c' hc' hcc' => ?_
      rcases hcases hjun hc (hreg' c hc).1 with hcr | hcs
      · obtain ⟨hxc, hpc'⟩ := hrot hcr.2.le
        rcases hcases hjun hc' (hreg' c' hc').1 with hcr' | hcs'
        · obtain ⟨hxc', hpc''⟩ := hrot hcr'.2.le
          have hq1 : qII K θ c' 1 = h := by rw [← hpc'']; exact hc'.2
          rw [hxc, hxc']
          exact Crossings.lem1734c_top h0 h1 hI hFH (hIcc hcr) (hIcc hcr') hcc'
            (by rw [← hpc', ← hpc'', hc.2, hc'.2]) (by rw [hq1]; linarith)
        · -- a final slide crossing above the strip: Lemma 18.3.3(b)
          rw [hxc]
          exact Crossings.lem1734c_top_pt h0 h1 hI hFH (hIcc hcr) hκγ hcr.2
            (P := qExt K θ κ c') (hsl hcs'.le) (by rw [← hpc']; exact hc.2.trans hc'.2.symm)
            (by have := hc'.2; simp only [hp] at this; rw [this]; linarith)
      · exfalso
        exact (hreg' c hc).2.2 (hsl2 hcs (hcs.trans hcc') hcc' (hc.2.trans hc'.2.symm))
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
  have hxKint := Crossings.integrableOn_xK hI hθ0 hFH
  have hfint : IntegrableOn f (Ioo (-(1 / 2) : ℝ) (1 / 2)) := hxKint.sub hσint.integrableOn
  have hfnn : 0 ≤ᵐ[volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))] f :=
    (ae_restrict_iff' measurableSet_Ioo).2 (hin.mono fun h hh hs => (hh hs).2)
  -- the area
  have hA : areaK K θ κ ≤ ENNReal.ofReal (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h) := by
    rw [areaK, volume_eq_lintegral_horizontal (measurableSet_sdiff_nicheK hK.isClosed),
      ofReal_integral_eq_lintegral_ofReal hfint hfnn, ← lintegral_indicator measurableSet_Ioo]
    exact lintegral_mono_ae hsec
  have hfI : 0 ≤ ∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h := integral_nonneg_of_ae hfnn
  have hle : (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h) ≤ QK K θ κ := by
    -- `∫_strip (x_K − σ) ≤ ∫ x_K − ∫ σ = Q_ϰ(K)`
    have hcompl : ∫ h in (Ioo (-(1 / 2) : ℝ) (1 / 2))ᶜ, σ h ≤ 0 := by
      refine setIntegral_nonpos_ae measurableSet_Ioo.compl ?_
      filter_upwards [hout, hedge] with h hh he hnot
      refine hh fun hI => hnot ⟨lt_of_le_of_ne hI.1 (Ne.symm he.2), lt_of_le_of_ne hI.2 he.1⟩
    have hsplit' := integral_add_compl (measurableSet_Ioo (a := -(1 / 2 : ℝ)) (b := 1 / 2)) hσint
    have hQ : QK K θ κ = (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), xK K h) - ∫ h, σ h := by
      rw [QK, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
        add_assoc, ← integral_qExt hκ0 hl0 hl1]
      rw [hσ, integral_neg, sub_neg_eq_add]
      congr 1
    rw [hQ, hf, integral_sub hxKint hσint.integrableOn]
    linarith
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA,
    (ENNReal.toReal_le_of_le_ofReal hfI hA).trans hle⟩

/-- **Theorem 18.3.4**, with the nonnegativity of the bound made explicit: under the hypotheses
of the theorem, `0 ≤ Q_κ(K)`. -/
theorem thm1834_QK_nonneg {θ κ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hκ0 : 0 < κ)
    (hκ1 : κ < π - θ) {K : Set ℝ²} (hK : IsCapK θ κ K)
    (hu : ∃ z ∈ K \ nicheK K θ κ, z 1 = 1 / 2) (hl : ∃ z ∈ K \ nicheK K θ κ, z 1 = -(1 / 2))
    (hm : ∃ z ∈ K \ nicheK K θ κ, ⟪z, e1 θ κ⟫ = dataA K θ κ - 1) : 0 ≤ QK K θ κ :=
  ENNReal.toReal_nonneg.trans (thm1834_real θ h0 h1 κ hκ0 hκ1 K hK hu hl hm).2

/-- **Theorem 18.3.4**, "in particular", in real form (`π/2 < θ < π`, `0 < κ < γ`): for every
full `S ∈ U_κ`, `|S|` is finite and `|S| ≤ Q_κ(K_κ(S))` as real numbers. -/
theorem thm1834_full_real {θ κ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hκ0 : 0 < κ)
    (hκ1 : κ < π - θ) {S : Set ℝ²} (hU : S ∈ classU θ κ) (hF : IsFullU θ κ S) :
    volume S ≠ ⊤ ∧ (volume S).toReal ≤ QK (capK θ κ S) θ κ := by
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hc : 1 + cos θ ≠ 0 := (one_add_cos_pos hθ0 h1).ne'
  obtain ⟨hK, -, hsub, ⟨u, hu, eu⟩, ⟨l, hl, el⟩, -, ⟨m, hm, em⟩⟩ := lem1832 hs hc hκ0.le hU hF
  obtain ⟨hfin, hle⟩ := thm1834_real θ h0 h1 κ hκ0 hκ1 _ hK ⟨u, hsub hu, eu⟩ ⟨l, hsub hl, el⟩
    ⟨m, hsub hm, em⟩
  have hmono : volume S ≤ areaK (capK θ κ S) θ κ := measure_mono hsub
  exact ⟨ne_top_of_le_ne_top hfin hmono, (ENNReal.toReal_mono hfin hmono).trans hle⟩

end AngledSofa.Obtuse
