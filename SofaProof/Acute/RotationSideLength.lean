import SofaProof.Acute.MaxCap
import Sofa.SideLength

/-!
# The side-length inequality (Section 11.2.1)

For an ω-cap `K` with `0 < ω < θ` and `t ∈ [0, ω]` let
`w_K(t) = (V_R − X_α(t))_1 = (V_R)_1 − (a(t) − 1)/sin(θ − t)` (`gapWθ`), the distance on the
floor from the crossing `X_α(t)` of the inner `α`-line to the corner `V_R`.

## Main statements

* `abs_gapWθ_sub_le`: **Lemma 11.2.1**, `|w_K(t) − w_{K'}(t)| ≤ (1/sin θ + 1/sin ε) d_H(K, K')`
  (pointwise in `t`; the printed statement is for the infima `w°`, and it follows at once).
* `IsMaxPolyCapθ.mem_top_segment`: **Theorem 11.2.2** for maximum polygon caps.
* `IsBalancedMaxCapθ.mem_top_segment`: **Theorem 11.2.2** for balanced maximum caps.

As in sofa-formal's port of Baek's Theorems 4.1.2 and 4.1.4, the conclusion
`σ_K({π/2}) ≥ w°_K` is stated as the segment inclusion it expresses: if `g ≥ 0` and
`g ≤ w_K(t)` for all `t ∈ (0, ω)`, then `C − (g, 0) ∈ K`, where `C = (tan(ε/2), 1)` is the right
end of the top edge. This avoids the surface area measure and its weak convergence: the limit
is taken on points, using only that `K` is closed. The second inequality `σ_K({π/2 − ε}) ≥ z°_K`
is the first one for the mirror image (`IsBalancedMaxCapθ.image_mirrorθ`), and is used in that
form in `RotationCorner.lean`.
-/

noncomputable section

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace

namespace AngledSofa.Acute

variable {θ ω : ℝ} {Θ : Finset ℝ} {K : Set ℝ²}

/-- `w_K(t) = (V_R)_1 − (a(t) − 1)/sin(θ − t)` (Section 11.2.1). -/
def gapWθ (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ :=
  cornerR θ K 0 - (supportFn K (al θ t) - 1) / sin (θ - t)

theorem Setup.sin_ε_le_sin_sub (hs : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    sin (θ - ω) ≤ sin (θ - t) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.ω_le, hs.θ_le, pi_pos])
    (by linarith [ht.1, hs.θ_le]) (by linarith [ht.2])

/-- **Lemma 11.2.1** (pointwise). -/
theorem abs_gapWθ_sub_le (hs : Setup θ ω) (hlt : ω < θ) {K K' : Set ℝ²} (hK : IsCompact K)
    (hK' : IsCompact K') (hne : K.Nonempty) (hne' : K'.Nonempty) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    |gapWθ θ K t - gapWθ θ K' t| ≤
      (1 / sin θ + 1 / sin (θ - ω)) * Metric.hausdorffDist K K' := by
  have hsθ := hs.sin_pos
  have hsε := hs.sin_ε_pos_of_lt hlt
  have hst := hs.sin_ε_le_sin_sub ht
  have hst0 : 0 < sin (θ - t) := lt_of_lt_of_le hsε hst
  set d := Metric.hausdorffDist K K'
  have hd0 : 0 ≤ d := Metric.hausdorffDist_nonneg
  have h0 := abs_le.1 (abs_supportFn_sub_le_hausdorffDist hK hK' hne hne' (al θ 0))
  have h1 := abs_le.1 (abs_supportFn_sub_le_hausdorffDist hK hK' hne hne' (al θ t))
  have hkey : gapWθ θ K t - gapWθ θ K' t =
      (supportFn K (al θ 0) - supportFn K' (al θ 0)) / sin θ -
        (supportFn K (al θ t) - supportFn K' (al θ t)) / sin (θ - t) := by
    simp only [gapWθ, cornerR_zero]; field_simp; ring
  have hq1 : |(supportFn K (al θ 0) - supportFn K' (al θ 0)) / sin θ| ≤ d / sin θ := by
    rw [abs_div, abs_of_pos hsθ]
    exact div_le_div_of_nonneg_right (abs_supportFn_sub_le_hausdorffDist hK hK' hne hne' _)
      hsθ.le
  have hq2 : |(supportFn K (al θ t) - supportFn K' (al θ t)) / sin (θ - t)| ≤ d / sin (θ - ω) := by
    rw [abs_div, abs_of_pos hst0]
    exact div_le_div₀ hd0 (abs_supportFn_sub_le_hausdorffDist hK hK' hne hne' _) hsε hst
  have e : (1 / sin θ + 1 / sin (θ - ω)) * d = d / sin θ + d / sin (θ - ω) := by ring
  rw [hkey, e]
  exact (abs_sub _ _).trans (add_le_add hq1 hq2)

/-- `w_K(ω) = (V_R)_1`, since `a(ω) = 1`. -/
theorem IsCapθ.gapWθ_self (hK : IsCapθ θ ω K) : gapWθ θ K ω = cornerR θ K 0 := by
  rw [gapWθ, hK.supp_end]; simp

theorem continuousAt_gapWθ (hK : IsCapθ θ ω K) (hlt : ω < θ) (hθ : θ - ω < π) :
    ContinuousAt (gapWθ θ K) ω := by
  have hsε : sin (θ - ω) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) hθ).ne'
  refine continuousAt_const.sub (ContinuousAt.div ?_ ?_ hsε)
  · exact ((continuous_supportFn hK.isCompact hK.nonempty).comp
      (continuous_add_const _)).continuousAt.sub continuousAt_const
  · exact (continuous_sin.comp (continuous_const.sub continuous_id)).continuousAt

/-- `w°_K ≤ (V_R)_1`: a lower bound for `w_K` on `(0, ω)` is at most `(V_R)_1`. -/
theorem IsCapθ.le_cornerR_of_le_gapWθ (hs : Setup θ ω) (hK : IsCapθ θ ω K) (hlt : ω < θ)
    {g : ℝ} (hg : ∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) : g ≤ cornerR θ K 0 := by
  have hc := continuousAt_gapWθ hK hlt (by linarith [hs.θ_lt_pi, hs.ω_pos])
  rw [← hK.gapWθ_self]
  have hT : Tendsto (gapWθ θ K) (𝓝[<] ω) (𝓝 (gapWθ θ K ω)) := hc.continuousWithinAt.tendsto
  refine ge_of_tendsto hT ?_
  have h2 : ∀ᶠ t in 𝓝[<] ω, 0 < t := nhdsWithin_le_nhds (eventually_gt_nhds hs.ω_pos)
  filter_upwards [h2, self_mem_nhdsWithin] with t ht0 ht1
  exact hg t ⟨ht0, ht1⟩

/-! ## The bottom edge in the graph representation -/

section Graph

variable (hP : PolySetupθ θ ω Θ)
include hP

omit hP in
lemma lineFn_pi_div_twoθ (c x : ℝ) : lineFn (π / 2) c x = c := Sofa.lineFn_pi_div_two c x

omit hP in
lemma floorFθ_nonneg {h : ℝ → ℝ} (h2 : h (π / 2) = 1) (x : ℝ) : 0 ≤ floorFθ θ ω h x := by
  have hle := Finset.le_sup' (fun s => lineFn s (h s - 1) x) (pi_div_two_mem_fanθFin θ ω)
  simp only [lineFn_pi_div_twoθ, h2, sub_self] at hle
  exact hle

lemma floorFθ_eq_zero_iff (hlt : ω < θ) {h : ℝ → ℝ} (h1 : h (al θ ω) = 1) (h2 : h (π / 2) = 1)
    (x : ℝ) : floorFθ θ ω h x = 0 ↔ 0 ≤ x := by
  have hsε := hP.setup.sin_ε_pos_of_lt hlt
  have hcε := hP.setup.cos_ε_pos
  constructor
  · intro hx
    have hle : lineFn (al θ ω) (h (al θ ω) - 1) x ≤ 0 := by
      rw [← hx]; exact Finset.le_sup' (fun s => lineFn s (h s - 1) x) (al_mem_fanθFin θ ω)
    rw [h1, lineFn, cos_al, sin_al, div_nonpos_iff] at hle
    rcases le_or_gt 0 x with hx0 | hx0
    · exact hx0
    · rcases hle with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> nlinarith
  · intro hx
    refine le_antisymm ?_ (floorFθ_nonneg h2 x)
    rw [floorFθ, Finset.sup'_le_iff, forall_fanFinθ]
    refine ⟨?_, ?_⟩
    · rw [h1, lineFn, cos_al, sin_al, div_nonpos_iff]
      right
      exact ⟨by nlinarith, hcε.le⟩
    · rw [lineFn_pi_div_twoθ, h2]; norm_num

lemma actFθ_pi_div_two (hlt : ω < θ) {h : ℝ → ℝ} (h1 : h (al θ ω) = 1) (h2 : h (π / 2) = 1) :
    actFθ θ ω h (π / 2) = Ici 0 := by
  ext x
  simp only [actFθ, mem_ofPred_eq, mem_Ici, lineFn_pi_div_twoθ, h2, sub_self]
  exact floorFθ_eq_zero_iff hP hlt h1 h2 x

omit hP in
lemma actRθ_pi_div_two_inter_posRθ (hΘ : Θ.Nonempty) {h : ℝ → ℝ} (h2 : h (π / 2) = 1) :
    actRθ θ Θ hΘ h (π / 2) ∩ posRθ θ ω Θ hΘ h = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx hR
  simp only [actRθ, mem_ofPred_eq, lineFn_pi_div_twoθ, h2, sub_self] at hx
  simp only [posRθ, mem_ofPred_eq, hx] at hR
  linarith [floorFθ_nonneg (θ := θ) (ω := ω) h2 x]

lemma Ici_inter_posRθ_subset (hK : IsPolyCapθ θ ω Θ K) {g : ℝ}
    (hg : ∀ t ∈ Θ, g ≤ gapWθ θ K t) :
    Ici (0 : ℝ) ∩ posRθ θ ω Θ hP.nonempty (supportFn K) ⊆ Iio (cornerR θ K 0 - g) := by
  rintro x ⟨-, hxR⟩
  simp only [posRθ, mem_ofPred_eq, roofRθ, Finset.lt_sup'_iff] at hxR
  obtain ⟨t, ht, hlt⟩ := hxR
  have hf := floorFθ_nonneg (θ := θ) (ω := ω) hK.1.supp_top x
  have h0 : 0 < lineFn (al θ t) (supportFn K (al θ t) - 1) x :=
    lt_of_le_of_lt hf (lt_of_lt_of_le hlt (min_le_left _ _))
  have hst := hP.sin_al_pos ht
  have hct := hP.cos_al_pos ht
  rw [lineFn, lt_div_iff₀ hst, zero_mul, cos_al] at h0
  rw [cos_al] at hct
  have hx : x < (supportFn K (al θ t) - 1) / sin (θ - t) := by rw [lt_div_iff₀ hct]; linarith
  have hw := hg t ht
  rw [gapWθ] at hw
  simp only [mem_Iio]
  linarith

lemma cornerL_zero_nonpos (hlt : ω < θ) (hK : IsCapθ θ ω K) (hC : topC θ ω ∈ K) :
    cornerL θ ω K 0 ≤ 0 := by
  have e0 := inner_cornerL_u_al θ ω K
  rw [inner_u_al] at e0
  have h1 := cornerL_one_pos hP.setup hlt hK hC
  have hsε := hP.setup.sin_ε_pos_of_lt hlt
  have hcε := hP.setup.cos_ε_pos
  nlinarith

lemma cornerR_zero_pos (hlt : ω < θ) (hK : IsCapθ θ ω K) (hC : topC θ ω ∈ K) :
    0 < cornerR θ K 0 := by
  have h := inner_cornerR_u_al_pos hP.setup hlt hK hC
  rw [inner_cornerR_u_al] at h
  have hsε := hP.setup.sin_ε_pos_of_lt hlt
  exact pos_of_mul_pos_left h hsε.le

lemma measureReal_Ici_inter_posUθ (hlt : ω < θ) (hK : IsPolyCapθ θ ω Θ K) (hC : topC θ ω ∈ K) :
    volume.real (Ici (0 : ℝ) ∩ posUθ θ ω Θ (supportFn K)) = cornerR θ K 0 := by
  have hL := cornerL_zero_nonpos hP hlt hK.1 hC
  have hR := (cornerR_zero_pos hP hlt hK.1 hC).le
  rw [posU_eq_Iooθ hP hK]
  have hfinIcc : volume (Icc (0 : ℝ) (cornerR θ K 0)) ≠ ⊤ := measure_Icc_lt_top.ne
  have hfin : volume (Ici (0 : ℝ) ∩ Ioo (cornerL θ ω K 0) (cornerR θ K 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono inter_subset_right)
  have hsub1 : Ioo (0 : ℝ) (cornerR θ K 0) ⊆ Ici (0 : ℝ) ∩ Ioo (cornerL θ ω K 0) (cornerR θ K 0) :=
    fun x hx => ⟨hx.1.le, ⟨by linarith [hx.1], hx.2⟩⟩
  have hsub2 : Ici (0 : ℝ) ∩ Ioo (cornerL θ ω K 0) (cornerR θ K 0) ⊆ Icc (0 : ℝ) (cornerR θ K 0) :=
    fun x hx => ⟨hx.1, hx.2.2.le⟩
  have h1 := measureReal_mono hsub1 hfin
  have h2 := measureReal_mono hsub2 hfinIcc
  rw [Real.volume_real_Ioo_of_le hR] at h1
  rw [Real.volume_real_Icc_of_le hR] at h2
  linarith

/-- Half of **Theorem 11.2.2** for polygon caps: `w ≤ τ_K(π/2)`. -/
theorem le_tauHθ_pi_div_two (hlt : ω < θ) (hK : IsPolyCapθ θ ω Θ K) (hC : topC θ ω ∈ K) {g : ℝ}
    (hgR : g ≤ cornerR θ K 0) (hg : ∀ t ∈ Θ, g ≤ gapWθ θ K t) :
    g ≤ tauHθ θ ω Θ hP.nonempty (supportFn K) (π / 2) := by
  have hA : actFθ θ ω (supportFn K) (π / 2) = Ici 0 :=
    actFθ_pi_div_two hP hlt hK.1.supp_end hK.1.supp_top
  have hR : actRθ θ Θ hP.nonempty (supportFn K) (π / 2) ∩ posRθ θ ω Θ hP.nonempty (supportFn K)
      = ∅ := actRθ_pi_div_two_inter_posRθ hP.nonempty hK.1.supp_top
  have hU := measureReal_Ici_inter_posUθ hP hlt hK hC
  have hsub : Ici (0 : ℝ) ∩ posRθ θ ω Θ hP.nonempty (supportFn K) ⊆ Ico 0 (cornerR θ K 0 - g) :=
    fun x hx => ⟨hx.1, Ici_inter_posRθ_subset hP hK hg hx⟩
  have hle : volume.real (Ici (0 : ℝ) ∩ posRθ θ ω Θ hP.nonempty (supportFn K)) ≤
      cornerR θ K 0 - g := by
    refine le_trans (measureReal_mono hsub measure_Ico_lt_top.ne) ?_
    rw [Real.volume_real_Ico_of_le (by linarith), sub_zero]
  rw [tauHθ, hA, hR, measureReal_empty, sin_pi_div_two, div_one, hU]
  linarith

/-! ## The top edge -/

omit hP in
lemma le_lineFn_of_mem_Iccθ {s c y a b x : ℝ} (hs : 0 < sin s) (ha : y ≤ lineFn s c a)
    (hb : y ≤ lineFn s c b) (hx : x ∈ Icc a b) : y ≤ lineFn s c x :=
  Sofa.le_lineFn_of_mem_Icc hs ha hb hx

lemma one_le_roofUθ_of_mem_Icc {h : ℝ → ℝ} {a b x : ℝ} (ha : 1 ≤ roofUθ θ ω Θ h a)
    (hb : 1 ≤ roofUθ θ ω Θ h b) (hx : x ∈ Icc a b) : 1 ≤ roofUθ θ ω Θ h x := by
  rw [roofUθ, Finset.le_inf'_iff]
  intro s hs
  exact le_lineFn_of_mem_Iccθ (hP.sin_pos hs)
    (le_trans ha (Finset.inf'_le (fun s => lineFn s (h s) a) hs))
    (le_trans hb (Finset.inf'_le (fun s => lineFn s (h s) b) hs)) hx


omit hP in
lemma roofUθ_le_one {h : ℝ → ℝ} (h2 : h (π / 2) = 1) (x : ℝ) : roofUθ θ ω Θ h x ≤ 1 := by
  have hle := Finset.inf'_le (fun s => lineFn s (h s) x) (mem_diamondθFin_of_fan
    (pi_div_two_mem_fanθFin θ ω) (Θ := Θ))
  simp only [lineFn_pi_div_twoθ, h2] at hle
  exact hle

/-- The top edge of a polygon cap containing `C` reaches at least `σ_K({π/2})` to the left of
`C`. -/
theorem pt_one_mem_of_mem_Iccθ (hlt : ω < θ) (hK : IsPolyCapθ θ ω Θ K) (hC : topC θ ω ∈ K)
    {x : ℝ} (hx : x ∈ Icc (tan ((θ - ω) / 2) - sigmaHθ θ ω Θ (supportFn K) (π / 2))
      (tan ((θ - ω) / 2))) : pt x 1 ∈ K := by
  classical
  have hs := hP.setup
  have hsε := hs.sin_ε_pos_of_lt hlt
  have hcε := hs.cos_ε_pos
  have h1 : supportFn K (al θ ω) = 1 := hK.1.supp_end
  have h2 : supportFn K (π / 2) = 1 := hK.1.supp_top
  have hcapH : capHθ θ ω Θ (supportFn K) = K := capH_supportFnθ hP hK
  set b : ℝ := tan ((θ - ω) / 2) with hb
  set xC : ℝ := cornerL θ ω K 0 with hxC
  have hτ : b * sin (θ - ω) + cos (θ - ω) = 1 := by
    have := inner_topC_u_al hs
    rw [inner_u_al] at this
    simpa [topC] using this
  have hb0 : 0 ≤ b := (tan_half_eps_pos hs hlt).le
  have hxC0 : xC ≤ 0 := cornerL_zero_nonpos hP hlt hK.1 hC
  -- `−cot ε ≤ xC`
  have hxCle : -(cos (θ - ω) / sin (θ - ω)) ≤ xC := by
    have hL := hK.1.cornerL_mem hs
    have e0 := inner_cornerL_u_al θ ω K
    rw [inner_u_al] at e0
    have hy := (hK.1.subset_Pθ hL).1.2
    rw [neg_le, le_div_iff₀ hsε]
    nlinarith
  set A' : Set ℝ := {y | 1 ≤ roofUθ θ ω Θ (supportFn K) y} ∩ Icc xC b with hA'
  have hA'closed : IsClosed A' :=
    (isClosed_le continuous_const (continuous_roofUθ _)).inter isClosed_Icc
  have hbA : 1 ≤ roofUθ θ ω Θ (supportFn K) b := by
    have hmem : pt b 1 ∈ capHθ θ ω Θ (supportFn K) := by
      rw [hcapH]
      convert hC using 1
      ext i; fin_cases i <;> simp [topC, hb]
    have := hmem.2
    rwa [pt_zero, pt_one] at this
  have hbA' : b ∈ A' := ⟨hbA, ⟨by linarith, le_rfl⟩⟩
  have hA'bdd : BddBelow A' := ⟨xC, fun y hy => hy.2.1⟩
  have ha₀ : sInf A' ∈ A' := hA'closed.csInf_mem ⟨b, hbA'⟩ hA'bdd
  have hA'ord : A'.OrdConnected :=
    Set.OrdConnected.inter ⟨fun y hy z hz w hw => one_le_roofUθ_of_mem_Icc hP hy hz hw⟩
      ordConnected_Icc
  have hIcc : Icc (sInf A') b ⊆ A' := hA'ord.out ha₀ hbA'
  -- the top edge is contained in `A'`
  have hE : actUθ θ ω Θ (supportFn K) (π / 2) ∩ posUθ θ ω Θ (supportFn K) ⊆ A' := by
    rintro y ⟨hy1, hy2⟩
    simp only [actUθ, mem_ofPred_eq, lineFn_pi_div_twoθ, h2] at hy1
    have hyU : 1 ≤ roofUθ θ ω Θ (supportFn K) y := le_of_eq hy1.symm
    have hyf : floorFθ θ ω (supportFn K) y ≤ 1 := by
      have : floorFθ θ ω (supportFn K) y < roofUθ θ ω Θ (supportFn K) y := hy2
      linarith
    have hmem : pt y 1 ∈ K := by
      rw [← hcapH]
      exact ⟨by rw [pt_zero, pt_one]; exact hyf, by rw [pt_zero, pt_one]; exact hyU⟩
    have hle := (hK.1.subset_Pθ hmem).2.2
    rw [inner_u_al, pt_zero, pt_one] at hle
    rw [posU_eq_Iooθ hP hK] at hy2
    refine ⟨hyU, ⟨hy2.1.le, ?_⟩⟩
    nlinarith
  have hσ : sigmaHθ θ ω Θ (supportFn K) (π / 2) ≤ b - sInf A' := by
    have hsub : actUθ θ ω Θ (supportFn K) (π / 2) ∩ posUθ θ ω Θ (supportFn K) ⊆ Icc (sInf A') b :=
      fun y hy => ⟨csInf_le hA'bdd (hE hy), (hE hy).2.2⟩
    have hmono := measureReal_mono hsub (measure_Icc_lt_top (μ := volume) (a := sInf A') (b := b)).ne
    rw [Real.volume_real_Icc_of_le (ha₀.2.2)] at hmono
    rw [sigmaHθ, sin_pi_div_two, div_one]
    exact hmono
  have hxA' : x ∈ A' := hIcc ⟨by linarith [hx.1], hx.2⟩
  rw [← hcapH]
  refine ⟨?_, ?_⟩
  · rw [pt_zero, pt_one, floorFθ, Finset.sup'_le_iff, forall_fanFinθ]
    refine ⟨?_, ?_⟩
    · rw [h1, lineFn, cos_al, sin_al, div_le_iff₀ hcε]
      have hxge : -(cos (θ - ω) / sin (θ - ω)) ≤ x := le_trans hxCle hxA'.2.1
      have h3 := mul_le_mul_of_nonneg_right hxge hsε.le
      rw [neg_mul, div_mul_cancel₀ _ hsε.ne'] at h3
      linarith
    · rw [lineFn_pi_div_twoθ, h2]; norm_num
  · rw [pt_zero, pt_one]; exact hxA'.1

/-- **Theorem 11.2.2** for maximum polygon caps: if `0 ≤ g ≤ (V_R)_1` and `g ≤ w_K(t)` for all
`t ∈ Θ`, then the top edge contains `C − (g, 0)`. -/
theorem IsMaxPolyCapθ.mem_top_segment (hlt : ω < θ) (hK : IsMaxPolyCapθ θ ω Θ K) {g : ℝ}
    (hg0 : 0 ≤ g) (hgR : g ≤ cornerR θ K 0) (hg : ∀ t ∈ Θ, g ≤ gapWθ θ K t) :
    pt (tan ((θ - ω) / 2) - g) 1 ∈ K := by
  have hbal := IsMaxPolyCapθ.balanced hP hK
    (mem_diamondθFin_of_fan (pi_div_two_mem_fanθFin θ ω) (Θ := Θ))
  have hτ := le_tauHθ_pi_div_two hP hlt hK.1 hK.2.1 hgR hg
  refine pt_one_mem_of_mem_Iccθ hP hlt hK.1 hK.2.1 ⟨?_, by linarith⟩
  rw [hbal]
  linarith

end Graph

end AngledSofa.Acute

/-! ## Passing to the limit -/

namespace AngledSofa.Acute

variable {θ ω : ℝ} {K : Set ℝ²}

theorem continuous_pt_sub_one (c : ℝ) : Continuous (fun y : ℝ => pt (c - y) 1) :=
  Sofa.continuous_pt_sub c

theorem pt_tan_one_eq_topC (θ ω : ℝ) : pt (tan ((θ - ω) / 2)) 1 = topC θ ω := by
  ext i; fin_cases i <;> simp [topC]

/-- **Theorem 11.2.2** for balanced maximum caps, in segment form: if `0 ≤ g ≤ w_K(t)` for all
`t ∈ (0, ω)`, i.e. `0 ≤ g ≤ w°_K`, then the top edge contains `C − (g, 0)`. -/
theorem IsBalancedMaxCapθ.mem_top_segment (hs : Setup θ ω) (hlt : ω < θ)
    (hK : IsBalancedMaxCapθ θ ω K) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) : pt (tan ((θ - ω) / 2) - g) 1 ∈ K := by
  obtain ⟨hcap, n, Ks, -, hn, hmax, hlim⟩ := hK
  have hP : ∀ i, PolySetupθ θ ω (uniformAngles ω (n i)) :=
    fun i => ⟨hs, uniformAngles_isAngleSet hs.ω_pos (hn i).1⟩
  have hsθ := hs.sin_pos
  have hsε := hs.sin_ε_pos_of_lt hlt
  have hgR : g ≤ cornerR θ K 0 := hcap.le_cornerR_of_le_gapWθ hs hlt hg
  set L : ℝ := 1 / sin θ + 1 / sin (θ - ω) with hL
  have hL0 : 0 < L := by positivity
  have key : ∀ g' : ℝ, 0 ≤ g' → g' < g → pt (tan ((θ - ω) / 2) - g') 1 ∈ K := by
    intro g' hg'0 hg'
    refine Sofa.mem_of_eventually_mem hcap.isCompact hcap.nonempty
      (fun i => (hmax i).1.1.isCompact) (fun i => (hmax i).1.1.nonempty) hlim ?_
    have hc : Tendsto (fun i => L * Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) := by
      simpa using hlim.const_mul L
    filter_upwards [hc.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < g - g'))]
      with i hi
    have hKi := (hmax i).1.1
    have hd0 : 0 ≤ Metric.hausdorffDist (Ks i) K := Metric.hausdorffDist_nonneg
    refine IsMaxPolyCapθ.mem_top_segment (hP i) hlt (hmax i) hg'0 ?_ ?_
    · have h0 := abs_le.1 (abs_supportFn_sub_le_hausdorffDist hKi.isCompact hcap.isCompact
        hKi.nonempty hcap.nonempty (al θ 0))
      have e : cornerR θ (Ks i) 0 - cornerR θ K 0 =
          (supportFn (Ks i) (al θ 0) - supportFn K (al θ 0)) / sin θ := by
        simp only [cornerR_zero]; field_simp
      have hq : |(supportFn (Ks i) (al θ 0) - supportFn K (al θ 0)) / sin θ| ≤
          Metric.hausdorffDist (Ks i) K / sin θ := by
        rw [abs_div, abs_of_pos hsθ]
        exact div_le_div_of_nonneg_right (abs_supportFn_sub_le_hausdorffDist hKi.isCompact
          hcap.isCompact hKi.nonempty hcap.nonempty _) hsθ.le
      have hq' := (abs_le.1 hq).1
      have hle : Metric.hausdorffDist (Ks i) K / sin θ ≤ L * Metric.hausdorffDist (Ks i) K := by
        rw [hL, add_mul, div_eq_mul_one_div, mul_comm]
        have : 0 ≤ 1 / sin (θ - ω) * Metric.hausdorffDist (Ks i) K := by positivity
        linarith
      linarith
    · intro t ht
      have ht' := (hP i).mem_Θ ht
      have h1 := (abs_le.1 (abs_gapWθ_sub_le hs hlt hKi.isCompact hcap.isCompact hKi.nonempty
        hcap.nonempty ⟨ht'.1.le, ht'.2.le⟩)).1
      have h2 := hg t ht'
      linarith
  rcases eq_or_lt_of_le hg0 with h0 | h0
  · rw [← h0, sub_zero, pt_tan_one_eq_topC]; exact topC_mem hs hcap hlt
  have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ => g - g * (1 / ((m : ℝ) + 1))) atTop (𝓝 g) := by
    simpa using tendsto_const_nhds.sub (h1.const_mul g)
  have htend : Tendsto (fun m : ℕ => pt (tan ((θ - ω) / 2) - (g - g * (1 / ((m : ℝ) + 1)))) 1)
      atTop (𝓝 (pt (tan ((θ - ω) / 2) - g) 1)) :=
    ((continuous_pt_sub_one _).tendsto g).comp h2
  refine hcap.isCompact.isClosed.mem_of_tendsto htend ?_
  filter_upwards with m
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))]
  have hmpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  exact key _ (by nlinarith) (by nlinarith)

end AngledSofa.Acute
