import SofaProof.Acute.RotationSideLength
import SofaProof.Paper.Ch05_L533

/-!
# Lemma 11.2.1: the side-length inequality, in its infimum form

**Lemma 11.2.1.** If `d_H(K, K′) = η`, then `|w°_K − w°_{K′}| ≤ (1/sin ε + 1/sin θ) η`.

Here (Section 11.2.1), for an ω-cap `K` with `0 < ω < θ`, `ε = θ − ω`, and `t ∈ [0, ω]`,
`w_K(t) = (V_R − X_α(t))₁ = (V_R)₁ − (a(t) − 1)/sin(θ − t)` (`Acute.gapWθ`) and
`w°_K = inf_{t ∈ (0, ω)} w_K(t)` (`Paper.gapWInfθ`). On the reflected floor `ℓ_ε`, `z_K(t)` is the
distance from `Z_β(t)` (the point of the inner `β`-line at `t` on `ℓ_ε`) to `V_L` along `ℓ_ε`, and
`z°_K = inf_{t ∈ (0, ω)} z_K(t)`.

## The function `z_K`

Parametrize `ℓ_ε = {p · n_ε = 0}`, `n_ε = u_{α(ω)} = (sin ε, cos ε)`, by `r ↦ r d` with
`d = (−cos ε, sin ε)`, so that `r > 0` is the side of `V_L`. Since `d · u_β(t) = sin(ε + t)`, the
inner `β`-line `{p · u_β(t) = b(t) − 1}` meets `ℓ_ε` at `r = (b(t) − 1)/sin(ε + t)`, and
`V_L`, which
lies on `ℓ_ε` and on the support line at `β(ω)` (Lemma 5.3.2(d)), is at `r = b(ω)/sin θ`. Hence
`z_K(t) = b(ω)/sin θ − (b(t) − 1)/sin(θ − ω + t)` (`Paper.gapZθ`). The points are
`Paper.zetaβθ` (on `ℓ_ε` and on the inner `β`-line: `zetaβθ_mem_ell`, `inner_zetaβθ_u_be`) and
`Acute.cornerL` (`cornerL_eq_smul`: it is `(b(ω)/sin θ) d`). By Lemma 5.3.3,
`z_K(t) = w_{RK}(ω − t)`
(`gapZθ_eq_gapWθ_mirror`), which is how Theorem 11.2.2 transfers the first side bound to the second.

## Main statements

* `Paper.lemma1121`: `|w°_K − w°_{K′}| ≤ (1/sin ε + 1/sin θ) d_H(K, K′)`.
* `Paper.lemma1121_z`: `|z°_K − z°_{K′}| ≤ (1/sin ε + 1/sin θ) d_H(K, K′)`.
* `Paper.abs_gapZθ_sub_le`: the pointwise bound for `z` (the pointwise bound for `w` is
  `Acute.abs_gapWθ_sub_le`).

The range is that of Chapter 11, `Setup θ ω` (`0 < ω ≤ θ ≤ π/2`) with `ω < θ`. The bounds hold for
all nonempty compact `K, K′` (not only ω-caps); only the support functions enter.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

/-- `w°_K = inf_{t ∈ (0, ω)} w_K(t)` (Section 11.2.1). -/
def gapWInfθ (θ ω : ℝ) (K : Set ℝ²) : ℝ := ⨅ t : Ioo 0 ω, gapWθ θ K t

/-- `z_K(t) = b(ω)/sin θ − (b(t) − 1)/sin(θ − ω + t)`: the distance along `ℓ_ε` from the point
`Z_β(t)` of the inner `β`-line on `ℓ_ε` to `V_L` (Section 11.2.1; see the module docstring). -/
def gapZθ (θ ω : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ :=
  supportFn K (be ω) / sin θ - (supportFn K (be t) - 1) / sin (θ - ω + t)

/-- `z°_K = inf_{t ∈ (0, ω)} z_K(t)` (Section 11.2.1). -/
def gapZInfθ (θ ω : ℝ) (K : Set ℝ²) : ℝ := ⨅ t : Ioo 0 ω, gapZθ θ ω K t

/-- The direction `d = (−cos ε, sin ε)` of `ℓ_ε` toward `V_L`. -/
def ellDirθ (θ ω : ℝ) : ℝ² := !₂[-cos (θ - ω), sin (θ - ω)]

/-- `Z_β(t) = ((b(t) − 1)/sin(ε + t)) d`, the point of the inner `β`-line at `t` on `ℓ_ε`. -/
def zetaβθ (θ ω : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² :=
  ((supportFn K (be t) - 1) / sin (θ - ω + t)) • ellDirθ θ ω

theorem inner_ellDirθ_u_al (θ ω : ℝ) : ⟪ellDirθ θ ω, u (al θ ω)⟫ = 0 := by
  rw [inner_u_al]; simp [ellDirθ]; ring

theorem inner_ellDirθ_u_be (θ ω t : ℝ) : ⟪ellDirθ θ ω, u (be t)⟫ = sin (θ - ω + t) := by
  rw [inner_u_be]; simp [ellDirθ]; rw [sin_add]; ring

/-- `Z_β(t)` lies on `ℓ_ε`. -/
theorem zetaβθ_mem_ell (θ ω : ℝ) (K : Set ℝ²) (t : ℝ) : ⟪zetaβθ θ ω K t, u (al θ ω)⟫ = 0 := by
  rw [zetaβθ, inner_smul_left, inner_ellDirθ_u_al]; simp

/-- `Z_β(t)` lies on the inner `β`-line at `t`, when `sin(θ − ω + t) ≠ 0`. -/
theorem inner_zetaβθ_u_be {θ ω t : ℝ} (h : sin (θ - ω + t) ≠ 0) (K : Set ℝ²) :
    ⟪zetaβθ θ ω K t, u (be t)⟫ = supportFn K (be t) - 1 := by
  rw [zetaβθ, inner_smul_left, inner_ellDirθ_u_be]; simp; field_simp

/-- `V_L = (b(ω)/sin θ) d`. -/
theorem cornerL_eq_smul (θ ω : ℝ) (K : Set ℝ²) :
    cornerL θ ω K = (supportFn K (be ω) / sin θ) • ellDirθ θ ω := by
  have h := (supportFn_mirrorθ_al_be (θ := θ) (ω := ω) K 0).1
  rw [sub_zero, al_zero] at h
  simp only [mirrorθ] at h
  have e1 : cos (al θ ω + π / 2) = -cos (θ - ω) := by
    rw [show al θ ω + π / 2 = π - (θ - ω) by simp only [al]; ring, cos_pi_sub]
  have e2 : sin (al θ ω + π / 2) = sin (θ - ω) := by
    rw [show al θ ω + π / 2 = π - (θ - ω) by simp only [al]; ring, sin_pi_sub]
  ext i
  fin_cases i
  · simp only [cornerL, mirrorθ, cornerR, ellDirθ]
    simp [h, e1]
  · simp only [cornerL, mirrorθ, cornerR, ellDirθ]
    simp [h, e2]

/-- `z_K(t)` is the signed distance from `Z_β(t)` to `V_L` along `ℓ_ε` (in the direction `d`). -/
theorem gapZθ_eq_inner (θ ω : ℝ) (K : Set ℝ²) (t : ℝ) :
    gapZθ θ ω K t = ⟪cornerL θ ω K - zetaβθ θ ω K t, ellDirθ θ ω⟫ := by
  have hd : ⟪ellDirθ θ ω, ellDirθ θ ω⟫ = 1 := by
    rw [Sofa.inner_eq]
    simp [ellDirθ]
    nlinarith [sin_sq_add_cos_sq (θ - ω)]
  rw [cornerL_eq_smul, zetaβθ, ← sub_smul, inner_smul_left, hd, gapZθ]
  simp

/-- By Lemma 5.3.3, `z_K(t) = w_{RK}(ω − t)`. -/
theorem gapZθ_eq_gapWθ_mirror (θ ω : ℝ) (K : Set ℝ²) (t : ℝ) :
    gapZθ θ ω K t = gapWθ θ (mirrorθ θ ω '' K) (ω - t) := by
  rw [gapZθ, gapWθ, cornerR_zero, (supportFn_mirrorθ_al_be (θ := θ) (ω := ω) K 0).1,
    (supportFn_mirrorθ_al_be (θ := θ) (ω := ω) K (ω - t)).1, sub_zero, sub_sub_cancel,
    show θ - (ω - t) = θ - ω + t by ring]

/-- `z°_K = w°_{RK}`. -/
theorem gapZInfθ_eq_gapWInfθ_mirror {θ ω : ℝ} (K : Set ℝ²) :
    gapZInfθ θ ω K = gapWInfθ θ ω (mirrorθ θ ω '' K) := by
  rw [gapZInfθ, gapWInfθ]
  let e : Ioo (0 : ℝ) ω ≃ Ioo (0 : ℝ) ω :=
    { toFun := fun t => ⟨ω - t, by linarith [t.2.2], by linarith [t.2.1]⟩
      invFun := fun t => ⟨ω - t, by linarith [t.2.2], by linarith [t.2.1]⟩
      left_inv := fun t => by ext; simp
      right_inv := fun t => by ext; simp }
  rw [← e.iInf_comp]
  congr 1
  ext t
  simp only [e, Equiv.coe_fn_mk]
  rw [gapZθ_eq_gapWθ_mirror, sub_sub_cancel]

/-- `|inf f − inf g| ≤ C` when `|f − g| ≤ C` pointwise and both are bounded below. -/
theorem abs_iInf_sub_iInf_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {C : ℝ}
    (hf : BddBelow (range f)) (hg : BddBelow (range g)) (h : ∀ i, |f i - g i| ≤ C) :
    |(⨅ i, f i) - ⨅ i, g i| ≤ C := by
  rw [abs_sub_le_iff]
  constructor
  · have : (⨅ i, f i) - C ≤ ⨅ i, g i := le_ciInf fun i => by
      have := ciInf_le hf i
      have := (abs_le.1 (h i)).2
      linarith
    linarith
  · have : (⨅ i, g i) - C ≤ ⨅ i, f i := le_ciInf fun i => by
      have := ciInf_le hg i
      have := (abs_le.1 (h i)).1
      linarith
    linarith

variable {θ ω : ℝ}

/-- `t ↦ w_K(t)` is bounded below on `(0, ω)` (it is continuous on `[0, ω]`). -/
theorem bddBelow_gapWθ (hs : Setup θ ω) (hlt : ω < θ) {K : Set ℝ²} (hK : IsCompact K)
    (hne : K.Nonempty) : BddBelow (range fun t : Ioo 0 ω => gapWθ θ K t) := by
  have hc : ContinuousOn (gapWθ θ K) (Icc 0 ω) := by
    refine continuousOn_const.sub (ContinuousOn.div ?_ (by fun_prop) fun t ht => ?_)
    · exact (((continuous_supportFn hK hne).comp (continuous_add_const _)).sub
        continuous_const).continuousOn
    · exact (lt_of_lt_of_le (hs.sin_ε_pos_of_lt hlt) (hs.sin_ε_le_sin_sub ht)).ne'
  obtain ⟨m, hm⟩ := (isCompact_Icc.bddBelow_image hc)
  refine ⟨m, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hm ⟨t, Ioo_subset_Icc_self t.2, rfl⟩

/-- **Lemma 11.2.1** (infimum form): `|w°_K − w°_{K′}| ≤ (1/sin ε + 1/sin θ) d_H(K, K′)`. -/
theorem lemma1121 (hs : Setup θ ω) (hlt : ω < θ) {K K' : Set ℝ²} (hK : IsCompact K)
    (hK' : IsCompact K') (hne : K.Nonempty) (hne' : K'.Nonempty) :
    |gapWInfθ θ ω K - gapWInfθ θ ω K'| ≤
      (1 / sin (θ - ω) + 1 / sin θ) * Metric.hausdorffDist K K' := by
  have : Nonempty (Ioo (0 : ℝ) ω) := ⟨⟨ω / 2, by linarith [hs.ω_pos], by linarith [hs.ω_pos]⟩⟩
  rw [add_comm (1 / sin (θ - ω))]
  exact abs_iInf_sub_iInf_le (bddBelow_gapWθ hs hlt hK hne) (bddBelow_gapWθ hs hlt hK' hne')
    fun t => abs_gapWθ_sub_le hs hlt hK hK' hne hne' (Ioo_subset_Icc_self t.2)

/-- `sin ε ≤ sin(θ − ω + t)` for `t ∈ [0, ω]`. -/
theorem sin_ε_le_sin_add_of_setup (hs : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    sin (θ - ω) ≤ sin (θ - ω + t) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.ω_le, hs.θ_le, pi_pos])
    (by linarith [ht.2, hs.θ_le]) (by linarith [ht.1])

/-- The pointwise bound for `z`: `|z_K(t) − z_{K′}(t)| ≤ (1/sin θ + 1/sin ε) d_H(K, K′)`. -/
theorem abs_gapZθ_sub_le (hs : Setup θ ω) (hlt : ω < θ) {K K' : Set ℝ²} (hK : IsCompact K)
    (hK' : IsCompact K') (hne : K.Nonempty) (hne' : K'.Nonempty) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    |gapZθ θ ω K t - gapZθ θ ω K' t| ≤
      (1 / sin θ + 1 / sin (θ - ω)) * Metric.hausdorffDist K K' := by
  have hsθ := hs.sin_pos
  have hsε := hs.sin_ε_pos_of_lt hlt
  have hst := sin_ε_le_sin_add_of_setup hs ht
  have hst0 : 0 < sin (θ - ω + t) := lt_of_lt_of_le hsε hst
  set d := Metric.hausdorffDist K K'
  have hd0 : 0 ≤ d := Metric.hausdorffDist_nonneg
  have hkey : gapZθ θ ω K t - gapZθ θ ω K' t =
      (supportFn K (be ω) - supportFn K' (be ω)) / sin θ -
        (supportFn K (be t) - supportFn K' (be t)) / sin (θ - ω + t) := by
    simp only [gapZθ]; field_simp; ring
  have hq1 : |(supportFn K (be ω) - supportFn K' (be ω)) / sin θ| ≤ d / sin θ := by
    rw [abs_div, abs_of_pos hsθ]
    exact div_le_div_of_nonneg_right (abs_supportFn_sub_le_hausdorffDist hK hK' hne hne' _)
      hsθ.le
  have hq2 : |(supportFn K (be t) - supportFn K' (be t)) / sin (θ - ω + t)| ≤
      d / sin (θ - ω) := by
    rw [abs_div, abs_of_pos hst0]
    exact div_le_div₀ hd0 (abs_supportFn_sub_le_hausdorffDist hK hK' hne hne' _) hsε hst
  have e : (1 / sin θ + 1 / sin (θ - ω)) * d = d / sin θ + d / sin (θ - ω) := by ring
  rw [hkey, e]
  exact (abs_sub _ _).trans (add_le_add hq1 hq2)

/-- `t ↦ z_K(t)` is bounded below on `(0, ω)`. -/
theorem bddBelow_gapZθ (hs : Setup θ ω) (hlt : ω < θ) {K : Set ℝ²} (hK : IsCompact K)
    (hne : K.Nonempty) : BddBelow (range fun t : Ioo 0 ω => gapZθ θ ω K t) := by
  have hc : ContinuousOn (gapZθ θ ω K) (Icc 0 ω) := by
    refine continuousOn_const.sub (ContinuousOn.div ?_ (by fun_prop) fun t ht => ?_)
    · exact (((continuous_supportFn hK hne).comp (continuous_add_const _)).sub
        continuous_const).continuousOn
    · exact (lt_of_lt_of_le (hs.sin_ε_pos_of_lt hlt) (sin_ε_le_sin_add_of_setup hs ht)).ne'
  obtain ⟨m, hm⟩ := (isCompact_Icc.bddBelow_image hc)
  refine ⟨m, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hm ⟨t, Ioo_subset_Icc_self t.2, rfl⟩

/-- **Lemma 11.2.1**, `z` version: `|z°_K − z°_{K′}| ≤ (1/sin ε + 1/sin θ) d_H(K, K′)`. -/
theorem lemma1121_z (hs : Setup θ ω) (hlt : ω < θ) {K K' : Set ℝ²} (hK : IsCompact K)
    (hK' : IsCompact K') (hne : K.Nonempty) (hne' : K'.Nonempty) :
    |gapZInfθ θ ω K - gapZInfθ θ ω K'| ≤
      (1 / sin (θ - ω) + 1 / sin θ) * Metric.hausdorffDist K K' := by
  have : Nonempty (Ioo (0 : ℝ) ω) := ⟨⟨ω / 2, by linarith [hs.ω_pos], by linarith [hs.ω_pos]⟩⟩
  rw [add_comm (1 / sin (θ - ω))]
  exact abs_iInf_sub_iInf_le (bddBelow_gapZθ hs hlt hK hne) (bddBelow_gapZθ hs hlt hK' hne')
    fun t => abs_gapZθ_sub_le hs hlt hK hK' hne hne' (Ioo_subset_Icc_self t.2)

/-- `w°_K` is a lower bound of `w_K` on `(0, ω)`, and the largest one. -/
theorem gapWInfθ_le (hs : Setup θ ω) (hlt : ω < θ) {K : Set ℝ²} (hK : IsCompact K)
    (hne : K.Nonempty) {t : ℝ} (ht : t ∈ Ioo 0 ω) : gapWInfθ θ ω K ≤ gapWθ θ K t :=
  ciInf_le (bddBelow_gapWθ hs hlt hK hne) ⟨t, ht⟩

theorem le_gapWInfθ (hs : Setup θ ω) {K : Set ℝ²} {g : ℝ} (hg : ∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) :
    g ≤ gapWInfθ θ ω K := by
  have : Nonempty (Ioo (0 : ℝ) ω) := ⟨⟨ω / 2, by linarith [hs.ω_pos], by linarith [hs.ω_pos]⟩⟩
  exact le_ciInf fun t => hg t t.2

end AngledSofa.Paper
