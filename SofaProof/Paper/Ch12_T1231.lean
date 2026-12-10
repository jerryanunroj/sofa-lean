import SofaProof.Paper.Ch12_L1222
import SofaProof.Paper.Ch07_R744
import SofaProof.Paper.Ch07_P732C1

/-!
# Theorem 12.3.1 (injectivity and side lengths) and Corollary 12.3.3 (the rotation step)

Fix `0 < ω ≤ θ ≤ π/2` (`Acute.Setup θ ω`), `ε = θ − ω`.

**Theorem 12.3.1 (Injectivity and side lengths).** Every maximizer `K*` satisfies the curvature
bounds of Proposition 7.3.2 and the strict arm bounds of Theorem 7.4.3. In particular it
satisfies (WI). If `ω < θ` it also satisfies
`σ_{K*}({π/2}) ≥ w°_{K*}`, `σ_{K*}({π/2 − ε}) ≥ z°_{K*}`.

**Corollary 12.3.3 (The rotation step).** Let `0 < θ ≤ π/2`. Suppose that `S` rotates by
`0 < ω < θ` in standard position and has area `µ(θ)`. Then a rotation of `S` by `ε = θ − ω`
followed by a translation gives a copy `S'` in standard position for a full turn. Its cap `K'`
satisfies `S' ⊆ K' ∖ N(K')`, `N(K') ⊆ K'`, `A(K') = µ(θ)`.

## Conventions

* A maximizer is `Acute.IsMaxCapθ θ ω K` (Definition 12.2.1, `isMaxCapθ_iff_muOmega`).
* "The curvature bounds of Proposition 7.3.2" are all its conclusions for `K*`: `K*` is a limit
  of polygon caps on refining dyadic meshes with vanishing total defect
  (`Acute.IsDefectLimit`, the hypothesis of Proposition 7.3.2), the density bounds
  (`Acute.DensityBounds`, part of `Acute.CurvBounds`) and the `C¹` regularity of `y_K` and
  `q_K` with the derivatives of Lemma 7.1.1 (`prop732_contDiffOn_outerC`,
  `prop732_contDiffOn_innerC`). The strict arm bounds of Theorem 7.4.3 are the other fields of
  `Acute.CurvBounds`; (WI) is `Acute.WIθ θ ω K` (Remark 7.4.4).
* `w_K(t)` is `Acute.gapWθ θ K t` (Section 11.2.1) and `w°_K = inf_{t ∈ (0, ω)} w_K(t)` is
  `wGapInf θ ω K`. `z_K(t)`, the distance from `Z_β(t)` to `V_L` along `ℓ_ε`, is `zGapθ θ ω K t`:
  on `ℓ_ε = {p · n_ε = 0}` with direction `u_{π−ε}`, `V_L` lies on `{p · u_{β(ω)} = b(ω)}` at
  distance `b(ω)/sin θ` from `O`, and `Z_β(t)` on `{p · u_{β(t)} = b(t) − 1}` at distance
  `(b(t) − 1)/sin(ε + t)`. `z°_K = inf_{t ∈ (0, ω)} z_K(t)` is `zGapInf θ ω K`. By Lemma 5.3.3,
  `z_K(t) = w_{RK}(ω − t)` (`zGapθ_eq_gapWθ_mirror`).
* `σ_K` is sofa-formal's surface area measure `sigmaK K`, `σ_K({φ})` the length of the edge
  `e_K(φ)` (`sigmaK_singleton`). We also give the segment forms used later: the top edge
  contains `C − (g, 0)` and the right edge contains `C + g (cos ε, −sin ε)`, `C = (tan(ε/2), 1)`,
  for every `0 ≤ g ≤ w°` (resp. `z°`).
* Corollary 12.3.3: `R_ε` is `Sofa.rot (θ − ω)`; the cap of `S'` is `Acute.capOf θ θ S'`,
  its niche `Acute.nicheθ θ θ`, `A` is `Acute.areaθ θ θ`, and `µ(θ)` is
  `(sofaConstant θ).toReal` (finite, `sofaConstant_ne_top_acute`).

## The corner lemma without normalization

`Acute.corner_of_side` (Theorem 11.2.3) assumes the normalization `(V_R(RK))_1 ≤ (V_R(K))_1`;
`Acute.cor1233` therefore composes with the reflection `R` when it fails. As in the printed
proof of Theorem 11.2.3 ("If we reflected `K` in Step 1, reflect back using `RΔ_ε = Δ_ε`"),
the cut `A₁A₂` is symmetric under `R`, so the conclusion holds without the normalization:
`corner_rot_of_side`. This gives the printed motion (a rotation by `+ε` followed by a
translation).

## Main statements

* `thm1231_full`: **Theorem 12.3.1** as printed.
* `corner_rot_of_side`: Theorem 11.2.3, last sentence, without the normalization.
* `cor1233_full`: **Corollary 12.3.3** as printed.
-/

noncomputable section

open Real Set MeasureTheory Filter Topology Sofa
open scoped RealInnerProductSpace ENNReal

namespace AngledSofa.Paper

open AngledSofa.Acute

variable {θ ω : ℝ} {K : Set ℝ²}

/-! ## The gaps `w` and `z` -/

/-- `w°_K = inf_{t ∈ (0, ω)} w_K(t)` (Section 11.2.1). -/
def wGapInf (θ ω : ℝ) (K : Set ℝ²) : ℝ := sInf (gapWθ θ K '' Ioo 0 ω)

/-- `z_K(t)`, the distance from `Z_β(t)` (the point of the inner `β`-line on `ℓ_ε`) to `V_L`
along `ℓ_ε` (Section 11.2.1): `b(ω)/sin θ − (b(t) − 1)/sin(ε + t)`. -/
def zGapθ (θ ω : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ :=
  supportFn K (be ω) / sin θ - (supportFn K (be t) - 1) / sin (θ - ω + t)

/-- `z°_K = inf_{t ∈ (0, ω)} z_K(t)` (Section 11.2.1). -/
def zGapInf (θ ω : ℝ) (K : Set ℝ²) : ℝ := sInf (zGapθ θ ω K '' Ioo 0 ω)

/-- `z_K(t) = w_{RK}(ω − t)` (Lemma 5.3.3). -/
theorem zGapθ_eq_gapWθ_mirror (θ ω : ℝ) (K : Set ℝ²) (t : ℝ) :
    zGapθ θ ω K t = gapWθ θ (mirrorθ θ ω '' K) (ω - t) := by
  rw [zGapθ, gapWθ, cornerR_zero, supportFn_mirrorθ, supportFn_mirrorθ]
  have e1 : al θ ω + π / 2 - al θ 0 = be ω := by simp only [al, be]; ring
  have e2 : al θ ω + π / 2 - al θ (ω - t) = be t := by simp only [al, be]; ring
  rw [e1, e2, show θ - (ω - t) = θ - ω + t by ring]

theorem gapWθ_nonneg (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K) {t : ℝ}
    (ht : t ∈ Ioo 0 ω) : 0 ≤ gapWθ θ K t :=
  (Real.sqrt_nonneg _).trans (hK.chord_le_gapWθ hs hlt ht)

theorem zGapθ_nonneg (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K) {t : ℝ}
    (ht : t ∈ Ioo 0 ω) : 0 ≤ zGapθ θ ω K t := by
  rw [zGapθ_eq_gapWθ_mirror]
  exact gapWθ_nonneg hs hlt hK.image_mirrorθ ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem wGapInf_le (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K) {t : ℝ}
    (ht : t ∈ Ioo 0 ω) : wGapInf θ ω K ≤ gapWθ θ K t :=
  csInf_le ⟨0, by rintro _ ⟨s, hs', rfl⟩; exact gapWθ_nonneg hs hlt hK hs'⟩ ⟨t, ht, rfl⟩

theorem zGapInf_le (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K) {t : ℝ}
    (ht : t ∈ Ioo 0 ω) : zGapInf θ ω K ≤ zGapθ θ ω K t :=
  csInf_le ⟨0, by rintro _ ⟨s, hs', rfl⟩; exact zGapθ_nonneg hs hlt hK hs'⟩ ⟨t, ht, rfl⟩

theorem wGapInf_nonneg (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K) :
    0 ≤ wGapInf θ ω K :=
  le_csInf ((nonempty_Ioo.2 hs.ω_pos).image _) (by
    rintro _ ⟨s, hs', rfl⟩; exact gapWθ_nonneg hs hlt hK hs')

theorem zGapInf_nonneg (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K) :
    0 ≤ zGapInf θ ω K :=
  le_csInf ((nonempty_Ioo.2 hs.ω_pos).image _) (by
    rintro _ ⟨s, hs', rfl⟩; exact zGapθ_nonneg hs hlt hK hs')

/-! ## Edge lengths -/

/-- Two points `p, q` of the edge `e_K(t)` give `σ_K({t}) ≥ ⟪p − q, v_t⟫`. -/
theorem ofReal_le_sigmaK_singleton (hK : IsCompact K) {t : ℝ} {p q : ℝ²} (hp : p ∈ K)
    (hq : q ∈ K) (hpt : ⟪p, u t⟫ = supportFn K t) (hqt : ⟪q, u t⟫ = supportFn K t) :
    ENNReal.ofReal ⟪p - q, v t⟫ ≤ sigmaK K {t} := by
  have hne : K.Nonempty := ⟨p, hp⟩
  rw [sigmaK_singleton hK hne]
  refine ENNReal.ofReal_le_ofReal ?_
  have hE := isCompact_edge hK t
  have hpE : p ∈ edge K t := ⟨hp, hpt⟩
  have hqE : q ∈ edge K t := ⟨hq, hqt⟩
  have h1 := le_supportFn hE hpE (t + π / 2)
  have h2 := le_supportFn hE hqE (t + π / 2 + π)
  rw [u_add_pi_div_two] at h1
  rw [u_add_pi, u_add_pi_div_two, inner_neg_right] at h2
  simp only [edgeLength, edgeMax, edgeMin, inner_sub_left]
  linarith

/-- The point `C + g (cos ε, −sin ε)` of `ℓ = {p · n_ε = 1}` is the mirror image of `C − (g, 0)`. -/
theorem mirrorθ_pt (hs : Setup θ ω) (hlt : ω < θ) (g : ℝ) :
    mirrorθ θ ω (pt (tan ((θ - ω) / 2) - g) 1) =
      pt (tan ((θ - ω) / 2) + g * cos (θ - ω)) (1 - g * sin (θ - ω)) := by
  have hsε : sin (θ - ω) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_le, hs.ω_pos, pi_pos])).ne'
  have hτ := tan_half_mul_one_add_cos hsε
  have e : al θ ω + π / 2 = π - (θ - ω) := by simp only [al]; ring
  have hc : cos (al θ ω + π / 2) = -cos (θ - ω) := by rw [e, cos_pi_sub]
  have hsn : sin (al θ ω + π / 2) = sin (θ - ω) := by rw [e, sin_pi_sub]
  ext i
  fin_cases i
  · simp only [mirrorθ, mirror_coord_zero, pt_zero, pt_one, hc, hsn, Fin.zero_eta, Fin.isValue]
    linear_combination -hτ
  · simp only [mirrorθ, mirror_coord_one, pt_zero, pt_one, hc, hsn, Fin.mk_one, Fin.isValue]
    have h2 := sin_sq_add_cos_sq (θ - ω)
    have h3 : tan ((θ - ω) / 2) * sin (θ - ω) = 1 - cos (θ - ω) := by
      have h4 : (1 + cos (θ - ω)) ≠ 0 := by
        intro h0
        have : sin (θ - ω) ^ 2 = 0 := by nlinarith
        exact hsε (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
      have : tan ((θ - ω) / 2) * sin (θ - ω) * (1 + cos (θ - ω)) =
          (1 - cos (θ - ω)) * (1 + cos (θ - ω)) := by
        rw [mul_assoc, mul_comm (sin _), ← mul_assoc, hτ]; nlinarith
      exact mul_right_cancel₀ h4 this
    linear_combination h3

/-! ## Theorem 12.3.1 -/

/-- **Theorem 12.3.1 (Injectivity and side lengths)**, as printed, for `0 < ω ≤ θ ≤ π/2`.
Every maximizer `K*` is a cap as in Proposition 7.3.2 (a limit of polygon caps on refining
dyadic meshes with vanishing total defect, by Lemma 12.2.3 and Proposition 12.2.4) and
satisfies its curvature bounds (the density bounds and the `C¹` regularity of `y` and `q`), the
strict arm bounds of Theorem 7.4.3 (`Acute.CurvBounds`) and (WI). If `ω < θ` it also satisfies
`σ_{K*}({π/2}) ≥ w°_{K*}` and `σ_{K*}({π/2 − ε}) ≥ z°_{K*}`, together with the segment forms of
these two bounds. -/
theorem thm1231_full (hs : Setup θ ω) (hK : IsMaxCapθ θ ω K) :
    IsDefectLimit θ ω K ∧ CurvBounds θ ω K ∧
    (ContDiffOn ℝ 1 (outerC θ K) (Icc 0 ω) ∧
      ∀ t ∈ Icc 0 ω, derivWithin (outerC θ K) (Icc 0 ω) t =
        (sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFm θ K t • v (be t))) ∧
    (ContDiffOn ℝ 1 (innerC θ K) (Icc 0 ω) ∧
      ∀ t ∈ Icc 0 ω, derivWithin (innerC θ K) (Icc 0 ω) t =
        (sin θ)⁻¹ • ((armGp θ K t - tan (θ / 2)) • v (al θ t) +
          (armFm θ K t - tan (θ / 2)) • v (be t))) ∧
    WIθ θ ω K ∧
    (ω < θ →
      ENNReal.ofReal (wGapInf θ ω K) ≤ sigmaK K {π / 2} ∧
      ENNReal.ofReal (zGapInf θ ω K) ≤ sigmaK K {π / 2 - (θ - ω)} ∧
      (∀ g : ℝ, 0 ≤ g → (∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) →
        pt (tan ((θ - ω) / 2) - g) 1 ∈ K) ∧
      (∀ g : ℝ, 0 ≤ g → (∀ t ∈ Ioo 0 ω, g ≤ zGapθ θ ω K t) →
        pt (tan ((θ - ω) / 2) + g * cos (θ - ω)) (1 - g * sin (θ - ω)) ∈ K)) := by
  have hdl : IsDefectLimit θ ω K := thm1231Defect θ ω K hs hK
  have hcb : CurvBounds θ ω K := hdl.curvBounds (thm743_of (prop732_of prop732Sigma)) hs
  refine ⟨hdl, hcb, prop732_contDiffOn_outerC hs hcb.toDensityBounds,
    prop732_contDiffOn_innerC hs hcb.toDensityBounds, R744.remark744_wi_of_curvBounds hs hcb,
    fun hlt => ?_⟩
  have hcap := hK.1
  have hKc := hcap.isCompact
  -- the segment forms (Theorem 11.2.2 for limits, applied to `K` and to `RK`)
  have hw : ∀ g : ℝ, 0 ≤ g → (∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) →
      pt (tan ((θ - ω) / 2) - g) 1 ∈ K := fun g hg0 hg =>
    hdl.mem_top_segment hs hlt hg0 hg
  have hz : ∀ g : ℝ, 0 ≤ g → (∀ t ∈ Ioo 0 ω, g ≤ zGapθ θ ω K t) →
      pt (tan ((θ - ω) / 2) + g * cos (θ - ω)) (1 - g * sin (θ - ω)) ∈ K := by
    intro g hg0 hg
    have hR := hK.image_mirrorθ
    have hmem := (thm1231Defect θ ω _ hs hR).mem_top_segment hs hlt hg0 (fun t ht => by
      have := hg (ω - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rwa [zGapθ_eq_gapWθ_mirror, sub_sub_cancel] at this)
    rw [mem_mirrorθ_image, mirrorθ_pt hs hlt] at hmem
    exact hmem
  -- the corner `C` and the two edges
  have hτ : 0 ≤ wGapInf θ ω K := wGapInf_nonneg hs hlt hcap
  have hζ : 0 ≤ zGapInf θ ω K := zGapInf_nonneg hs hlt hcap
  have hC := hw 0 le_rfl fun t ht => gapWθ_nonneg hs hlt hcap ht
  have hP := hw _ hτ fun t ht => wGapInf_le hs hlt hcap ht
  have hQ := hz _ hζ fun t ht => zGapInf_le hs hlt hcap ht
  rw [sub_zero] at hC
  have hal : al θ ω = π / 2 - (θ - ω) := by simp only [al]; ring
  refine ⟨?_, ?_, hw, hz⟩
  · have h := ofReal_le_sigmaK_singleton (t := π / 2) hKc hP hC
      (by rw [inner_u_pi_div_two, pt_one, hcap.supp_top])
      (by rw [inner_u_pi_div_two, pt_one, hcap.supp_top])
    refine le_trans (le_of_eq ?_) h
    congr 1
    simp only [inner_sub_left, inner_eq, pt_zero, pt_one, v_coord_zero, v_coord_one,
      sin_pi_div_two, cos_pi_div_two]
    ring
  · have hsε : sin (θ - ω) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_le, hs.ω_pos, pi_pos])).ne'
    have hτε := Acute.tan_half_mul_sin (φ := θ - ω) (by linarith [pi_pos])
      (by linarith [hs.θ_le, hs.ω_pos, pi_pos])
    have hline : ∀ g : ℝ, ⟪pt (tan ((θ - ω) / 2) + g * cos (θ - ω)) (1 - g * sin (θ - ω)),
        u (π / 2 - (θ - ω))⟫ = supportFn K (π / 2 - (θ - ω)) := by
      intro g
      rw [← hal, hcap.supp_end, inner_u_al, pt_zero, pt_one]
      linear_combination hτε
    have h := ofReal_le_sigmaK_singleton (t := π / 2 - (θ - ω)) hKc hC hQ
      (by have := hline 0; simpa using this) (hline _)
    refine le_trans (le_of_eq ?_) h
    congr 1
    simp only [inner_sub_left, inner_eq, pt_zero, pt_one, v_coord_zero, v_coord_one,
      sin_pi_div_two_sub, cos_pi_div_two_sub]
    have := sin_sq_add_cos_sq (θ - ω)
    linear_combination (-zGapInf θ ω K) * this

/-! ## The corner lemma without normalization -/

/-- The cut of Theorem 11.2.3 (Step 5) under the normalization `(V_R(RK))_1 ≤ (V_R(K))_1`
(from the proof of `Acute.corner_of_side`): every point of `K ∖ N(K)` lies on the side of the
line `A₁A₂` containing `C`. -/
theorem cut_of_side (hs : Setup θ ω) (hlt : ω < θ) (hcap : IsCapθ θ ω K)
    (hside : ∀ g : ℝ, 0 ≤ g → (∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) →
      pt (tan ((θ - ω) / 2) - g) 1 ∈ K)
    (hm : hammersleyH θ ≤ areaθ θ ω K)
    (hX : cornerR θ (mirrorθ θ ω '' K) 0 ≤ cornerR θ K 0) :
    ∀ p ∈ K \ nicheθ θ ω K,
      1 - cos (θ - ω) ≤ p 0 * sin (θ - ω) + p 1 * cos (θ - ω) + p 1 := by
  have hpi := pi_gt_three
  have hε0 : 0 < θ - ω := by linarith
  have hc : 0 < cos (θ - ω) := hs.cos_ε_pos
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
  have hX1 := hcap.cornerR_mul_sin_le hs
  have hAK : areaθ θ ω K ≤ (volume K).toReal := by
    rw [areaθ]; linarith [ENNReal.toReal_nonneg (a := volume (nicheθ θ ω K))]
  have hA := hcap.toReal_volume_le_areaA hs hlt hX
  have hd1 : (cornerR θ K 0 - tan ((θ - ω) / 2)) * tan (θ - ω) ≤ 1 := by
    rw [tan_eq_sin_div_cos (θ - ω), ← mul_div_assoc, div_le_one hc]; nlinarith
  obtain ⟨h2ε, t, ht0, htε, hα, hβ⟩ := corner_time hε0 (by linarith [hs.ω_pos]) hs.θ_le
    (two_div_sin_le_hammersleyH hs.θ_pos hs.θ_le) (two_lt_hammersleyH hs.θ_pos hs.θ_le) hd1
    (by linarith)
  have htω : t < ω := by linarith
  have hP1 := hside _ (Real.sqrt_nonneg _) (fun t' ht' => hcap.chord_le_gapWθ hs hlt ht')
  intro p ⟨hpK, hpN⟩
  by_contra hlt'
  push Not at hlt'
  obtain ⟨⟨h1, -⟩, h3, -⟩ := hcap.subset_Pθ hpK
  rw [inner_u_al] at h3
  exact hpN (hcap.mem_nicheθ_of_tri hs hlt ht0 htε htω hP1 hα hβ h1 h3 hlt')

/-- **Theorem 11.2.3** (corner lemma, last sentence), without the normalization: for
`0 < ω < θ ≤ π/2`, an ω-cap `K` with `N(K) ⊆ K`, `A(K) ≥ H(θ)` and the two side-length bounds of
Theorem 11.2.2 (the second one is the first one for `RK`, by Lemma 5.3.3), the rotation
`R_ε (K ∖ N(K))` is a sofa rotating by `θ` in standard position. -/
theorem corner_rot_of_side (hs : Setup θ ω) (hlt : ω < θ) (hcap : IsCapθ θ ω K)
    (hN : nicheθ θ ω K ⊆ K)
    (hside : ∀ g : ℝ, 0 ≤ g → (∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) →
      pt (tan ((θ - ω) / 2) - g) 1 ∈ K)
    (hside' : ∀ g : ℝ, 0 ≤ g → (∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ (mirrorθ θ ω '' K) t) →
      pt (tan ((θ - ω) / 2) - g) 1 ∈ mirrorθ θ ω '' K)
    (hm : hammersleyH θ ≤ areaθ θ ω K) :
    IsStdSofa θ θ (rot (θ - ω) '' (K \ nicheθ θ ω K)) := by
  obtain ⟨hstd, -, -, -⟩ := thm555a θ ω K hs hcap hN
  refine isStdSofa_rot_image hs hlt hstd ?_
  by_cases hX : cornerR θ (mirrorθ θ ω '' K) 0 ≤ cornerR θ K 0
  · exact cut_of_side hs hlt hcap hside hm hX
  · push Not at hX
    have hX' : cornerR θ (mirrorθ θ ω '' (mirrorθ θ ω '' K)) 0 ≤
        cornerR θ (mirrorθ θ ω '' K) 0 := by
      rw [mirrorθ_image_image]; exact hX.le
    have hcut := cut_of_side hs hlt hcap.image_mirrorθ hside' (by rw [areaθ_mirrorθ]; exact hm)
      hX'
    intro p hp
    have hRp : mirrorθ θ ω p ∈ mirrorθ θ ω '' K \ nicheθ θ ω (mirrorθ θ ω '' K) := by
      rw [nicheθ_mirrorθ, ← image_sdiff (mirrorθ_injective θ ω)]
      exact mem_image_of_mem _ hp
    have h := hcut _ hRp
    have e1 : (mirrorθ θ ω p) 0 * sin (θ - ω) + (mirrorθ θ ω p) 1 * cos (θ - ω) =
        ⟪mirrorθ θ ω p, u (al θ ω)⟫ := (inner_u_al θ ω _).symm
    have e2 : (mirrorθ θ ω p) 1 = ⟪mirrorθ θ ω p, u (π / 2)⟫ := (inner_u_pi_div_two _).symm
    rw [e1, e2, inner_mirrorθ_u', inner_mirrorθ_u',
      show al θ ω + π / 2 - al θ ω = π / 2 by ring,
      show al θ ω + π / 2 - π / 2 = al θ ω by ring, inner_u_pi_div_two, inner_u_al] at h
    linarith

/-! ## Corollary 12.3.3 -/

/-- **Corollary 12.3.3 (The rotation step)**, as printed. Let `0 < ω < θ ≤ π/2` and let `S` be a
sofa rotating by `ω` in standard position with `|S| = µ(θ)`. Then the rotation of `S` by
`ε = θ − ω` followed by a translation by some `v` is a copy `S'` in standard position for a full
turn, and its cap `K' = C(S')` satisfies `S' ⊆ K' ∖ N(K')`, `N(K') ⊆ K'` and `A(K') = µ(θ)`. -/
theorem cor1233_full (hs : Setup θ ω) (hlt : ω < θ) {S : Set ℝ²} (hS : IsStdSofa θ ω S)
    (hvol : volume S = sofaConstant θ) :
    ∃ (v : ℝ²) (S' : Set ℝ²), S' = (· + v) '' (rot (θ - ω) '' S) ∧ IsStdSofa θ θ S' ∧
      S' ⊆ capOf θ θ S' \ nicheθ θ θ (capOf θ θ S') ∧
      nicheθ θ θ (capOf θ θ S') ⊆ capOf θ θ S' ∧
      areaθ θ θ (capOf θ θ S') = (sofaConstant θ).toReal := by
  have hsθ := setup_self hs.θ_pos hs.θ_le
  have hfin : sofaConstant θ ≠ ⊤ := sofaConstant_ne_top_acute hs.θ_pos hs.θ_le
  obtain ⟨hmax, hA, hN, hSK⟩ := lemma1222c hs hS hvol
  set K := capOf θ ω S with hKdef
  have hside := ((thm1231_full hs hmax).2.2.2.2.2 hlt).2.2.1
  have hside' := ((thm1231_full hs hmax.image_mirrorθ).2.2.2.2.2 hlt).2.2.1
  have hm : hammersleyH θ ≤ areaθ θ ω K := by
    rw [hA]; exact hammersleyH_le_toReal hs.θ_pos hs.θ_le hfin
  have hT := corner_rot_of_side hs hlt hmax.1 hN hside hside' hm
  set S₁ := rot (θ - ω) '' S with hS₁
  have hS₁T : S₁ ⊆ rot (θ - ω) '' (K \ nicheθ θ ω K) := image_mono hSK
  have hS₁c : IsCompact S₁ := hS.isCompact.image (continuous_rot _)
  have hS₁conn : IsConnected S₁ := hS.isConnected.image _ (continuous_rot _).continuousOn
  have hS₁P : S₁ ⊆ Hstrip := by
    have := hT.subset; rw [Pθ_self] at this; exact hS₁T.trans this
  obtain ⟨v, hv⟩ := exists_translate_isStdSofa hsθ hS₁c hS₁conn hS₁P
    (fun t ht => by
      obtain ⟨y, hy⟩ := hT.fits t ht
      exact ⟨y, hS₁T.trans hy⟩)
    (fun p hp => by
      rw [al_self, inner_u_pi_div_two]
      have := (supportFn_le_iff hS₁c hS₁conn.nonempty _ _).2 fun q hq => by
        rw [inner_u_pi_div_two]; exact (hS₁P hq).2
      linarith [(hS₁P hp).1])
  have hvol' : volume ((· + v) '' S₁) = sofaConstant θ := by
    have e : (· + v) '' S₁ = ((e2Rot (θ - ω)).trans (e2Translate v)) '' S := by
      rw [AffineIsometryEquiv.coe_trans, image_comp, coe_e2Rot, coe_e2Translate]
    rw [e, Obtuse.volume_image_E2, hvol]
  obtain ⟨-, hA', hN', hSK'⟩ := lemma1222c hsθ hv hvol'
  exact ⟨v, _, rfl, hv, hSK', hN', hA'⟩

end AngledSofa.Paper
