import SofaProof.Obtuse.PatternI.C2073Geo

/-!
# Lemma 20.7.3: the added layer and the changed wedges

The proof of Lemma 20.7.3 raises the strip by `ε` and adds the layer
`D_ε = [T_{L,1} + η, T_{R,1} − η] × [1, 1 + ε]` (`layer K η ε`). We use the supporting hallways
of `K ∪ D_ε` (`raised K η ε`). Since only support values enter the wedges, this gives the same
wedges as the supporting hallways of `S_K ∪ D_ε` used in the paper (where `S_K` has the supports
of `K` on `J` by tightness), and every point we keep lies in `K ∪ D_ε`.

## Where the wedges change

Write `a = h_K(α(t))`, `b = h_K(β(t))`. A point of `D_ε` has
`d · u_β(t) ≤ −(T_{L,1} + η) sin t + cos t + ε max(cos t, 0)` (`layer_be`), while
`b ≥ T_L · u_β(t) = −T_{L,1} sin t + cos t`. So the `β`-support can increase only if
`ε cos t > η sin t` (`change_be`): "Comparing the rectangle with `T_L`, the `β`-support can
increase only if `ε cos t > η sin t`, hence only within `O_η(ε)` of zero." The `α`-support
changes only near `θ`, by reflection (`change_al`). For small `ε` the two cannot change at the
same time (`not_both_change`).

## Main statements

* `layer_survives`: "Thus the entire rectangle survives." No point of `D_ε` lies in a wedge of
  `K ∪ D_ε`. At an unchanged time the wedge is `W_K(t)`, which lies below the corner, of height
  at most one by Lemma 20.7.1. At a changed time the new inner wall lies below the rectangle.
* `lost_cases`: an old point `z ∈ S_K` with `z₂ ≥ ε` that falls into a new wedge lies at height
  `O_η(ε)` and, at the left end, right of `T_{L,1} + η` with `A_{(z₁, 0)}(0) ≤ O_η(ε)`; or the
  reflected statement at the right end. This is the paragraph "Old points near the floor".
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace L2073

open C2071 (inner_u_al_coord inner_u_be_coord)

variable {θ η ε : ℝ} {K : Set ℝ²}

/-- The layer `D_ε = [T_{L,1} + η, T_{R,1} − η] × [1, 1 + ε]` added along the top. -/
def layer (K : Set ℝ²) (η ε : ℝ) : Set ℝ² :=
  L2021.rect (Icc (topL K + η) (topR K - η)) (Icc 1 (1 + ε))

/-- The set `K ∪ D_ε` whose supporting hallways are used. -/
def raised (K : Set ℝ²) (η ε : ℝ) : Set ℝ² := K ∪ layer K η ε

theorem rect_eq_image (B A : Set ℝ) :
    L2021.rect B A = (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) '' (B ×ˢ A) := by
  ext z
  constructor
  · intro hz
    exact ⟨(z 0, z 1), ⟨hz.1, hz.2⟩, (eq_pt z).symm⟩
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    show (!₂[p.1, p.2] : ℝ²) 0 ∈ B ∧ (!₂[p.1, p.2] : ℝ²) 1 ∈ A
    rw [pt_zero, pt_one]
    exact ⟨h1, h2⟩

theorem isCompact_rect {a b c d : ℝ} : IsCompact (L2021.rect (Icc a b) (Icc c d)) := by
  rw [rect_eq_image]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

theorem measurableSet_rect {B A : Set ℝ} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    MeasurableSet (L2021.rect B A) := by
  have h0 : Measurable fun z : ℝ² => z 0 := (by fun_prop : Continuous fun z : ℝ² => z 0).measurable
  have h1 : Measurable fun z : ℝ² => z 1 := (by fun_prop : Continuous fun z : ℝ² => z 1).measurable
  exact (hB.preimage h0).inter (hA.preimage h1)

theorem isCompact_layer (K : Set ℝ²) (η ε : ℝ) : IsCompact (layer K η ε) := isCompact_rect

theorem isCompact_raised (hK : IsCapI θ K) (η ε : ℝ) : IsCompact (raised K η ε) :=
  hK.isCompact.union (isCompact_layer K η ε)

theorem raised_nonempty (hK : IsCapI θ K) (η ε : ℝ) : (raised K η ε).Nonempty :=
  hK.nonempty.mono subset_union_left

/-- A bound on `K` by `R` bounds the ends of the top edge. -/
theorem abs_top_le (hK : IsCapI θ K) {R : ℝ} (hR : ∀ k ∈ K, |k 0| ≤ R) :
    |topL K| ≤ R ∧ |topR K| ≤ R := by
  have h1 := hR _ (Ct2075.topL_mem hK)
  have h2 := hR _ (topR_mem hK)
  rw [pt_zero] at h1 h2
  exact ⟨h1, h2⟩

/-! ## Support values of the layer and of `K` -/

theorem layer_be {t : ℝ} (hst : 0 ≤ sin t) {d : ℝ²} (hd : d ∈ layer K η ε) :
    ⟪d, u (be t)⟫ ≤ -((topL K + η) * sin t) + cos t + ε * max (cos t) 0 := by
  obtain ⟨⟨h0, -⟩, ⟨h1, h1'⟩⟩ := hd
  rw [inner_u_be_coord]
  have e1 : (topL K + η) * sin t ≤ d 0 * sin t := mul_le_mul_of_nonneg_right h0 hst
  have e2 : (d 1 - 1) * cos t ≤ (d 1 - 1) * max (cos t) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have e3 : (d 1 - 1) * max (cos t) 0 ≤ ε * max (cos t) 0 :=
    mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
  nlinarith

theorem layer_al {t : ℝ} (hsT : 0 ≤ sin (θ - t)) {d : ℝ²}
    (hd : d ∈ layer K η ε) :
    ⟪d, u (al θ t)⟫ ≤ (topR K - η) * sin (θ - t) + cos (θ - t) + ε * max (cos (θ - t)) 0 := by
  obtain ⟨⟨-, h0⟩, ⟨h1, h1'⟩⟩ := hd
  rw [inner_u_al_coord]
  have e1 : d 0 * sin (θ - t) ≤ (topR K - η) * sin (θ - t) := mul_le_mul_of_nonneg_right h0 hsT
  have e2 : (d 1 - 1) * cos (θ - t) ≤ (d 1 - 1) * max (cos (θ - t)) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have e3 : (d 1 - 1) * max (cos (θ - t)) 0 ≤ ε * max (cos (θ - t)) 0 :=
    mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
  nlinarith

/-- `h_{K ∪ D}(ψ) ≤ max(h_K(ψ), P)` whenever `P` bounds `D` in the direction `u_ψ`. -/
theorem supp_raised_le (hK : IsCapI θ K) {η ε ψ P : ℝ}
    (hP : ∀ d ∈ layer K η ε, ⟪d, u ψ⟫ ≤ P) :
    supportFn (raised K η ε) ψ ≤ max (supportFn K ψ) P := by
  rw [supportFn_le_iff (isCompact_raised hK η ε) (raised_nonempty hK η ε)]
  rintro p (hp | hp)
  · exact (le_supportFn hK.isCompact hp ψ).trans (le_max_left _ _)
  · exact (hP p hp).trans (le_max_right _ _)

theorem supp_be_raised (hK : IsCapI θ K) (hε : 0 ≤ ε) {t : ℝ} (hst : 0 ≤ sin t) :
    supportFn (raised K η ε) (be t) ≤
      max (supportFn K (be t)) (-((topL K + η) * sin t) + cos t + ε * max (cos t) 0) :=
  supp_raised_le hK fun _ hd => layer_be hst hd

theorem supp_al_raised (hK : IsCapI θ K) (hε : 0 ≤ ε) {t : ℝ} (hsT : 0 ≤ sin (θ - t)) :
    supportFn (raised K η ε) (al θ t) ≤
      max (supportFn K (al θ t))
        ((topR K - η) * sin (θ - t) + cos (θ - t) + ε * max (cos (θ - t)) 0) :=
  supp_raised_le hK fun _ hd => layer_al hsT hd

theorem supp_be_ge (hK : IsCapI θ K) (t : ℝ) :
    -(topL K * sin t) + cos t ≤ supportFn K (be t) := by
  have := le_supportFn hK.isCompact (Ct2075.topL_mem hK) (be t)
  rwa [inner_pt_be, one_mul] at this

theorem supp_al_ge (hK : IsCapI θ K) (t : ℝ) :
    topR K * sin (θ - t) + cos (θ - t) ≤ supportFn K (al θ t) := by
  have := le_supportFn hK.isCompact (topR_mem hK) (al θ t)
  rwa [inner_pt_al, one_mul] at this

theorem supp_be_le (hK : IsCapI θ K) {R : ℝ} (hR : ∀ k ∈ K, |k 0| ≤ R) {t : ℝ}
    (hst : 0 ≤ sin t) (hct : 0 ≤ cos t) : supportFn K (be t) ≤ R * sin t + cos t := by
  rw [supportFn_le_iff hK.isCompact hK.nonempty]
  intro k hk
  rw [inner_u_be_coord]
  have h1 := hK.subset hk
  have h2 := hR k hk
  have e1 : -(k 0 * sin t) ≤ R * sin t := by
    have := neg_abs_le (k 0)
    nlinarith
  have e2 : k 1 * cos t ≤ cos t := by nlinarith [h1.2]
  linarith

theorem supp_al_le (hK : IsCapI θ K) {R : ℝ} (hR : ∀ k ∈ K, |k 0| ≤ R) {t : ℝ}
    (hsT : 0 ≤ sin (θ - t)) (hcT : 0 ≤ cos (θ - t)) :
    supportFn K (al θ t) ≤ R * sin (θ - t) + cos (θ - t) := by
  rw [supportFn_le_iff hK.isCompact hK.nonempty]
  intro k hk
  rw [inner_u_al_coord]
  have h1 := hK.subset hk
  have h2 := hR k hk
  have e1 : k 0 * sin (θ - t) ≤ R * sin (θ - t) := by
    have := le_abs_self (k 0)
    nlinarith
  have e2 : k 1 * cos (θ - t) ≤ cos (θ - t) := by nlinarith [h1.2]
  linarith

/-! ## Where the wedges change -/

/-- The `β`-support can increase only if `ε cos t > η sin t`. -/
theorem change_be (hK : IsCapI θ K) {t : ℝ} (hst : 0 ≤ sin t) (hη : 0 < η)
    (h : supportFn K (be t) < -((topL K + η) * sin t) + cos t + ε * max (cos t) 0) :
    0 < cos t ∧ η * sin t < ε * cos t := by
  have hb := supp_be_ge hK t
  have h1 : η * sin t < ε * max (cos t) 0 := by nlinarith
  have hc : 0 < cos t := by
    by_contra hc
    push Not at hc
    rw [max_eq_right hc, mul_zero] at h1
    nlinarith
  rw [max_eq_left hc.le] at h1
  exact ⟨hc, h1⟩

/-- The `α`-support can increase only if `ε cos(θ − t) > η sin(θ − t)`. -/
theorem change_al (hK : IsCapI θ K) {t : ℝ} (hsT : 0 ≤ sin (θ - t)) (hη : 0 < η)
    (h : supportFn K (al θ t) <
      (topR K - η) * sin (θ - t) + cos (θ - t) + ε * max (cos (θ - t)) 0) :
    0 < cos (θ - t) ∧ η * sin (θ - t) < ε * cos (θ - t) := by
  have ha := supp_al_ge hK t
  have h1 : η * sin (θ - t) < ε * max (cos (θ - t)) 0 := by nlinarith
  have hc : 0 < cos (θ - t) := by
    by_contra hc
    push Not at hc
    rw [max_eq_right hc, mul_zero] at h1
    nlinarith
  rw [max_eq_left hc.le] at h1
  exact ⟨hc, h1⟩

/-- For `ε ≤ η |cos θ|` the two supports never change at the same time. -/
theorem not_both_change (h0 : π / 2 < θ) (hθπ : θ < π) {t : ℝ} (ht : t ∈ Icc 0 θ)
    (hη : 0 < η) (hεc : ε ≤ η * -cos θ)
    (hb : 0 < cos t ∧ η * sin t < ε * cos t)
    (ha : 0 < cos (θ - t) ∧ η * sin (θ - t) < ε * cos (θ - t)) : False := by
  have ht1 : t < π / 2 := by
    by_contra h
    push Not at h
    have := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [ht.2])
    linarith [hb.1]
  have ht2 : θ - π / 2 < t := by
    by_contra h
    push Not at h
    have := cos_nonpos_of_pi_div_two_le_of_le (x := θ - t) (by linarith) (by linarith [ht.1])
    linarith [ha.1]
  have hsin : sin (θ - π / 2) < sin t :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) ht1.le ht2
  rw [sin_sub_pi_div_two] at hsin
  have hcθ : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have h1 := mul_lt_mul_of_pos_left hsin hη
  rcases le_or_gt 0 ε with hε | hε
  · have : ε * cos t ≤ ε := mul_le_of_le_one_right hε (cos_le_one t)
    linarith [hb.2]
  · have : ε * cos t < 0 := mul_neg_of_neg_of_pos hε hb.1
    nlinarith [hb.2]

/-! ## The layer survives -/

/-- **The entire rectangle survives.** If `(2R + η) ε ≤ η`, no point of `D_ε` lies in a wedge of
`K ∪ D_ε`. -/
theorem layer_survives (h0 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K)
    (h71 : ∀ t ∈ Icc 0 θ, cornerH θ K t ≤ 1) {R : ℝ} (hR : ∀ k ∈ K, |k 0| ≤ R) (hR0 : 0 ≤ R)
    (hη : 0 < η) (hε : 0 < ε) (hsmall : (2 * R + η) * ε ≤ η) {d : ℝ²}
    (hd : d ∈ layer K η ε) : d ∉ nicheI θ (raised K η ε) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hc : 1 + cos θ ≠ 0 := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hθπ
    linarith
  obtain ⟨hTL, hTR⟩ := abs_top_le hK hR
  have hd' := hd
  obtain ⟨⟨hd0, hd0'⟩, ⟨hd1, hd1'⟩⟩ := hd'
  intro hmem
  obtain ⟨t, ht, hA, hB⟩ := mem_iUnion₂.1 hmem
  change ⟪d, u (al θ t)⟫ < _ at hA
  change ⟪d, u (be t)⟫ < _ at hB
  have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
  have hsT : 0 ≤ sin (θ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have hYb := supp_be_raised (η := η) hK hε.le hst
  have hYa := supp_al_raised (η := η) hK hε.le hsT
  by_cases hβ : -((topL K + η) * sin t) + cos t + ε * max (cos t) 0 ≤ supportFn K (be t)
  · by_cases hα : (topR K - η) * sin (θ - t) + cos (θ - t) + ε * max (cos (θ - t)) 0 ≤
        supportFn K (al θ t)
    · -- unchanged wedge: it lies below the corner, of height at most one
      rw [max_eq_left hβ] at hYb
      rw [max_eq_left hα] at hYa
      have hW : d ∈ wedgeS θ K t :=
        ⟨show ⟪d, u (al θ t)⟫ < supportFn K (al θ t) - 1 by linarith,
          show ⟪d, u (be t)⟫ < supportFn K (be t) - 1 by linarith⟩
      have := lt_cornerH_of_mem_wedgeS hs hc hθπ ht hW
      linarith [h71 t ht]
    · -- the `α`-support changed: the new inner `α`-wall lies below the rectangle
      push Not at hα
      obtain ⟨hcT, hηT⟩ := change_al hK hsT hη hα
      rw [max_eq_left hcT.le] at hYa
      have ha := supp_al_le hK hR hsT hcT.le
      rw [inner_u_al_coord] at hA
      have e1 : -R * sin (θ - t) ≤ d 0 * sin (θ - t) := by
        have : -R ≤ d 0 := by linarith [(abs_le.1 hTL).1]
        nlinarith
      have e2 : cos (θ - t) ≤ d 1 * cos (θ - t) := by nlinarith
      have e3 : (topR K - η) * sin (θ - t) ≤ R * sin (θ - t) := by
        have : topR K - η ≤ R := by linarith [(abs_le.1 hTR).2]
        nlinarith
      have hc1 := cos_le_one (θ - t)
      have hmax : max (supportFn K (al θ t))
          ((topR K - η) * sin (θ - t) + cos (θ - t) + ε * cos (θ - t)) ≤
          R * sin (θ - t) + cos (θ - t) + ε * cos (θ - t) :=
        max_le (by nlinarith) (by linarith)
      have key : 1 < 2 * R * sin (θ - t) + ε * cos (θ - t) := by linarith
      have hpos : 0 ≤ (2 * R + η) * ε := by positivity
      have f1 := mul_lt_mul_of_pos_left key hη
      have f2 := mul_le_mul_of_nonneg_left hηT.le hR0
      have f3 := mul_le_mul_of_nonneg_left hc1 hpos
      linarith
  · -- the `β`-support changed: the new inner `β`-wall lies below the rectangle
    push Not at hβ
    obtain ⟨hct, hηt⟩ := change_be hK hst hη hβ
    rw [max_eq_left hct.le] at hYb
    have hb := supp_be_le hK hR hst hct.le
    rw [inner_u_be_coord] at hB
    have e1 : d 0 * sin t ≤ R * sin t := by
      have : d 0 ≤ R := by linarith [(abs_le.1 hTR).2]
      nlinarith
    have e2 : cos t ≤ d 1 * cos t := by nlinarith
    have e3 : -((topL K + η) * sin t) ≤ R * sin t := by
      have : -R ≤ topL K + η := by linarith [(abs_le.1 hTL).1]
      nlinarith
    have hc1 := cos_le_one t
    have hmax : max (supportFn K (be t))
        (-((topL K + η) * sin t) + cos t + ε * cos t) ≤ R * sin t + cos t + ε * cos t :=
      max_le (by nlinarith) (by linarith)
    have key : 1 < 2 * R * sin t + ε * cos t := by linarith
    have hpos : 0 ≤ (2 * R + η) * ε := by positivity
    have f1 := mul_lt_mul_of_pos_left key hη
    have f2 := mul_le_mul_of_nonneg_left hηt.le hR0
    have f3 := mul_le_mul_of_nonneg_left hc1 hpos
    linarith

end L2073

end AngledSofa.Obtuse.PatternI.C2076
