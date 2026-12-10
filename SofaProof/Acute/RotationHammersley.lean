import SofaProof.Acute.RotationCornerArea

/-!
# The θ-Hammersley cap (Lemma 5.6.1, cap level)

For `0 < θ ≤ π/2`, `s = sin θ`, `c = cos θ`, `z = θ − sc` and `r = s²/z`, the cap
`hamCap θ r = P ∩ ⋂_{φ ∈ J} H(φ, 1 + r |cos φ|)` is the paper's set `K` of the proof of
**Lemma 5.6.1**: the constraints `(p − A) · u_α ≤ 1` and `(p − A') · u_β ≤ 1` with
`A = (r, 0)`, `A' = (−r, 0)`.

* `isCapθ_hamCap`: `K` is a θ-cap (Definition 5.3.1). Its prescribed levels are realized as
  supports because `K` is an intersection of half-planes with normals in `J`
  (`isCapθ_of_eq_iInter`).
* `ofReal_le_volume_hamCap`: `|K| ≥ 2r + θ + cot θ`. The horizontal slice at height `y`
  contains `[−(r + ℓ(y)), r + ℓ(y)]`, where `ℓ` is the half-width of the end (the tangent
  line below `y = c`, the unit arc above).
* `nicheθ_hamCap_subset`: `N(K)` lies in the circular segment `D` cut off by `A'A`, whose circle
  has radius `R = r/s` and center `(0, −rc/s)`.
* `volume_segD_le`: `|D| ≤ R²(θ − sc) = r²z/s²`.
* `lemma561Cap : Lemma561Cap`.
-/

noncomputable section

open Real Set Sofa MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ENNReal

namespace AngledSofa.Acute

/-! ## An antiderivative of `√(R² − v²)` -/

/-- `G_R(v) = (v √(R² − v²) + R² arcsin(v/R))/2`. -/
def sqrtAnti (R v : ℝ) : ℝ := (v * √(R ^ 2 - v ^ 2) + R ^ 2 * arcsin (v / R)) / 2

theorem continuous_sqrtAnti (R : ℝ) : Continuous (sqrtAnti R) := by
  unfold sqrtAnti
  refine Continuous.div_const ?_ _
  refine (continuous_id.mul (Real.continuous_sqrt.comp (by fun_prop))).add
    (continuous_const.mul (Real.continuous_arcsin.comp (by fun_prop)))

theorem hasDerivAt_sqrtAnti {R v : ℝ} (hR : 0 < R) (hv : v ∈ Ioo (-R) R) :
    HasDerivAt (sqrtAnti R) √(R ^ 2 - v ^ 2) v := by
  have hpos : 0 < R ^ 2 - v ^ 2 := by nlinarith [hv.1, hv.2]
  set S := √(R ^ 2 - v ^ 2) with hSdef
  have hS : 0 < S := Real.sqrt_pos.2 hpos
  have hS2 : S ^ 2 = R ^ 2 - v ^ 2 := Real.sq_sqrt hpos.le
  have h1 : v / R ≠ -1 := by
    rw [Ne, div_eq_iff hR.ne']; intro h; linarith [hv.1]
  have h2 : v / R ≠ 1 := by
    rw [Ne, div_eq_iff hR.ne']; intro h; linarith [hv.2]
  have hsq : HasDerivAt (fun w => √(R ^ 2 - w ^ 2)) ((-(2 * v)) / (2 * S)) v := by
    have : HasDerivAt (fun w => R ^ 2 - w ^ 2) (-(2 * v)) v := by
      simpa using (hasDerivAt_pow 2 v).const_sub (R ^ 2)
    exact this.sqrt hpos.ne'
  have has : HasDerivAt (fun w => arcsin (w / R)) (1 / √(1 - (v / R) ^ 2) * (1 / R)) v := by
    have := (Real.hasDerivAt_arcsin h1 h2).comp v ((hasDerivAt_id' v).div_const R)
    exact this
  have e1 : √(1 - (v / R) ^ 2) = S / R := by
    rw [show 1 - (v / R) ^ 2 = (R ^ 2 - v ^ 2) / R ^ 2 by field_simp, Real.sqrt_div' _
      (sq_nonneg R), Real.sqrt_sq hR.le]
  have hd : HasDerivAt (fun w => (w * √(R ^ 2 - w ^ 2) + R ^ 2 * arcsin (w / R)) / 2)
      ((1 * S + v * ((-(2 * v)) / (2 * S)) + R ^ 2 * (1 / √(1 - (v / R) ^ 2) * (1 / R))) / 2)
      v := (((hasDerivAt_id' v).mul hsq).add (has.const_mul (R ^ 2))).div_const 2
  refine HasDerivAt.congr_deriv (f := sqrtAnti R) hd ?_
  rw [e1]
  field_simp
  linear_combination (-1) * hS2

/-- `∫_a^b √(R² − v²) dv = G_R(b) − G_R(a)` for `−R ≤ a ≤ b ≤ R`. -/
theorem integral_sqrt_sq_sub_sq' {R a b : ℝ} (hR : 0 < R) (ha : -R ≤ a) (hab : a ≤ b)
    (hb : b ≤ R) : ∫ v in a..b, √(R ^ 2 - v ^ 2) = sqrtAnti R b - sqrtAnti R a := by
  refine integral_eq_sub_of_hasDerivAt_of_le hab (continuous_sqrtAnti R).continuousOn
    (fun v hv => hasDerivAt_sqrtAnti hR ⟨by linarith [hv.1], by linarith [hv.2]⟩) ?_
  exact (Real.continuous_sqrt.comp (by fun_prop)).intervalIntegrable _ _

theorem sqrtAnti_self {R : ℝ} (hR : 0 < R) : sqrtAnti R R = R ^ 2 * (π / 4) := by
  rw [sqrtAnti, sub_self, Real.sqrt_zero, div_self hR.ne', arcsin_one]; ring

/-- `G_R(R cos θ) = R² (sin θ cos θ + π/2 − θ)/2` for `0 ≤ θ ≤ π`. -/
theorem sqrtAnti_mul_cos {R θ : ℝ} (hR : 0 < R) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π) :
    sqrtAnti R (R * cos θ) = R ^ 2 * (sin θ * cos θ + (π / 2 - θ)) / 2 := by
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0 hθ1
  have e : R ^ 2 - (R * cos θ) ^ 2 = (R * sin θ) ^ 2 := by
    have := sin_sq_add_cos_sq θ; linear_combination (-R ^ 2) * this
  rw [sqrtAnti, e, Real.sqrt_sq (by positivity), mul_div_cancel_left₀ _ hR.ne',
    arcsin_eq_pi_div_two_sub_arccos, arccos_cos hθ0 hθ1]
  ring

/-! ## Cavalieri's principle on a range of heights -/

theorem lintegral_le_volume_of_slices {A : Set ℝ²} (hA : MeasurableSet A) {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ y ∈ Icc a b, 0 ≤ f y)
    (hslice : ∀ y ∈ Icc a b, ENNReal.ofReal (f y) ≤ volume {x : ℝ | !₂[x, y] ∈ A}) :
    ENNReal.ofReal (∫ y in a..b, f y) ≤ volume A := by
  rw [volume_eq_lintegral_horizR hA]
  calc ENNReal.ofReal (∫ y in a..b, f y)
      = ∫⁻ y, (Icc a b).indicator (fun y => ENNReal.ofReal (f y)) y := by
        rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
          hf.integrableOn_Icc ((ae_restrict_iff' measurableSet_Icc).2
            (Filter.Eventually.of_forall hf0)),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    _ ≤ ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ A} := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Icc a b
        · rw [indicator_of_mem hy]; exact hslice y hy
        · rw [indicator_of_notMem hy]; exact zero_le

theorem volume_le_of_slices_Icc {A : Set ℝ²} (hA : MeasurableSet A) {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ y ∈ Icc a b, 0 ≤ f y)
    (hAy : ∀ p ∈ A, p 1 ∈ Icc a b)
    (hslice : ∀ y ∈ Icc a b, volume {x : ℝ | !₂[x, y] ∈ A} ≤ ENNReal.ofReal (f y)) :
    volume A ≤ ENNReal.ofReal (∫ y in a..b, f y) := by
  rw [volume_eq_lintegral_horizR hA]
  calc ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ A}
      ≤ ∫⁻ y, (Icc a b).indicator (fun y => ENNReal.ofReal (f y)) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Icc a b
        · rw [indicator_of_mem hy]; exact hslice y hy
        · rw [indicator_of_notMem hy]
          have : {x : ℝ | !₂[x, y] ∈ A} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hx
            have h := hAy _ hx
            simp only [Matrix.cons_val_one] at h
            exact hy h
          rw [this, measure_empty]
    _ = ENNReal.ofReal (∫ y in a..b, f y) := by
        rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
          hf.integrableOn_Icc ((ae_restrict_iff' measurableSet_Icc).2
            (Filter.Eventually.of_forall hf0)),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-! ## Caps cut out by half-planes -/

/-- An intersection of `P` with half-planes whose normals lie in `J` is an ω-cap as soon as it
is bounded, nonempty and its two upper supports are one: the prescribed levels may be replaced by
the supports. -/
theorem isCapθ_of_eq_iInter {θ ω : ℝ} {K : Set ℝ²} (hs : Setup θ ω) (c : ℝ → ℝ)
    (hK : K = Pθ θ ω ∩ ⋂ φ ∈ capJ θ ω, hpLe φ (c φ)) (hb : Bornology.IsBounded K)
    (hne : K.Nonempty) (htop : supportFn K (π / 2) = 1) (hend : supportFn K (al θ ω) = 1) :
    IsCapθ θ ω K := by
  have hcl : IsClosed K := by
    rw [hK]; exact (isClosed_Pθ θ ω).inter (isClosed_biInter fun φ _ => isClosed_hpLe φ _)
  have hc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hcl hb
  have hsub : K ⊆ Pθ θ ω := by rw [hK]; exact inter_subset_left
  have key : ∀ φ ∈ capJ θ ω, supportFn K φ ≤ c φ := fun φ hφ =>
    (supportFn_le_iff hc hne φ _).2 fun q hq => by
      rw [hK] at hq; exact mem_iInter₂.1 hq.2 φ hφ
  refine (isCapθ_iff hs).2 ⟨?_, hc, hne, hsub, htop, hend, ?_⟩
  · rw [hK]; exact (convex_Pθ θ ω).inter (convex_iInter₂ fun φ _ => convex_hpLe φ _)
  · apply Subset.antisymm
    · exact subset_inter hsub (subset_iInter₂ fun φ _ => subset_hpLe_supportFn hc φ)
    · rintro p ⟨hp, hpJ⟩
      have : p ∈ Pθ θ ω ∩ ⋂ φ ∈ capJ θ ω, hpLe φ (c φ) :=
        ⟨hp, mem_iInter₂.2 fun φ hφ =>
          (show ⟪p, u φ⟫ ≤ _ from mem_iInter₂.1 hpJ φ hφ).trans (key φ hφ)⟩
      rwa [← hK] at this

/-! ## The θ-Hammersley cap -/

/-- The θ-Hammersley cap with half-gap `r`: `P ∩ ⋂_{φ ∈ J} H(φ, 1 + r |cos φ|)`, i.e. the
constraints `(p − A) · u_α(t) ≤ 1`, `(p − A') · u_β(t) ≤ 1` with `A = (r, 0)`, `A' = (−r, 0)`
(proof of Lemma 5.6.1). -/
def hamCap (θ r : ℝ) : Set ℝ² := Pθ θ θ ∩ ⋂ φ ∈ capJ θ θ, hpLe φ (1 + r * |cos φ|)

variable {θ r : ℝ}

theorem mem_hamCap_iff (hθ1 : θ ≤ π) {p : ℝ²} :
    p ∈ hamCap θ r ↔ (0 ≤ p 1 ∧ p 1 ≤ 1) ∧ ∀ t ∈ Icc 0 θ,
      p 0 * sin (θ - t) + p 1 * cos (θ - t) ≤ 1 + r * sin (θ - t) ∧
      -(p 0 * sin t) + p 1 * cos t ≤ 1 + r * sin t := by
  have hα : ∀ t ∈ Icc 0 θ, |cos (al θ t)| = sin (θ - t) := by
    intro t ht
    rw [show al θ t = π / 2 - (θ - t) by simp only [al]; ring, cos_pi_div_two_sub,
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1]))]
  have hβ : ∀ t ∈ Icc 0 θ, |cos (be t)| = sin t := by
    intro t ht
    rw [be, cos_add_pi_div_two, abs_neg,
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))]
  simp only [hamCap, Pθ_self, mem_inter_iff, mem_iInter₂]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht => ⟨?_, ?_⟩⟩
    · have : ⟪p, u (al θ t)⟫ ≤ _ := h2 (al θ t) (al_mem_capJ ht)
      rwa [inner_u_al, hα t ht] at this
    · have : ⟪p, u (be t)⟫ ≤ _ := h2 (be t) (be_mem_capJ ht)
      rwa [inner_u_be, hβ t ht] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun φ hφ => ?_⟩
    rcases hφ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · show ⟪p, u (al θ t)⟫ ≤ _
      rw [inner_u_al, hα t ht]; exact (h2 t ht).1
    · show ⟪p, u (be t)⟫ ≤ _
      rw [inner_u_be, hβ t ht]; exact (h2 t ht).2

theorem isClosed_hamCap (θ r : ℝ) : IsClosed (hamCap θ r) :=
  (isClosed_Pθ θ θ).inter (isClosed_biInter fun φ _ => isClosed_hpLe φ _)

theorem pt_zero_one_mem_hamCap (hθ1 : θ ≤ π / 2) (hr : 0 ≤ r) :
    pt 0 1 ∈ hamCap θ r := by
  have hpi := pi_gt_three
  rw [mem_hamCap_iff (by linarith)]
  refine ⟨⟨by simp, by simp⟩, fun t ht => ⟨?_, ?_⟩⟩ <;>
    simp only [pt_zero, pt_one, zero_mul, zero_add, neg_zero, one_mul]
  · have := cos_le_one (θ - t)
    have := mul_nonneg hr
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2] : 0 ≤ θ - t) (by linarith [ht.1]))
    linarith
  · have := cos_le_one t
    have := mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))
    linarith

theorem isBounded_hamCap (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    Bornology.IsBounded (hamCap θ r) := by
  have hpi := pi_gt_three
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcθ : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  refine isBounded_iff_forall_norm_le.2 ⟨(1 + r * sin θ) / sin θ + 1, fun p hp => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_hamCap_iff (by linarith)).1 hp
  have hA := (h3 0 ⟨le_rfl, hθ0.le⟩).1
  have hB := (h3 θ ⟨hθ0.le, le_rfl⟩).2
  rw [sub_zero] at hA
  have hy := mul_nonneg h1 hcθ
  refine norm_le_add_of_abs_coord_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨by linarith, h2⟩)
  · rw [neg_le, le_div_iff₀ hsθ]; linarith
  · rw [le_div_iff₀ hsθ]; linarith

theorem isCompact_hamCap (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : IsCompact (hamCap θ r) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_hamCap θ r) (isBounded_hamCap hθ0 hθ1)

/-- **Lemma 5.6.1** (proof): `K` is a θ-cap. -/
theorem isCapθ_hamCap (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hr : 0 ≤ r) :
    IsCapθ θ θ (hamCap θ r) := by
  have hpi := pi_gt_three
  have hs : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩
  have hc := isCompact_hamCap (r := r) hθ0 hθ1
  have h01 := pt_zero_one_mem_hamCap hθ1 hr
  have htop : supportFn (hamCap θ r) (π / 2) = 1 := by
    refine le_antisymm ((supportFn_le_iff hc ⟨_, h01⟩ _ _).2 fun q hq => ?_) ?_
    · rw [inner_u_pi_div_two]; exact ((mem_hamCap_iff (by linarith)).1 hq).1.2
    · have := le_supportFn hc h01 (π / 2)
      rwa [inner_u_pi_div_two, pt_one] at this
  exact isCapθ_of_eq_iInter hs (fun φ => 1 + r * |cos φ|) rfl (isBounded_hamCap hθ0 hθ1)
    ⟨_, h01⟩ htop (by rw [al_self]; exact htop)

/-! ## The area of the cap -/

/-- The half-width of the right end at height `y`: the tangent line `x s + y c = 1` below
`y = c`, the unit arc above. -/
def hamEnd (θ y : ℝ) : ℝ := if y ≤ cos θ then (1 - y * cos θ) / sin θ else √(1 - y ^ 2)

theorem continuous_hamEnd (hθ0 : 0 < θ) (hθ1 : θ < π) : Continuous (hamEnd θ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθ1
  refine Continuous.if_le (by fun_prop) (Real.continuous_sqrt.comp (by fun_prop)) continuous_id
    continuous_const fun y hy => ?_
  rw [hy, show 1 - cos θ ^ 2 = sin θ ^ 2 by linarith [sin_sq_add_cos_sq θ],
    Real.sqrt_sq hs.le, show 1 - cos θ * cos θ = sin θ ^ 2 by linarith [sin_sq_add_cos_sq θ]]
  field_simp

/-- The end lies below the tangent lines: `s ≥ (1 − y c) sin ψ + y s cos ψ` for `ψ ∈ [0, θ]`,
`0 ≤ y ≤ c`. With `θ = ψ + δ` the difference is `(1 − cos δ) s + (c − y) sin δ`. -/
lemma end_core {ψ δ y : ℝ} (hψ0 : 0 ≤ ψ) (hδ0 : 0 ≤ δ) (hψδ : ψ + δ ≤ π / 2)
    (hyc : y ≤ cos (ψ + δ)) :
    (1 - y * cos (ψ + δ)) * sin ψ + y * sin (ψ + δ) * cos ψ ≤ sin (ψ + δ) := by
  have hpi := pi_gt_three
  have key : sin (ψ + δ) - ((1 - y * cos (ψ + δ)) * sin ψ + y * sin (ψ + δ) * cos ψ) =
      (1 - cos δ) * sin (ψ + δ) + (cos (ψ + δ) - y) * sin δ := by
    rw [sin_add, cos_add]
    linear_combination (-(y * sin δ)) * sin_sq_add_cos_sq ψ + sin ψ * sin_sq_add_cos_sq δ
  have h1 : 0 ≤ 1 - cos δ := by linarith [cos_le_one δ]
  have h2 : 0 ≤ sin (ψ + δ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  nlinarith [mul_nonneg h1 h2, mul_nonneg (sub_nonneg.2 hyc) h3]

theorem hamEnd_ineq (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) {ψ y q : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ θ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hq : q ≤ hamEnd θ y) : q * sin ψ + y * cos ψ ≤ 1 := by
  have hpi := pi_gt_three
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsψ : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith)
  have hcψ := cos_le_one ψ
  have hyψ : y * cos ψ ≤ y := by nlinarith
  rcases le_or_gt q 0 with hq0 | hq0
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hq0 hsψ]
  have hqs : q * sin ψ ≤ hamEnd θ y * sin ψ := mul_le_mul_of_nonneg_right hq hsψ
  unfold hamEnd at hqs
  split_ifs at hqs with h
  · have hc := end_core (y := y) hψ0 (by linarith : 0 ≤ θ - ψ) (by linarith)
      (by rwa [add_sub_cancel])
    rw [add_sub_cancel] at hc
    have : (1 - y * cos θ) / sin θ * sin ψ ≤ 1 - y * cos ψ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith
    linarith
  · set a := √(1 - y ^ 2)
    have ha : a ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
    have hsq : (a * sin ψ + y * cos ψ) ^ 2 ≤ 1 ^ 2 := by
      nlinarith [sq_nonneg (a * cos ψ - y * sin ψ), sin_sq_add_cos_sq ψ]
    have := (abs_le_of_sq_le_sq' hsq zero_le_one).2
    linarith

theorem hamEnd_nonneg (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) {y : ℝ} (hy0 : 0 ≤ y) :
    0 ≤ hamEnd θ y := by
  have hpi := pi_gt_three
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  unfold hamEnd
  split_ifs with h
  · refine div_nonneg ?_ hs.le
    nlinarith [cos_le_one θ]
  · exact Real.sqrt_nonneg _

/-- `∫₀¹ ℓ = (θ + cot θ)/2`: the area of one end. -/
theorem integral_hamEnd (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    ∫ y in (0 : ℝ)..1, hamEnd θ y = (θ + cos θ / sin θ) / 2 := by
  have hpi := pi_gt_three
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hc1 := cos_le_one θ
  have hcont := continuous_hamEnd hθ0 (by linarith)
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (cos θ))
    (hcont.intervalIntegrable (cos θ) 1)]
  have e1 : ∫ y in (0 : ℝ)..cos θ, hamEnd θ y =
      ∫ y in (0 : ℝ)..cos θ, (1 / sin θ + (-(cos θ / sin θ)) * y) := by
    refine integral_congr fun y hy => ?_
    rw [uIcc_of_le hc0] at hy
    simp only [hamEnd, if_pos hy.2]
    field_simp
    ring
  have e2 : ∫ y in cos θ..1, hamEnd θ y = ∫ y in cos θ..1, √(1 ^ 2 - y ^ 2) := by
    refine integral_congr fun y hy => ?_
    rw [uIcc_of_le hc1] at hy
    rw [one_pow]
    unfold hamEnd
    split_ifs with h
    · have hy' : y = cos θ := le_antisymm h hy.1
      rw [hy', show 1 - cos θ ^ 2 = sin θ ^ 2 by linarith [sin_sq_add_cos_sq θ],
        Real.sqrt_sq hs.le, show 1 - cos θ * cos θ = sin θ ^ 2 by linarith [sin_sq_add_cos_sq θ]]
      field_simp
    · rfl
  rw [e1, e2, integral_affine, integral_sqrt_sq_sub_sq' one_pos (by linarith) hc1 le_rfl,
    sqrtAnti_self one_pos, show cos θ = 1 * cos θ by ring,
    sqrtAnti_mul_cos one_pos hθ0.le (by linarith)]
  have hsc := sin_sq_add_cos_sq θ
  field_simp
  linear_combination (-(cos θ * 8)) * hsc

/-- **Lemma 5.6.1** (proof): `|K| ≥ 2r + θ + cot θ`. -/
theorem ofReal_le_volume_hamCap (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hr : 0 ≤ r) :
    ENNReal.ofReal (2 * r + θ + cos θ / sin θ) ≤ volume (hamCap θ r) := by
  have hpi := pi_gt_three
  have hcont := continuous_hamEnd hθ0 (by linarith)
  have hint : ∫ y in (0 : ℝ)..1, (2 * (r + hamEnd θ y)) = 2 * r + θ + cos θ / sin θ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (hcont.intervalIntegrable _ _), intervalIntegral.integral_const, integral_hamEnd hθ0 hθ1,
      smul_eq_mul]
    ring
  rw [← hint]
  refine lintegral_le_volume_of_slices (isClosed_hamCap θ r).measurableSet zero_le_one
    (continuous_const.mul (continuous_const.add hcont))
    (fun y hy => by have := hamEnd_nonneg hθ0 hθ1 hy.1; positivity) fun y hy => ?_
  rw [show 2 * (r + hamEnd θ y) = (r + hamEnd θ y) - (-(r + hamEnd θ y)) by ring,
    ← Real.volume_Icc]
  refine measure_mono fun x hx => ?_
  simp only [mem_ofPred_eq]
  rw [mem_hamCap_iff (by linarith)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨hy, fun t ht => ⟨?_, ?_⟩⟩
  · have := hamEnd_ineq hθ0 hθ1 (ψ := θ - t) (q := x - r) (by linarith [ht.2])
      (by linarith [ht.1]) hy.1 hy.2 (by linarith [hx.2])
    linarith
  · have := hamEnd_ineq hθ0 hθ1 (ψ := t) (q := -x - r) ht.1 ht.2 hy.1 hy.2
      (by linarith [hx.1])
    linarith

/-! ## The niche -/

/-- The closed circular segment `D` cut off by the chord `A'A`: the part above the floor of the
disc of radius `R = r/s` about `(0, −rc/s)`. -/
def segD (θ r : ℝ) : Set ℝ² :=
  {p | 0 ≤ p 1 ∧ p 0 ^ 2 + (p 1 + r * cos θ / sin θ) ^ 2 ≤ (r / sin θ) ^ 2}

theorem isClosed_segD (θ r : ℝ) : IsClosed (segD θ r) := by
  have h1 : Continuous fun p : ℝ² => p 1 := by fun_prop
  have h2 : Continuous fun p : ℝ² => p 0 ^ 2 + (p 1 + r * cos θ / sin θ) ^ 2 := by fun_prop
  exact (isClosed_le continuous_const h1).inter (isClosed_le h2 continuous_const)

/-- The inscribed-angle inequality, as a polynomial certificate: if `p` lies strictly below the
lines through `A = (r, 0)` with normal `u_α` and through `A' = (−r, 0)` with normal `u_β`, where
the normals make the angle `θ = a + b`, then `p` lies inside the circle through `A`, `A'` on which
the chord subtends `π − θ`. -/
lemma niche_core {a b r x y : ℝ} (ha : 0 < sin a) (hb : 0 < sin b) (hs : 0 < sin (a + b))
    (hy : 0 ≤ y) (h1 : x * sin a + y * cos a < r * sin a)
    (h2 : -(x * sin b) + y * cos b < r * sin b) :
    2 * y * r * cos (a + b) < sin (a + b) * (r ^ 2 - x ^ 2 - y ^ 2) := by
  set L1 := (r - x) * sin a - y * cos a
  set L2 := (x + r) * sin b - y * cos b
  have hL1 : 0 < L1 := by simp only [L1]; linarith
  have hL2 : 0 < L2 := by simp only [L2]; linarith
  have key : sin a * sin b * (sin (a + b) * (r ^ 2 - x ^ 2 - y ^ 2) - 2 * y * r * cos (a + b)) =
      sin (a + b) * L1 * L2 + y * sin a * L1 + y * sin b * L2 := by
    simp only [L1, L2]
    rw [sin_add, cos_add]
    linear_combination (cos b ^ 2 * (r * y - x * y) - cos b * sin b * y ^ 2 +
        2 * r * sin b ^ 2 * y - r * y + x * y) * sin_sq_add_cos_sq a +
      (cos a ^ 2 * (-r * y + x * y) - cos a * sin a * y ^ 2 + r * y - x * y) * sin_sq_add_cos_sq b
  have hpos : 0 < sin (a + b) * L1 * L2 + y * sin a * L1 + y * sin b * L2 := by
    have := mul_pos (mul_pos hs hL1) hL2
    have := mul_nonneg (mul_nonneg hy ha.le) hL1.le
    have := mul_nonneg (mul_nonneg hy hb.le) hL2.le
    linarith
  rw [← key] at hpos
  have := (pos_iff_pos_of_mul_pos hpos).1 (mul_pos ha hb)
  linarith

/-- **Lemma 5.6.1** (proof): `N(K) ⊆ D`. -/
theorem nicheθ_hamCap_subset (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hr : 0 ≤ r) :
    nicheθ θ θ (hamCap θ r) ⊆ segD θ r := by
  have hpi := pi_gt_three
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc := isCompact_hamCap (r := r) hθ0 hθ1
  have hne : (hamCap θ r).Nonempty := ⟨_, pt_zero_one_mem_hamCap hθ1 hr⟩
  have hmem := fun q => mem_hamCap_iff (r := r) (p := q) (by linarith : θ ≤ π)
  rintro p ⟨hpf, hpU⟩
  rw [fanθ_self] at hpf
  obtain ⟨t, ht, hw1, hw2⟩ := mem_iUnion₂.1 hpU
  have hα : supportFn (hamCap θ r) (al θ t) ≤ 1 + r * sin (θ - t) :=
    (supportFn_le_iff hc hne _ _).2 fun q hq => by
      rw [inner_u_al]; exact ((hmem q).1 hq).2 t (Ioo_subset_Icc_self ht) |>.1
  have hβ : supportFn (hamCap θ r) (be t) ≤ 1 + r * sin t :=
    (supportFn_le_iff hc hne _ _).2 fun q hq => by
      rw [inner_u_be]; exact ((hmem q).1 hq).2 t (Ioo_subset_Icc_self ht) |>.2
  have h1 : p 0 * sin (θ - t) + p 1 * cos (θ - t) < r * sin (θ - t) := by
    have : ⟪p, u (al θ t)⟫ < _ := hw1
    rw [inner_u_al] at this; linarith
  have h2 : -(p 0 * sin t) + p 1 * cos t < r * sin t := by
    have : ⟪p, u (be t)⟫ < _ := hw2
    rw [inner_u_be] at this; linarith
  have hsa : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])
  have hsb : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  have hcore := niche_core (a := θ - t) (b := t) hsa hsb (by rwa [sub_add_cancel]) hpf h1 h2
  rw [sub_add_cancel] at hcore
  refine ⟨hpf, ?_⟩
  have e : (r / sin θ) ^ 2 - (p 0 ^ 2 + (p 1 + r * cos θ / sin θ) ^ 2) =
      (sin θ * (r ^ 2 - p 0 ^ 2 - p 1 ^ 2) - 2 * p 1 * r * cos θ) / sin θ := by
    field_simp
    linear_combination (-r ^ 2) * sin_sq_add_cos_sq θ
  have : 0 ≤ (sin θ * (r ^ 2 - p 0 ^ 2 - p 1 ^ 2) - 2 * p 1 * r * cos θ) / sin θ :=
    div_nonneg (by linarith) hsθ.le
  linarith

/-- `D ⊆ K` as soon as the segment is no higher than the hallway: `r(1 − c) ≤ s`. -/
theorem segD_subset_hamCap (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hr : 0 ≤ r)
    (hh : r * (1 - cos θ) ≤ sin θ) : segD θ r ⊆ hamCap θ r := by
  have hpi := pi_gt_three
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcθ : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  rintro p ⟨hy, hD⟩
  have hk : 0 ≤ r * cos θ / sin θ := by positivity
  have hR : 0 ≤ r / sin θ := by positivity
  -- the height: `y + k ≤ R`
  have hyR : p 1 + r * cos θ / sin θ ≤ r / sin θ :=
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p 0)]) hR).2
  have hy1 : p 1 ≤ 1 := by
    have e : r / sin θ - r * cos θ / sin θ = r * (1 - cos θ) / sin θ := by ring
    have : r * (1 - cos θ) / sin θ ≤ 1 := by rw [div_le_one hsθ]; exact hh
    linarith
  -- the width: `x² ≤ R² − k² = r²`
  have hx : p 0 ^ 2 ≤ r ^ 2 := by
    have e : (r / sin θ) ^ 2 - (r * cos θ / sin θ) ^ 2 = r ^ 2 := by
      field_simp; linear_combination (-r ^ 2) * sin_sq_add_cos_sq θ
    nlinarith
  have hx' := abs_le_of_sq_le_sq' hx hr
  rw [mem_hamCap_iff (by linarith)]
  refine ⟨⟨hy, hy1⟩, fun t ht => ⟨?_, ?_⟩⟩
  · have hsa : 0 ≤ sin (θ - t) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
    have := mul_le_mul_of_nonneg_right hx'.2 hsa
    have := mul_le_mul_of_nonneg_left (cos_le_one (θ - t)) hy
    linarith
  · have hsb : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
    have := mul_le_mul_of_nonneg_right hx'.1 hsb
    have := mul_le_mul_of_nonneg_left (cos_le_one t) hy
    linarith

/-- **Lemma 5.6.1** (proof): `|D| ≤ R²(2θ − sin 2θ)/2 = r²(θ − sc)/s²`. -/
theorem volume_segD_le (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hr : 0 < r) :
    volume (segD θ r) ≤
      ENNReal.ofReal (r ^ 2 * (θ - sin θ * cos θ) / sin θ ^ 2) := by
  have hpi := pi_gt_three
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcθ : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  set R := r / sin θ with hRdef
  set k := r * cos θ / sin θ with hkdef
  have hR : 0 < R := by positivity
  have hkR : k = R * cos θ := by simp only [hRdef, hkdef]; ring
  have hk : 0 ≤ k := by positivity
  have hkR' : k ≤ R := by rw [hkR]; nlinarith [cos_le_one θ]
  have hf : Continuous fun y => 2 * √(R ^ 2 - (y + k) ^ 2) :=
    continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))
  have hint : ∫ y in (0 : ℝ)..(R - k), 2 * √(R ^ 2 - (y + k) ^ 2) =
      r ^ 2 * (θ - sin θ * cos θ) / sin θ ^ 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun v => √(R ^ 2 - v ^ 2)), zero_add,
      sub_add_cancel, integral_sqrt_sq_sub_sq' hR (by linarith) hkR' le_rfl, sqrtAnti_self hR,
      hkR, sqrtAnti_mul_cos hR hθ0.le (by linarith), hRdef]
    field_simp
    ring
  rw [← hint]
  refine volume_le_of_slices_Icc (isClosed_segD θ r).measurableSet (by linarith)
    hf (fun y _ => by positivity) (fun p hp => ⟨hp.1, ?_⟩) fun y hy => ?_
  · obtain ⟨-, hp2⟩ := hp
    have hsq : (p 1 + k) ^ 2 ≤ R ^ 2 := by
      have := sq_nonneg (p 0); simp only [hkdef, hRdef]; linarith
    have := (abs_le_of_sq_le_sq' hsq hR.le).2
    linarith
  · rw [show 2 * √(R ^ 2 - (y + k) ^ 2) =
      √(R ^ 2 - (y + k) ^ 2) - (-√(R ^ 2 - (y + k) ^ 2)) by ring, ← Real.volume_Icc]
    refine measure_mono fun x hx => ?_
    obtain ⟨-, hD⟩ := hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hD
    exact abs_le.1 (Real.abs_le_sqrt (by linarith))

/-! ## Lemma 5.6.1 -/

/-- **Lemma 5.6.1** (the θ-Hammersley sofa), at the level of caps: with `r = s²/z`,
`A(K) ≥ 2r + θ + cot θ − r² z/s² = H(θ)`, and the niche fits in the central rectangle because
its height `s(1 − c)/z` is below one (`s < θ`). -/
theorem lemma561Cap : Lemma561Cap := by
  intro θ hθ0 hθ1
  have hpi := pi_gt_three
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcθ : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hz : 0 < θ - sin θ * cos θ := by linarith [sin_mul_cos_lt hθ0]
  set r := sin θ ^ 2 / (θ - sin θ * cos θ) with hrdef
  have hr0 : 0 < r := by positivity
  have hh : r * (1 - cos θ) ≤ sin θ := by
    rw [hrdef, div_mul_eq_mul_div, div_le_iff₀ hz]
    nlinarith [sin_le hθ0.le]
  have hK := isCapθ_hamCap hθ0 hθ1 hr0.le
  have hND := nicheθ_hamCap_subset hθ0 hθ1 hr0.le
  refine ⟨hamCap θ r, hK, hND.trans (segD_subset_hamCap hθ0 hθ1 hr0.le hh), ?_⟩
  have h1 := ofReal_le_volume_hamCap hθ0 hθ1 hr0.le
  have h2 := (measure_mono hND).trans (volume_segD_le hθ0 hθ1 hr0)
  have e1 := (ENNReal.ofReal_le_iff_le_toReal hK.isCompact.measure_lt_top.ne).1 h1
  have e2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  have e : 2 * r + θ + cos θ / sin θ - r ^ 2 * (θ - sin θ * cos θ) / sin θ ^ 2 =
      hammersleyH θ := by
    rw [hammersleyH, hrdef]
    field_simp
    ring
  rw [areaθ]
  linarith

end AngledSofa.Acute
