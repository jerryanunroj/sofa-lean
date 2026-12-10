import SofaProof.Obtuse.PatternI.C2076Len2

/-!
# The derivative of the arc-length parametrization

`gam K a b` (`C2076Len2.lean`) is the arc-length parametrization of the part of `∂K` with outer
normals in `(a, b]`. Here we show that for almost every `x ∈ (arcFn a, arcFn b)` it has derivative
`v(φ(x))`, where `φ = phiOf K a b` is the inverse normal angle (`gam_hasDerivAt_ae`).

* `norm_vtxP_sub_sub_le`: `‖v⁺(r) − v⁺(s) − σ_K((s, r]) v_s‖ ≤ σ_K((s, r]) (r − s)`, from
  `v⁺(r) − v⁺(s) = ∫_{(s,r]} v_t σ_K(dt)` (Baek's Theorem 5.2.2) and `‖v_t − v_s‖ ≤ |t − s|`;
* `norm_vtxM_sub_sub_le`: the same with the left vertex `v⁻(r)` and `σ_K((s, r))`;
* `norm_gam_sub_sub_le`: `‖γ(y) − γ(x) − (y − x) v_{φ(x)}‖ ≤ (y − x)(φ(y) − φ(x))` for
  `x ≤ y ≤ arcFn b`;
* `gam_hasDerivAt_of_continuousAt`: `γ'(x) = v_{φ(x)}` wherever `φ` is continuous;
* `gam_hasDerivAt_ae`: `φ` is monotone, so it is continuous off a countable set.

No convexity of `K` is needed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Filter Topology MeasureTheory Sofa
open scoped EuclideanGeometry RealInnerProductSpace ENNReal NNReal

variable {K : Set ℝ²}

/-- `v` is `1`-Lipschitz: `‖v_b − v_a‖ ≤ |b − a|`. -/
theorem norm_v_sub_le' (a b : ℝ) : ‖v b - v a‖ ≤ |b - a| := by
  have := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := v) (f' := fun t => -u t) (C := 1) (fun t _ => (hasDerivAt_v t).hasDerivWithinAt)
    (fun t _ => by rw [norm_neg, norm_u]) (mem_univ a) (mem_univ b)
  rwa [one_mul, Real.norm_eq_abs] at this

/-- `‖v⁺(r) − v⁺(s) − σ_K((s, r]) v_s‖ ≤ σ_K((s, r]) (r − s)`. -/
theorem norm_vtxP_sub_sub_le (hK : IsCompact K) (hne : K.Nonempty) {s r : ℝ} (hsr : s ≤ r) :
    ‖vtxP K r - vtxP K s - (arcFn K r - arcFn K s) • v s‖ ≤
      (arcFn K r - arcFn K s) * (r - s) := by
  have hfin : sigmaK K (Ioc s r) < ⊤ := lt_top_iff_ne_top.2 (sigmaK_Ioc_ne_top hK hne s r)
  have hreal : (sigmaK K).real (Ioc s r) = arcFn K r - arcFn K s := by
    rw [Measure.real, sigmaK_Ioc_toReal hK hne hsr]
  have hint : IntegrableOn v (Ioc s r) (sigmaK K) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc
      (Continuous.continuousOn continuous_v)).mono_set Ioc_subset_Icc_self
  have hc : (arcFn K r - arcFn K s) • v s = ∫ t in Ioc s r, v s ∂(sigmaK K) := by
    rw [setIntegral_const, hreal]
  have e : vtxP K r - vtxP K s - (arcFn K r - arcFn K s) • v s =
      ∫ t in Ioc s r, (v t - v s) ∂(sigmaK K) := by
    rw [vtxP_sub_eq_setIntegral hK hne hsr, hc, integral_sub hint (integrableOn_const hfin.ne)]
  rw [e]
  have h := norm_setIntegral_le_of_norm_le_const (μ := sigmaK K) (s := Ioc s r)
    (f := fun t => v t - v s) (C := r - s) hfin fun t ht => by
      refine (norm_v_sub_le' s t).trans ?_
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
  rw [hreal, mul_comm] at h
  exact h

/-- `‖v⁻(r) − v⁺(s) − σ_K((s, r)) v_s‖ ≤ σ_K((s, r)) (r − s)` for `s < r`. -/
theorem norm_vtxM_sub_sub_le (hK : IsCompact K) (hne : K.Nonempty) {s r : ℝ} (hsr : s < r) :
    ‖vtxM K r - vtxP K s - (arcFn K r - edgeLength K r - arcFn K s) • v s‖ ≤
      (arcFn K r - edgeLength K r - arcFn K s) * (r - s) := by
  have h1 : Tendsto (fun q => ‖vtxP K q - vtxP K s - (arcFn K q - arcFn K s) • v s‖) (𝓝[<] r)
      (𝓝 ‖vtxM K r - vtxP K s - (arcFn K r - edgeLength K r - arcFn K s) • v s‖) :=
    (((tendsto_vtxP_left hK hne r).sub_const _).sub
      (((tendsto_arcFn_nhdsLT hK hne r).sub_const _).smul_const _)).norm
  have h2 : Tendsto (fun q => (arcFn K q - arcFn K s) * (r - s)) (𝓝[<] r)
      (𝓝 ((arcFn K r - edgeLength K r - arcFn K s) * (r - s))) :=
    ((tendsto_arcFn_nhdsLT hK hne r).sub_const _).mul_const _
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hsr] with q hq
  refine (norm_vtxP_sub_sub_le hK hne hq.1.le).trans ?_
  have : 0 ≤ arcFn K q - arcFn K s := by linarith [arcFn_mono hK hne hq.1.le]
  exact mul_le_mul_of_nonneg_left (by linarith [hq.2]) this

section
variable (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a ≤ b)
include hK hne hab

/-- The first-order estimate: `‖γ(y) − γ(x) − (y − x) v_{φ(x)}‖ ≤ (y − x)(φ(y) − φ(x))` for
`x ≤ y ≤ arcFn b`. -/
theorem norm_gam_sub_sub_le {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ arcFn K b) :
    ‖gam K a b y - gam K a b x - (y - x) • v (phiOf K a b x)‖ ≤
      (y - x) * (phiOf K a b y - phiOf K a b x) := by
  have hx : x ≤ arcFn K b := hxy.trans hy
  set φ₁ := phiOf K a b x with hφ₁
  set φ₂ := phiOf K a b y with hφ₂
  have h12 : φ₁ ≤ φ₂ := phiOf_mono hK hne hab hxy hy
  have hm1 := phiOf_mem hK hne hab hx
  have hf1 := le_arcFn_phiOf hK hne hab hx
  rcases eq_or_lt_of_le h12 with he | hlt
  · have e : gam K a b y - gam K a b x - (y - x) • v φ₁ = 0 := by
      unfold gam; rw [← hφ₁, ← hφ₂, ← he]; module
    rw [e, norm_zero, ← he, sub_self, mul_zero]
  · have hc2 := arcFn_sub_le_of_phiOf hK hne hab hy (lt_of_le_of_lt hm1.1 hlt)
    have hch := norm_vtxM_sub_sub_le hK hne hlt
    have hM : 0 ≤ arcFn K φ₂ - edgeLength K φ₂ - arcFn K φ₁ := by
      linarith [arcFn_sub_edgeLength_ge hK hne hlt]
    set A := y - (arcFn K φ₂ - edgeLength K φ₂)
    have e : gam K a b y - gam K a b x - (y - x) • v φ₁ =
        (vtxM K φ₂ - vtxP K φ₁ - (arcFn K φ₂ - edgeLength K φ₂ - arcFn K φ₁) • v φ₁) +
          A • (v φ₂ - v φ₁) := by
      unfold gam
      rw [← hφ₁, ← hφ₂]
      have hv := vtxP_sub_vtxM K φ₂
      rw [sub_eq_iff_eq_add] at hv
      rw [hv]
      simp only [A]
      module
    rw [e]
    have hA : 0 ≤ A := by simp only [A]; linarith
    have hvv : ‖v φ₂ - v φ₁‖ ≤ φ₂ - φ₁ := by
      have := norm_v_sub_le' φ₁ φ₂
      rwa [abs_of_nonneg (by linarith)] at this
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA]
    have : A * ‖v φ₂ - v φ₁‖ ≤ A * (φ₂ - φ₁) := mul_le_mul_of_nonneg_left hvv hA
    have hyx : y - x = A + (arcFn K φ₂ - edgeLength K φ₂ - arcFn K φ₁) + (arcFn K φ₁ - x) := by
      simp only [A]; ring
    rw [hyx]
    nlinarith

/-- The two-sided first-order estimate:
`‖γ(y) − γ(x) − (y − x) v_{φ(x)}‖ ≤ 2 |y − x| |φ(y) − φ(x)|` for `x, y ≤ arcFn b`. -/
theorem norm_gam_sub_sub_le_abs {x y : ℝ} (hx : x ≤ arcFn K b) (hy : y ≤ arcFn K b) :
    ‖gam K a b y - gam K a b x - (y - x) • v (phiOf K a b x)‖ ≤
      2 * (|y - x| * |phiOf K a b y - phiOf K a b x|) := by
  rcases le_total x y with h | h
  · have h1 := norm_gam_sub_sub_le hK hne hab h hy
    have hφ : phiOf K a b x ≤ phiOf K a b y := phiOf_mono hK hne hab h hy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have : 0 ≤ (y - x) * (phiOf K a b y - phiOf K a b x) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have h1 := norm_gam_sub_sub_le hK hne hab h hx
    have hφ : phiOf K a b y ≤ phiOf K a b x := phiOf_mono hK hne hab h hx
    have hvv : ‖v (phiOf K a b x) - v (phiOf K a b y)‖ ≤ phiOf K a b x - phiOf K a b y := by
      have := norm_v_sub_le' (phiOf K a b y) (phiOf K a b x)
      rwa [abs_of_nonneg (by linarith)] at this
    have e : gam K a b y - gam K a b x - (y - x) • v (phiOf K a b x) =
        -(gam K a b x - gam K a b y - (x - y) • v (phiOf K a b y)) +
          (x - y) • (v (phiOf K a b x) - v (phiOf K a b y)) := by
      module
    rw [e, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have : (x - y) * ‖v (phiOf K a b x) - v (phiOf K a b y)‖ ≤
        (x - y) * (phiOf K a b x - phiOf K a b y) :=
      mul_le_mul_of_nonneg_left hvv (by linarith)
    nlinarith

/-- `γ'(x) = v_{φ(x)}` at every `x < arcFn b` where `φ` is continuous. -/
theorem gam_hasDerivAt_of_continuousAt {x : ℝ} (hx : x < arcFn K b)
    (hc : ContinuousAt (phiOf K a b) x) : HasDerivAt (gam K a b) (v (phiOf K a b x)) x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc' := Metric.continuousAt_iff.1 hc (ε / 2) (by linarith)
  obtain ⟨δ, hδ, hδφ⟩ := hc'
  filter_upwards [Iio_mem_nhds hx, Metric.ball_mem_nhds x hδ] with y hy hyb
  have h := norm_gam_sub_sub_le_abs hK hne hab hx.le (le_of_lt hy) (y := y)
  have hφ : |phiOf K a b y - phiOf K a b x| < ε / 2 := by
    have := hδφ (Metric.mem_ball.1 hyb)
    rwa [Real.dist_eq] at this
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  have : |y - x| * |phiOf K a b y - phiOf K a b x| ≤ |y - x| * (ε / 2) :=
    mul_le_mul_of_nonneg_left hφ.le (abs_nonneg _)
  linarith

/-- **The derivative of the arc-length parametrization**: for almost every
`x ∈ (arcFn a, arcFn b)`, `γ'(x) = v_{φ(x)}`. -/
theorem gam_hasDerivAt_ae :
    ∀ᵐ x, x ∈ Ioo (arcFn K a) (arcFn K b) → HasDerivAt (gam K a b) (v (phiOf K a b x)) x := by
  set f : ℝ → ℝ := fun x => phiOf K a b (min x (arcFn K b))
  have hf : Monotone f := fun x y hxy =>
    phiOf_mono hK hne hab (min_le_min_right _ hxy) (min_le_right _ _)
  filter_upwards [hf.countable_not_continuousAt.ae_notMem volume] with x hx hxI
  have hcf : ContinuousAt f x := by simpa using hx
  have heq : f =ᶠ[𝓝 x] phiOf K a b := by
    filter_upwards [Iio_mem_nhds hxI.2] with y hy
    simp only [f, min_eq_left (le_of_lt (mem_Iio.1 hy))]
  exact gam_hasDerivAt_of_continuousAt hK hne hab hxI.2 (hcf.congr heq)

end

end AngledSofa.Obtuse.PatternI.C2076
