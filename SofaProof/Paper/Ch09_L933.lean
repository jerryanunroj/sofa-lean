import SofaProof.Paper.Ch02ProductRule

/-!
# Lemma 9.3.3: the variation of the curve-area functional

Let `C^BV[a, b]` be the continuous curves `x : [a, b] → ℝ²` of bounded variation (Section 9.3).
The curve-area functional is `J(x) = ½ ∫_{(a,b]} x × dx`, where for a measure `μ = (μ₁, μ₂)`
we write `p × μ = p₁ μ₂ − p₂ μ₁`.

**Lemma 9.3.3.** For a continuous curve `x` of bounded variation on `[a, b]` and an affine
variation through such curves,
`J̇(x) = ∫_{(a,b]} ẋ × dx + ½ [x × ẋ]_a^b`.

## Formalization

Curves take values in `Fin 2 → ℝ`, with `cross p q = p₀ q₁ − p₁ q₀`, as in Lemma 2.3.1
(`Ch02ProductRule.lean`). The Lebesgue–Stieltjes integral `∫_{(a,b]} φ dF` is `lsIntegral`
from that file (the Jordan decomposition of `F`), and the vector integral is
`crossInt hab x … p = ∫_{(a,b]} p × dx = ∫ p₀ dx₁ − ∫ p₁ dx₀`.
The functional is `curveJBV hab x … = ½ crossInt hab x … x`.

An affine variation through `C^BV[a, b]` is `λ ↦ x + λ y` with `x, y ∈ C^BV[a, b]` (so
`ẋ = y`). `lem933` gives the derivative at every `λ₀`, which is the printed formula for the
curve `x + λ₀ y`; `lem933_zero` is the printed formula at `λ₀ = 0`.

The two ingredients are:
* `lsIntegral_eq_of_decomp`: `∫ φ dF` may be computed from any decomposition `F = P − N` into
  Stieltjes functions on `[a, b]`, for `φ` continuous on `[a, b]`. Hence `∫ φ dF` is linear in
  `F` (`lsIntegral_add_mul`), and `J(x + λ y)` is a quadratic polynomial in `λ`
  (`two_mul_curveJBV_aff`).
* the product rule (Lemma 2.3.1, `lem231`), which for continuous curves gives
  `∫ x × dy = ∫ y × dx + [x × y]_a^b`.
-/

noncomputable section

namespace AngledSofa.Paper

open Set Filter MeasureTheory Function Topology
open scoped NNReal

variable {a b : ℝ}

/-! ## Bounded variation and right continuity of affine combinations -/

/-- The variation of a sum is at most the sum of the variations. -/
theorem eVariationOn_add_le' {F G : ℝ → ℝ} (s : Set ℝ) :
    eVariationOn (fun t => F t + G t) s ≤ eVariationOn F s + eVariationOn G s := by
  refine iSup_le fun p => ?_
  calc ∑ i ∈ Finset.range p.1, edist (F (p.2.1 (i + 1)) + G (p.2.1 (i + 1)))
          (F (p.2.1 i) + G (p.2.1 i))
      ≤ ∑ i ∈ Finset.range p.1, (edist (F (p.2.1 (i + 1))) (F (p.2.1 i)) +
          edist (G (p.2.1 (i + 1))) (G (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ = ∑ i ∈ Finset.range p.1, edist (F (p.2.1 (i + 1))) (F (p.2.1 i)) +
          ∑ i ∈ Finset.range p.1, edist (G (p.2.1 (i + 1))) (G (p.2.1 i)) :=
        Finset.sum_add_distrib
    _ ≤ eVariationOn F s + eVariationOn G s :=
        add_le_add (eVariationOn.sum_le (f := F) p.2.2.1 p.2.2.2)
          (eVariationOn.sum_le (f := G) p.2.2.1 p.2.2.2)

theorem bv_add_mul {F G : ℝ → ℝ} {s : Set ℝ} (hF : BoundedVariationOn F s)
    (hG : BoundedVariationOn G s) (l : ℝ) : BoundedVariationOn (fun t => F t + l * G t) s := by
  have hc : BoundedVariationOn (fun _ : ℝ => l) s := by
    have : eVariationOn (fun _ : ℝ => l) s = 0 :=
      eVariationOn.constant_on (by simp [Set.Subsingleton])
    simp [BoundedVariationOn, this]
  have hlG : BoundedVariationOn (fun t => l * G t) s := hc.mul hG
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hF, hlG⟩) (eVariationOn_add_le' s)

theorem rightContOn_of_continuousOn {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b)) :
    RightContOn F a b := fun x hx =>
  (hF x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))

/-! ## Independence of the decomposition -/

/-- `∫_{(a,b]} φ dP − ∫_{(a,b]} φ dN` for Stieltjes functions `P, N`. -/
def lsDiff (a b : ℝ) (P N : StieltjesFunction ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ x in Ioc a b, φ x ∂P.measure) - ∫ x in Ioc a b, φ x ∂N.measure

theorem integrableOn_Ioc_of_continuousOn (P : StieltjesFunction ℝ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) : IntegrableOn φ (Ioc a b) P.measure :=
  (hφ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Two Stieltjes functions whose increments agree on `[a, b]` have the same measure on
`(a, b]`. -/
theorem restrict_measure_eq_of_eqOn (P Q : StieltjesFunction ℝ)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, P y - P x = Q y - Q x) :
    P.measure.restrict (Ioc a b) = Q.measure.restrict (Ioc a b) := by
  have key : ∀ u v : ℝ, P.measure (Ioc u v ∩ Ioc a b) = Q.measure (Ioc u v ∩ Ioc a b) := by
    intro u v
    rw [Ioc_inter_Ioc]
    rcases lt_or_ge (u ⊔ a) (v ⊓ b) with huv | huv
    · rw [P.measure_Ioc, Q.measure_Ioc]
      have h1 : u ⊔ a ∈ Icc a b := ⟨le_sup_right, huv.le.trans inf_le_right⟩
      have h2 : v ⊓ b ∈ Icc a b := ⟨le_sup_right.trans huv.le, inf_le_right⟩
      rw [h _ h1 _ h2]
    · rw [Ioc_eq_empty (not_lt.2 huv), measure_empty, measure_empty]
  have := isFiniteMeasure_restrict_Ioc P a b
  refine Measure.ext_of_Ioc_finite _ _ ?_ fun u v _ => ?_
  · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      ← inter_self (Ioc a b), key]
  · rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc, key]

/-- `lsDiff` depends only on `P − N` on `[a, b]`, for `φ` continuous on `[a, b]`. -/
theorem lsDiff_eq_of_eqOn {P N P' N' : StieltjesFunction ℝ}
    (h : ∀ x ∈ Icc a b, P x - N x = P' x - N' x) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b)) :
    lsDiff a b P N φ = lsDiff a b P' N' φ := by
  have hm : (P + N').measure.restrict (Ioc a b) = (P' + N).measure.restrict (Ioc a b) := by
    refine restrict_measure_eq_of_eqOn _ _ fun x hx y hy => ?_
    simp only [StieltjesFunction.add_apply]
    have := h x hx; have := h y hy; linarith
  rw [StieltjesFunction.measure_add, StieltjesFunction.measure_add, Measure.restrict_add,
    Measure.restrict_add] at hm
  have e := congrArg (fun μ => ∫ x, φ x ∂μ) hm
  rw [integral_add_measure (integrableOn_Ioc_of_continuousOn P hφ)
      (integrableOn_Ioc_of_continuousOn N' hφ),
    integral_add_measure (integrableOn_Ioc_of_continuousOn P' hφ)
      (integrableOn_Ioc_of_continuousOn N hφ)] at e
  simp only [lsDiff]
  linarith

theorem lsIntegral_eq_lsDiff (hab : a ≤ b) {F : ℝ → ℝ} (hF : BoundedVariationOn F (Icc a b))
    (hr : RightContOn F a b) (φ : ℝ → ℝ) :
    lsIntegral hab hF hr φ = lsDiff a b (jordanPos hab hF hr) (jordanNeg hab hF hr) φ := rfl

/-- `∫_{(a,b]} φ dF` may be computed from any decomposition `F = P − N` on `[a, b]` into
Stieltjes functions, for `φ` continuous on `[a, b]`. -/
theorem lsIntegral_eq_of_decomp (hab : a ≤ b) {F : ℝ → ℝ} (hF : BoundedVariationOn F (Icc a b))
    (hr : RightContOn F a b) (P N : StieltjesFunction ℝ) (hEq : ∀ x ∈ Icc a b, F x = P x - N x)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b)) :
    lsIntegral hab hF hr φ = lsDiff a b P N φ := by
  rw [lsIntegral_eq_lsDiff]
  exact lsDiff_eq_of_eqOn (fun x hx => by rw [← eq_jordan hab hF hr hx, hEq x hx]) hφ

theorem lsDiff_add (P N P' N' : StieltjesFunction ℝ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) :
    lsDiff a b (P + P') (N + N') φ = lsDiff a b P N φ + lsDiff a b P' N' φ := by
  simp only [lsDiff, StieltjesFunction.measure_add, Measure.restrict_add]
  rw [integral_add_measure (integrableOn_Ioc_of_continuousOn P hφ)
      (integrableOn_Ioc_of_continuousOn P' hφ),
    integral_add_measure (integrableOn_Ioc_of_continuousOn N hφ)
      (integrableOn_Ioc_of_continuousOn N' hφ)]
  ring

theorem lsDiff_smul (c : ℝ≥0) (P N : StieltjesFunction ℝ) (φ : ℝ → ℝ) :
    lsDiff a b (c • P) (c • N) φ = c * lsDiff a b P N φ := by
  simp only [lsDiff, StieltjesFunction.measure_smul, Measure.restrict_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  ring

theorem lsDiff_swap (P N : StieltjesFunction ℝ) (φ : ℝ → ℝ) :
    lsDiff a b N P φ = -lsDiff a b P N φ := by
  simp only [lsDiff]; ring

/-- **Linearity of `∫ φ dF` in `F`**: `∫ φ d(F + λ G) = ∫ φ dF + λ ∫ φ dG`, for `φ` continuous
on `[a, b]`. -/
theorem lsIntegral_add_mul (hab : a ≤ b) {F G : ℝ → ℝ} (hF : BoundedVariationOn F (Icc a b))
    (hFr : RightContOn F a b) (hG : BoundedVariationOn G (Icc a b)) (hGr : RightContOn G a b)
    (l : ℝ) (hH : BoundedVariationOn (fun t => F t + l * G t) (Icc a b))
    (hHr : RightContOn (fun t => F t + l * G t) a b) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) :
    lsIntegral hab hH hHr φ = lsIntegral hab hF hFr φ + l * lsIntegral hab hG hGr φ := by
  set V := jordanPos hab hF hFr
  set W := jordanNeg hab hF hFr
  set V' := jordanPos hab hG hGr
  set W' := jordanNeg hab hG hGr
  rw [lsIntegral_eq_lsDiff hab hF, lsIntegral_eq_lsDiff hab hG]
  rcases le_total 0 l with hl | hl
  · let c : ℝ≥0 := ⟨l, hl⟩
    rw [lsIntegral_eq_of_decomp hab hH hHr (V + c • V') (W + c • W') ?_ hφ, lsDiff_add _ _ _ _ hφ,
      lsDiff_smul]
    · rfl
    intro x hx
    show F x + l * G x = (V x + l * V' x) - (W x + l * W' x)
    rw [eq_jordan hab hF hFr hx, eq_jordan hab hG hGr hx]; ring
  · let c : ℝ≥0 := ⟨-l, neg_nonneg.2 hl⟩
    rw [lsIntegral_eq_of_decomp hab hH hHr (V + c • W') (W + c • V') ?_ hφ, lsDiff_add _ _ _ _ hφ,
      lsDiff_smul, lsDiff_swap V' W']
    · show _ + (-l) * -_ = _; ring
    intro x hx
    show F x + l * G x = (V x + (-l) * W' x) - (W x + (-l) * V' x)
    rw [eq_jordan hab hF hFr hx, eq_jordan hab hG hGr hx]; ring

/-- Linearity of `∫ φ dF` in `φ`, for `φ, ψ` continuous on `[a, b]`. -/
theorem lsIntegral_integrand_add_mul (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : BoundedVariationOn F (Icc a b)) (hFr : RightContOn F a b) {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hψ : ContinuousOn ψ (Icc a b)) (l : ℝ) :
    lsIntegral hab hF hFr (fun t => φ t + l * ψ t) =
      lsIntegral hab hF hFr φ + l * lsIntegral hab hF hFr ψ := by
  simp only [lsIntegral]
  rw [integral_add (integrableOn_Ioc_of_continuousOn _ hφ)
      ((integrableOn_Ioc_of_continuousOn _ hψ).const_mul l),
    integral_add (integrableOn_Ioc_of_continuousOn _ hφ)
      ((integrableOn_Ioc_of_continuousOn _ hψ).const_mul l),
    integral_const_mul, integral_const_mul]
  ring

/-- `∫ φ dF` depends only on `φ` on `(a, b]`. -/
theorem lsIntegral_congr_integrand (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : BoundedVariationOn F (Icc a b)) (hFr : RightContOn F a b) {φ ψ : ℝ → ℝ}
    (h : EqOn φ ψ (Ioc a b)) : lsIntegral hab hF hFr φ = lsIntegral hab hF hFr ψ := by
  simp only [lsIntegral]
  rw [setIntegral_congr_fun measurableSet_Ioc h, setIntegral_congr_fun measurableSet_Ioc h]

/-- `∫ φ dF` depends only on `F` (not on the proofs). -/
theorem lsIntegral_congr_fun (hab : a ≤ b) {F G : ℝ → ℝ} (hFG : F = G)
    (hF : BoundedVariationOn F (Icc a b)) (hFr : RightContOn F a b)
    (hG : BoundedVariationOn G (Icc a b)) (hGr : RightContOn G a b) (φ : ℝ → ℝ) :
    lsIntegral hab hF hFr φ = lsIntegral hab hG hGr φ := by
  subst hFG; rfl

theorem leftLim_eq_of_continuousOn {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b)) {t : ℝ}
    (ht : t ∈ Ioc a b) : leftLim F t = F t := by
  apply leftLim_eq_of_tendsto
  exact (hF t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioo_mem_nhdsLT ht.1)
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))

/-! ## The curve-area functional on `C^BV[a, b]` -/

/-- `∫_{(a,b]} p × dx = ∫ p₀ dx₁ − ∫ p₁ dx₀`, for a curve `x` of bounded variation. -/
def crossInt (hab : a ≤ b) (x : ℝ → Fin 2 → ℝ)
    (hx : ∀ i, BoundedVariationOn (fun t => x t i) (Icc a b))
    (hxr : ∀ i, RightContOn (fun t => x t i) a b) (p : ℝ → Fin 2 → ℝ) : ℝ :=
  lsIntegral hab (hx 1) (hxr 1) (fun t => p t 0) - lsIntegral hab (hx 0) (hxr 0) (fun t => p t 1)

/-- The **curve-area functional** `J(x) = ½ ∫_{(a,b]} x × dx` of Section 9.3. -/
def curveJBV (hab : a ≤ b) (x : ℝ → Fin 2 → ℝ)
    (hx : ∀ i, BoundedVariationOn (fun t => x t i) (Icc a b))
    (hxr : ∀ i, RightContOn (fun t => x t i) a b) : ℝ :=
  crossInt hab x hx hxr x / 2

theorem bvAff {x y : ℝ → Fin 2 → ℝ}
    (hx : ∀ i, BoundedVariationOn (fun t => x t i) (Icc a b))
    (hy : ∀ i, BoundedVariationOn (fun t => y t i) (Icc a b)) (l : ℝ) :
    ∀ i, BoundedVariationOn (fun t => (x t + l • y t) i) (Icc a b) :=
  fun i => bv_add_mul (hx i) (hy i) l

theorem continuousOn_coord {x : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Icc a b)) (i : Fin 2) :
    ContinuousOn (fun t => x t i) (Icc a b) :=
  (continuous_apply i).comp_continuousOn hxc

theorem continuousOn_aff {x y : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Icc a b))
    (hyc : ContinuousOn y (Icc a b)) (l : ℝ) :
    ContinuousOn (fun t => x t + l • y t) (Icc a b) :=
  hxc.add (hyc.const_smul l)

theorem rcOf {x : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Icc a b)) :
    ∀ i, RightContOn (fun t => x t i) a b :=
  fun i => rightContOn_of_continuousOn (continuousOn_coord hxc i)

/-- Linearity of `crossInt` in the integrator. -/
theorem crossInt_aff (hab : a ≤ b) {x y p : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Icc a b))
    (hyc : ContinuousOn y (Icc a b)) (hpc : ContinuousOn p (Icc a b))
    (hx : ∀ i, BoundedVariationOn (fun t => x t i) (Icc a b))
    (hy : ∀ i, BoundedVariationOn (fun t => y t i) (Icc a b)) (l : ℝ) :
    crossInt hab (fun t => x t + l • y t) (bvAff hx hy l) (rcOf (continuousOn_aff hxc hyc l)) p =
      crossInt hab x hx (rcOf hxc) p + l * crossInt hab y hy (rcOf hyc) p := by
  simp only [crossInt]
  have h := fun i (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Icc a b)) =>
    lsIntegral_add_mul hab (hx i) (rcOf hxc i) (hy i) (rcOf hyc i) l (bvAff hx hy l i)
      (rcOf (continuousOn_aff hxc hyc l) i) hφ
  rw [h 1 _ (continuousOn_coord hpc 0), h 0 _ (continuousOn_coord hpc 1)]
  ring

/-- Linearity of `crossInt` in the integrand. -/
theorem crossInt_integrand_aff (hab : a ≤ b) {x p q : ℝ → Fin 2 → ℝ}
    (hx : ∀ i, BoundedVariationOn (fun t => x t i) (Icc a b))
    (hxr : ∀ i, RightContOn (fun t => x t i) a b) (hpc : ContinuousOn p (Icc a b))
    (hqc : ContinuousOn q (Icc a b)) (l : ℝ) :
    crossInt hab x hx hxr (fun t => p t + l • q t) =
      crossInt hab x hx hxr p + l * crossInt hab x hx hxr q := by
  simp only [crossInt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [lsIntegral_integrand_add_mul hab (hx 1) (hxr 1) (continuousOn_coord hpc 0)
      (continuousOn_coord hqc 0),
    lsIntegral_integrand_add_mul hab (hx 0) (hxr 0) (continuousOn_coord hpc 1)
      (continuousOn_coord hqc 1)]
  ring

/-- `J(x + λ y)` is a quadratic polynomial in `λ`. -/
theorem two_mul_curveJBV_aff (hab : a ≤ b) {x y : ℝ → Fin 2 → ℝ}
    (hxc : ContinuousOn x (Icc a b)) (hyc : ContinuousOn y (Icc a b))
    (hx : ∀ i, BoundedVariationOn (fun t => x t i) (Icc a b))
    (hy : ∀ i, BoundedVariationOn (fun t => y t i) (Icc a b)) (l : ℝ) :
    2 * curveJBV hab (fun t => x t + l • y t) (bvAff hx hy l) (rcOf (continuousOn_aff hxc hyc l)) =
      crossInt hab x hx (rcOf hxc) x +
        l * (crossInt hab x hx (rcOf hxc) y + crossInt hab y hy (rcOf hyc) x) +
          l ^ 2 * crossInt hab y hy (rcOf hyc) y := by
  simp only [curveJBV]
  rw [crossInt_aff hab hxc hyc (continuousOn_aff hxc hyc l) hx hy l,
    crossInt_integrand_aff hab hx (rcOf hxc) hxc hyc,
    crossInt_integrand_aff hab hy (rcOf hyc) hxc hyc]
  ring

/-- The product rule (Lemma 2.3.1) for continuous curves:
`∫ x × dy = ∫ y × dx + [x × y]_a^b`. -/
theorem crossInt_swap (hab : a ≤ b) {x y : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Icc a b))
    (hyc : ContinuousOn y (Icc a b)) (hx : ∀ i, BoundedVariationOn (fun t => x t i) (Icc a b))
    (hy : ∀ i, BoundedVariationOn (fun t => y t i) (Icc a b)) :
    crossInt hab y hy (rcOf hyc) x =
      crossInt hab x hx (rcOf hxc) y + (cross (x b) (y b) - cross (x a) (y a)) := by
  have h := lem231 hab hx (rcOf hxc) hy (rcOf hyc)
  have e : ∀ i, ∀ (G : ℝ → ℝ) (hG : BoundedVariationOn G (Icc a b)) (hGr : RightContOn G a b),
      lsIntegral hab hG hGr (leftLim fun t => x t i) = lsIntegral hab hG hGr (fun t => x t i) :=
    fun i G hG hGr => lsIntegral_congr_integrand hab hG hGr fun t ht =>
      leftLim_eq_of_continuousOn (continuousOn_coord hxc i) ht
  rw [e 0, e 1] at h
  simp only [crossInt]
  linarith

/-- **Lemma 9.3.3**, at every point of the variation. For continuous curves `x, y` of bounded
variation on `[a, b]` and the affine variation `λ ↦ x + λ y` (so `ẋ = y`),
`d/dλ J(x + λ y) |_{λ₀} = ∫_{(a,b]} y × d(x + λ₀ y) + ½ [(x + λ₀ y) × y]_a^b`. -/
theorem lem933 (hab : a ≤ b) {x y : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Icc a b))
    (hyc : ContinuousOn y (Icc a b)) (hx : ∀ i, BoundedVariationOn (fun t => x t i) (Icc a b))
    (hy : ∀ i, BoundedVariationOn (fun t => y t i) (Icc a b)) (l₀ : ℝ) :
    HasDerivAt
      (fun l => curveJBV hab (fun t => x t + l • y t) (bvAff hx hy l)
        (rcOf (continuousOn_aff hxc hyc l)))
      (crossInt hab (fun t => x t + l₀ • y t) (bvAff hx hy l₀)
          (rcOf (continuousOn_aff hxc hyc l₀)) y +
        (cross (x b + l₀ • y b) (y b) - cross (x a + l₀ • y a) (y a)) / 2) l₀ := by
  have hJ : (fun l => curveJBV hab (fun t => x t + l • y t) (bvAff hx hy l)
      (rcOf (continuousOn_aff hxc hyc l))) = fun l =>
      (crossInt hab x hx (rcOf hxc) x +
        l * (crossInt hab x hx (rcOf hxc) y + crossInt hab y hy (rcOf hyc) x) +
          l ^ 2 * crossInt hab y hy (rcOf hyc) y) / 2 := by
    funext l
    rw [← two_mul_curveJBV_aff hab hxc hyc hx hy l]; ring
  rw [hJ, crossInt_aff hab hxc hyc hyc hx hy l₀, crossInt_swap hab hxc hyc hx hy]
  have hd : HasDerivAt (fun l : ℝ =>
      (crossInt hab x hx (rcOf hxc) x +
        l * (crossInt hab x hx (rcOf hxc) y +
          (crossInt hab x hx (rcOf hxc) y + (cross (x b) (y b) - cross (x a) (y a)))) +
          l ^ 2 * crossInt hab y hy (rcOf hyc) y) / 2)
      ((crossInt hab x hx (rcOf hxc) y +
          (crossInt hab x hx (rcOf hxc) y + (cross (x b) (y b) - cross (x a) (y a))) +
          2 * l₀ * crossInt hab y hy (rcOf hyc) y) / 2) l₀ := by
    have := (((hasDerivAt_id l₀).mul_const (crossInt hab x hx (rcOf hxc) y +
          (crossInt hab x hx (rcOf hxc) y + (cross (x b) (y b) - cross (x a) (y a))))).add
        ((hasDerivAt_pow 2 l₀).mul_const (crossInt hab y hy (rcOf hyc) y))).const_add
        (crossInt hab x hx (rcOf hxc) x) |>.div_const 2
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun l => ?_)
    · norm_num
    · simp only [Pi.add_apply, id]; ring
  convert hd using 1
  simp only [cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Lemma 9.3.3** (as printed, at the curve `x`): for continuous curves `x, y` of bounded
variation on `[a, b]` and the affine variation `λ ↦ x + λ y`,
`J̇(x) = ∫_{(a,b]} ẋ × dx + ½ [x × ẋ]_a^b` with `ẋ = y`. -/
theorem lem933_zero (hab : a ≤ b) {x y : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Icc a b))
    (hyc : ContinuousOn y (Icc a b)) (hx : ∀ i, BoundedVariationOn (fun t => x t i) (Icc a b))
    (hy : ∀ i, BoundedVariationOn (fun t => y t i) (Icc a b)) :
    HasDerivAt
      (fun l => curveJBV hab (fun t => x t + l • y t) (bvAff hx hy l)
        (rcOf (continuousOn_aff hxc hyc l)))
      (crossInt hab x hx (rcOf hxc) y + (cross (x b) (y b) - cross (x a) (y a)) / 2) 0 := by
  have h := lem933 hab hxc hyc hx hy 0
  rw [crossInt_aff hab hxc hyc hyc hx hy 0] at h
  simpa using h

end AngledSofa.Paper
