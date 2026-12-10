import Mathlib

/-!
# Lemma 2.3.1: the product rule for Lebesgue–Stieltjes integrals

**Lemma 2.3.1** (Product rule). Let `F, G` be right-continuous of bounded variation on `[a, b]`,
with values in `ℝ²`, and let `F⁻(t) = lim_{u↑t} F(u)`. Then
`F(b) × G(b) − F(a) × G(a) = ∫_{(a,b]} F⁻ × dG + ∫_{(a,b]} dF × G`.
The same rule holds for the ordinary product of real functions.

## The measure `dF`

For a right-continuous function `F` of bounded variation on `[a, b]` (`a ≤ b`), `dF` is the
signed Lebesgue–Stieltjes measure on `(a, b]` with `dF((a, x]) = F(x) − F(a)`. We realize it
through the Jordan decomposition. Extend `F` by constants outside `[a, b]`
(`clampExt F a b`); the extension has bounded variation on `ℝ` and is right-continuous
everywhere. Its variation function `V(x) = Var_{[a, x]}` and `W = V − F` are monotone and
right-continuous, hence Stieltjes functions (`jordanPos`, `jordanNeg`), and
`F = V − W` on `[a, b]` (`eq_jordan`). Then
`∫_{(a,b]} φ dF = ∫_{(a,b]} φ dV − ∫_{(a,b]} φ dW` (`lsIntegral`). As a check,
`dF((u, v]) = F(v) − F(u)` for `a ≤ u ≤ v ≤ b` (`lsIntegral_indicator_Ioc`), which
characterizes the measure.

## Proof (as printed)

For monotone right-continuous `F`, `G` (Stieltjes functions), split `(a, b]²` into `{s < t}`
and `{s ≥ t}` and integrate `dF(s) dG(t)` over the two triangles by Fubini:
`(F(b) − F(a))(G(b) − G(a)) = ∫_{(a,b]} (F⁻(t) − F(a)) dG(t) + ∫_{(a,b]} (G(s) − G(a)) dF(s)`
(`prodRule_stieltjes`). Expanding gives the claim. The general case follows by bilinearity
from the Jordan decompositions, and the `ℝ²` case (with `p × q = p₀ q₁ − p₁ q₀`) from the real
case.

## Main statements

* `prodRule_stieltjes`: the product rule for two Stieltjes functions.
* `lem231_real`: Lemma 2.3.1 for real functions.
* `lem231`: Lemma 2.3.1 for `ℝ²`-valued functions and the cross product.
-/

noncomputable section

namespace AngledSofa.Paper

open Set Filter MeasureTheory Function Topology

/-! ## Monotone (Stieltjes) case -/

theorem isFiniteMeasure_restrict_Ioc (F : StieltjesFunction ℝ) (a b : ℝ) :
    IsFiniteMeasure (F.measure.restrict (Ioc a b)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, F.measure_Ioc]
  exact ENNReal.ofReal_lt_top

/-- A monotone function is integrable on `(a, b]` for a Stieltjes measure. -/
theorem integrableOn_Ioc_of_monotone (F : StieltjesFunction ℝ) {f : ℝ → ℝ} (hf : Monotone f)
    (a b : ℝ) : IntegrableOn f (Ioc a b) F.measure := by
  have := isFiniteMeasure_restrict_Ioc F a b
  refine Integrable.of_bound hf.measurable.aestronglyMeasurable (|f a| + |f b|) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
  have h1 := hf hx.1.le
  have h2 := hf hx.2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> cases abs_cases (f a) <;> cases abs_cases (f b) <;> linarith

/-- The product rule for two Stieltjes functions, in the form of the printed proof:
`(F(b) − F(a))(G(b) − G(a)) = ∫_{(a,b]} (F⁻ − F(a)) dG + ∫_{(a,b]} (G − G(a)) dF`. -/
theorem prodRule_stieltjes_aux (F G : StieltjesFunction ℝ) {a b : ℝ} (hab : a ≤ b) :
    (F b - F a) * (G b - G a) =
      (∫ t in Ioc a b, (leftLim F t - F a) ∂G.measure) +
        ∫ s in Ioc a b, (G s - G a) ∂F.measure := by
  set μ := F.measure.restrict (Ioc a b) with hμ
  set ν := G.measure.restrict (Ioc a b) with hν
  have := isFiniteMeasure_restrict_Ioc F a b
  have := isFiniteMeasure_restrict_Ioc G a b
  set D : Set (ℝ × ℝ) := {p | p.1 < p.2} with hD
  have hDm : MeasurableSet D := measurableSet_lt measurable_fst measurable_snd
  -- the two integrands
  have hf1 : Monotone fun t => leftLim F t - F a := fun x y h => by
    simpa using F.mono.leftLim h
  have hf2 : Monotone fun s => G s - G a := fun x y h => by simpa using G.mono h
  have hI1 := integrableOn_Ioc_of_monotone G hf1 a b
  have hI2 := integrableOn_Ioc_of_monotone F hf2 a b
  have hn1 : 0 ≤ᵐ[G.measure.restrict (Ioc a b)] fun t => leftLim F t - F a :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => by
      simpa using F.mono.le_leftLim ht.1)
  have hn2 : 0 ≤ᵐ[F.measure.restrict (Ioc a b)] fun s => G s - G a :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => by
      simpa using G.mono hs.1.le)
  -- the triangle `{s < t}`
  have hT1 : (μ.prod ν) D = ENNReal.ofReal (∫ t in Ioc a b, (leftLim F t - F a) ∂G.measure) := by
    rw [Measure.prod_apply_symm hDm, ofReal_integral_eq_lintegral_ofReal hI1 hn1, hν]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have e : (fun x => (x, t)) ⁻¹' D = Iio t := by ext x; simp [hD]
    rw [e, hμ, Measure.restrict_apply measurableSet_Iio,
      show Iio t ∩ Ioc a b = Ioo a t by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans ht.2⟩,
      F.measure_Ioo]
  -- the triangle `{s ≥ t}`
  have hT2 : (μ.prod ν) Dᶜ = ENNReal.ofReal (∫ s in Ioc a b, (G s - G a) ∂F.measure) := by
    rw [Measure.prod_apply hDm.compl, ofReal_integral_eq_lintegral_ofReal hI2 hn2, hμ]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have e : Prod.mk s ⁻¹' Dᶜ = Iic s := by ext x; simp [hD]
    rw [e, hν, Measure.restrict_apply measurableSet_Iic,
      show Iic s ∩ Ioc a b = Ioc a s by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hs.2⟩,
      G.measure_Ioc]
  -- the square
  have hsq : (μ.prod ν) univ = ENNReal.ofReal ((F b - F a) * (G b - G a)) := by
    rw [← univ_prod_univ, Measure.prod_prod, hμ, hν, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, F.measure_Ioc, G.measure_Ioc,
      ENNReal.ofReal_mul (sub_nonneg.2 (F.mono hab))]
  have hsplit := measure_add_measure_compl (μ := μ.prod ν) hDm
  rw [hT1, hT2, hsq, ← ENNReal.ofReal_add (integral_nonneg_of_ae hn1)
    (integral_nonneg_of_ae hn2)] at hsplit
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (sub_nonneg.2 (F.mono hab))
    (sub_nonneg.2 (G.mono hab))) (add_nonneg (integral_nonneg_of_ae hn1)
    (integral_nonneg_of_ae hn2))).1 hsplit.symm

/-- **The product rule for Stieltjes functions**:
`F(b)G(b) − F(a)G(a) = ∫_{(a,b]} F⁻ dG + ∫_{(a,b]} G dF`. -/
theorem prodRule_stieltjes (F G : StieltjesFunction ℝ) {a b : ℝ} (hab : a ≤ b) :
    F b * G b - F a * G a =
      (∫ t in Ioc a b, leftLim F t ∂G.measure) + ∫ s in Ioc a b, G s ∂F.measure := by
  have h := prodRule_stieltjes_aux F G hab
  have hI1 := integrableOn_Ioc_of_monotone G F.mono.leftLim a b
  have hI2 := integrableOn_Ioc_of_monotone F G.mono a b
  have := isFiniteMeasure_restrict_Ioc F a b
  have := isFiniteMeasure_restrict_Ioc G a b
  rw [integral_sub hI1 (integrable_const _), integral_sub hI2 (integrable_const _)] at h
  simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
    F.measure_Ioc, G.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (F.mono hab)),
    ENNReal.toReal_ofReal (sub_nonneg.2 (G.mono hab))] at h
  linarith

/-! ## The Jordan decomposition of a right-continuous function of bounded variation -/

/-- The extension of `F|[a, b]` by constants: `F(max a (min x b))`. -/
def clampExt (F : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ := fun x => F (max a (min x b))

theorem clampExt_eq (F : ℝ → ℝ) {a b x : ℝ} (hx : x ∈ Icc a b) : clampExt F a b x = F x := by
  simp [clampExt, min_eq_left hx.2, max_eq_right hx.1]

theorem clamp_monotone (a b : ℝ) : Monotone fun x : ℝ => max a (min x b) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem bv_clampExt {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : BoundedVariationOn F (Icc a b)) :
    BoundedVariationOn (clampExt F a b) univ := by
  refine ne_top_of_le_ne_top hF ?_
  exact eVariationOn.comp_le_of_monotoneOn F _ ((clamp_monotone a b).monotoneOn _)
    fun x _ => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

/-- Right-continuity of `F` on `[a, b)` (within `[x, ∞)`), the hypothesis of Lemma 2.3.1. -/
def RightContOn (F : ℝ → ℝ) (a b : ℝ) : Prop := ∀ x ∈ Ico a b, ContinuousWithinAt F (Ici x) x

theorem rightCont_clampExt {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hr : RightContOn F a b)
    (x : ℝ) : ContinuousWithinAt (clampExt F a b) (Ici x) x := by
  rcases lt_or_ge x a with hxa | hxa
  · -- constant on `(-∞, a)`
    refine (continuousAt_const (y := F a)).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxa)] with y hy
      have hy : y < a := hy
      simp [clampExt, min_eq_left (hy.le.trans hab), max_eq_left hy.le]
    · simp [clampExt, min_eq_left (hxa.le.trans hab), max_eq_left hxa.le]
  rcases lt_or_ge x b with hxb | hxb
  · -- equal to `F` on `[x, b)`
    refine (hr x ⟨hxa, hxb⟩).congr_of_eventuallyEq ?_ (clampExt_eq F ⟨hxa, hxb.le⟩)
    have : Ico x b ∈ 𝓝[Ici x] x := Ico_mem_nhdsGE hxb
    filter_upwards [this] with y hy
    exact clampExt_eq F ⟨hxa.trans hy.1, hy.2.le⟩
  · -- constant on `[b, ∞)`
    refine (continuousAt_const (y := F b)).continuousWithinAt.congr_of_mem ?_ self_mem_Ici
    intro y hy
    simp [clampExt, min_eq_right (hxb.trans hy), max_eq_right hab]

variable {F : ℝ → ℝ} {a b : ℝ}

/-- The positive part `V(x) = Var_{[a, x]}` of the Jordan decomposition (of the extension). -/
def jordanPos (hab : a ≤ b) (hF : BoundedVariationOn F (Icc a b)) (hr : RightContOn F a b) :
    StieltjesFunction ℝ where
  toFun := variationOnFromTo (clampExt F a b) univ a
  mono' := monotoneOn_univ.1
    (variationOnFromTo.monotoneOn (bv_clampExt hab hF).locallyBoundedVariationOn (mem_univ a))
  right_continuous' x :=
    (bv_clampExt hab hF).continuousWithinAt_variationOnFromTo_Ici (rightCont_clampExt hab hr x)

/-- The negative part `W = V − F` of the Jordan decomposition (of the extension). -/
def jordanNeg (hab : a ≤ b) (hF : BoundedVariationOn F (Icc a b)) (hr : RightContOn F a b) :
    StieltjesFunction ℝ where
  toFun := variationOnFromTo (clampExt F a b) univ a - clampExt F a b
  mono' := monotoneOn_univ.1
    (variationOnFromTo.sub_self_monotoneOn (bv_clampExt hab hF).locallyBoundedVariationOn
      (mem_univ a))
  right_continuous' x :=
    ((bv_clampExt hab hF).continuousWithinAt_variationOnFromTo_Ici
      (rightCont_clampExt hab hr x)).sub (rightCont_clampExt hab hr x)

theorem eq_jordan (hab : a ≤ b) (hF : BoundedVariationOn F (Icc a b)) (hr : RightContOn F a b)
    {x : ℝ} (hx : x ∈ Icc a b) : F x = jordanPos hab hF hr x - jordanNeg hab hF hr x := by
  show F x = variationOnFromTo (clampExt F a b) univ a x -
    (variationOnFromTo (clampExt F a b) univ a x - clampExt F a b x)
  rw [clampExt_eq F hx]; ring

/-- `∫_{(a,b]} φ dF` for a right-continuous function `F` of bounded variation on `[a, b]`. -/
def lsIntegral (hab : a ≤ b) (hF : BoundedVariationOn F (Icc a b)) (hr : RightContOn F a b)
    (φ : ℝ → ℝ) : ℝ :=
  (∫ x in Ioc a b, φ x ∂(jordanPos hab hF hr).measure) -
    ∫ x in Ioc a b, φ x ∂(jordanNeg hab hF hr).measure

/-- `dF((u, v]) = F(v) − F(u)` for `a ≤ u ≤ v ≤ b`: `lsIntegral` integrates against the
Lebesgue–Stieltjes measure of `F`. -/
theorem lsIntegral_indicator_Ioc (hab : a ≤ b) (hF : BoundedVariationOn F (Icc a b))
    (hr : RightContOn F a b) {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    lsIntegral hab hF hr ((Ioc u v).indicator 1) = F v - F u := by
  have key : ∀ G : StieltjesFunction ℝ,
      ∫ x in Ioc a b, (Ioc u v).indicator 1 x ∂G.measure = G v - G u := by
    intro G
    rw [integral_indicator_one measurableSet_Ioc, Measure.real,
      Measure.restrict_apply measurableSet_Ioc,
      show Ioc u v ∩ Ioc a b = Ioc u v by
        ext x; simp only [mem_inter_iff, mem_Ioc]
        constructor
        · rintro ⟨h, -⟩; exact h
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, hau.trans_lt h1, h2.trans hvb⟩,
      G.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (G.mono huv))]
  rw [lsIntegral, key, key, eq_jordan hab hF hr ⟨hau.trans huv, hvb⟩,
    eq_jordan hab hF hr ⟨hau, huv.trans hvb⟩]
  ring

/-! ## Lemma 2.3.1 -/

/-- The left limit of a difference of Stieltjes functions. -/
theorem leftLim_eq_sub {F : ℝ → ℝ} (P N : StieltjesFunction ℝ) {a b t : ℝ}
    (hEq : ∀ x ∈ Icc a b, F x = P x - N x) (ht : t ∈ Ioc a b) :
    leftLim F t = leftLim P t - leftLim N t := by
  apply leftLim_eq_of_tendsto
  have h := (P.mono.tendsto_leftLim t).sub (N.mono.tendsto_leftLim t)
  refine h.congr' ?_
  have : Ioo a t ∈ 𝓝[<] t := Ioo_mem_nhdsLT ht.1
  filter_upwards [this] with x hx
  exact (hEq x ⟨hx.1.le, hx.2.le.trans ht.2⟩).symm

/-- Lemma 2.3.1 for a function written as a difference of Stieltjes functions on `[a, b]`. -/
theorem prodRule_sub (P₁ N₁ P₂ N₂ : StieltjesFunction ℝ) {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, F x = P₁ x - N₁ x) (hG : ∀ x ∈ Icc a b, G x = P₂ x - N₂ x) :
    F b * G b - F a * G a =
      ((∫ t in Ioc a b, leftLim F t ∂P₂.measure) - ∫ t in Ioc a b, leftLim F t ∂N₂.measure) +
        ((∫ s in Ioc a b, G s ∂P₁.measure) - ∫ s in Ioc a b, G s ∂N₁.measure) := by
  have hl : ∀ (μ : StieltjesFunction ℝ),
      ∫ t in Ioc a b, leftLim F t ∂μ.measure =
        (∫ t in Ioc a b, leftLim P₁ t ∂μ.measure) - ∫ t in Ioc a b, leftLim N₁ t ∂μ.measure := by
    intro μ
    rw [← integral_sub (integrableOn_Ioc_of_monotone μ P₁.mono.leftLim a b)
      (integrableOn_Ioc_of_monotone μ N₁.mono.leftLim a b)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => leftLim_eq_sub P₁ N₁ hF ht
  have hg : ∀ (μ : StieltjesFunction ℝ),
      ∫ s in Ioc a b, G s ∂μ.measure =
        (∫ s in Ioc a b, P₂ s ∂μ.measure) - ∫ s in Ioc a b, N₂ s ∂μ.measure := by
    intro μ
    rw [← integral_sub (integrableOn_Ioc_of_monotone μ P₂.mono a b)
      (integrableOn_Ioc_of_monotone μ N₂.mono a b)]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => hG s (Ioc_subset_Icc_self hs)
  rw [hl, hl, hg, hg, hF b ⟨hab, le_rfl⟩, hF a ⟨le_rfl, hab⟩, hG b ⟨hab, le_rfl⟩,
    hG a ⟨le_rfl, hab⟩]
  have h1 := prodRule_stieltjes P₁ P₂ hab
  have h2 := prodRule_stieltjes P₁ N₂ hab
  have h3 := prodRule_stieltjes N₁ P₂ hab
  have h4 := prodRule_stieltjes N₁ N₂ hab
  linarith

/-- **Lemma 2.3.1** (Product rule), for real functions. Let `F, G` be right-continuous of
bounded variation on `[a, b]`. Then `F(b)G(b) − F(a)G(a) = ∫_{(a,b]} F⁻ dG + ∫_{(a,b]} G dF`,
where `F⁻(t) = lim_{u↑t} F(u)` is `leftLim F t`. -/
theorem lem231_real {F G : ℝ → ℝ} (hab : a ≤ b) (hF : BoundedVariationOn F (Icc a b))
    (hFr : RightContOn F a b) (hG : BoundedVariationOn G (Icc a b)) (hGr : RightContOn G a b) :
    F b * G b - F a * G a =
      lsIntegral hab hG hGr (leftLim F) + lsIntegral hab hF hFr G :=
  prodRule_sub _ _ _ _ hab (fun _ hx => eq_jordan hab hF hFr hx)
    (fun _ hx => eq_jordan hab hG hGr hx)

/-- The cross product `p × q = p₀ q₁ − p₁ q₀` in `ℝ²`. -/
def cross (p q : Fin 2 → ℝ) : ℝ := p 0 * q 1 - p 1 * q 0

/-- **Lemma 2.3.1** (Product rule), for `ℝ²`-valued functions. Let `F, G : ℝ → ℝ²` be
right-continuous of bounded variation on `[a, b]` (componentwise; `dF` is taken
componentwise). Then `F(b) × G(b) − F(a) × G(a) = ∫_{(a,b]} F⁻ × dG + ∫_{(a,b]} dF × G`, where
`∫ F⁻ × dG = ∫ F₀⁻ dG₁ − ∫ F₁⁻ dG₀` and `∫ dF × G = ∫ G₁ dF₀ − ∫ G₀ dF₁`. -/
theorem lem231 {F G : ℝ → Fin 2 → ℝ} (hab : a ≤ b)
    (hF : ∀ i, BoundedVariationOn (fun x => F x i) (Icc a b))
    (hFr : ∀ i, RightContOn (fun x => F x i) a b)
    (hG : ∀ i, BoundedVariationOn (fun x => G x i) (Icc a b))
    (hGr : ∀ i, RightContOn (fun x => G x i) a b) :
    cross (F b) (G b) - cross (F a) (G a) =
      (lsIntegral hab (hG 1) (hGr 1) (leftLim fun x => F x 0) -
          lsIntegral hab (hG 0) (hGr 0) (leftLim fun x => F x 1)) +
        (lsIntegral hab (hF 0) (hFr 0) (fun x => G x 1) -
          lsIntegral hab (hF 1) (hFr 1) (fun x => G x 0)) := by
  have h1 := lem231_real hab (hF 0) (hFr 0) (hG 1) (hGr 1)
  have h2 := lem231_real hab (hF 1) (hFr 1) (hG 0) (hGr 0)
  simp only [cross]
  linarith

end AngledSofa.Paper
