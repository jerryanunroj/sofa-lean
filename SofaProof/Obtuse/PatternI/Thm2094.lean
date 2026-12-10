import SofaProof.Obtuse.PatternI.AngleComparison
import SofaProof.Obtuse.Main
import SofaProof.Obtuse.GobtuseMem

/-!
# Theorem 20.9.4 (uniqueness in the relaxed pattern-I class): reduction

Theorem 20.9.4: for `π/2 < θ ≤ θc`, `µ*_I(θ) = G(θ)`, and every `S ∈ S_I` of this area is a
horizontal translate of `G_θ`. We reduce it to the lemmas used in its printed proof (Section
20.9), following that proof step by step.

## Main definitions

* `hcontr φ`: the horizontal contraction `Φ(x, y) = (φ(x), y)` of Lemma 20.1.1.
* `projX S`, `phiS S x = |π(S) ∩ (−∞, x]|`: the projection and the gap-closing map of
  Lemma 20.1.1(b).
* `dθ θ = 2 cot(θ/4)` and `boxθ θ = [0, dθ] × [0, 1]` (Lemma 20.1.2).
* `Jv S = ∫_S z₂ dz`, the vertical moment (Section 20.6.1).
* `reflectX S`: the reflection of `S` in the vertical axis.
* `Separation θ S`: the separation (20.8).
* `IsAreaSupport S`: `S` is the support of its area measure.
* `IsHTranslateG θ S`: `S` is a horizontal translate of `G_θ`.
* `OtherMax θ S`: `S` is a maximizer in `S_I`, in the box `[0, dθ] × [0, 1]`, with maximum
  height one and an interval as projection, and not a horizontal translate of `G_θ` (the family
  considered in the proof of Theorem 20.9.4).

## Named steps (each a `Prop`)

* `Lem2011b`: **Lemma 20.1.1(b)** (closing gaps preserves area; the image projects onto
  `[0, |π(S)|]`).
* `Lem2012a`: **Lemma 20.1.2(a)** (span bound `dθ` for interval projections).
* `Lem2012b`: **Lemma 20.1.2(b)** (existence of a maximizer).
* `Lem2093`: **Lemma 20.9.3** (rigidity under horizontal contraction).
* `Lem2092`: **Lemma 20.9.2** (separation of any other maximizer).
* `Ext2094`: the compactness step of the proof of Theorem 20.9.4: `Jv` attains its maximum on
  the family `OtherMax`, at a set that is the support of its area measure.
* `Step2065`: **Lemma 20.6.5** (translation) combined with the renormalization of the last
  paragraph of the proof of Theorem 20.9.4: a separated member of the family that is the
  support of its area measure yields a member with larger `Jv`.

## Main statements

* `phiS_monotone`, `phiS_lipschitz`: the map of Lemma 20.1.1(b) is nondecreasing and
  1-Lipschitz.
* `hcontr_mem_relaxed`: **Lemma 20.1.1(a)**, proved.
* `normalize`: the normalization in the proof of Theorem 20.9.4 (close the gaps, translate up
  to the ceiling), from `Lem2011b`, `Lem2012a`, `Lem2093`.
* `maximizer_isHTranslateG_of`: every maximizer is a horizontal translate of `G_θ`.
* `thm2094_of`: **Theorem 20.9.4** (`Thm2094`) from the named steps.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-! ## Definitions -/

/-- The horizontal contraction `Φ(x, y) = (φ(x), y)` (Lemma 20.1.1). -/
def hcontr (φ : ℝ → ℝ) (z : ℝ²) : ℝ² := !₂[φ (z 0), z 1]

/-- The projection `π(S)` to the first axis. -/
def projX (S : Set ℝ²) : Set ℝ := (fun z : ℝ² => z 0) '' S

/-- The gap-closing map `φ(x) = |π(S) ∩ (−∞, x]|` of Lemma 20.1.1(b). -/
def phiS (S : Set ℝ²) (x : ℝ) : ℝ := (volume (projX S ∩ Iic x)).toReal

/-- `dθ = 2 cot(θ/4)` (Lemma 20.1.2). -/
def dθ (θ : ℝ) : ℝ := 2 * cot (θ / 4)

/-- The box `[0, dθ] × [0, 1]` (Lemma 20.1.2). -/
def boxθ (θ : ℝ) : Set ℝ² := {z | 0 ≤ z 0 ∧ z 0 ≤ dθ θ ∧ 0 ≤ z 1 ∧ z 1 ≤ 1}

/-- The vertical moment `Jv(S) = ∫_S z₂ dz` (Section 20.6.1). -/
def Jv (S : Set ℝ²) : ℝ := ∫ z in S, z 1

/-- The reflection of `S` in the vertical axis. -/
def reflectX (S : Set ℝ²) : Set ℝ² := (fun z : ℝ² => !₂[-z 0, z 1]) '' S

/-- `S` is the support of its area measure: every neighborhood of a point of `S` meets `S` in
positive area. -/
def IsAreaSupport (S : Set ℝ²) : Prop :=
  ∀ z ∈ S, ∀ U : Set ℝ², IsOpen U → z ∈ U → 0 < volume (U ∩ S)

/-- `S` is a horizontal translate of `G_θ`. -/
def IsHTranslateG (θ : ℝ) (S : Set ℝ²) : Prop := ∃ x : ℝ, S = (· + !₂[x, 0]) '' Gobtuse θ

/-- **The separation (20.8)**: for some `u ∈ [0, θ]`, with `q = q_S(u)`, the pieces
`R = S ∩ {(z − q)·u_α(u) ≥ 0}` and `L = S ∩ {(z − q)·u_β(u) ≥ 0}` are nonempty and have a common
supporting line with normal `u_ν`, where `0 < ν < π/2`, `α(u) < ν < β(u)` and
`h_S(ν) < q · u_ν`. -/
def Separation (θ : ℝ) (S : Set ℝ²) : Prop :=
  ∃ w ∈ Icc 0 θ, ∃ ν : ℝ,
    let q := innerC θ S w
    let R := S ∩ {z | 0 ≤ ⟪z - q, u (al θ w)⟫}
    let L := S ∩ {z | 0 ≤ ⟪z - q, u (be w)⟫}
    R.Nonempty ∧ L.Nonempty ∧ 0 < ν ∧ ν < π / 2 ∧ al θ w < ν ∧ ν < be w ∧
      supportFn R ν = supportFn S ν ∧ supportFn L ν = supportFn S ν ∧
      supportFn S ν < ⟪q, u ν⟫

/-- The family of the proof of Theorem 20.9.4: maximizers in `S_I` in the box
`[0, dθ] × [0, 1]`, of maximum height one, with an interval as projection, that are not
horizontal translates of `G_θ`. -/
def OtherMax (θ : ℝ) (S : Set ℝ²) : Prop :=
  S ∈ classI θ ∧ volume S = muI θ ∧ S ⊆ boxθ θ ∧ (∃ p ∈ S, p 1 = 1) ∧
    (∃ a b : ℝ, projX S = Icc a b) ∧ ¬ IsHTranslateG θ S

/-! ## Named steps -/

/-- **Lemma 20.1.1(b)**: for a nonempty compact `S ⊆ P`, the map `Φ` with
`φ(x) = |π(S) ∩ (−∞, x]|` preserves area, and the projection of `Φ(S)` is `[0, |π(S)|]`. -/
def Lem2011b : Prop :=
  ∀ S : Set ℝ², IsCompact S → S.Nonempty → S ⊆ Hstrip →
    volume (hcontr (phiS S) '' S) = volume S ∧
      projX (hcontr (phiS S) '' S) = Icc 0 (volume (projX S)).toReal

/-- **Lemma 20.1.2(a)** (for `Θ = [0, θ]`): if `S ∈ S_I` projects onto an interval, its length
is at most `dθ`. -/
def Lem2012a : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ S ∈ classI θ, ∀ a b : ℝ, projX S = Icc a b → b - a ≤ dθ θ

/-- **Lemma 20.1.2(b)** (for `Θ = [0, θ]`): `µ*_I(θ)` is attained. -/
def Lem2012b : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ S ∈ classI θ, volume S = muI θ

/-- **Lemma 20.9.3** (rigidity under horizontal contraction): let `X ∈ S_I` and `Φ = hcontr φ`
with `φ` nondecreasing and 1-Lipschitz. If `Φ(X)` contains a horizontal translate of `G_θ`, then
`X` is a horizontal translate of `G_θ`. -/
def Lem2093 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ X ∈ classI θ, ∀ φ : ℝ → ℝ, Monotone φ → LipschitzWith 1 φ →
    (∃ x : ℝ, (· + !₂[x, 0]) '' Gobtuse θ ⊆ hcontr φ '' X) → IsHTranslateG θ X

/-- **Lemma 20.9.2** (separation of any other maximizer), in the form used by Theorem 20.9.4:
every member of the family `OtherMax` admits the separation (20.8), possibly after reflection in
a vertical line. -/
def Lem2092 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ S, OtherMax θ S → Separation θ S ∨ Separation θ (reflectX S)

/-- The compactness step of the proof of **Theorem 20.9.4**: if the family `OtherMax` is
nonempty, `Jv` attains its maximum on it at a set that is the support of its area measure
(Hausdorff compactness, upper semicontinuity of area and of `Jv`, and restriction to the support
of the area measure followed by renormalization). -/
def Ext2094 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → (∃ S, OtherMax θ S) →
    ∃ S, OtherMax θ S ∧ IsAreaSupport S ∧ ∀ S', OtherMax θ S' → Jv S' ≤ Jv S

/-- **Lemma 20.6.5** (translation) with `Θ = [0, θ]`, combined with the last paragraph of the
proof of Theorem 20.9.4: if a member `S` of the family is the support of its area measure and
admits a separation (possibly after reflection), then raising one piece, closing gaps and
renormalizing gives a member of the family with strictly larger `Jv`. -/
def Step2065 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ S, OtherMax θ S → IsAreaSupport S →
    (Separation θ S ∨ Separation θ (reflectX S)) → ∃ S', OtherMax θ S' ∧ Jv S < Jv S'

/-! ## The map of Lemma 20.1.1(b) -/

theorem isCompact_projX {S : Set ℝ²} (hS : IsCompact S) : IsCompact (projX S) :=
  hS.image (by fun_prop)

theorem phiS_monotone {S : Set ℝ²} (hS : IsCompact S) : Monotone (phiS S) := by
  intro x y hxy
  have hfin : volume (projX S ∩ Iic y) ≠ ∞ :=
    (measure_mono (μ := volume) (inter_subset_left : projX S ∩ Iic _ ⊆ projX S)).trans_lt
      (isCompact_projX hS).measure_lt_top |>.ne
  exact ENNReal.toReal_mono hfin (measure_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hxy)))

theorem phiS_lipschitz {S : Set ℝ²} (hS : IsCompact S) : LipschitzWith 1 (phiS S) := by
  have hfin : ∀ x, volume (projX S ∩ Iic x) ≠ ∞ := fun x =>
    (measure_mono (μ := volume) (inter_subset_left : projX S ∩ Iic _ ⊆ projX S)).trans_lt
      (isCompact_projX hS).measure_lt_top |>.ne
  refine LipschitzWith.of_le_add fun x y => ?_
  rcases le_total x y with h | h
  · exact (phiS_monotone hS h).trans (le_add_of_nonneg_right dist_nonneg)
  · have hsub : projX S ∩ Iic x ⊆ (projX S ∩ Iic y) ∪ Ioc y x := by
      intro z ⟨hz, hzx⟩
      by_cases hzy : z ≤ y
      · exact Or.inl ⟨hz, hzy⟩
      · exact Or.inr ⟨lt_of_not_ge hzy, hzx⟩
    have h1 := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    rw [Real.volume_Ioc] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin y, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (hfin y) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)] at h2
    unfold phiS
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

/-! ## Lemma 20.1.1(a) -/

theorem hcontr_sub_inner {φ : ℝ → ℝ} (hmono : Monotone φ) (hlip : LipschitzWith 1 φ)
    {r z : ℝ²} (hr : r ∈ Hstrip) (hz : z ∈ Hstrip) {γ : ℝ} (h : ⟪r - z, nv γ⟫ ≤ 1) :
    ⟪hcontr φ r - hcontr φ z, nv γ⟫ ≤ 1 := by
  simp only [Hstrip, mem_ofPred_eq] at hr hz
  rw [inner_nv] at h ⊢
  simp only [hcontr, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  -- `φ(r₁) − φ(z₁) = λ (r₁ − z₁)` with `λ ∈ [0, 1]`; `(r₂ − z₂) cos γ ≤ 1`
  have he : (r 1 - z 1) * cos γ ≤ 1 := by
    have h1 : |r 1 - z 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := abs_cos_le_one γ
    calc (r 1 - z 1) * cos γ ≤ |(r 1 - z 1) * cos γ| := le_abs_self _
      _ = |r 1 - z 1| * |cos γ| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hl := hlip.dist_le_mul (r 0) (z 0)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hl
  rcases lt_trichotomy (r 0) (z 0) with hlt | heq | hgt
  · set d := z 0 - r 0 with hd
    set D := φ (z 0) - φ (r 0) with hD
    have hd0 : 0 < d := by linarith
    have hD0 : 0 ≤ D := by have := hmono hlt.le; linarith
    have hDd : D ≤ d := by
      rw [abs_sub_comm, abs_of_nonneg hD0, abs_sub_comm, abs_of_pos hd0] at hl; exact hl
    set lam := D / d with hlam
    have hl0 : 0 ≤ lam := div_nonneg hD0 hd0.le
    have hl1 : lam ≤ 1 := (div_le_one hd0).2 hDd
    have hDe : φ (r 0) - φ (z 0) = lam * (r 0 - z 0) := by
      rw [hlam]; field_simp; linarith
    rw [hDe]
    nlinarith [mul_le_mul_of_nonneg_left h hl0, mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1 - lam)]
  · have e0 : φ (r 0) - φ (z 0) = 0 := by rw [heq, sub_self]
    rw [e0, zero_mul, zero_add]
    exact he
  · set d := r 0 - z 0 with hd
    set D := φ (r 0) - φ (z 0) with hD
    have hd0 : 0 < d := by linarith
    have hD0 : 0 ≤ D := by have := hmono hgt.le; linarith
    have hDd : D ≤ d := by rw [abs_of_nonneg hD0, abs_of_pos hd0] at hl; exact hl
    set lam := D / d with hlam
    have hl0 : 0 ≤ lam := div_nonneg hD0 hd0.le
    have hl1 : lam ≤ 1 := (div_le_one hd0).2 hDd
    have hDe : D = lam * d := by rw [hlam]; field_simp
    rw [hDe]
    nlinarith [mul_le_mul_of_nonneg_left h hl0, mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1 - lam)]

theorem wb_hcontr {φ : ℝ → ℝ} (hmono : Monotone φ) (hlip : LipschitzWith 1 φ) {S : Set ℝ²}
    (hP : S ⊆ Hstrip) {p : ℝ²} (hp : p ∈ S) {γ : ℝ} (h : WB S p γ 1) :
    WB (hcontr φ '' S) (hcontr φ p) γ 1 := by
  rintro _ ⟨r, hr, rfl⟩
  exact hcontr_sub_inner hmono hlip (hP hr) (hP hp) (h r hr)

theorem continuous_hcontr {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous (hcontr φ) := by
  unfold hcontr
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hφ.comp (by fun_prop)
  · exact (by fun_prop : Continuous fun z : ℝ² => z 1)

/-- **Lemma 20.1.1(a)** (horizontal contractions): if `φ` is nondecreasing and 1-Lipschitz and
`S ∈ S(Θ)`, then `Φ(S) ∈ S(Θ)`. -/
theorem hcontr_mem_relaxed {θ : ℝ} (hθ : sin θ ≠ 0) {Θ : Set ℝ} {φ : ℝ → ℝ} (hmono : Monotone φ)
    (hlip : LipschitzWith 1 φ) {S : Set ℝ²} (hS : S ∈ relaxed θ Θ) :
    hcontr φ '' S ∈ relaxed θ Θ := by
  obtain ⟨hc, hP, hfit⟩ := hS
  have hc' : IsCompact (hcontr φ '' S) := hc.image (continuous_hcontr hlip.continuous)
  refine ⟨hc', ?_, fun t ht => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have := hP hz
    simpa [hcontr, Hstrip] using this
  rcases S.eq_empty_or_nonempty with hSe | hne
  · exact ⟨0, by rw [hSe, image_empty]; exact empty_subset _⟩
  have hcrit := (exists_subset_hallAt_iff_wb hθ hc hne).1 (hfit t ht)
  rw [exists_subset_hallAt_iff_wb hθ hc' (hne.image _)]
  rintro _ ⟨p, hp, rfl⟩
  rcases hcrit p hp with h | h
  · exact Or.inl (wb_hcontr hmono hlip hP hp h)
  · exact Or.inr (wb_hcontr hmono hlip hP hp h)

/-! ## Vertical translation -/

theorem translate_mem_classI {θ : ℝ} {S : Set ℝ²} (hS : S ∈ classI θ) (v : ℝ²)
    (hv : (· + v) '' S ⊆ Hstrip) : (· + v) '' S ∈ classI θ := by
  obtain ⟨hc, -, hfit⟩ := hS
  refine ⟨hc.image (continuous_add_const v), hv, fun t ht => ?_⟩
  obtain ⟨y, hy⟩ := hfit t ht
  exact ⟨y + v, translate_mem_hallAt hy v⟩

theorem projX_translate (S : Set ℝ²) (h : ℝ) : projX ((· + !₂[0, h]) '' S) = projX S := by
  unfold projX
  rw [image_image]
  congr 1
  funext z
  simp

/-! ## The normalization -/

/-- The normalization of the proof of Theorem 20.9.4: a maximizer that is not a horizontal
translate of `G_θ` gives a member of the family `OtherMax` (close the gaps of the projection by
Lemma 20.1.1, translate up to the ceiling; Lemma 20.9.3 keeps it different from `G_θ`). -/
theorem normalize (h2011 : Lem2011b) (h2012a : Lem2012a) (h2093 : Lem2093) {θ : ℝ}
    (h0 : π / 2 < θ) (h1 : θ ≤ θc) (hθπ : θ < π) (hfloor : ∃ p ∈ Gobtuse θ, p 1 = 0)
    {S : Set ℝ²} (hS : S ∈ classI θ) (hne : S.Nonempty) (hmax : volume S = muI θ)
    (hnot : ¬ IsHTranslateG θ S) : ∃ S', OtherMax θ S' := by
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ).ne'
  have hc := hS.1
  have hP := hS.2.1
  set φ := phiS S
  have hmono := phiS_monotone hc
  have hlip := phiS_lipschitz hc
  obtain ⟨hvol, hproj⟩ := h2011 S hc hne hP
  set S₁ := hcontr φ '' S with hS₁
  have hS₁I : S₁ ∈ classI θ := hcontr_mem_relaxed hsθ hmono hlip hS
  have hS₁c : IsCompact S₁ := hS₁I.1
  have hS₁P : S₁ ⊆ Hstrip := hS₁I.2.1
  have hS₁ne : S₁.Nonempty := hne.image _
  obtain ⟨p, hp, hpmax⟩ := hS₁c.exists_isMaxOn hS₁ne
    ((by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn)
  set hgt := p 1 with hhgt
  have hp01 := hS₁P hp
  simp only [Hstrip, mem_ofPred_eq] at hp01
  set S₂ := (· + !₂[0, 1 - hgt]) '' S₁ with hS₂
  have hS₂P : S₂ ⊆ Hstrip := by
    rintro _ ⟨z, hz, rfl⟩
    have hz01 := hS₁P hz
    have hzp : z 1 ≤ hgt := hpmax hz
    simp only [Hstrip, mem_ofPred_eq, PiLp.add_apply, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero] at hz01 ⊢
    constructor <;> linarith
  have hS₂I : S₂ ∈ classI θ := translate_mem_classI hS₁I _ hS₂P
  have hproj₂ : projX S₂ = Icc 0 (volume (projX S)).toReal := by
    rw [hS₂, projX_translate, hS₁, hproj]
  refine ⟨S₂, hS₂I, ?_, ?_, ?_, ⟨_, _, hproj₂⟩, ?_⟩
  · rw [hS₂, volume_translate, hS₁, hvol, hmax]
  · rintro _ ⟨z, hz, rfl⟩
    have hz2 := hS₂P ⟨z, hz, rfl⟩
    have hzx : (z + !₂[0, 1 - hgt]) 0 ∈ projX S₂ := ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hproj₂] at hzx
    have hspan := h2012a θ h0 hθπ S₂ hS₂I _ _ hproj₂
    simp only [Hstrip, mem_ofPred_eq] at hz2
    exact ⟨hzx.1, by linarith [hzx.2], hz2.1, hz2.2⟩
  · exact ⟨p + !₂[0, 1 - hgt], ⟨p, hp, rfl⟩, by simp [hhgt]⟩
  · rintro ⟨x, hx⟩
    -- the floor point of `G_θ` forces `hgt = 1`
    obtain ⟨V, hV, hV0⟩ := hfloor
    have hVS₂ : V + !₂[x, 0] ∈ S₂ := by rw [hx]; exact ⟨V, hV, rfl⟩
    obtain ⟨w, hw, hw'⟩ := hVS₂
    have hw01 := hS₁P hw
    simp only [Hstrip, mem_ofPred_eq] at hw01
    have hw1 : w 1 + (1 - hgt) = 0 := by
      have := congrArg (fun z : ℝ² => z 1) hw'
      simpa [hV0] using this
    have hg1 : hgt = 1 := by linarith
    have hS₁eq : S₁ = (· + !₂[x, 0]) '' Gobtuse θ := by
      have e : S₂ = S₁ := by
        rw [hS₂, hg1, sub_self]
        have : (fun z : ℝ² => z + !₂[(0 : ℝ), 0]) = id := by
          funext z; ext i; fin_cases i <;> simp
        rw [this, image_id]
      rw [← e, hx]
    exact hnot (h2093 θ h0 h1 S hS φ hmono hlip ⟨x, hS₁eq.symm.subset⟩)

/-! ## Theorem 20.9.4 -/

/-- Every maximizer in `S_I` is a horizontal translate of `G_θ` (the proof of Theorem 20.9.4). -/
theorem maximizer_isHTranslateG_of (h2011 : Lem2011b) (h2012a : Lem2012a) (h2093 : Lem2093)
    (h2092 : Lem2092) (hext : Ext2094) (hstep : Step2065) {θ : ℝ} (h0 : π / 2 < θ)
    (h1 : θ ≤ θc) (hθπ : θ < π) (hfloor : ∃ p ∈ Gobtuse θ, p 1 = 0)
    (hpos : 0 < volume (Gobtuse θ)) (hG : Gobtuse θ ∈ classI θ) {S : Set ℝ²}
    (hS : S ∈ classI θ) (hmax : volume S = muI θ) : IsHTranslateG θ S := by
  by_contra hnot
  have hne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have := (volume_le_muI hG).trans_eq hmax.symm
    rw [measure_empty] at this
    exact absurd (le_antisymm this (zero_le)) hpos.ne'
  obtain ⟨S₀, hS₀⟩ := normalize h2011 h2012a h2093 h0 h1 hθπ hfloor hS hne hmax hnot
  obtain ⟨S₁, hS₁, hsupp, hbest⟩ := hext θ h0 h1 ⟨S₀, hS₀⟩
  obtain ⟨S₂, hS₂, hlt⟩ := hstep θ h0 h1 S₁ hS₁ hsupp (h2092 θ h0 h1 S₁ hS₁)
  exact absurd (hbest S₂ hS₂) (not_le.2 hlt)

/-- **Theorem 20.9.4** (uniqueness in the relaxed pattern-I class), from Lemmas 20.1.1(b),
20.1.2(a),(b), 20.9.2, 20.9.3, the compactness step `Ext2094` and the translation step
`Step2065`. The facts on `G_θ` used: `G_θ ∈ S_I` (proved, `gobtuseMem`), a floor point of
`G_θ`, and `|G_θ| > 0` (both from `ObtuseLower` and `GobtuseFacts`, see `thm2094_of'`). -/
theorem thm2094_of (h2011 : Lem2011b) (h2012a : Lem2012a) (h2012b : Lem2012b) (h2093 : Lem2093)
    (h2092 : Lem2092) (hext : Ext2094) (hstep : Step2065) (hc1 : θc < π)
    (hfloor : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ p ∈ Gobtuse θ, p 1 = 0)
    (hpos : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → 0 < volume (Gobtuse θ)) : Thm2094 := by
  intro θ h0 h1
  have hθπ : θ < π := h1.trans_lt hc1
  have hG := gobtuseMem θ h0 h1
  have key : ∀ S ∈ classI θ, volume S = muI θ → IsHTranslateG θ S := fun S hS hmax =>
    maximizer_isHTranslateG_of h2011 h2012a h2093 h2092 hext hstep h0 h1 hθπ
      (hfloor θ h0 h1) (hpos θ h0 h1) hG hS hmax
  obtain ⟨S, hS, hmax⟩ := h2012b θ h0 h1
  obtain ⟨x, hx⟩ := key S hS hmax
  have hmu : muI θ = volume (Gobtuse θ) := by rw [← hmax, hx, volume_translate]
  exact ⟨hmu, fun S hS hv => key S hS (hv.trans hmu.symm)⟩

/-- **Theorem 20.9.4** with the facts on `G_θ` taken from `ObtuseParameters`, `ObtuseLower` and
`GobtuseFacts` (Proposition 13.3.5: the floor vertices of `K*` lie in `G_θ`). -/
theorem thm2094_of' (h2011 : Lem2011b) (h2012a : Lem2012a) (h2012b : Lem2012b)
    (h2093 : Lem2093) (h2092 : Lem2092) (hext : Ext2094) (hstep : Step2065)
    (po : ObtuseParameters) (hl : ObtuseLower) (hgf : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc →
      GobtuseFacts θ) : Thm2094 := by
  refine thm2094_of h2011 h2012a h2012b h2093 h2092 hext hstep (θc_lt_pi po) ?_ ?_
  · intro θ h0 h1
    obtain ⟨VL, hVL, -, -, hVL0, -⟩ := (hgf θ h0 h1).floor
    exact ⟨VL, hVL, hVL0⟩
  · intro θ h0 h1
    have hc0 := pi_div_two_lt_θc po
    have hc1 := θc_lt_pi po
    have hT : 0 < volume (Gobtuse θc) := by
      rw [hl.crossing, Teardrop.obtuseBounds_tearArea' θc hc0.le hc1]
      exact ENNReal.ofReal_pos.2 (Monotonicity.Tarea_pos hc0.le hc1)
    rcases h1.lt_or_eq with h | h
    · exact hT.trans (hl.strictAnti ⟨h0, h.le⟩ ⟨hc0, le_rfl⟩ h)
    · rw [h]; exact hT

end AngledSofa.Obtuse.PatternI
