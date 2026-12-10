import SofaProof.Obtuse.PatternII.Visits
import SofaProof.Paper.Ch02_C233

/-!
# Lemma 17.1.3, the remaining parts

**Lemma 17.1.3.** Let `S` be as in Definition 17.1.2 and `K = K(S)`.
(a) `S ⊂ L(t, q(t))` for all `t ∈ [0, γ]`. Hence `S ⊂ K ∖ N(K)` and `|S| ≤ A(K)`.
(b) `K` is a cap with the same data as `S`, and `S ⊂ K ⊂ H`. It is of full height if and only
if `S` meets both lines `z₂ = ±1/2`.
For every cap `K`:
(c) If `z ∈ K` and `r ≥ 0` then `z − (r, 0) ∈ K`. The set `K ∖ N(K)` is bounded, so
`A(K) < ∞`.
(d) On every compact subinterval of `(0, γ)` the data `a, b` are support functions of a common
compact truncation `K^{x₀} = K ∩ {z₁ ≥ x₀}`. They are Lipschitz there, their derivatives have
bounded variation, and `a + a''`, `b + b''` are nonnegative measures. These conclusions hold on
`[0, γ]` if `K` attains both extreme heights, in particular for `K(S)` and for every cap of full
height. In the latter case `K` also contains `H ∩ {z₁ ≤ x₀}` for sufficiently negative `x₀`.

Here `γ = π − θ`. Parts (a), the first sentences of (b) and the first sentence of (c) are in
`SofaProof/Obtuse/PatternII/Caps.lean` and `Visits.lean` (`subset_LII_qII`,
`subset_capII_sdiff_nicheII`, `isCapII_capII`, `dataA_capII`, `dataB_capII`,
`isFullHeight_capII`, `IsCapII.sub_mem`). This file proves the rest:

* `lem1713b_fullHeight_iff`: (b), full height if *and only if* `S` meets both lines.
* `lem1713c_isBounded`, `lem1713c_areaII_lt_top`: (c), `K ∖ N(K)` is bounded and `A(K) < ∞`.
* `lem1713d_interior`: (d) on a compact subinterval `[t₁, t₂] ⊂ (0, γ)`: one compact truncation
  `K^{x₀}` whose support function gives both data there.
* `lem1713d_attained`: the same on `[0, γ]` when `K` attains both extreme heights;
  `capII_attains` (for `K(S)`) and `IsFullHeight.attains` (for caps of full height) supply the
  hypothesis; `lem1713d_halfStrip`: a cap of full height contains `H ∩ {z₁ ≤ x₀}`.
* `supportReg_of_eq`, `SupportReg`: the regularity of a function that agrees on `[t₁, t₂]` with
  a shifted support function `φ ↦ h_T(φ₀ + φ)` of a compact convex body `T`: Lipschitz,
  one-sided derivatives `v^±_T · v`, right derivative of bounded variation, and
  `d(f'_+) + f dt = σ_T(φ₀ + ·)` on every `(u, x] ⊆ (t₁, t₂]`, a nonnegative measure. This is
  how "`a + a''` is a nonnegative measure" is stated: the measure `a + a''` gives `(u, x]` the
  mass `a'_+(x) − a'_+(u) + ∫_u^x a`, and that mass is `σ_T((φ₀ + u, φ₀ + x]) ≥ 0`
  (Corollary 2.3.3, `Paper.cor233`).
* `lem1713d_reg_interior`, `lem1713d_reg_attained`: (d) assembled, for both data.

The angle hypotheses are `0 < θ < π` for (c), and `0 < θ` (interior intervals) or `0 ≤ θ`
(the closed interval `[0, γ]`, which is empty unless `θ ≤ π`) for (d).
They cover the obtuse range `π/2 < θ < π` of Chapter 17.
-/

noncomputable section

namespace AngledSofa.Obtuse.L1713

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Metric
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ}

/-! ## Elementary facts -/

theorem dataA_eq_supportFn (K : Set ℝ²) (θ t : ℝ) :
    dataA K θ t = supportFn K (π / 2 - (π - θ) + t) := rfl

theorem dataB_eq_supportFn (K : Set ℝ²) (t : ℝ) :
    dataB K t = supportFn K (-(π / 2) + t) := by
  show supportFn K (t - π / 2) = _
  congr 1; ring

theorem inner_e1_gamma (θ : ℝ) (z : ℝ²) : ⟪z, e1 θ (π - θ)⟫ = z 1 := by
  rw [inner_e1, show θ + (π - θ) = π by ring, sin_pi, cos_pi]; ring

theorem inner_e2_zero' (z : ℝ²) : ⟪z, e2 0⟫ = -z 1 := by
  rw [inner_e2, sin_zero, cos_zero]; ring

theorem abs_coord_one_le {z : ℝ²} (hz : z ∈ Hc) : |z 1| ≤ 1 / 2 := abs_le.2 ⟨hz.1, hz.2⟩

theorem abs_mul_le_half {y c : ℝ} (hy : |y| ≤ 1 / 2) (hc : |c| ≤ 1) : |y * c| ≤ 1 / 2 := by
  rw [abs_mul]; nlinarith [abs_nonneg y, abs_nonneg c]

theorem continuous_coordII (i : Fin 2) : Continuous fun z : ℝ² => z i := by fun_prop

/-- A bounded strip piece `{x₀ ≤ z₁ ≤ M} ∩ H` is bounded. -/
theorem isBounded_strip (x0 M : ℝ) :
    Bornology.IsBounded {z : ℝ² | z ∈ Hc ∧ x0 ≤ z 0 ∧ z 0 ≤ M} := by
  refine isBounded_iff_forall_norm_le.2 ⟨|x0| + |M| + 1, fun z hz => ?_⟩
  obtain ⟨hH, h1, h2⟩ := hz
  have hy := abs_coord_one_le hH
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  have ha : |z 0| ≤ |x0| + |M| := by
    rw [abs_le]; constructor
    · linarith [neg_abs_le x0, abs_nonneg M]
    · linarith [le_abs_self M, abs_nonneg x0]
  rw [sqrt_le_left (by positivity)]
  have hy0 := abs_nonneg (z 1)
  have ha0 := abs_nonneg (z 0)
  have : z 0 ^ 2 = |z 0| ^ 2 := (sq_abs _).symm
  have : z 1 ^ 2 = |z 1| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg x0, abs_nonneg M]

/-! ## Lemma 17.1.3(b): full height if and only if -/

/-- **Lemma 17.1.3(b)**, last sentence: for a compact nonempty `S ⊂ H`, the cap `K(S)` is of full
height if and only if `S` meets both lines `z₂ = ±1/2`. (The "if" direction is
`isFullHeight_capII`.) -/
theorem lem1713b_fullHeight_iff (hγ : 0 ≤ π - θ) {S : Set ℝ²} (hS : IsCompact S)
    (hne : S.Nonempty) (hH : S ⊆ Hc) :
    IsFullHeight (capII θ S) ↔ (∃ z ∈ S, z 1 = 1 / 2) ∧ ∃ z ∈ S, z 1 = -(1 / 2) := by
  have hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S) := fun t _ =>
    ⟨bddAbove_inner_of_isCompact hS _, bddAbove_inner_of_isCompact hS _⟩
  refine ⟨fun ⟨⟨z₁, hz₁, e₁⟩, ⟨z₂, hz₂, e₂⟩⟩ => ⟨?_, ?_⟩,
    fun ⟨h₁, h₂⟩ => isFullHeight_capII hH hb h₁ h₂⟩
  · obtain ⟨w, hw, hmax⟩ := hS.exists_isMaxOn hne (continuous_coordII 1).continuousOn
    have h1 := (capII_subset_halfplanes ⟨hγ, le_rfl⟩ hz₁).1
    rw [inner_e1_gamma] at h1
    have h2 : dataA S θ (π - θ) ≤ w 1 := csSup_le (hne.image _) (by
      rintro _ ⟨z, hz, rfl⟩
      simp only [inner_e1_gamma]
      exact hmax hz)
    exact ⟨w, hw, le_antisymm (hH hw).2 (by linarith)⟩
  · obtain ⟨w, hw, hmin⟩ := hS.exists_isMinOn hne (continuous_coordII 1).continuousOn
    have h1 := (capII_subset_halfplanes ⟨le_rfl, hγ⟩ hz₂).2
    rw [inner_e2_zero'] at h1
    have h2 : dataB S 0 ≤ -w 1 := csSup_le (hne.image _) (by
      rintro _ ⟨z, hz, rfl⟩
      simp only [inner_e2_zero', neg_le_neg_iff]
      exact hmin hz)
    exact ⟨w, hw, le_antisymm (by linarith) (hH hw).1⟩

/-! ## Lemma 17.1.3(c): boundedness -/

/-- **Lemma 17.1.3(c)**: for every cap `K` (with `0 < θ < π`, so `γ > 0`), the set `K ∖ N(K)`
is bounded. Every point of `H` far enough to the left lies in the wedge `W(γ/2, q(γ/2))`. -/
theorem lem1713c_isBounded (hθ0 : 0 < θ) (hθπ : θ < π) {K : Set ℝ²} (hK : IsCapII θ K) :
    Bornology.IsBounded (K \ nicheII K θ) := by
  set t := (π - θ) / 2 with ht_def
  set q := qII K θ t
  have ht : t ∈ Ioo 0 (π - θ) := ⟨by rw [ht_def]; linarith, by rw [ht_def]; linarith⟩
  have s1 : 0 < sin (θ + t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have s2 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  obtain ⟨M, hM⟩ := hK.bddAbove
  set x0 := min ((⟪q, e1 θ t⟫ - 1 / 2) / sin (θ + t)) ((⟪q, e2 t⟫ - 1 / 2) / sin t)
  refine (isBounded_strip x0 M).subset fun z hz => ?_
  obtain ⟨hzK, hzN⟩ := hz
  have hzH := hK.subset hzK
  refine ⟨hzH, ?_, hM ⟨z, hzK, rfl⟩⟩
  by_contra hlt
  push Not at hlt
  apply hzN
  refine ⟨hzH, mem_iUnion₂.2 ⟨t, ht, ?_⟩⟩
  have hy := abs_coord_one_le hzH
  have hA : x0 * sin (θ + t) ≤ ⟪q, e1 θ t⟫ - 1 / 2 :=
    (le_div_iff₀ s1).1 (min_le_left _ _)
  have hB : x0 * sin t ≤ ⟪q, e2 t⟫ - 1 / 2 := (le_div_iff₀ s2).1 (min_le_right _ _)
  have m1 : z 0 * sin (θ + t) < x0 * sin (θ + t) := mul_lt_mul_of_pos_right hlt s1
  have m2 : z 0 * sin t < x0 * sin t := mul_lt_mul_of_pos_right hlt s2
  have c1 := abs_le.1 (abs_mul_le_half hy (abs_cos_le_one (θ + t)))
  have c2 := abs_le.1 (abs_mul_le_half hy (abs_cos_le_one t))
  show ⟪z - q, e1 θ t⟫ < 0 ∧ ⟪z - q, e2 t⟫ < 0
  rw [inner_sub_left, inner_sub_left, inner_e1 θ t z, inner_e2 t z]
  constructor <;> linarith [c1.1, c2.1]

/-- **Lemma 17.1.3(c)**: `A(K) < ∞`. -/
theorem lem1713c_areaII_lt_top (hθ0 : 0 < θ) (hθπ : θ < π) {K : Set ℝ²} (hK : IsCapII θ K) :
    areaII K θ < ∞ :=
  (lem1713c_isBounded hθ0 hθπ hK).measure_lt_top

/-! ## Lemma 17.1.3(d): truncations -/

/-- The truncation `K^{x₀} = K ∩ {z₁ ≥ x₀}`. -/
def truncII (K : Set ℝ²) (x0 : ℝ) : Set ℝ² := K ∩ {z | x0 ≤ z 0}

theorem truncII_subset (K : Set ℝ²) (x0 : ℝ) : truncII K x0 ⊆ K := inter_subset_left

theorem isCompact_truncII {K : Set ℝ²} (hK : IsCapII θ K) (x0 : ℝ) :
    IsCompact (truncII K x0) := by
  obtain ⟨M, hM⟩ := hK.bddAbove
  refine Metric.isCompact_of_isClosed_isBounded
    (hK.isClosed.inter (isClosed_le continuous_const (continuous_coordII 0))) ?_
  exact (isBounded_strip x0 M).subset fun z hz => ⟨hK.subset hz.1, hz.2, hM ⟨z, hz.1, rfl⟩⟩

/-- Two suprema agree when every value on the large set is dominated by one on the small set. -/
theorem sSup_inner_eq_of_dominated {K T : Set ℝ²} (hT : T ⊆ K) (hne : T.Nonempty) (e : ℝ²)
    (hb : BddAbove ((fun z => ⟪z, e⟫) '' K)) (hdom : ∀ z ∈ K, ∃ w ∈ T, ⟪z, e⟫ ≤ ⟪w, e⟫) :
    sSup ((fun z => ⟪z, e⟫) '' K) = sSup ((fun z => ⟪z, e⟫) '' T) := by
  refine le_antisymm (csSup_le ((hne.mono hT).image _) ?_)
    (csSup_le_csSup hb (hne.image _) (image_mono hT))
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, h⟩ := hdom z hz
  exact h.trans (le_csSup (hb.mono (image_mono hT)) ⟨w, hw, rfl⟩)

/-- A point of `H` far to the left gives a smaller projection than a fixed point, in a direction
whose first component is at least `m > 0`. -/
theorem inner_le_of_left {e z w : ℝ²} {m : ℝ} (hm : 0 < m) (he0 : m ≤ e 0) (he1 : |e 1| ≤ 1)
    (hz : z ∈ Hc) (hw : w ∈ Hc) (hzw : z 0 ≤ w 0 - 1 / m) : ⟪z, e⟫ ≤ ⟪w, e⟫ := by
  rw [inner_eq, inner_eq]
  have hm' : 0 < 1 / m := by positivity
  have h1 : 1 ≤ (w 0 - z 0) * e 0 := by
    have : 1 / m ≤ w 0 - z 0 := by linarith
    calc (1 : ℝ) = 1 / m * m := by field_simp
      _ ≤ (w 0 - z 0) * e 0 := mul_le_mul this he0 hm.le (by linarith)
  have c1 := abs_le.1 (abs_mul_le_half (abs_coord_one_le hz) he1)
  have c2 := abs_le.1 (abs_mul_le_half (abs_coord_one_le hw) he1)
  nlinarith [c1.1, c1.2, c2.1, c2.2]

theorem min_sin_le {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hx : x ∈ Icc a b) :
    min (sin a) (sin b) ≤ sin x := by
  have hab : a ≤ b := hx.1.trans hx.2
  refine strictConcaveOn_sin_Icc.concaveOn.ge_on_segment ⟨ha, hab.trans hb⟩
    ⟨ha.trans hab, hb⟩ ?_
  rw [segment_eq_Icc hab]; exact hx

/-- **Lemma 17.1.3(d)**, interior intervals: on every compact `[t₁, t₂] ⊂ (0, γ)` the data `a, b`
of a cap are the data, hence the support values, of one compact nonempty truncation
`K^{x₀} = K ∩ {z₁ ≥ x₀}`. -/
theorem lem1713d_interior (hθ0 : 0 < θ) {K : Set ℝ²} (hK : IsCapII θ K) {t1 t2 : ℝ}
    (h1 : 0 < t1) (h12 : t1 ≤ t2) (h2 : t2 < π - θ) :
    ∃ x0, IsCompact (truncII K x0) ∧ (truncII K x0).Nonempty ∧ ∀ t ∈ Icc t1 t2,
      dataA K θ t = dataA (truncII K x0) θ t ∧ dataB K t = dataB (truncII K x0) t := by
  obtain ⟨w, hw⟩ := hK.nonempty
  set m := min (min (sin (θ + t1)) (sin (θ + t2))) (min (sin t1) (sin t2))
  have hm : 0 < m := lt_min (lt_min (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (lt_min (sin_pos_of_pos_of_lt_pi h1 (by linarith)) (sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith)))
  refine ⟨w 0 - 1 / m, isCompact_truncII hK _, ⟨w, hw, by
    show w 0 - 1 / m ≤ w 0; linarith [show 0 < 1 / m by positivity]⟩, fun t ht => ?_⟩
  have hwT : w ∈ truncII K (w 0 - 1 / m) := ⟨hw, by
    show w 0 - 1 / m ≤ w 0; linarith [show 0 < 1 / m by positivity]⟩
  have htI : t ∈ Icc 0 (π - θ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdom : ∀ e : ℝ², m ≤ e 0 → |e 1| ≤ 1 →
      ∀ z ∈ K, ∃ w' ∈ truncII K (w 0 - 1 / m), ⟪z, e⟫ ≤ ⟪w', e⟫ := by
    intro e he0 he1 z hz
    by_cases hz0 : w 0 - 1 / m ≤ z 0
    · exact ⟨z, ⟨hz, hz0⟩, le_rfl⟩
    · exact ⟨w, hwT, inner_le_of_left hm he0 he1 (hK.subset hz) (hK.subset hw)
        (le_of_lt (not_le.1 hz0))⟩
  constructor
  · refine sSup_inner_eq_of_dominated (truncII_subset _ _) ⟨w, hwT⟩ _ (hK.bdd htI).1
      (hdom _ ?_ ?_)
    · rw [e1_zero]
      exact (min_le_left _ _).trans <| min_sin_le (by linarith) (by linarith)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [e1_one, abs_neg]; exact abs_cos_le_one _
  · refine sSup_inner_eq_of_dominated (truncII_subset _ _) ⟨w, hwT⟩ _ (hK.bdd htI).2
      (hdom _ ?_ ?_)
    · rw [e2_zero]
      exact (min_le_right _ _).trans <| min_sin_le h1.le (by linarith) ht
    · rw [e2_one, abs_neg]; exact abs_cos_le_one _

/-- **Lemma 17.1.3(d)**, the half-strip: by (c) and convexity, a cap containing `z⁺` and `z⁻`
contains every point to the left of both whose height lies between theirs. -/
theorem lem1713d_mem_halfStrip (h0 : 0 ≤ θ) {K : Set ℝ²} (hK : IsCapII θ K) {zp zm z : ℝ²}
    (hzp : zp ∈ K) (hzm : zm ∈ K) (h1 : zm 1 ≤ z 1) (h2 : z 1 ≤ zp 1) (h3 : z 0 ≤ zp 0)
    (h4 : z 0 ≤ zm 0) : z ∈ K := by
  have hp := hK.sub_mem h0 hzp (sub_nonneg.2 h3)
  have hm := hK.sub_mem h0 hzm (sub_nonneg.2 h4)
  set p := zp - !₂[zp 0 - z 0, 0]
  set n := zm - !₂[zm 0 - z 0, 0]
  have p0 : p 0 = z 0 := by simp [p]
  have p1 : p 1 = zp 1 := by simp [p]
  have n0 : n 0 = z 0 := by simp [n]
  have n1 : n 1 = zm 1 := by simp [n]
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · have : z = p := by
      ext i; fin_cases i
      · exact p0.symm
      · show z 1 = p 1; rw [p1]; linarith
    exact this ▸ hp
  · set l := (z 1 - zm 1) / (zp 1 - zm 1)
    have hd : 0 < zp 1 - zm 1 := sub_pos.2 hlt
    have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.2 h1) hd.le
    have hl1 : l ≤ 1 := (div_le_one hd).2 (by linarith)
    have hmem := hK.convex hm hp (sub_nonneg.2 hl1) hl0 (by ring)
    have : (1 - l) • n + l • p = z := by
      ext i; fin_cases i
      · show (1 - l) * n 0 + l * p 0 = z 0
        rw [n0, p0]; ring
      · show (1 - l) * n 1 + l * p 1 = z 1
        rw [n1, p1]
        have : l * (zp 1 - zm 1) = z 1 - zm 1 := div_mul_cancel₀ _ hd.ne'
        linarith
    exact this ▸ hmem

/-- `K` attains both extreme heights. -/
def AttainsHeights (K : Set ℝ²) : Prop :=
  (∃ zp ∈ K, ∀ z ∈ K, z 1 ≤ zp 1) ∧ ∃ zm ∈ K, ∀ z ∈ K, zm 1 ≤ z 1

/-- **Lemma 17.1.3(d)**, the closed interval: if `K` attains both extreme heights then a single
compact truncation `K^{x₀}` gives both data on all of `[0, γ]`. -/
theorem lem1713d_attained (h0 : 0 ≤ θ) {K : Set ℝ²} (hK : IsCapII θ K)
    (hatt : AttainsHeights K) :
    ∃ x0, IsCompact (truncII K x0) ∧ (truncII K x0).Nonempty ∧ ∀ t ∈ Icc 0 (π - θ),
      dataA K θ t = dataA (truncII K x0) θ t ∧ dataB K t = dataB (truncII K x0) t := by
  obtain ⟨⟨zp, hzp, hp⟩, ⟨zm, hzm, hm⟩⟩ := hatt
  set x0 := min (zp 0) (zm 0)
  have hpT : zp ∈ truncII K x0 := ⟨hzp, show x0 ≤ zp 0 from min_le_left _ _⟩
  refine ⟨x0, isCompact_truncII hK _, ⟨zp, hpT⟩, fun t ht => ?_⟩
  have hdom : ∀ e : ℝ², 0 ≤ e 0 → ∀ z ∈ K, ∃ w ∈ truncII K x0, ⟪z, e⟫ ≤ ⟪w, e⟫ := by
    intro e he0 z hz
    by_cases hz0 : x0 ≤ z 0
    · exact ⟨z, ⟨hz, hz0⟩, le_rfl⟩
    · push Not at hz0
      have hwK : !₂[x0, z 1] ∈ K := lem1713d_mem_halfStrip h0 hK hzp hzm
        (by simpa using hm z hz) (by simpa using hp z hz) (by simp [x0])
        (by simp [x0])
      refine ⟨!₂[x0, z 1], ⟨hwK, by simp⟩, ?_⟩
      rw [inner_eq, inner_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith
  constructor
  · refine sSup_inner_eq_of_dominated (truncII_subset _ _) ⟨zp, hpT⟩ _ (hK.bdd ht).1
      (hdom _ ?_)
    rw [e1_zero]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  · refine sSup_inner_eq_of_dominated (truncII_subset _ _) ⟨zp, hpT⟩ _ (hK.bdd ht).2
      (hdom _ ?_)
    rw [e2_zero]
    exact sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])

/-- **Lemma 17.1.3(d)**: `K(S)` attains both extreme heights (they are attained in `S`, by (b)). -/
theorem capII_attains (hγ : 0 ≤ π - θ) {S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty)
    (hH : S ⊆ Hc) : AttainsHeights (capII θ S) := by
  have hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S) := fun t _ =>
    ⟨bddAbove_inner_of_isCompact hS _, bddAbove_inner_of_isCompact hS _⟩
  constructor
  · obtain ⟨w, hw, hmax⟩ := hS.exists_isMaxOn hne (continuous_coordII 1).continuousOn
    refine ⟨w, subset_capII hH hb hw, fun z hz => ?_⟩
    have h1 := (capII_subset_halfplanes ⟨hγ, le_rfl⟩ hz).1
    rw [inner_e1_gamma] at h1
    exact h1.trans (csSup_le (hne.image _) (by
      rintro _ ⟨z, hz, rfl⟩
      simp only [inner_e1_gamma]
      exact hmax hz))
  · obtain ⟨w, hw, hmin⟩ := hS.exists_isMinOn hne (continuous_coordII 1).continuousOn
    refine ⟨w, subset_capII hH hb hw, fun z hz => ?_⟩
    have h1 := (capII_subset_halfplanes ⟨le_rfl, hγ⟩ hz).2
    rw [inner_e2_zero'] at h1
    have h2 : dataB S 0 ≤ -w 1 := csSup_le (hne.image _) (by
      rintro _ ⟨z, hz, rfl⟩
      simp only [inner_e2_zero', neg_le_neg_iff]
      exact hmin hz)
    linarith

/-- **Lemma 17.1.3(d)**: a cap of full height attains both extreme heights. -/
theorem IsFullHeight.attains {K : Set ℝ²} (hK : IsCapII θ K) (hF : IsFullHeight K) :
    AttainsHeights K := by
  obtain ⟨⟨zp, hzp, ep⟩, ⟨zm, hzm, em⟩⟩ := hF
  exact ⟨⟨zp, hzp, fun z hz => ep ▸ (hK.subset hz).2⟩,
    ⟨zm, hzm, fun z hz => em ▸ (hK.subset hz).1⟩⟩

/-- **Lemma 17.1.3(d)**, last sentence: a cap of full height contains `H ∩ {z₁ ≤ x₀}` for
sufficiently negative `x₀`. -/
theorem lem1713d_halfStrip (h0 : 0 ≤ θ) {K : Set ℝ²} (hK : IsCapII θ K) (hF : IsFullHeight K) :
    ∃ x0, ∀ x ≤ x0, Hc ∩ {z | z 0 ≤ x} ⊆ K := by
  obtain ⟨⟨zp, hzp, ep⟩, ⟨zm, hzm, em⟩⟩ := hF
  refine ⟨min (zp 0) (zm 0), fun x hx z hz => lem1713d_mem_halfStrip h0 hK hzp hzm
    (em ▸ hz.1.1) (ep ▸ hz.1.2) ?_ ?_⟩
  · exact (hz.2.trans hx).trans (min_le_left _ _)
  · exact (hz.2.trans hx).trans (min_le_right _ _)

/-! ## Regularity of shifted support functions -/

/-- The regularity of Lemma 17.1.3(d) for a function `f` that agrees on `[t₁, t₂]` with the
shifted support function `t ↦ h_T(φ₀ + t)` of a compact nonempty `T`:
* `f` is Lipschitz on `[t₁, t₂]`;
* its right derivative (within `[t, t₂]`) is `F(t) = v^+_T(φ₀ + t) · v_{φ₀+t}` and its left
  derivative (within `[t₁, t]`) is `v^-_T(φ₀ + t) · v_{φ₀+t}`;
* `F` has bounded variation on `[t₁, t₂]`;
* the measure `f + f''`, i.e. `dF + f dt`, gives every `(u, x] ⊆ (t₁, t₂]` the mass
  `σ_T((φ₀ + u, φ₀ + x]) ≥ 0`. -/
def SupportReg (f : ℝ → ℝ) (T : Set ℝ²) (φ0 t1 t2 : ℝ) : Prop :=
  (∃ L, LipschitzOnWith L f (Icc t1 t2)) ∧
  (∀ t ∈ Ico t1 t2, HasDerivWithinAt f ⟪vtxP T (φ0 + t), v (φ0 + t)⟫ (Icc t t2) t) ∧
  (∀ t ∈ Ioc t1 t2, HasDerivWithinAt f ⟪vtxM T (φ0 + t), v (φ0 + t)⟫ (Icc t1 t) t) ∧
  BoundedVariationOn (fun t => ⟪vtxP T (φ0 + t), v (φ0 + t)⟫) (Icc t1 t2) ∧
  (∀ u x, t1 ≤ u → u ≤ x → x ≤ t2 →
    ⟪vtxP T (φ0 + x), v (φ0 + x)⟫ - ⟪vtxP T (φ0 + u), v (φ0 + u)⟫ + ∫ s in u..x, f s =
      (sigmaK T (Ioc (φ0 + u) (φ0 + x))).toReal ∧
    0 ≤ ⟪vtxP T (φ0 + x), v (φ0 + x)⟫ - ⟪vtxP T (φ0 + u), v (φ0 + u)⟫ + ∫ s in u..x, f s)

theorem supportReg_of_eq {f : ℝ → ℝ} {T : Set ℝ²} (hT : IsCompact T) (hne : T.Nonempty)
    {φ0 t1 t2 : ℝ} (hf : ∀ t ∈ Icc t1 t2, f t = supportFn T (φ0 + t)) :
    SupportReg f T φ0 t1 t2 := by
  have hmaps : ∀ s : Set ℝ, MapsTo (fun x => φ0 + x) s ((fun x => φ0 + x) '' s) :=
    fun s => mapsTo_image _ s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := Paper.cor233_lipschitz hT hne
    refine ⟨L, fun x hx y hy => ?_⟩
    rw [hf x hx, hf y hy]
    have := hL (φ0 + x) (φ0 + y)
    rwa [edist_add_left] at this
  · intro t ht
    have hd := (Paper.cor233_deriv_right hT hne (φ0 + t)).scomp t
      ((hasDerivAt_id' t).const_add φ0).hasDerivWithinAt (s := Ioi t)
      (fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith)
    rw [one_smul] at hd
    have hd' := (hasDerivWithinAt_Ioi_iff_Ici.1 hd).mono (Icc_subset_Ici_self : Icc t t2 ⊆ Ici t)
    refine hd'.congr (fun s hs => hf s ⟨ht.1.trans hs.1, hs.2⟩) (hf t ⟨ht.1, ht.2.le⟩)
  · intro t ht
    have hd := (Paper.cor233_deriv_left hT hne (φ0 + t)).scomp t
      ((hasDerivAt_id' t).const_add φ0).hasDerivWithinAt (s := Iio t)
      (fun s hs => by simp only [mem_Iio] at hs ⊢; linarith)
    rw [one_smul] at hd
    have hd' := (hasDerivWithinAt_Iio_iff_Iic.1 hd).mono (Icc_subset_Iic_self : Icc t1 t ⊆ Iic t)
    refine hd'.congr (fun s hs => hf s ⟨hs.1, hs.2.trans ht.2⟩) (hf t ⟨ht.1.le, ht.2⟩)
  · have hbv := Paper.cor233_boundedVariationOn hT hne (φ0 + t1) (φ0 + t2)
    have hmono : MonotoneOn (fun x : ℝ => φ0 + x) (Icc t1 t2) :=
      fun a _ b _ hab => by simp only; linarith
    have := eVariationOn.comp_eq_of_monotoneOn (fun φ => ⟪vtxP T φ, v φ⟫) _ hmono
    rw [image_const_add_Icc] at this
    unfold BoundedVariationOn
    rw [show (fun t => ⟪vtxP T (φ0 + t), v (φ0 + t)⟫) =
      (fun φ => ⟪vtxP T φ, v φ⟫) ∘ (fun x : ℝ => φ0 + x) from rfl, this]
    exact hbv
  · intro u x hu hux hx
    have hm := Paper.cor233_measure hT hne (show φ0 + u ≤ φ0 + x by linarith)
    have hint : ∫ s in u..x, f s = ∫ φ in (φ0 + u)..(φ0 + x), supportFn T φ := by
      rw [← intervalIntegral.integral_comp_add_left (fun φ => supportFn T φ) φ0]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hux] at hs
      exact hf s ⟨hu.trans hs.1, hs.2.trans hx⟩
    have heq : ⟪vtxP T (φ0 + x), v (φ0 + x)⟫ - ⟪vtxP T (φ0 + u), v (φ0 + u)⟫ +
        ∫ s in u..x, f s = (sigmaK T (Ioc (φ0 + u) (φ0 + x))).toReal := by
      rw [hint, hm]; ring
    exact ⟨heq, heq ▸ ENNReal.toReal_nonneg⟩

/-! ## Lemma 17.1.3(d), assembled -/

/-- **Lemma 17.1.3(d)** on a compact `[t₁, t₂] ⊂ (0, γ)`: the data `a, b` of a cap agree there with
the support function of one compact nonempty truncation `T = K^{x₀}` (`a(t) = h_T(θ − π/2 + t)`,
`b(t) = h_T(t − π/2)`), and both have the regularity `SupportReg`: Lipschitz, one-sided
derivatives, right derivative of bounded variation, `a + a''` and `b + b''` nonnegative
measures. -/
theorem lem1713d_reg_interior (hθ0 : 0 < θ) {K : Set ℝ²} (hK : IsCapII θ K) {t1 t2 : ℝ}
    (h1 : 0 < t1) (h12 : t1 ≤ t2) (h2 : t2 < π - θ) :
    ∃ x0, IsCompact (truncII K x0) ∧ (truncII K x0).Nonempty ∧
      (∀ t ∈ Icc t1 t2, dataA K θ t = supportFn (truncII K x0) (π / 2 - (π - θ) + t) ∧
        dataB K t = supportFn (truncII K x0) (-(π / 2) + t)) ∧
      SupportReg (dataA K θ) (truncII K x0) (π / 2 - (π - θ)) t1 t2 ∧
      SupportReg (dataB K) (truncII K x0) (-(π / 2)) t1 t2 := by
  obtain ⟨x0, hc, hne, heq⟩ := lem1713d_interior hθ0 hK h1 h12 h2
  have hA : ∀ t ∈ Icc t1 t2, dataA K θ t = supportFn (truncII K x0) (π / 2 - (π - θ) + t) :=
    fun t ht => (heq t ht).1
  have hB : ∀ t ∈ Icc t1 t2, dataB K t = supportFn (truncII K x0) (-(π / 2) + t) :=
    fun t ht => (heq t ht).2.trans (dataB_eq_supportFn _ _)
  exact ⟨x0, hc, hne, fun t ht => ⟨hA t ht, hB t ht⟩, supportReg_of_eq hc hne hA,
    supportReg_of_eq hc hne hB⟩

/-- **Lemma 17.1.3(d)** on `[0, γ]`, when `K` attains both extreme heights (in particular for
`K(S)`, `capII_attains`, and for every cap of full height, `IsFullHeight.attains`). -/
theorem lem1713d_reg_attained (h0 : 0 ≤ θ) {K : Set ℝ²} (hK : IsCapII θ K)
    (hatt : AttainsHeights K) :
    ∃ x0, IsCompact (truncII K x0) ∧ (truncII K x0).Nonempty ∧
      (∀ t ∈ Icc 0 (π - θ), dataA K θ t = supportFn (truncII K x0) (π / 2 - (π - θ) + t) ∧
        dataB K t = supportFn (truncII K x0) (-(π / 2) + t)) ∧
      SupportReg (dataA K θ) (truncII K x0) (π / 2 - (π - θ)) 0 (π - θ) ∧
      SupportReg (dataB K) (truncII K x0) (-(π / 2)) 0 (π - θ) := by
  obtain ⟨x0, hc, hne, heq⟩ := lem1713d_attained h0 hK hatt
  have hA : ∀ t ∈ Icc 0 (π - θ), dataA K θ t =
      supportFn (truncII K x0) (π / 2 - (π - θ) + t) := fun t ht => (heq t ht).1
  have hB : ∀ t ∈ Icc 0 (π - θ), dataB K t = supportFn (truncII K x0) (-(π / 2) + t) :=
    fun t ht => (heq t ht).2.trans (dataB_eq_supportFn _ _)
  exact ⟨x0, hc, hne, fun t ht => ⟨hA t ht, hB t ht⟩, supportReg_of_eq hc hne hA,
    supportReg_of_eq hc hne hB⟩

/-- **Lemma 17.1.3(d)** for `K(S)`: with `S` compact, nonempty and in `H`, the conclusions hold on
all of `[0, γ]`. -/
theorem lem1713d_reg_capII (h0 : 0 ≤ θ) (hπ : θ ≤ π) (hθ : 0 < sin θ) {S : Set ℝ²}
    (hS : IsCompact S) (hne : S.Nonempty) (hH : S ⊆ Hc) :
    ∃ x0, IsCompact (truncII (capII θ S) x0) ∧ (truncII (capII θ S) x0).Nonempty ∧
      (∀ t ∈ Icc 0 (π - θ),
        dataA (capII θ S) θ t = supportFn (truncII (capII θ S) x0) (π / 2 - (π - θ) + t) ∧
        dataB (capII θ S) t = supportFn (truncII (capII θ S) x0) (-(π / 2) + t)) ∧
      SupportReg (dataA (capII θ S) θ) (truncII (capII θ S) x0) (π / 2 - (π - θ)) 0 (π - θ) ∧
      SupportReg (dataB (capII θ S)) (truncII (capII θ S) x0) (-(π / 2)) 0 (π - θ) := by
  have hγ : 0 ≤ π - θ := by linarith
  have hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' S) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' S) := fun t _ =>
    ⟨bddAbove_inner_of_isCompact hS _, bddAbove_inner_of_isCompact hS _⟩
  exact lem1713d_reg_attained h0 (isCapII_capII hθ hγ hne hH hb) (capII_attains hγ hS hne hH)

end AngledSofa.Obtuse.L1713
