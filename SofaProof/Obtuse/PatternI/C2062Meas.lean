import Mathlib

/-!
# General measure-theoretic tools for Lemma 20.6.2

These are the general facts behind the sentence "The Lipschitz map `q` sends null sets and the
set where `q' = 0` to sets of length zero, by the area formula" in the proof of Lemma 20.6.2,
together with the countability arguments that replace density points in our proof.

## Main statements

* `C2062.hausdorff_countable`: a countable set has `H¹`-measure zero.
* `C2062.hausdorff_image_null`: a Lipschitz map `ℝ → E` sends Lebesgue-null sets to `H¹`-null
  sets.
* `C2062.hausdorff_image_deriv_zero`: the one-dimensional Sard lemma. For `f : ℝ → E`, the
  image of a set on which `f` has derivative `0` is `H¹`-null.
* `C2062.countable_endpoint_right`, `C2062.countable_endpoint_left`: for `γ : ℝ → X` and
  `U ⊆ X`, the points `p ∉ U` with `p = γ x` and `γ y ∈ U ∪ {p}` for all `y` in a one-sided
  neighborhood of `x` form a countable set.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2062

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A countable set has one-dimensional Hausdorff measure zero. -/
theorem hausdorff_countable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : Set X} (hs : s.Countable) : Measure.hausdorffMeasure 1 s = 0 := by
  have := Measure.nullSingletonClass_hausdorff X (d := 1) one_pos
  exact hs.measure_zero _

/-- A Lipschitz map `ℝ → E` sends Lebesgue-null sets to `H¹`-null sets. -/
theorem hausdorff_image_null {f : ℝ → E} {C : ℝ≥0} {s N : Set ℝ} (hf : LipschitzOnWith C f s)
    (hN : N ⊆ s) (h0 : volume N = 0) : Measure.hausdorffMeasure 1 (f '' N) = 0 := by
  have h := (hf.mono hN).hausdorffMeasure_image_le zero_le_one
  rw [hausdorffMeasure_real, h0, mul_zero] at h
  exact le_antisymm h bot_le

/-- The pieces `{x : ⌊m x⌋ = k}` of the real line. -/
theorem floor_piece_dist {m : ℝ} (hm : 0 < m) {x y : ℝ} (h : ⌊m * x⌋ = ⌊m * y⌋) :
    |x - y| < 1 / m := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← mul_sub, abs_mul, abs_of_pos hm] at this
  rw [lt_div_iff₀ hm]
  linarith

/-- The key step of the Sard lemma: if every point of `S` has the `ε`-flatness property at
scale `1/m`, then `H¹(f(S ∩ I)) ≤ ε |I|` for every measurable `I`. -/
theorem hausdorff_image_flat_le {f : ℝ → E} {S I : Set ℝ} (hI : MeasurableSet I) {ε : ℝ≥0}
    {m : ℝ} (hm : 0 < m)
    (hS : ∀ x ∈ S, ∀ y, |y - x| < 1 / m → ‖f y - f x‖ ≤ ε * |y - x|) :
    Measure.hausdorffMeasure 1 (f '' (S ∩ I)) ≤ ε * volume I := by
  set P : ℤ → Set ℝ := fun k => {x | ⌊m * x⌋ = k}
  have hPm : ∀ k, MeasurableSet (P k) := fun k =>
    (measurableSet_singleton k).preimage ((measurable_const_mul m).floor)
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    exact hij (hi.symm.trans hj)
  have hPu : (⋃ k, P k) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨_, rfl⟩
  have hsplit : f '' (S ∩ I) = ⋃ k, f '' (S ∩ (I ∩ P k)) := by
    rw [← image_iUnion]; congr 1
    rw [← inter_iUnion, ← inter_iUnion, hPu, inter_univ]
  have hpiece : ∀ k, Measure.hausdorffMeasure 1 (f '' (S ∩ (I ∩ P k))) ≤
      ε * volume (I ∩ P k) := by
    intro k
    have hL : LipschitzOnWith ε f (S ∩ (I ∩ P k)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      have hxy : |y - x| < 1 / m := floor_piece_dist hm (hy.2.2.trans hx.2.2.symm)
      rw [dist_eq_norm, Real.dist_eq, norm_sub_rev, abs_sub_comm]
      exact hS x hx.1 y hxy
    calc Measure.hausdorffMeasure 1 (f '' (S ∩ (I ∩ P k)))
        ≤ (ε : ℝ≥0∞) ^ (1 : ℝ) * Measure.hausdorffMeasure 1 (S ∩ (I ∩ P k)) :=
          hL.hausdorffMeasure_image_le zero_le_one
      _ ≤ ε * volume (I ∩ P k) := by
          rw [ENNReal.rpow_one, hausdorffMeasure_real]
          exact mul_le_mul_right (measure_mono inter_subset_right) _
  calc Measure.hausdorffMeasure 1 (f '' (S ∩ I))
      = Measure.hausdorffMeasure 1 (⋃ k, f '' (S ∩ (I ∩ P k))) := by rw [hsplit]
    _ ≤ ∑' k, Measure.hausdorffMeasure 1 (f '' (S ∩ (I ∩ P k))) := measure_iUnion_le _
    _ ≤ ∑' k, ε * volume (I ∩ P k) := ENNReal.tsum_le_tsum hpiece
    _ = ε * volume I := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion _ (fun k => hI.inter (hPm k)),
          ← inter_iUnion, hPu, inter_univ]
        exact fun i j hij => (hPd hij).mono inter_subset_right inter_subset_right

/-- **The one-dimensional Sard lemma**: if `f : ℝ → E` has derivative `0` at every point of
`S`, then `H¹(f(S)) = 0`. -/
theorem hausdorff_image_deriv_zero {f : ℝ → E} {S : Set ℝ} (hS : ∀ x ∈ S, HasDerivAt f 0 x) :
    Measure.hausdorffMeasure 1 (f '' S) = 0 := by
  -- reduce to bounded pieces
  have hS' : S = ⋃ M : ℕ, S ∩ Icc (-(M : ℝ)) M := by
    rw [← inter_iUnion]
    refine (inter_eq_left.2 fun x _ => ?_).symm
    obtain ⟨M, hM⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨M, abs_le.1 hM⟩
  rw [hS', image_iUnion]
  refine measure_iUnion_null fun M => ?_
  set I := Icc (-(M : ℝ)) M
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  -- the `ε'`-flat points at scale `1/(n+1)`
  set ε' : ℝ≥0 := ε / (2 * M + 1)
  have hε' : 0 < ε' := by
    simp only [ε']
    exact div_pos hε (by positivity)
  set Sn : ℕ → Set ℝ := fun n =>
    {x ∈ S | ∀ y, |y - x| < 1 / ((n : ℝ) + 1) → ‖f y - f x‖ ≤ ε' * |y - x|}
  have hcover : S ∩ I = ⋃ n, Sn n ∩ I := by
    rw [← iUnion_inter]
    congr 1
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n => fun x hx => hx.1)
    have hd := hasDerivAt_iff_isLittleO.1 (hS x hx)
    have hev := hd.def (c := (ε' : ℝ)) hε'
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.2 ⟨n, hx, fun y hy => ?_⟩
    have := hball (y := y) (by rw [Real.dist_eq]; linarith)
    simpa [Real.norm_eq_abs] using this
  have hmono : Monotone fun n => f '' (Sn n ∩ I) := by
    intro n k hnk
    refine image_mono (inter_subset_inter_left _ fun x hx => ⟨hx.1, fun y hy => hx.2 y ?_⟩)
    refine hy.trans_le ?_
    have : (n : ℝ) ≤ k := by exact_mod_cast hnk
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [hcover, image_iUnion, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  refine (hausdorff_image_flat_le measurableSet_Icc (by positivity : (0 : ℝ) < n + 1)
    fun x hx => hx.2).trans ?_
  rw [Real.volume_Icc]
  have hM : ENNReal.ofReal ((M : ℝ) - -(M : ℝ)) ≤ (2 * M + 1 : ℝ≥0) := by
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    simp only [ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_natCast, NNReal.coe_one]
    linarith
  calc (ε' : ℝ≥0∞) * ENNReal.ofReal ((M : ℝ) - -(M : ℝ))
      ≤ (ε' : ℝ≥0∞) * ((2 * M + 1 : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ = ε := by
        rw [← ENNReal.coe_mul]
        congr 1
        simp only [ε']
        rw [div_mul_cancel₀]
        positivity

end

/-! ## One-sided endpoints -/

section

variable {X : Type*}

/-- The points `p ∉ U` that are a right endpoint of `γ⁻¹(U)` in the weak sense: `p = γ x` and
`γ y ∈ U ∪ {p}` for all `y ∈ (x, x + ε)`. -/
def endR (γ : ℝ → X) (U : Set X) : Set X :=
  {p | p ∉ U ∧ ∃ x, γ x = p ∧ ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), γ y ∈ U ∨ γ y = p}

/-- The mirror of `endR`: `γ y ∈ U ∪ {p}` for all `y ∈ (x − ε, x)`. -/
def endL (γ : ℝ → X) (U : Set X) : Set X :=
  {p | p ∉ U ∧ ∃ x, γ x = p ∧ ∃ ε > 0, ∀ y ∈ Ioo (x - ε) x, γ y ∈ U ∨ γ y = p}

theorem countable_endpoint_right (γ : ℝ → X) (U : Set X) : (endR γ U).Countable := by
  have key : ∀ p ∈ endR γ U, ∃ r : ℚ, ∃ x, γ x = p ∧ x < r ∧
      ∀ y ∈ Ioo x (r : ℝ), γ y ∈ U ∨ γ y = p := by
    rintro p ⟨-, x, hx, ε, hε, h⟩
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    exact ⟨r, x, hx, hr1, fun y hy => h y ⟨hy.1, hy.2.trans hr2⟩⟩
  choose! r xs hx hxr hy using key
  refine Set.MapsTo.countable_of_injOn (f := r) (t := univ) (fun _ _ => mem_univ _) ?_
    Set.countable_univ
  · intro p hp p' hp' he
    by_contra hne
    rcases lt_trichotomy (xs p) (xs p') with h | h | h
    · have := hy p hp (xs p') ⟨h, he ▸ hxr p' hp'⟩
      rw [hx p' hp'] at this
      rcases this with h1 | h1
      · exact hp'.1 h1
      · exact hne h1.symm
    · exact hne ((hx p hp).symm.trans (h ▸ hx p' hp'))
    · have := hy p' hp' (xs p) ⟨h, he ▸ hxr p hp⟩
      rw [hx p hp] at this
      rcases this with h1 | h1
      · exact hp.1 h1
      · exact hne h1

theorem countable_endpoint_left (γ : ℝ → X) (U : Set X) : (endL γ U).Countable := by
  have h : endL γ U ⊆ endR (fun x => γ (-x)) U := by
    rintro p ⟨hp, x, hx, ε, hε, h⟩
    refine ⟨hp, -x, by simpa using hx, ε, hε, fun y hy => h (-y) ⟨?_, ?_⟩⟩
    · linarith [hy.2]
    · linarith [hy.1]
  exact (countable_endpoint_right _ U).mono h

end

end AngledSofa.Obtuse.PatternI.C2062
