import SofaProof.Obtuse.PatternI.C2076Len2
import SofaProof.Obtuse.PatternI.C2076Len3

/-!
# The length–measure identity, part 4: the lower bound and the identity

For a convex body `K` and `a ≤ b ≤ a + 2π`,

  `H¹(⋃_{ψ ∈ (a, b]} e_K(ψ)) = σ_K((a, b])`   (`hausdorffMeasure_normSet_Ioc`).

The upper bound is `hausdorffMeasure_normSet_le`. For the lower bound, cut `(a, b]` at points
`a < c₀ < c₁ < … < c_N = b` with mesh at most `δ`, where `c₀, …, c_{N−1}` are not atoms of `σ_K`
(the atoms are countable). The closed pieces `C_k = ⋃_{φ ∈ [c_k, c_{k+1}]} e_K(φ)` are compact,
and two of them meet only in the vertices `v⁺(c_{k+1})` or `v⁺(c₀)` (the normal cone of a
boundary point is convex, and no point has opposite normals), so the `H¹`-measures add up.
Each piece has `H¹(C_k) ≥ (cos δ − δ tan δ) σ_K((c_k, c_{k+1}])` (`C2076Len3.lean`); letting
`δ → 0` and `c₀ → a` gives `H¹ ≥ σ_K((a, b])`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Filter Topology MeasureTheory Sofa
open scoped EuclideanGeometry RealInnerProductSpace ENNReal NNReal

variable {K : Set ℝ²}

/-- The error factor `cos δ − δ tan δ`. -/
def errF (δ : ℝ) : ℝ := cos δ - δ * tan δ

theorem errF_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < π / 2) : errF y ≤ errF x := by
  unfold errF
  have h1 : cos y ≤ cos x := cos_le_cos_of_nonneg_of_le_pi hx (by linarith) hxy
  have h2 : tan x ≤ tan y := tan_le_tan_of_le hx hxy hy
  have h3 : 0 ≤ tan x := tan_nonneg_of_nonneg_of_le_pi_div_two hx (by linarith)
  nlinarith

theorem tendsto_errF : Tendsto errF (𝓝 0) (𝓝 1) := by
  have hc : ContinuousAt errF 0 := by
    unfold errF
    exact continuous_cos.continuousAt.sub
      (continuousAt_id.mul (continuousAt_tan.2 (by simp)))
  have := hc.tendsto
  simpa [errF] using this

/-- Non-atoms are dense. -/
theorem exists_edgeLength_eq_zero (hK : IsCompact K) (hne : K.Nonempty) {x y : ℝ} (hxy : x < y) :
    ∃ c ∈ Ioo x y, edgeLength K c = 0 := by
  by_contra hn
  push Not at hn
  have hsub : Ioo x y ⊆ {t : ℝ | edgeLength K t ≠ 0} := fun t ht => hn t ht
  have h0 := measure_mono_null hsub ((countable_edgeLength_ne_zero hK hne).measure_zero volume)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

section
variable (hK : IsCompact K) (hcv : Convex ℝ K) (hint : (interior K).Nonempty)
include hK hcv hint

theorem nonempty_of_interior : K.Nonempty := hint.mono interior_subset

/-- Two closed pieces meet in at most two vertices. -/
theorem inter_pieces_subset {N : ℕ} {c : ℕ → ℝ} (hmono : Monotone c) {a b : ℝ}
    (hb : c N = b) (hb2 : b ≤ a + 2 * π) (ha : a < c 0)
    (hat : ∀ k < N, edgeLength K (c k) = 0) {i j : ℕ} (hij : i < j) (hj : j < N) :
    normSet K (Icc (c i) (c (i + 1))) ∩ normSet K (Icc (c j) (c (j + 1))) ⊆
      {vtxP K (c (i + 1)), vtxP K (c 0)} := by
  have hne := nonempty_of_interior hK hcv hint
  rintro p ⟨hp, hp'⟩
  obtain ⟨ψ, hψ, hpe⟩ := mem_normSet.1 hp
  obtain ⟨ψ', hψ', hpe'⟩ := mem_normSet.1 hp'
  have hcj1 : c (j + 1) ≤ b := hb ▸ hmono (by omega)
  have hm : c (i + 1) ≤ c j := hmono (by omega)
  rcases mem_edge_of_overlap hK hint hpe hpe' (c₀ := c 0) (m := c (i + 1))
      ((hmono (Nat.zero_le i)).trans hψ.1) hψ.2 (hm.trans hψ'.1)
      (by linarith [hψ'.2]) with h | h
  · rw [edge_eq_singleton hK hne hcv (hat _ (by omega))] at h
    exact Or.inl h
  · rw [edge_eq_singleton hK hne hcv (hat 0 (by omega))] at h
    exact Or.inr h

/-- **The lower bound for a partition.** -/
theorem lower_of_partition {N : ℕ} {c : ℕ → ℝ} (hmono : Monotone c) {a b δ : ℝ}
    (hb : c N = b) (hb2 : b ≤ a + 2 * π) (ha : a < c 0)
    (hat : ∀ k < N, edgeLength K (c k) = 0) (hgap : ∀ k < N, c (k + 1) - c k ≤ δ)
    (hδ : δ < π / 2) :
    ENNReal.ofReal (errF δ * (arcFn K b - arcFn K (c 0))) ≤
      Measure.hausdorffMeasure 1 (normSet K (Ioc a b)) := by
  have hne := nonempty_of_interior hK hcv hint
  have := Measure.nullSingletonClass_hausdorff ℝ² (d := 1) one_pos
  set C : ℕ → Set ℝ² := fun k => normSet K (Icc (c k) (c (k + 1)))
  -- the pieces lie in the arc
  have hsub : (⋃ k ∈ Finset.range N, C k) ⊆ normSet K (Ioc a b) := by
    intro p hp
    simp only [mem_iUnion, Finset.mem_range] at hp
    obtain ⟨k, hk, hpk⟩ := hp
    obtain ⟨φ, hφ, hpe⟩ := mem_normSet.1 hpk
    refine mem_normSet.2 ⟨φ, ⟨?_, ?_⟩, hpe⟩
    · exact lt_of_lt_of_le ha ((hmono (Nat.zero_le k)).trans hφ.1)
    · exact hφ.2.trans (hb ▸ hmono (by omega))
  -- additivity
  have hadd : Measure.hausdorffMeasure 1 (⋃ k ∈ Finset.range N, C k) =
      ∑ k ∈ Finset.range N, Measure.hausdorffMeasure 1 (C k) := by
    refine measure_biUnion_finset₀ ?_ fun k _ =>
      (isCompact_normSet_Icc hK hne _ _).isClosed.measurableSet.nullMeasurableSet
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio] at hi hj
    show Measure.hausdorffMeasure 1 (C i ∩ C j) = 0
    rcases lt_or_gt_of_ne hij with h | h
    · exact measure_mono_null (inter_pieces_subset hK hcv hint hmono hb hb2 ha hat h hj)
        ((Set.toFinite _).measure_zero _)
    · rw [inter_comm]
      exact measure_mono_null (inter_pieces_subset hK hcv hint hmono hb hb2 ha hat h hi)
        ((Set.toFinite _).measure_zero _)
  -- the estimate
  rcases lt_or_ge (errF δ) 0 with hneg | hpos
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg.le
      (by linarith [arcFn_mono hK hne (show c 0 ≤ b from hb ▸ hmono (Nat.zero_le N))]))]
    exact zero_le
  have htel : arcFn K b - arcFn K (c 0) =
      ∑ k ∈ Finset.range N, (arcFn K (c (k + 1)) - arcFn K (c k)) := by
    rw [Finset.sum_range_sub (fun k => arcFn K (c k)), hb]
  have hσk : ∀ k, 0 ≤ arcFn K (c (k + 1)) - arcFn K (c k) := fun k => by
    linarith [arcFn_mono hK hne (hmono (Nat.le_succ k))]
  rw [htel, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg hpos (hσk k)]
  calc ∑ k ∈ Finset.range N, ENNReal.ofReal (errF δ * (arcFn K (c (k + 1)) - arcFn K (c k)))
      ≤ ∑ k ∈ Finset.range N, Measure.hausdorffMeasure 1 (C k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hck : c k ≤ c (k + 1) := hmono (Nat.le_succ k)
        have hgk := hgap k hk
        have hpiece := hausdorffMeasure_normSet_Icc_ge hK hne hcv hck (by linarith)
        rw [hat k hk, add_zero] at hpiece
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) hpiece
        exact mul_le_mul_of_nonneg_right (errF_anti (by linarith) hgk hδ) (hσk k)
    _ = Measure.hausdorffMeasure 1 (⋃ k ∈ Finset.range N, C k) := hadd.symm
    _ ≤ Measure.hausdorffMeasure 1 (normSet K (Ioc a b)) := measure_mono hsub

/-- A partition with mesh `3(b − a)/(2N)` and first point in `(a, a + (b − a)/N)`. -/
theorem exists_lower {a b : ℝ} (hab : a < b) (hb2 : b ≤ a + 2 * π) (n : ℕ) :
    ∃ c₀ ∈ Ioo a (a + (b - a) / (n + 7)),
      ENNReal.ofReal (errF (3 * ((b - a) / (n + 7)) / 2) * (arcFn K b - arcFn K c₀)) ≤
        Measure.hausdorffMeasure 1 (normSet K (Ioc a b)) := by
  have hne := nonempty_of_interior hK hcv hint
  set N : ℕ := n + 7
  set h := (b - a) / (n + 7)
  have hN : (0 : ℝ) < n + 7 := by positivity
  have hh : 0 < h := div_pos (by linarith) hN
  have hNh : (N : ℝ) * h = b - a := by
    simp only [N, h]; push_cast; field_simp
  choose d hd hd0 using fun k : ℕ =>
    exists_edgeLength_eq_zero hK hne (x := a + k * h) (y := a + k * h + h / 2) (by linarith)
  set c : ℕ → ℝ := fun k => if k < N then d k else b
  have hdb : ∀ k < N, d k < b := by
    intro k hk
    have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have := (hd k).2
    nlinarith
  have hmono : Monotone c := by
    refine monotone_nat_of_le_succ fun k => ?_
    simp only [c]
    by_cases hk1 : k + 1 < N
    · rw [if_pos (by omega), if_pos hk1]
      have := (hd k).2; have := (hd (k + 1)).1; push_cast at *; linarith
    · rw [if_neg hk1]
      split_ifs with hk
      · exact (hdb k hk).le
      · exact le_rfl
  have hc0 : c 0 = d 0 := by simp only [c]; rw [if_pos (by omega)]
  have hd00 := hd 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at hd00
  have hδ : 3 * h / 2 < π / 2 := by
    have : h ≤ 2 * π / 7 := by
      rw [div_le_div_iff₀ hN (by norm_num)]
      nlinarith [pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith [pi_pos]
  refine ⟨d 0, ⟨hd00.1, by linarith [hd00.2]⟩, ?_⟩
  rw [← hc0]
  refine lower_of_partition hK hcv hint hmono (N := N) (by simp [c]) hb2 (by rw [hc0]; exact hd00.1)
    (fun k hk => by simp only [c]; rw [if_pos hk]; exact hd0 k) (fun k hk => ?_) hδ
  simp only [c]
  rw [if_pos hk]
  by_cases hk1 : k + 1 < N
  · rw [if_pos hk1]
    have := (hd k).1; have := (hd (k + 1)).2; push_cast at *; linarith
  · rw [if_neg hk1]
    have hkN : k + 1 = N := by omega
    have : (k : ℝ) + 1 = N := by exact_mod_cast hkN
    have := (hd k).1
    nlinarith

/-- **The lower bound**: `σ_K((a, b]) ≤ H¹(⋃_{ψ ∈ (a, b]} e_K(ψ))` for `a ≤ b ≤ a + 2π`. -/
theorem le_hausdorffMeasure_normSet {a b : ℝ} (hab : a ≤ b) (hb2 : b - a ≤ 2 * π) :
    sigmaK K (Ioc a b) ≤ Measure.hausdorffMeasure 1 (normSet K (Ioc a b)) := by
  have hne := nonempty_of_interior hK hcv hint
  rcases eq_or_lt_of_le hab with he | hlt
  · rw [he, Ioc_self, measure_empty]; exact zero_le
  choose c₀ hc₀ hle using exists_lower hK hcv hint hlt (by linarith)
  have hN : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 7)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (n : ℝ) + 7) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact this.const_div_atTop _
  have hc : Tendsto c₀ atTop (𝓝[>] a) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => (hc₀ n).1)
    have h2 : Tendsto (fun n : ℕ => a + (b - a) / ((n : ℝ) + 7)) atTop (𝓝 a) := by
      simpa using hN.const_add a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => (hc₀ n).1.le) (fun n => (hc₀ n).2.le)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (errF (3 * ((b - a) / ((n : ℝ) + 7)) / 2) *
      (arcFn K b - arcFn K (c₀ n)))) atTop (𝓝 (ENNReal.ofReal (1 * (arcFn K b - arcFn K a)))) := by
    refine ENNReal.tendsto_ofReal (Tendsto.mul ?_ ?_)
    · refine tendsto_errF.comp ?_
      simpa using (hN.const_mul 3).div_const 2
    · exact tendsto_const_nhds.sub ((tendsto_arcFn_nhdsGT hK hne a).comp hc)
  rw [sigmaK_Ioc hK hne, ← one_mul (arcFn K b - arcFn K a)]
  exact le_of_tendsto' hlim hle

end

/-- **The length–measure identity** (Section 20.2.2): for a convex body `K` and
`a ≤ b ≤ a + 2π`, the one-dimensional Hausdorff measure of the part of `∂K` with outer normals in
`(a, b]` is `σ_K((a, b])`. -/
theorem hausdorffMeasure_normSet_Ioc (hK : IsCompact K) (hcv : Convex ℝ K)
    (hint : (interior K).Nonempty) {a b : ℝ} (hab : a ≤ b) (hb2 : b - a ≤ 2 * π) :
    Measure.hausdorffMeasure 1 (normSet K (Ioc a b)) = sigmaK K (Ioc a b) :=
  le_antisymm (hausdorffMeasure_normSet_le hK (nonempty_of_interior hK hcv hint) hab hcv)
    (le_hausdorffMeasure_normSet hK hcv hint hab hb2)

end AngledSofa.Obtuse.PatternI.C2076
