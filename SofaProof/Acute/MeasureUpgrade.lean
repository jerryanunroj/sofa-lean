import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Measure bounds from interval bounds (proof of Lemma 7.3.1)

The last step of Lemma 7.3.1 turns interval inequalities `μ((x, y] ∩ S) ≤ ν((x, y] ∩ S)`,
known only for endpoints `x < y` in a dense set `D` (the continuity points of the limit
measure), into the measure inequality `μ|_S ≤ ν|_S`.

The proof uses the Stieltjes function `G(x) = ν|_S((−∞, x]) − μ|_S((−∞, x])`. It is
right-continuous, and the interval bounds together with density make it monotone. Its Stieltjes
measure `λ` satisfies `μ|_S + λ = ν|_S` on every interval `(a, b]`, hence everywhere.

* `restrict_le_of_Ioc_le`: the main statement.
-/

noncomputable section

namespace AngledSofa.Acute

open Set MeasureTheory Filter Topology
open scoped ENNReal

/-- The distribution function `x ↦ μ((−∞, x])` of a finite measure is right-continuous. -/
theorem continuousWithinAt_measure_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    ContinuousWithinAt (fun y => (μ (Iic y)).toReal) (Ici x) x := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have h := tendsto_measure_biInter_gt (μ := μ) (s := Iic) (a := x)
    (fun r _ => measurableSet_Iic.nullMeasurableSet) (fun i j _ hij => Iic_subset_Iic.2 hij)
    ⟨x + 1, by linarith, measure_ne_top _ _⟩
  have he : (⋂ r > x, Iic r) = Iic x := by
    ext y
    simp only [mem_iInter, mem_Iic]
    exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense h, fun h r hr => h.trans hr.le⟩
  rw [he] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- `μ((x, y]) = μ((−∞, y]) − μ((−∞, x])` for a finite measure. -/
theorem measure_Ioc_eq_ofReal (μ : Measure ℝ) [IsFiniteMeasure μ] {x y : ℝ} (hxy : x ≤ y) :
    μ (Ioc x y) = ENNReal.ofReal ((μ (Iic y)).toReal - (μ (Iic x)).toReal) := by
  have hU : μ (Iic y) = μ (Iic x) + μ (Ioc x y) := by
    rw [← Iic_union_Ioc_eq_Iic hxy]
    exact measure_union (Set.disjoint_left.2 fun z hz hz' => absurd hz (not_le.2 hz'.1))
      measurableSet_Ioc
  rw [hU, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), add_sub_cancel_left,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Interval bounds give a measure bound** (last step of the proof of Lemma 7.3.1). Let
`S ⊆ (e₀, e₁)` have finite `μ`- and `ν`-measure. If `μ((x, y] ∩ S) ≤ ν((x, y] ∩ S)` for all
`e₀ < x < y < e₁` in a dense set `D`, then `μ|_S ≤ ν|_S`. -/
theorem restrict_le_of_Ioc_le {μ ν : Measure ℝ} {S D : Set ℝ} {e₀ e₁ : ℝ} (he : e₀ < e₁)
    (hSsub : S ⊆ Ioo e₀ e₁) (hμS : μ S ≠ ∞) (hνS : ν S ≠ ∞)
    (hD : Dense D)
    (h : ∀ x ∈ D, ∀ y ∈ D, e₀ < x → x < y → y < e₁ → μ (Ioc x y ∩ S) ≤ ν (Ioc x y ∩ S)) :
    μ.restrict S ≤ ν.restrict S := by
  set μ₁ := μ.restrict S with hμ₁
  set μ₂ := ν.restrict S with hμ₂
  have : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁, Measure.restrict_apply_univ]; exact hμS.lt_top⟩
  have : IsFiniteMeasure μ₂ := ⟨by rw [hμ₂, Measure.restrict_apply_univ]; exact hνS.lt_top⟩
  set F₁ : ℝ → ℝ := fun y => (μ₁ (Iic y)).toReal with hF₁
  set F₂ : ℝ → ℝ := fun y => (μ₂ (Iic y)).toReal with hF₂
  set G : ℝ → ℝ := fun y => F₂ y - F₁ y with hG
  have hrc : ∀ x, ContinuousWithinAt G (Ici x) x := fun x =>
    (continuousWithinAt_measure_Iic μ₂ x).sub (continuousWithinAt_measure_Iic μ₁ x)
  have hIoc₁ : ∀ x y, x ≤ y → μ₁ (Ioc x y) = ENNReal.ofReal (F₁ y - F₁ x) :=
    fun x y hxy => measure_Ioc_eq_ofReal μ₁ hxy
  have hIoc₂ : ∀ x y, x ≤ y → μ₂ (Ioc x y) = ENNReal.ofReal (F₂ y - F₂ x) :=
    fun x y hxy => measure_Ioc_eq_ofReal μ₂ hxy
  have hF₁mono : Monotone F₁ := fun x y hxy =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 hxy))
  have hF₂mono : Monotone F₂ := fun x y hxy =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 hxy))
  -- the bound on good pairs
  have hgood : ∀ x ∈ D, ∀ y ∈ D, e₀ < x → x < y → y < e₁ → G x ≤ G y := by
    intro x hx y hy hx0 hxy hy1
    have h1 := h x hx y hy hx0 hxy hy1
    rw [← Measure.restrict_apply measurableSet_Ioc, ← Measure.restrict_apply measurableSet_Ioc,
      ← hμ₁, ← hμ₂, hIoc₁ x y hxy.le, hIoc₂ x y hxy.le] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by linarith [hF₂mono hxy.le])).1 h1
    simp only [hG]; linarith
  -- (M1) monotone on `(e₀, e₁)`
  have hM1 : ∀ x y, e₀ < x → x < y → y < e₁ → G x ≤ G y := by
    intro x y hx0 hxy hy1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨η, hη, hηy⟩ := Metric.continuousWithinAt_iff.1 (hrc y) (ε / 2) (by linarith)
    obtain ⟨η', hη', hηx⟩ := Metric.continuousWithinAt_iff.1 (hrc x) (ε / 2) (by linarith)
    obtain ⟨z, hzD, hyz, hz⟩ := hD.exists_between (lt_min (by linarith : y < y + η) hy1)
    obtain ⟨x', hx'D, hxx', hx'⟩ := hD.exists_between (lt_min (by linarith : x < x + η') hxy)
    have hz1 := hηy (show z ∈ Ici y from hyz.le)
      (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (y + η) e₁])
    have hx1 := hηx (show x' ∈ Ici x from hxx'.le)
      (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (x + η') y])
    rw [Real.dist_eq, abs_lt] at hz1 hx1
    have := hgood x' hx'D z hzD (by linarith) (by linarith [min_le_right (x + η') y])
      (by linarith [min_le_right (y + η) e₁])
    linarith
  -- (M0) the values outside `(e₀, e₁)`
  have hS0 : ∀ x ≤ e₀, μ₁ (Iic x) = 0 ∧ μ₂ (Iic x) = 0 := by
    intro x hx
    have he : Iic x ∩ S = ∅ := by
      ext z; simp only [mem_inter_iff, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro hz hzS; linarith [(hSsub hzS).1]
    rw [hμ₁, hμ₂, Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply
      measurableSet_Iic, he, measure_empty, measure_empty]
    exact ⟨rfl, rfl⟩
  have hG0 : ∀ x ≤ e₀, G x = 0 := by
    intro x hx; simp only [hG, hF₁, hF₂, (hS0 x hx).1, (hS0 x hx).2]; simp
  have hS1 : ∀ y, e₁ ≤ y → μ₁ (Iic y) = μ₁ (Iic e₁) ∧ μ₂ (Iic y) = μ₂ (Iic e₁) := by
    intro y hy
    have he : ∀ z, e₁ ≤ z → Iic z ∩ S = S := fun z hz =>
      inter_eq_right.2 fun w hw => (mem_Iic.2 ((hSsub hw).2.le.trans hz))
    rw [hμ₁, hμ₂, Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply
      measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply
      measurableSet_Iic, he y hy, he e₁ le_rfl]
    exact ⟨rfl, rfl⟩
  have hG1 : ∀ y, e₁ ≤ y → G y = G e₁ := by
    intro y hy; simp only [hG, hF₁, hF₂, (hS1 y hy).1, (hS1 y hy).2]
  -- (M2) nonnegativity on `(e₀, e₁)`, from right-continuity at `e₀`
  have hM2 : ∀ y, e₀ < y → y < e₁ → 0 ≤ G y := by
    intro y hy0 hy1
    have hT : Tendsto G (𝓝[>] e₀) (𝓝 (G e₀)) :=
      (hrc e₀).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rw [hG0 e₀ le_rfl] at hT
    refine le_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsGT hy0] with z hz
    exact hM1 z y hz.1 hz.2 hy1
  -- (M3) the value at `e₁` dominates, by continuity from below
  have hM3 : ∀ x, e₀ < x → x < e₁ → G x ≤ G e₁ := by
    intro x hx0 hx1
    set s : ℕ → Set ℝ := fun n => Iic (e₁ - 1 / ((n : ℝ) + 1)) with hs
    have hsm : Monotone s := by
      intro m n hmn
      refine Iic_subset_Iic.2 ?_
      have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hU : (⋃ n, s n) = Iio e₁ := by
      ext z; simp only [hs, mem_iUnion, mem_Iic, mem_Iio]
      constructor
      · rintro ⟨n, hn⟩; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
        exact ⟨n, by linarith⟩
    have hIio : ∀ m : Measure ℝ, m = μ₁ ∨ m = μ₂ → m (Iio e₁) = m (Iic e₁) := by
      intro m hm
      have he : Iic e₁ ∩ S = Iio e₁ ∩ S := by
        ext z; simp only [mem_inter_iff, mem_Iic, mem_Iio]
        exact ⟨fun h => ⟨(hSsub h.2).2, h.2⟩, fun h => ⟨h.1.le, h.2⟩⟩
      rcases hm with rfl | rfl
      · rw [hμ₁, Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply
          measurableSet_Iic, he]
      · rw [hμ₂, Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply
          measurableSet_Iic, he]
    have hT₁ := tendsto_measure_iUnion_atTop (μ := μ₁) hsm
    have hT₂ := tendsto_measure_iUnion_atTop (μ := μ₂) hsm
    rw [hU, hIio μ₁ (Or.inl rfl)] at hT₁
    rw [hU, hIio μ₂ (Or.inr rfl)] at hT₂
    have hT : Tendsto (fun n : ℕ => G (e₁ - 1 / ((n : ℝ) + 1))) atTop (𝓝 (G e₁)) :=
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hT₂).sub
        ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hT₁)
    refine ge_of_tendsto hT ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hx1)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact hM1 x _ hx0 (by linarith) (by linarith)
  have hmid : 0 ≤ G e₁ := by
    obtain ⟨z, hz0, hz1⟩ := exists_between he
    exact (hM2 z hz0 hz1).trans (hM3 z hz0 hz1)
  have hmono : Monotone G := by
    intro x y hxy
    rcases le_or_gt x e₀ with hx0 | hx0
    · rw [hG0 x hx0]
      rcases le_or_gt y e₀ with hy0 | hy0
      · rw [hG0 y hy0]
      rcases lt_or_ge y e₁ with hy1 | hy1
      · exact hM2 y hy0 hy1
      · rw [hG1 y hy1]; exact hmid
    rcases lt_or_ge x e₁ with hx1 | hx1
    · rcases lt_or_ge y e₁ with hy1 | hy1
      · rcases eq_or_lt_of_le hxy with rfl | hxy'
        · exact le_rfl
        exact hM1 x y hx0 hxy' hy1
      · rw [hG1 y hy1]; exact hM3 x hx0 hx1
    · rw [hG1 x hx1, hG1 y (hx1.trans hxy)]
  let Gs : StieltjesFunction ℝ := ⟨G, hmono, hrc⟩
  have hGs : ∀ x, Gs x = G x := fun _ => rfl
  have heq : μ₁ + Gs.measure = μ₂ := by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b hab => ?_)
    · rw [Measure.add_apply, StieltjesFunction.measure_Ioc]
      exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    · rw [Measure.add_apply, StieltjesFunction.measure_Ioc, hGs, hGs, hIoc₁ a b hab.le,
        hIoc₂ a b hab.le, ← ENNReal.ofReal_add (by linarith [hF₁mono hab.le])
        (by linarith [hmono hab.le])]
      congr 1
      simp only [hG]; ring
  calc μ₁ ≤ μ₁ + Gs.measure := Measure.le_add_right le_rfl
    _ = μ₂ := heq

end AngledSofa.Acute
