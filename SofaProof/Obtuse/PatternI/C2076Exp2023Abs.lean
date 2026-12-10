import Mathlib

/-!
# Theorem 20.2.3(b): the abstract limit step

The proof of Theorem 20.2.3(b) bounds the exposed length of a polygon cap near each mesh
node by an explicit mass `m i j`. Spreading the mass of node `j` uniformly over a cell of
length `δ_i`, the masses become a step function `cellF`. A dominated (reverse Fatou) limit
then bounds `liminf_i ∑_j m i j` by the integral of any pointwise upper limit `ρ` of the step
functions. This file proves that abstract step; it uses no geometry.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Set MeasureTheory Filter Topology
open scoped ENNReal

/-- The step function that spreads the mass `m i j` uniformly over the cell `c i j` of
length `δ i`. -/
def cellF (δ : ℕ → ℝ) (S : ℕ → Finset ℕ) (c : ℕ → ℕ → Set ℝ) (m : ℕ → ℕ → ℝ≥0∞) (i : ℕ)
    (z : ℝ) : ℝ≥0∞ :=
  ∑ j ∈ S i, (c i j).indicator (fun _ => m i j / ENNReal.ofReal (δ i)) z

variable {δ : ℕ → ℝ} {S : ℕ → Finset ℕ} {c : ℕ → ℕ → Set ℝ} {m : ℕ → ℕ → ℝ≥0∞}

/-- On pairwise disjoint cells, the step function is bounded by any bound of the masses of
the cells that contain the point. -/
theorem cellF_le {i : ℕ} (hdisj : (S i : Set ℕ).PairwiseDisjoint (c i)) {z : ℝ} {B : ℝ≥0∞}
    (h : ∀ j ∈ S i, z ∈ c i j → m i j / ENNReal.ofReal (δ i) ≤ B) :
    cellF δ S c m i z ≤ B := by
  unfold cellF
  by_cases hz : ∃ j ∈ S i, z ∈ c i j
  · obtain ⟨j, hj, hzj⟩ := hz
    rw [Finset.sum_eq_single_of_mem j hj]
    · rw [indicator_of_mem hzj]
      exact h j hj hzj
    · intro j' hj' hne
      apply indicator_of_notMem
      intro hz'
      exact Set.disjoint_left.1 (hdisj hj' hj hne) hz' hzj
  · push Not at hz
    rw [Finset.sum_eq_zero]
    · exact zero_le
    · intro j hj
      exact indicator_of_notMem (hz j hj) _

theorem measurable_cellF (hc : ∀ i j, MeasurableSet (c i j)) (i : ℕ) :
    Measurable (cellF δ S c m i) := by
  unfold cellF
  exact Finset.measurable_sum _ fun j _ => (measurable_const).indicator (hc i j)

theorem lintegral_cellF (hδ : ∀ i, 0 < δ i) (hc : ∀ i j, MeasurableSet (c i j))
    (hcv : ∀ i j, volume (c i j) = ENNReal.ofReal (δ i)) (i : ℕ) :
    ∫⁻ z, cellF δ S c m i z = ∑ j ∈ S i, m i j := by
  unfold cellF
  rw [lintegral_finsetSum _ fun j _ => (measurable_const).indicator (hc i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_indicator_const (hc i j), hcv]
  have h0 : ENNReal.ofReal (δ i) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hδ i
  exact ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top

/-- `∫⁻` of `ofReal ρ` over `(x, y)` is `ofReal` of the interval integral. -/
theorem lintegral_Ioo_ofReal {ρ : ℝ → ℝ} {M x y : ℝ} (hρm : Measurable ρ) (hρ0 : ∀ z, 0 ≤ ρ z)
    (hρM : ∀ z, ρ z ≤ M) (hxy : x ≤ y) :
    ∫⁻ z in Ioo x y, ENNReal.ofReal (ρ z) = ENNReal.ofReal (∫ z in x..y, ρ z) := by
  rw [intervalIntegral.integral_of_le hxy, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn ρ (Ioc x y) volume := by
    refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne
      hρm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hρ0 z)]
    exact hρM z
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => hρ0 z)]

/-- **The abstract limit step.** If the masses `m i j` are eventually bounded by `M δ_i` and
supported in a fixed bounded window, and the step functions have pointwise upper limit at
most `ρ` on `(x, y)` and `0` elsewhere (almost everywhere), then
`liminf_i ∑_{j ∈ S_i} m i j ≤ ∫_x^y ρ`. -/
theorem liminf_sum_le (hδ : ∀ i, 0 < δ i) (hc : ∀ i j, MeasurableSet (c i j))
    (hcv : ∀ i j, volume (c i j) = ENNReal.ofReal (δ i))
    (hdisj : ∀ i, (S i : Set ℕ).PairwiseDisjoint (c i))
    {M x y x' y' : ℝ} {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ z, 0 ≤ ρ z)
    (hρM : ∀ z, ρ z ≤ M) (hxy : x ≤ y)
    (hm : ∀ᶠ i in atTop, ∀ j ∈ S i, m i j ≤ ENNReal.ofReal (M * δ i) ∧ c i j ⊆ Ioo x' y')
    (hpt : ∀ᵐ z, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      cellF δ S c m i z ≤ (Ioo x y).indicator (fun z => ENNReal.ofReal (ρ z)) z +
        ENNReal.ofReal η) :
    liminf (fun i => ∑ j ∈ S i, m i j) atTop ≤ ENNReal.ofReal (∫ z in x..y, ρ z) := by
  set g : ℝ → ℝ≥0∞ := (Ioo x' y').indicator (fun _ => ENNReal.ofReal M) with hg
  set ψ : ℕ → ℝ → ℝ≥0∞ := fun i z => min (cellF δ S c m i z) (g z) with hψ
  have hψm : ∀ i, Measurable (ψ i) := fun i =>
    (measurable_cellF hc i).min ((measurable_const).indicator measurableSet_Ioo)
  -- Eventually the truncation does nothing.
  have hev : ∀ᶠ i in atTop, cellF δ S c m i = ψ i := by
    filter_upwards [hm] with i hi
    funext z
    refine (min_eq_left ?_).symm
    refine cellF_le (hdisj i) fun j hj hz => ?_
    obtain ⟨hmj, hcj⟩ := hi j hj
    rw [hg, indicator_of_mem (hcj hz)]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul (le_trans (hρ0 0) (hρM 0))]
    exact hmj
  have hfin : ∫⁻ z, g z ≠ ∞ := by
    rw [hg, lintegral_indicator_const measurableSet_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioo_lt_top.ne
  have hfatou := limsup_lintegral_le g hψm (fun i => Eventually.of_forall fun z =>
    min_le_right _ _) hfin
  -- The pointwise upper limit.
  have hnull : ∀ᵐ z : ℝ, z ≠ x ∧ z ≠ y := by
    have h1 : ∀ᵐ z : ℝ, z ≠ x := by
      rw [ae_iff]; simp
    have h2 : ∀ᵐ z : ℝ, z ≠ y := by
      rw [ae_iff]; simp
    filter_upwards [h1, h2] with z hz1 hz2 using ⟨hz1, hz2⟩
  have hls : ∀ᵐ z, limsup (fun i => ψ i z) atTop ≤
      (Ioo x y).indicator (fun z => ENNReal.ofReal (ρ z)) z := by
    filter_upwards [hpt] with z hz
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hz η (by exact_mod_cast hη)] with i hi
    refine (min_le_left _ _).trans ?_
    simpa using hi
  calc liminf (fun i => ∑ j ∈ S i, m i j) atTop
      = liminf (fun i => ∫⁻ z, ψ i z) atTop := by
        refine liminf_congr ?_
        filter_upwards [hev] with i hi
        rw [← lintegral_cellF (m := m) hδ hc hcv i, hi]
    _ ≤ limsup (fun i => ∫⁻ z, ψ i z) atTop := liminf_le_limsup
    _ ≤ ∫⁻ z, limsup (fun i => ψ i z) atTop := hfatou
    _ ≤ ∫⁻ z, (Ioo x y).indicator (fun z => ENNReal.ofReal (ρ z)) z := lintegral_mono_ae hls
    _ = ∫⁻ z in Ioo x y, ENNReal.ofReal (ρ z) := lintegral_indicator measurableSet_Ioo _
    _ = ENNReal.ofReal (∫ z in x..y, ρ z) := lintegral_Ioo_ofReal hρm hρ0 hρM hxy

end AngledSofa.Obtuse.PatternI.C2076.E2023
