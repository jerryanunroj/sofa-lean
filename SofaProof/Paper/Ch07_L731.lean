import SofaProof.Acute.MeasureUpgrade
import SofaProof.Acute.Setup
import Sofa.SigmaLimit
import Sofa.PolyCap

/-!
# Lemma 7.3.1 (From sides to curvature), as printed

**Lemma 7.3.1.** Let `U = [0, ω)`. Suppose polygons `K_i → K` have uniform meshes of step
`δ_i = ω/n_i → 0` on `[0, ω]`. Assume that on `α([0, ω))` their surface area measures are
supported at the interior mesh nodes, and a fixed open arc immediately preceding `α(0)` carries
no mass. Write `m_i(t)` for the mass at `α(t)`. Assume on each compact subset of `U`, for all
sufficiently large `i`, `m_i(t) ≤ δ_i b_i(t) + e_i(t)` at the nodes, with `b_i` uniformly bounded
there, `e_i ≥ 0` and `Σ_t e_i(t) → 0` there. If for almost every `x ∈ U` the node
`t_i = δ_i⌊x/δ_i⌋` satisfies `lim sup_i b_i(t_i) ≤ b(x)` for a bounded measurable `b`, then
`σ^α_K|_U ≤ b(x) dx`. The conclusion also holds for a measure `ν` in place of `σ^α_K|_U` and
partial side lengths `m_i` if for each nonnegative continuous `p` compactly supported in `U`,
`∫ p dν ≤ lim inf_i Σ_t p(t) m_i(t)` (7.1).

## Lean statements

* `L731.lem731` — the main statement, in the arm coordinate `α = al θ`, `α(t) = t + π/2 − θ`.
  `L731.lem731_shift` is the same for an arbitrary shift `α(t) = t + c`.
* `L731.lem731_variant` — the variant for a measure `ν` under (7.1).

`σ^α_K` is `L731.sigmaShift K c`, the image of `σ_K` under `φ ↦ φ − c`, so that
`σ^α_K(A) = σ_K(α(A))` (`sigmaShift_apply`). The conclusion `σ^α_K|_U ≤ b(x) dx` is the measure
inequality `(sigmaShift K c).restrict U ≤ (volume.restrict U).withDensity (ofReal ∘ b)`; we also
prove `b ≥ 0` a.e. on `U`, so this is exactly `b(x) dx`, and the signed bound
`σ^α_K(A) ≤ ∫_A b` for every measurable `A ⊆ U`.

## Formalization choices (no hypothesis is strengthened)

* The polygons `K_i` may be arbitrary compact nonempty sets; `K_i → K` is convergence in the
  Hausdorff distance, and `K` is compact and nonempty.
* "Supported at the interior mesh nodes on `α([0, ω))`" is
  `σ_{K_i}(α([0, ω)) \ α(nodes_i)) = 0`, with `nodes_i = uniformAngles ω (n_i)` the interior
  nodes; the empty arc is `(α(0) − η, α(0))` for one `η > 0` and all `i`;
  `m_i(t) = σ_{K_i}({α(t)})`.
* The side bounds are `L731.SideBounds`, quantified over every compact `C ⊆ U` as printed.
* `lim sup_i b_i(t_i) ≤ b(x)` is written in the equivalent form
  `∀ ε > 0, eventually b_i(t_i) ≤ b(x) + ε` (`L731.LimsupBound`).
* In (7.1) the test functions are `L731.IsTest ω p`: `p` continuous and nonnegative on `U` and
  zero on `(T, ω)` for some `T < ω`; these are exactly the restrictions to `U` of the continuous
  nonnegative functions with compact support in `U` (values off `U` play no role). `∫ p dν` is
  `∫⁻_U ofReal p dν`, and the lim inf is taken in `EReal`, literally as printed.

The proof follows the printed one in substance, with two technical changes. The bound for
`σ_K` is proved on intervals `(x, y]` with endpoints at continuity points of `σ_K`
(`Sofa.tendsto_sigmaK_Ioc`) instead of through test functions, and then upgraded to all
measurable sets (`L731.upgrade`, via `AngledSofa.Acute.restrict_le_of_Ioc_le`). The "upper
bound in Fatou's lemma" is replaced by dominated convergence for the positive parts of the cell
step functions (`L731.cell_limsup`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute
open scoped ENNReal

namespace L731

/-! ## Mesh cells -/

/-- The step function that spreads the value `F(jδ)` over the cell `[jδ, (j+1)δ)` of each interior
node `jδ`, `0 < j < n`, `δ = ω/n`. -/
def cellFn (ω : ℝ) (n : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ioo 0 n, (Ico ((j : ℝ) * ω / n) ((j : ℝ) * ω / n + ω / n)).indicator
    (fun _ => F ((j : ℝ) * ω / n)) x

theorem measurable_cellFn (ω : ℝ) (n : ℕ) (F : ℝ → ℝ) : Measurable (cellFn ω n F) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

theorem integrable_cellFn (ω : ℝ) (n : ℕ) (F : ℝ → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (cellFn ω n F) μ := by
  unfold cellFn
  exact integrable_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_Ico

/-- The cells are inside `[0, ω)`. -/
theorem cell_subset {ω : ℝ} (hω : 0 < ω) {n j : ℕ} (hj : j ∈ Finset.Ioo 0 n) :
    Ico ((j : ℝ) * ω / n) ((j : ℝ) * ω / n + ω / n) ⊆ Ico 0 ω := by
  obtain ⟨hj0, hjn⟩ := Finset.mem_Ioo.1 hj
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  intro x hx
  refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
  rw [← add_div, div_le_iff₀ hn]
  nlinarith

/-- `∫_{[0, ω)} cellFn = δ Σ_{t ∈ Θ_n} F(t)`. -/
theorem integral_cellFn {ω : ℝ} (hω : 0 < ω) {n : ℕ} (hn : 0 < n) (F : ℝ → ℝ) :
    ∫ x in Ico 0 ω, cellFn ω n F x = ω / n * ∑ t ∈ uniformAngles ω n, F t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold cellFn
  rw [integral_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_Ico]
  have hcell : ∀ j ∈ Finset.Ioo 0 n, ∫ x in Ico 0 ω,
      (Ico ((j : ℝ) * ω / n) ((j : ℝ) * ω / n + ω / n)).indicator
        (fun _ => F ((j : ℝ) * ω / n)) x = ω / n * F ((j : ℝ) * ω / n) := by
    intro j hj
    rw [integral_indicator_const _ measurableSet_Ico, Measure.real,
      Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 (cell_subset hω hj),
      Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [Finset.sum_congr rfl hcell, ← Finset.mul_sum, uniformAngles, Finset.sum_image]
  intro i _ j _ h
  have : (i : ℝ) = j := by
    have h' : (i : ℝ) * ω / n = j * ω / n := h
    rw [div_left_inj' hn'.ne'] at h'
    exact mul_right_cancel₀ hω.ne' h'
  exact_mod_cast this

/-- On `[0, ω)`, `cellFn` is `F` at the node `δ⌊x/δ⌋` of the cell containing `x`, or zero on the
first cell `[0, δ)`. -/
theorem cellFn_eq {ω : ℝ} (hω : 0 < ω) {n : ℕ} (hn : 0 < n) (F : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ico 0 ω) :
    cellFn ω n F x = if ⌊x / (ω / n)⌋₊ ∈ Finset.Ioo 0 n then
      F ((⌊x / (ω / n)⌋₊ : ℝ) * ω / n) else 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < ω / n := div_pos hω hn'
  have hr : 0 ≤ x / (ω / n) := div_nonneg hx.1 hδ.le
  have hmem : ∀ j : ℕ, x ∈ Ico ((j : ℝ) * ω / n) ((j : ℝ) * ω / n + ω / n) ↔
      ⌊x / (ω / n)⌋₊ = j := by
    intro j
    rw [Nat.floor_eq_iff hr, mem_Ico, le_div_iff₀ hδ, div_lt_iff₀ hδ]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> (try rw [mul_div_assoc] at *) <;>
      nlinarith
  unfold cellFn
  simp_rw [indicator_apply, hmem]
  rw [Finset.sum_ite_eq]

/-- `δ⌊x/δ⌋`, written with the natural floor for `x ≥ 0`. -/
theorem node_eq {ω : ℝ} {n : ℕ} {x : ℝ} (hδ : 0 < ω / n) (hx : 0 ≤ x) :
    (⌊x / (ω / n)⌋₊ : ℝ) * ω / n = ω / n * ⌊x / (ω / n)⌋ := by
  have h : ((⌊x / (ω / n)⌋₊ : ℤ) : ℝ) = ((⌊x / (ω / n)⌋ : ℤ) : ℝ) := by
    rw [Int.natCast_floor_eq_floor (div_nonneg hx hδ.le)]
  push_cast at h
  rw [h]; ring

/-- **The cell estimate** (proof of Lemma 7.3.1). Let `0 ≤ w ≤ W` be a weight, and let the
values `b_i` be bounded by `B` at the nodes where `w ≠ 0`. If for almost every `x ∈ [0, ω)` the
node `t_i = δ_i⌊x/δ_i⌋` satisfies `lim sup_i b_i(t_i) ≤ b(x)` and `w(t_i) → w(x)`, then
`lim sup_i δ_i Σ_t w(t) b_i(t) ≤ ∫_{[0, ω)} w b`. The proof is the upper bound in Fatou's lemma,
in the form of dominated convergence for `(g_i − w b)⁺`, where `g_i` spreads `w(t) b_i(t)` over
the cell of `t`. -/
theorem cell_limsup {ω : ℝ} (hω : 0 < ω) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {b : ℕ → ℝ → ℝ} {bl w : ℝ → ℝ} {W M B : ℝ} {N : ℕ}
    (hbl : Measurable bl) (hM : ∀ x, |bl x| ≤ M)
    (hw0 : ∀ x, 0 ≤ w x) (hwW : ∀ x, w x ≤ W)
    (hwm : AEStronglyMeasurable w (volume.restrict (Ico 0 ω)))
    (hB : ∀ i ≥ N, ∀ t ∈ uniformAngles ω (n i), w t ≠ 0 → |b i t| ≤ B)
    (hlim : ∀ᵐ x ∂volume, x ∈ Ico 0 ω → ∀ ε > 0, ∀ᶠ i in atTop,
      b i (ω / n i * ⌊x / (ω / n i)⌋) ≤ bl x + ε)
    (hwlim : ∀ᵐ x ∂volume, x ∈ Ico 0 ω →
      Tendsto (fun i => w (ω / n i * ⌊x / (ω / n i)⌋)) atTop (𝓝 (w x))) :
    ∀ ε > 0, ∀ᶠ i in atTop,
      ω / n i * ∑ t ∈ uniformAngles ω (n i), w t * b i t ≤ (∫ x in Ico 0 ω, w x * bl x) + ε := by
  intro ε hε
  set μ := volume.restrict (Ico (0 : ℝ) ω) with hμ
  have : IsFiniteMeasure μ :=
    ⟨by rw [hμ, Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hW0 : 0 ≤ W := (hw0 0).trans (hwW 0)
  set G : ℕ → ℝ → ℝ := fun i => cellFn ω (n i) (fun t => w t * b i t) with hG
  set H : ℕ → ℝ → ℝ := fun i x => max (G i x - w x * bl x) 0 with hH
  have hnpos : ∀ᶠ i in atTop, 0 < n i := hn.eventually_gt_atTop 0
  have hnat : Tendsto (fun i => (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hδ : Tendsto (fun i => ω / (n i : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have hwbl_m : AEStronglyMeasurable (fun x => w x * bl x) μ :=
    hwm.mul hbl.aestronglyMeasurable
  have hwbl_bd : ∀ x, ‖w x * bl x‖ ≤ W * M := fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x)]
    exact mul_le_mul (hwW x) (hM x) (abs_nonneg _) hW0
  have hwbl_int : Integrable (fun x => w x * bl x) μ :=
    Integrable.of_bound hwbl_m (W * M) (Eventually.of_forall hwbl_bd)
  -- the bound on the cell function
  have hGbd : ∀ i ≥ N, 0 < n i → ∀ x ∈ Ico 0 ω, |G i x| ≤ W * |B| := by
    intro i hi hni x hx
    simp only [hG]
    rw [cellFn_eq hω hni _ hx]
    split_ifs with hj
    · set t := (⌊x / (ω / n i)⌋₊ : ℝ) * ω / n i
      have ht : t ∈ uniformAngles ω (n i) := Finset.mem_image.2 ⟨_, hj, rfl⟩
      rw [abs_mul, abs_of_nonneg (hw0 t)]
      by_cases hwt : w t = 0
      · rw [hwt, zero_mul]; positivity
      · exact mul_le_mul (hwW t) ((hB i hi t ht hwt).trans (le_abs_self B)) (abs_nonneg _) hW0
    · rw [abs_zero]; positivity
  have hHbd : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, ‖H i x‖ ≤ W * |B| + W * M := by
    filter_upwards [hnpos, eventually_ge_atTop N] with i hni hi
    rw [hμ, ae_restrict_iff' measurableSet_Ico]
    refine Eventually.of_forall fun x hx => ?_
    have h1 := hGbd i hi hni x hx
    have h2 := hwbl_bd x
    rw [Real.norm_eq_abs] at h2 ⊢
    simp only [hH]
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    linarith [le_abs_self (G i x), neg_abs_le (w x * bl x)]
  have hHm : ∀ᶠ i in atTop, AEStronglyMeasurable (H i) μ :=
    Eventually.of_forall fun i =>
      (((measurable_cellFn _ _ _).aestronglyMeasurable.sub hwbl_m).sup
        aestronglyMeasurable_const)
  -- pointwise convergence of the positive parts
  have hHlim : ∀ᵐ x ∂μ, Tendsto (fun i => H i x) atTop (𝓝 0) := by
    have hne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      exact ae_iff.2 (by simp)
    rw [hμ, ae_restrict_iff' measurableSet_Ico]
    filter_upwards [hlim, hwlim, hne0] with x hl hwl hx0 hx
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (le_max_right _ _),
      fun η hη => ?_⟩
    have hε' : 0 < η / (2 * (W + 1)) := by positivity
    have hη' : 0 < η / (2 * (M + 1)) := by positivity
    filter_upwards [hl hx _ hε', (Metric.tendsto_nhds.1 (hwl hx)) _ hη', hnpos,
      hδ.eventually (gt_mem_nhds hxpos)] with i hbi hwi hni hδi
    have hn' : (0 : ℝ) < n i := by exact_mod_cast hni
    have hδpos : 0 < ω / n i := div_pos hω hn'
    have hj : ⌊x / (ω / n i)⌋₊ ∈ Finset.Ioo 0 (n i) := by
      rw [Finset.mem_Ioo, Nat.floor_pos, Nat.floor_lt (div_nonneg hx.1 hδpos.le),
        one_le_div hδpos, div_lt_iff₀ hδpos]
      refine ⟨hδi.le, ?_⟩
      have : (n i : ℝ) * (ω / n i) = ω := by field_simp
      linarith [hx.2]
    have hGx : G i x = w (ω / n i * ⌊x / (ω / n i)⌋) * b i (ω / n i * ⌊x / (ω / n i)⌋) := by
      simp only [hG]
      rw [cellFn_eq hω hni _ hx, if_pos hj, node_eq hδpos hx.1]
    simp only [hH]
    refine max_lt ?_ hη
    rw [hGx]
    set t := ω / n i * (⌊x / (ω / n i)⌋ : ℝ)
    rw [Real.dist_eq] at hwi
    have e1 : w t * (b i t - bl x) ≤ W * (η / (2 * (W + 1))) := by
      have : b i t - bl x ≤ η / (2 * (W + 1)) := by linarith
      calc w t * (b i t - bl x) ≤ w t * (η / (2 * (W + 1))) :=
            mul_le_mul_of_nonneg_left this (hw0 t)
        _ ≤ W * (η / (2 * (W + 1))) := mul_le_mul_of_nonneg_right (hwW t) hε'.le
    have e2 : (w t - w x) * bl x ≤ η / (2 * (M + 1)) * M := by
      calc (w t - w x) * bl x ≤ |w t - w x| * |bl x| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ η / (2 * (M + 1)) * M := mul_le_mul hwi.le (hM x) (abs_nonneg _) hη'.le
    have e3 : W * (η / (2 * (W + 1))) < η / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have e4 : η / (2 * (M + 1)) * M < η / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have : w t * b i t - w x * bl x = w t * (b i t - bl x) + (w t - w x) * bl x := by ring
    linarith
  have hDCT : Tendsto (fun i => ∫ x, H i x ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => W * |B| + W * M) hHm hHbd
      (integrable_const _) hHlim
  rw [integral_zero] at hDCT
  filter_upwards [hDCT.eventually (gt_mem_nhds hε), hnpos, hHbd, hHm] with i hi hni hbdi hmi
  have hHint : Integrable (H i) μ := Integrable.of_bound hmi _ hbdi
  have hle : ∫ x, G i x ∂μ ≤ ∫ x, (w x * bl x + H i x) ∂μ :=
    integral_mono (integrable_cellFn _ _ _ _) (hwbl_int.add hHint) fun x => by
      simp only [hH]; linarith [le_max_left (G i x - w x * bl x) 0]
  rw [integral_add hwbl_int hHint] at hle
  have := integral_cellFn hω hni (fun t => w t * b i t)
  simp only [hG] at hle
  rw [hμ] at hle hi
  linarith

/-! ## From intervals to measures -/

/-- The density measure of a bounded density is finite on sets of finite measure. -/
theorem withDensity_ne_top' {G : ℝ → ℝ} {M : ℝ} (hGM : ∀ t, G t ≤ M) {S : Set ℝ}
    (hS : MeasurableSet S) (hSv : volume S ≠ ∞) :
    (volume.withDensity fun φ => ENNReal.ofReal (G φ)) S ≠ ∞ := by
  rw [withDensity_apply _ hS]
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in S, ENNReal.ofReal M) ?_
    (setLIntegral_mono measurable_const fun φ _ => ENNReal.ofReal_le_ofReal (hGM φ))
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSv

/-- `ofReal (∫ f) ≤ ∫⁻ ofReal f` for an integrable real function. -/
theorem ofReal_integral_le {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
  exact ENNReal.ofReal_toReal_le

/-- **From intervals to measures, with signs** (last step of the proof of Lemma 7.3.1). Let
`b` be bounded and measurable and `U = [0, ω)`. If `ν((x, y] ∩ U)` is finite and at most
`∫_{(x, y] ∩ U} b` for all `x < y < ω` in a dense set, then `b ≥ 0` almost everywhere on `U`,
`ν|_U ≤ b dx`, and `ν(A) ≤ ∫_A b` for every measurable `A ⊆ U`. -/
theorem upgrade {ω : ℝ} (hω : 0 < ω) {ν : Measure ℝ} {bl : ℝ → ℝ} {M : ℝ} (hbl : Measurable bl)
    (hM : ∀ x, |bl x| ≤ M) {D : Set ℝ} (hD : Dense D)
    (h : ∀ x ∈ D, ∀ y ∈ D, x < y → y < ω → ν (Ioc x y ∩ Ico 0 ω) ≠ ∞ ∧
      (ν (Ioc x y ∩ Ico 0 ω)).toReal ≤ ∫ z in Ioc x y ∩ Ico 0 ω, bl z) :
    ν.restrict (Ico 0 ω) ≤
        (volume.restrict (Ico 0 ω)).withDensity (fun x => ENNReal.ofReal (bl x)) ∧
      (∀ᵐ x ∂volume, x ∈ Ico 0 ω → 0 ≤ bl x) ∧
      ∀ A ⊆ Ico 0 ω, MeasurableSet A → ν A ≠ ∞ ∧ (ν A).toReal ≤ ∫ z in A, bl z := by
  set U := Ico (0 : ℝ) ω with hU
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hUv : volume U < ∞ := by rw [hU, Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hint : ∀ S ⊆ U, IntegrableOn bl S := fun S hS =>
    (Measure.integrableOn_of_bounded (M := M) (measure_mono hS |>.trans_lt hUv).ne
      hbl.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hM x))
  have hJU : ∀ x y : ℝ, Ioc x y ∩ U ⊆ U := fun _ _ => inter_subset_right
  -- `ν(U) < ∞`
  obtain ⟨x₀, hx₀D, hx₀⟩ := hD.exists_between (show (-1 : ℝ) < 0 by norm_num)
  have hJbd : ∀ y ∈ D, x₀ < y → y < ω → ν (Ioc x₀ y ∩ U) ≤ ENNReal.ofReal (M * ω) := by
    intro y hy hxy hyω
    obtain ⟨hfin, hle⟩ := h x₀ hx₀D y hy hxy hyω
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := bl)
      ((measure_mono (hJU x₀ y)).trans_lt hUv) (C := M) (fun x _ => by
        rw [Real.norm_eq_abs]; exact hM x)
    refine (le_abs_self _).trans (this.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hM0
    have h1 : volume.real (Ioc x₀ y ∩ U) ≤ volume.real U :=
      measureReal_mono (hJU x₀ y) hUv.ne
    rw [hU, Real.volume_real_Ico_of_le hω.le, sub_zero] at h1
    exact h1
  have hνU : ν U ≠ ∞ := by
    set S : ℕ → Set ℝ := fun k => Ico 0 (ω - ω / (k + 2)) with hS
    have hmono : Monotone S := by
      intro k l hkl
      refine Ico_subset_Ico le_rfl ?_
      have : (k : ℝ) + 2 ≤ l + 2 := by exact_mod_cast Nat.add_le_add_right hkl 2
      have : ω / (l + 2) ≤ ω / (k + 2) :=
        div_le_div_of_nonneg_left hω.le (by positivity) this
      linarith
    have hUeq : U = ⋃ k, S k := by
      ext x
      simp only [hU, hS, mem_Ico, mem_iUnion]
      constructor
      · rintro ⟨h0, h1⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (ω / (ω - x))
        refine ⟨k, h0, ?_⟩
        have hpos : 0 < ω - x := by linarith
        have : ω / ((k : ℝ) + 2) < ω - x := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hpos] at hk
          nlinarith
        linarith
      · rintro ⟨k, h0, h1⟩
        exact ⟨h0, h1.trans_le (by have : 0 ≤ ω / ((k : ℝ) + 2) := by positivity
                                   linarith)⟩
    rw [hUeq, hmono.measure_iUnion]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M * ω)) (iSup_le fun k => ?_)
    have hlt : ω - ω / (k + 2) < ω := by
      have : 0 < ω / ((k : ℝ) + 2) := by positivity
      linarith
    obtain ⟨y, hyD, hy⟩ := hD.exists_between (max_lt hlt hω)
    have hy1 : ω - ω / (k + 2) < y := (le_max_left _ _).trans_lt hy.1
    have hy0 : x₀ < y := hx₀.2.trans ((le_max_right _ _).trans_lt hy.1)
    have hsub : S k ⊆ Ioc x₀ y ∩ U := by
      intro z hz
      simp only [hS, mem_Ico] at hz
      exact ⟨⟨hx₀.2.trans_le hz.1, hz.2.le.trans hy1.le⟩, ⟨hz.1, hz.2.trans hlt⟩⟩
    exact (measure_mono hsub).trans (hJbd y hyD hy0 hy.2)
  -- interval masses of the two density measures
  set μp := volume.withDensity fun x => ENNReal.ofReal (bl x) with hμp
  set μn := volume.withDensity fun x => ENNReal.ofReal (-bl x) with hμn
  have hμpU : μp U ≠ ∞ := withDensity_ne_top' (M := M)
    (fun t => (le_abs_self _).trans (hM t)) measurableSet_Ico hUv.ne
  have hμnU : μn U ≠ ∞ := withDensity_ne_top' (G := fun x => -bl x) (M := M)
    (fun t => (neg_le_abs _).trans (hM t)) measurableSet_Ico hUv.ne
  have hJm : ∀ x y : ℝ, MeasurableSet (Ioc x y ∩ U) := fun _ _ =>
    measurableSet_Ioc.inter measurableSet_Ico
  have hpos : ∀ x y : ℝ, μp (Ioc x y ∩ U) = ∫⁻ z in Ioc x y ∩ U, ENNReal.ofReal (bl z) :=
    fun x y => withDensity_apply _ (hJm x y)
  have hneg : ∀ x y : ℝ, μn (Ioc x y ∩ U) = ∫⁻ z in Ioc x y ∩ U, ENNReal.ofReal (-bl z) :=
    fun x y => withDensity_apply _ (hJm x y)
  -- (i)
  have hi : ν.restrict U ≤ μp.restrict U := by
    refine restrict_le_of_Ioc_le (e₀ := -1) (e₁ := ω) (by linarith)
      (fun z hz => ⟨by linarith [hz.1], hz.2⟩) hνU hμpU hD ?_
    intro x hx y hy _ hxy hyω
    obtain ⟨hfin, hle⟩ := h x hx y hy hxy hyω
    rw [← ENNReal.ofReal_toReal hfin, hpos]
    exact (ENNReal.ofReal_le_ofReal hle).trans (ofReal_integral_le (hint _ (hJU x y)))
  -- (ii)
  have hnp : μn.restrict U ≤ μp.restrict U := by
    refine restrict_le_of_Ioc_le (e₀ := -1) (e₁ := ω) (by linarith)
      (fun z hz => ⟨by linarith [hz.1], hz.2⟩) hμnU hμpU hD ?_
    intro x hx y hy _ hxy hyω
    obtain ⟨-, hle⟩ := h x hx y hy hxy hyω
    have h0 : 0 ≤ ∫ z in Ioc x y ∩ U, bl z := ENNReal.toReal_nonneg.trans hle
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint _ (hJU x y))] at h0
    rw [hpos, hneg]
    have hf1 : ∫⁻ z in Ioc x y ∩ U, ENNReal.ofReal (bl z) ≠ ∞ := by
      rw [← hpos]; exact ne_top_of_le_ne_top hμpU (measure_mono (hJU x y))
    have hf2 : ∫⁻ z in Ioc x y ∩ U, ENNReal.ofReal (-bl z) ≠ ∞ := by
      rw [← hneg]; exact ne_top_of_le_ne_top hμnU (measure_mono (hJU x y))
    exact (ENNReal.toReal_le_toReal hf2 hf1).1 (by linarith)
  have hii : ∀ᵐ x ∂volume, x ∈ U → 0 ≤ bl x := by
    set Nn := {x | bl x < 0} ∩ U with hNn
    have hNm : MeasurableSet Nn := (measurableSet_lt hbl measurable_const).inter measurableSet_Ico
    have hp0 : μp.restrict U Nn = 0 := by
      rw [Measure.restrict_apply hNm, hμp, withDensity_apply _ (hNm.inter measurableSet_Ico)]
      refine setLIntegral_eq_zero_iff' ?_ ?_ |>.2 ?_
      · exact hNm.inter measurableSet_Ico
      · exact (hbl.ennreal_ofReal).aemeasurable
      · exact Eventually.of_forall fun z hz => ENNReal.ofReal_eq_zero.2 hz.1.1.le
    have hn0 : μn.restrict U Nn = 0 := le_antisymm ((hnp Nn).trans hp0.le) bot_le
    rw [Measure.restrict_apply hNm, hμn, withDensity_apply _ (hNm.inter measurableSet_Ico)] at hn0
    have := (setLIntegral_eq_zero_iff' (hNm.inter measurableSet_Ico)
      (hbl.neg.ennreal_ofReal).aemeasurable).1 hn0
    rw [ae_iff] at this ⊢
    refine measure_mono_null (fun z hz => ?_) this
    simp only [mem_ofPred_eq] at hz ⊢
    push Not at hz ⊢
    refine ⟨⟨⟨hz.2, hz.1⟩, hz.1⟩, ?_⟩
    rw [Pi.neg_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith [hz.2]
  -- (iii)
  refine ⟨by
    rw [hμp, restrict_withDensity (show MeasurableSet U from measurableSet_Ico)] at hi; exact hi,
    hii, ?_⟩
  intro A hA hAm
  have hAle : ν A ≤ ENNReal.ofReal (∫ z in A, bl z) := by
    have h1 : ν A = ν.restrict U A := by rw [Measure.restrict_apply hAm, inter_eq_left.2 hA]
    have h2 : μp.restrict U A = ∫⁻ z in A, ENNReal.ofReal (bl z) := by
      rw [Measure.restrict_apply hAm, inter_eq_left.2 hA, hμp, withDensity_apply _ hAm]
    rw [h1, ofReal_integral_eq_lintegral_ofReal (hint A hA), ← h2]
    · exact hi A
    · rw [EventuallyLE, ae_restrict_iff' hAm]
      filter_upwards [hii] with z hz hzA using hz (hA hzA)
  have h0 : 0 ≤ ∫ z in A, bl z := by
    refine setIntegral_nonneg_of_ae_restrict ?_
    rw [EventuallyLE, ae_restrict_iff' hAm]
    filter_upwards [hii] with z hz hzA using hz (hA hzA)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAle, ENNReal.toReal_le_of_le_ofReal h0 hAle⟩

/-! ## The weighted side sums -/

/-- **The weighted side sums** (proof of Lemma 7.3.1). Under the hypotheses of Lemma 7.3.1 on a
compact set `C ⊆ [0, ω)` carrying the weight `w`, `lim sup_i Σ_t w(t) m_i(t) ≤ ∫_{[0, ω)} w b`.
The errors contribute at most `W Σ_{t ∈ C} e_i(t) → 0`. -/
theorem weighted_limsup {ω : ℝ} (hω : 0 < ω) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {m b e : ℕ → ℝ → ℝ} {bl w : ℝ → ℝ} {W M B : ℝ} {N : ℕ} {C : Set ℝ}
    (hbl : Measurable bl) (hM : ∀ x, |bl x| ≤ M)
    (hw0 : ∀ x, 0 ≤ w x) (hwW : ∀ x, w x ≤ W)
    (hwm : AEStronglyMeasurable w (volume.restrict (Ico 0 ω)))
    (hwC : ∀ t, w t ≠ 0 → t ∈ C)
    (hC : ∀ i ≥ N, ∀ t ∈ uniformAngles ω (n i), t ∈ C →
      m i t ≤ ω / n i * b i t + e i t ∧ |b i t| ≤ B ∧ 0 ≤ e i t)
    (he : Tendsto (fun i => ∑ t ∈ uniformAngles ω (n i), C.indicator (e i) t) atTop (𝓝 0))
    (hlim : ∀ᵐ x ∂volume, x ∈ Ico 0 ω → ∀ ε > 0, ∀ᶠ i in atTop,
      b i (ω / n i * ⌊x / (ω / n i)⌋) ≤ bl x + ε)
    (hwlim : ∀ᵐ x ∂volume, x ∈ Ico 0 ω →
      Tendsto (fun i => w (ω / n i * ⌊x / (ω / n i)⌋)) atTop (𝓝 (w x))) :
    ∀ ε > 0, ∀ᶠ i in atTop,
      ∑ t ∈ uniformAngles ω (n i), w t * m i t ≤ (∫ x in Ico 0 ω, w x * bl x) + ε := by
  intro ε hε
  have hW0 : 0 ≤ W := (hw0 0).trans (hwW 0)
  have hcell := cell_limsup hω hn hbl hM hw0 hwW hwm (B := B) (N := N)
    (fun i hi t ht hwt => (hC i hi t ht (hwC t hwt)).2.1) hlim hwlim (ε / 2) (by positivity)
  have hε' : 0 < ε / (2 * (W + 1)) := by positivity
  filter_upwards [hcell, eventually_ge_atTop N, he.eventually (gt_mem_nhds hε')] with i hci hi hei
  have hpt : ∀ t ∈ uniformAngles ω (n i), w t * m i t ≤
      ω / n i * (w t * b i t) + W * C.indicator (e i) t := by
    intro t ht
    by_cases hwt : w t = 0
    · rw [hwt, zero_mul, zero_mul, mul_zero, zero_add]
      refine mul_nonneg hW0 ?_
      by_cases htC : t ∈ C
      · rw [indicator_of_mem htC]; exact (hC i hi t ht htC).2.2
      · rw [indicator_of_notMem htC]
    · have htC := hwC t hwt
      obtain ⟨h1, -, h3⟩ := hC i hi t ht htC
      rw [indicator_of_mem htC]
      have := mul_le_mul_of_nonneg_left h1 (hw0 t)
      have := mul_le_mul_of_nonneg_right (hwW t) h3
      nlinarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hS0 : 0 ≤ ∑ t ∈ uniformAngles ω (n i), C.indicator (e i) t := by
    refine Finset.sum_nonneg fun t ht => ?_
    by_cases htC : t ∈ C
    · rw [indicator_of_mem htC]; exact (hC i hi t ht htC).2.2
    · rw [indicator_of_notMem htC]
  have hWe : W * ∑ t ∈ uniformAngles ω (n i), C.indicator (e i) t ≤ ε / 2 := by
    calc W * ∑ t ∈ uniformAngles ω (n i), C.indicator (e i) t
        ≤ (W + 1) * (ε / (2 * (W + 1))) :=
          mul_le_mul (by linarith) hei.le hS0 (by linarith)
      _ = ε / 2 := by field_simp
  linarith

/-! ## The nodes `t_i(x) = δ_i⌊x/δ_i⌋` -/

theorem node_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : δ * ⌊x / δ⌋ ≤ x := by
  have := Int.floor_le (x / δ)
  calc δ * ⌊x / δ⌋ ≤ δ * (x / δ) := mul_le_mul_of_nonneg_left this hδ.le
    _ = x := by field_simp

theorem lt_node {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : x - δ < δ * ⌊x / δ⌋ := by
  have := Int.lt_floor_add_one (x / δ)
  have h2 : δ * (x / δ) < δ * (⌊x / δ⌋ + 1) := mul_lt_mul_of_pos_left this hδ
  have : δ * (x / δ) = x := by field_simp
  linarith

theorem node_nonneg {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ δ * ⌊x / δ⌋ :=
  mul_nonneg hδ.le (by exact_mod_cast Int.floor_nonneg.2 (div_nonneg hx hδ.le))

theorem eventually_step_pos {ω : ℝ} (hω : 0 < ω) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∀ᶠ i in atTop, 0 < ω / (n i : ℝ) := by
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  exact div_pos hω (by exact_mod_cast hi)

theorem tendsto_step {ω : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => ω / (n i : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)

/-- `t_i(x) = δ_i⌊x/δ_i⌋ → x`. -/
theorem tendsto_node {ω : ℝ} (hω : 0 < ω) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ℝ) :
    Tendsto (fun i => ω / n i * (⌊x / (ω / n i)⌋ : ℝ)) atTop (𝓝 x) := by
  have h1 : Tendsto (fun i => x - ω / (n i : ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_step (ω := ω) hn).const_sub x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_step_pos hω hn] with i hi using (lt_node hi x).le
  · filter_upwards [eventually_step_pos hω hn] with i hi using node_le hi x

/-! ## Lemma 7.3.1, variant (7.1): test functions -/

/-- A test function for (7.1): continuous and nonnegative on `U = [0, ω)`, and zero near `ω`
(compactly supported in `U`; the value at `0` may be nonzero). -/
def IsTest (ω : ℝ) (p : ℝ → ℝ) : Prop :=
  ContinuousOn p (Ico 0 ω) ∧ (∀ x ∈ Ico 0 ω, 0 ≤ p x) ∧ ∃ T < ω, ∀ x ∈ Ioo T ω, p x = 0

/-- The hypotheses of Lemma 7.3.1 on the side bounds: on each compact `C ⊆ [0, ω)`, for all
sufficiently large `i`, `m_i(t) ≤ δ_i b_i(t) + e_i(t)` at the nodes `t ∈ C`, with `b_i` uniformly
bounded there, `e_i ≥ 0` and `Σ_{t ∈ C} e_i(t) → 0`. -/
def SideBounds (ω : ℝ) (n : ℕ → ℕ) (m b e : ℕ → ℝ → ℝ) : Prop :=
  ∀ C : Set ℝ, IsCompact C → C ⊆ Ico 0 ω → ∃ (B : ℝ) (N : ℕ),
    (∀ i ≥ N, ∀ t ∈ uniformAngles ω (n i), t ∈ C →
      m i t ≤ ω / n i * b i t + e i t ∧ |b i t| ≤ B ∧ 0 ≤ e i t) ∧
    Tendsto (fun i => ∑ t ∈ uniformAngles ω (n i), C.indicator (e i) t) atTop (𝓝 0)

/-- The limsup hypothesis of Lemma 7.3.1: for almost every `x ∈ [0, ω)` the node
`t_i = δ_i⌊x/δ_i⌋` satisfies `lim sup_i b_i(t_i) ≤ b(x)`. -/
def LimsupBound (ω : ℝ) (n : ℕ → ℕ) (b : ℕ → ℝ → ℝ) (bl : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume, x ∈ Ico 0 ω → ∀ ε > 0, ∀ᶠ i in atTop,
    b i (ω / n i * ⌊x / (ω / n i)⌋) ≤ bl x + ε

/-- The test inequality: `∫ p dν ≤ ∫_U p b` for every test function, from (7.1). -/
theorem test_ineq {ω : ℝ} (hω : 0 < ω) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {m b e : ℕ → ℝ → ℝ} {bl : ℝ → ℝ} {M : ℝ} (hbl : Measurable bl) (hM : ∀ x, |bl x| ≤ M)
    (hbe : SideBounds ω n m b e) (hlim : LimsupBound ω n b bl) {ν : Measure ℝ} {p : ℝ → ℝ}
    (hp : IsTest ω p)
    (h71 : ∀ ε > 0, ∀ᶠ i in atTop, (∫⁻ x in Ico 0 ω, ENNReal.ofReal (p x) ∂ν).toReal ≤
      ∑ t ∈ uniformAngles ω (n i), p t * m i t + ε) :
    (∫⁻ x in Ico 0 ω, ENNReal.ofReal (p x) ∂ν).toReal ≤ ∫ x in Ico 0 ω, p x * bl x := by
  obtain ⟨hpc, hp0, T, hT, hpT⟩ := hp
  set T' := max T 0 with hT'
  have hT'ω : T' < ω := max_lt hT hω
  set C := Icc 0 T' with hC
  have hCU : C ⊆ Ico 0 ω := fun x hx => ⟨hx.1, hx.2.trans_lt hT'ω⟩
  obtain ⟨B, N, hCb, he⟩ := hbe C isCompact_Icc hCU
  obtain ⟨W₀, hW₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hpc.mono hCU)
  set W := max W₀ 0
  set w := C.indicator p with hw
  have hpU : ∀ x ∈ Ico 0 ω, w x = p x := by
    intro x hx
    by_cases hxC : x ∈ C
    · rw [hw, indicator_of_mem hxC]
    · rw [hw, indicator_of_notMem hxC]
      have : T' < x := by
        simp only [hC, mem_Icc, not_and, not_le] at hxC; exact hxC hx.1
      exact (hpT x ⟨(le_max_left _ _).trans_lt this, hx.2⟩).symm
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    by_cases hxC : x ∈ C
    · rw [hw, indicator_of_mem hxC]; exact hp0 x (hCU hxC)
    · rw [hw, indicator_of_notMem hxC]
  have hwW : ∀ x, w x ≤ W := fun x => by
    by_cases hxC : x ∈ C
    · rw [hw, indicator_of_mem hxC]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hW₀ x hxC).trans (le_max_left _ _))
    · rw [hw, indicator_of_notMem hxC]; exact le_max_right _ _
  have hwm : AEStronglyMeasurable w (volume.restrict (Ico 0 ω)) := by
    refine (hpc.aestronglyMeasurable measurableSet_Ico).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ico]
    exact Eventually.of_forall fun x hx => (hpU x hx).symm
  have hwC : ∀ t, w t ≠ 0 → t ∈ C := fun t ht => by
    by_contra h; exact ht (by rw [hw, indicator_of_notMem h])
  have hwlim : ∀ᵐ x ∂volume, x ∈ Ico 0 ω →
      Tendsto (fun i => w (ω / n i * ⌊x / (ω / n i)⌋)) atTop (𝓝 (w x)) := by
    refine Eventually.of_forall fun x hx => ?_
    rw [hpU x hx]
    have hT := tendsto_node hω hn x
    have hmem : ∀ᶠ i in atTop, ω / n i * (⌊x / (ω / n i)⌋ : ℝ) ∈ Ico 0 ω := by
      filter_upwards [eventually_step_pos hω hn] with i hi
      exact ⟨node_nonneg hi hx.1, (node_le hi x).trans_lt hx.2⟩
    have hT' : Tendsto (fun i => ω / n i * (⌊x / (ω / n i)⌋ : ℝ)) atTop (𝓝[Ico 0 ω] x) :=
      tendsto_nhdsWithin_iff.2 ⟨hT, hmem⟩
    refine ((hpc x hx).tendsto.comp hT').congr' ?_
    filter_upwards [hmem] with i hi
    exact (hpU _ hi).symm
  have hlims := weighted_limsup hω hn hbl hM hw0 hwW hwm hwC hCb he hlim hwlim
  have hint : ∫ x in Ico 0 ω, w x * bl x = ∫ x in Ico 0 ω, p x * bl x :=
    setIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [hpU x hx]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨i, hi1, hi2⟩ := ((h71 (ε / 2) (by positivity)).and
    (hlims (ε / 2) (by positivity))).exists
  have hnodes : ∑ t ∈ uniformAngles ω (n i), p t * m i t =
      ∑ t ∈ uniformAngles ω (n i), w t * m i t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hj0, hjn⟩ := Finset.mem_Ioo.1 hj
    have hn' : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
    have : (j : ℝ) * ω / n i ∈ Ico 0 ω := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ hn']
      have : (j : ℝ) < n i := by exact_mod_cast hjn
      nlinarith
    rw [hpU _ this]
  rw [hnodes] at hi1
  rw [← hint]
  linarith

/-- The trapezoid test functions `p_k = min 1 (max 0 (1 − k · max(a − z, z − y)))`, equal to
one on `[a, y]` and to zero at distance `≥ 1/k` from it. -/
def trap (a y : ℝ) (k : ℕ) (z : ℝ) : ℝ := min 1 (max 0 (1 - k * max (a - z) (z - y)))

theorem continuous_trap (a y : ℝ) (k : ℕ) : Continuous (trap a y k) := by
  unfold trap; fun_prop

theorem trap_nonneg (a y : ℝ) (k : ℕ) (z : ℝ) : 0 ≤ trap a y k z :=
  le_min zero_le_one (le_max_left _ _)

theorem trap_le_one (a y : ℝ) (k : ℕ) (z : ℝ) : trap a y k z ≤ 1 := min_le_left _ _

theorem trap_eq_one {a y : ℝ} (k : ℕ) {z : ℝ} (hz : z ∈ Icc a y) : trap a y k z = 1 := by
  unfold trap
  have h1 : max (a - z) (z - y) ≤ 0 := max_le (by linarith [hz.1]) (by linarith [hz.2])
  have h2 : 1 ≤ 1 - (k : ℝ) * max (a - z) (z - y) := by
    have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  exact min_eq_left (h2.trans (le_max_right _ _))

theorem trap_eq_zero {a y : ℝ} {k : ℕ} {z : ℝ} (h : 1 ≤ (k : ℝ) * max (a - z) (z - y)) :
    trap a y k z = 0 := by
  unfold trap
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem tendsto_trap (a y z : ℝ) :
    Tendsto (fun k : ℕ => trap a y k z) atTop (𝓝 ((Icc a y).indicator 1 z)) := by
  by_cases hz : z ∈ Icc a y
  · rw [indicator_of_mem hz]
    exact tendsto_const_nhds.congr fun k => (trap_eq_one k hz).symm
  · rw [indicator_of_notMem hz]
    have hd : 0 < max (a - z) (z - y) := by
      simp only [mem_Icc, not_and_or, not_le] at hz
      rcases hz with h | h
      · exact lt_max_of_lt_left (by linarith)
      · exact lt_max_of_lt_right (by linarith)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / max (a - z) (z - y))
    filter_upwards [eventually_ge_atTop K] with k hk
    refine (trap_eq_zero ?_).symm
    have : (K : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_iff₀ hd] at hK
    nlinarith

/-- **Lemma 7.3.1, variant (7.1)**, the interval bounds. -/
theorem variant_interval {ω : ℝ} {ν : Measure ℝ} {bl : ℝ → ℝ} {M : ℝ}
    (hbl : Measurable bl) (hM : ∀ x, |bl x| ≤ M)
    (htest : ∀ p, IsTest ω p → ∫⁻ x in Ico 0 ω, ENNReal.ofReal (p x) ∂ν ≠ ∞ ∧
      (∫⁻ x in Ico 0 ω, ENNReal.ofReal (p x) ∂ν).toReal ≤ ∫ x in Ico 0 ω, p x * bl x)
    {x y : ℝ} (hyω : y < ω) :
    ν (Ioc x y ∩ Ico 0 ω) ≠ ∞ ∧
      (ν (Ioc x y ∩ Ico 0 ω)).toReal ≤ ∫ z in Ioc x y ∩ Ico 0 ω, bl z := by
  set U := Ico (0 : ℝ) ω with hU
  set J := Ioc x y ∩ U with hJ
  set a := max x 0 with ha
  have hJm : MeasurableSet J := measurableSet_Ioc.inter measurableSet_Ico
  have hJa : J ⊆ Icc a y := fun z hz => ⟨max_le hz.1.1.le hz.2.1, hz.1.2⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hUv : volume U < ∞ := by rw [hU, Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  -- the test functions
  have hgood : ∀ᶠ k : ℕ in atTop, IsTest ω (trap a y k) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / (ω - y))
    filter_upwards [eventually_ge_atTop K] with k hk
    refine ⟨(continuous_trap a y k).continuousOn, fun z _ => trap_nonneg a y k z,
      y + (ω - y) / 2, by linarith, fun z hz => trap_eq_zero ?_⟩
    have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
    have hpos : 0 < ω - y := by linarith
    rw [div_lt_iff₀ hpos] at hK
    have : z - y ≤ max (a - z) (z - y) := le_max_right _ _
    have hz1 : (ω - y) / 2 < z - y := by linarith [hz.1]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hbound : ∀ k : ℕ, IsTest ω (trap a y k) → ν J ≤
      ∫⁻ z in U, ENNReal.ofReal (trap a y k z) ∂ν := by
    intro k _
    have h1 : ν J = ∫⁻ z in U, J.indicator 1 z ∂ν := by
      rw [lintegral_indicator_one hJm, Measure.restrict_apply hJm, inter_eq_left.2
        inter_subset_right]
    rw [h1]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ J
    · rw [indicator_of_mem hz, trap_eq_one k (hJa hz), ENNReal.ofReal_one]; rfl
    · rw [indicator_of_notMem hz]; exact bot_le
  obtain ⟨k₀, hk₀⟩ := hgood.exists
  have hfin : ν J ≠ ∞ := ne_top_of_le_ne_top (htest _ hk₀).1 (hbound k₀ hk₀)
  refine ⟨hfin, ?_⟩
  -- the limit `k → ∞`
  have hDCT : Tendsto (fun k : ℕ => ∫ z in U, trap a y k z * bl z) atTop
      (𝓝 (∫ z in U, (Icc a y).indicator 1 z * bl z)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => ((continuous_trap a y k).measurable.mul hbl).aestronglyMeasurable)
      (integrable_const _) (fun k => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => (tendsto_trap a y z).mul_const _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (trap_nonneg a y k z)]
    calc trap a y k z * |bl z| ≤ 1 * M :=
          mul_le_mul (trap_le_one a y k z) (hM z) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hlimval : ∫ z in U, (Icc a y).indicator 1 z * bl z = ∫ z in J, bl z := by
    have h1 : ∀ z, (Icc a y).indicator 1 z * bl z = (Icc a y).indicator bl z := fun z => by
      by_cases hz : z ∈ Icc a y
      · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    simp_rw [h1]
    rw [setIntegral_indicator measurableSet_Icc]
    have hIU : U ∩ Icc a y = Icc a y := inter_eq_right.2 fun z hz =>
      ⟨(le_max_right x 0).trans hz.1, hz.2.trans_lt hyω⟩
    rw [hIU]
    refine setIntegral_congr_set ?_
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun z hz => ?_) (Real.volume_singleton (a := a))
      obtain ⟨hz1, hz2⟩ := hz
      have hzU : z ∈ U := ⟨(le_max_right x 0).trans hz1.1, hz1.2.trans_lt hyω⟩
      have : ¬ x < z := fun h => hz2 ⟨⟨h, hz1.2⟩, hzU⟩
      push Not at this
      exact le_antisymm (this.trans (le_max_left x 0)) hz1.1
    · rw [sdiff_eq_empty.2 hJa, measure_empty]
  rw [← hlimval]
  refine ge_of_tendsto hDCT ?_
  filter_upwards [hgood] with k hk
  have h1 := hbound k hk
  obtain ⟨h2, h3⟩ := htest _ hk
  exact (ENNReal.toReal_mono h2 h1).trans h3

theorem node_mem {ω : ℝ} (hω : 0 < ω) {n : ℕ} {t : ℝ} (ht : t ∈ uniformAngles ω n) :
    0 < t ∧ t < ω := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨hj0, hjn⟩ := Finset.mem_Ioo.1 hj
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hn']
  have : (j : ℝ) < n := by exact_mod_cast hjn
  nlinarith

theorem step_mul_card_le {ω : ℝ} (hω : 0 < ω) {n : ℕ} (hn : 0 < n) :
    ω / n * (uniformAngles ω n).card ≤ ω := by
  have h1 : ((uniformAngles ω n).card : ℝ) ≤ n := by
    have : (uniformAngles ω n).card ≤ (Finset.Ioo 0 n).card := Finset.card_image_le
    have h2 : (Finset.Ioo 0 n).card ≤ n := by simp
    exact_mod_cast this.trans h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc ω / n * (uniformAngles ω n).card ≤ ω / n * n :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ω := by field_simp

/-- Under the side bounds the node sums `Σ_t p(t) m_i(t)` of a test function are eventually
bounded above. -/
theorem sum_bound {ω : ℝ} (hω : 0 < ω) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {m b e : ℕ → ℝ → ℝ} (hbe : SideBounds ω n m b e) {p : ℝ → ℝ} (hp : IsTest ω p) :
    ∃ R : ℝ, ∀ᶠ i in atTop, ∑ t ∈ uniformAngles ω (n i), p t * m i t ≤ R := by
  obtain ⟨hpc, hp0, T, hT, hpT⟩ := hp
  set T' := max T 0 with hT'
  have hT'ω : T' < ω := max_lt hT hω
  set C := Icc 0 T' with hC
  have hCU : C ⊆ Ico 0 ω := fun x hx => ⟨hx.1, hx.2.trans_lt hT'ω⟩
  obtain ⟨B, N, hCb, he⟩ := hbe C isCompact_Icc hCU
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn (hpc.mono hCU)
  refine ⟨|P| * (ω * |B| + 1), ?_⟩
  have he1 : ∀ᶠ i in atTop, ∑ t ∈ uniformAngles ω (n i), C.indicator (e i) t ≤ 1 :=
    he.eventually (ge_mem_nhds one_pos)
  filter_upwards [he1, eventually_ge_atTop N, hn.eventually (eventually_gt_atTop 0)] with
    i hi1 hiN hin
  have hδ : 0 ≤ ω / n i := by positivity
  have hterm : ∀ t ∈ uniformAngles ω (n i),
      p t * m i t ≤ |P| * (ω / n i * |B| + C.indicator (e i) t) := by
    intro t ht
    obtain ⟨ht0, htω⟩ := node_mem hω ht
    by_cases htC : t ∈ C
    · obtain ⟨h1, h2, h3⟩ := hCb i hiN t ht htC
      rw [indicator_of_mem htC]
      have hpt : p t ≤ |P| := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hP t htC).trans
        (le_abs_self _))
      have hp0t : 0 ≤ p t := hp0 t ⟨ht0.le, htω⟩
      have hb : b i t ≤ |B| := (le_abs_self _).trans (h2.trans (le_abs_self _))
      calc p t * m i t ≤ p t * (ω / n i * b i t + e i t) := mul_le_mul_of_nonneg_left h1 hp0t
        _ ≤ p t * (ω / n i * |B| + e i t) := by gcongr
        _ ≤ |P| * (ω / n i * |B| + e i t) := by gcongr
    · rw [indicator_of_notMem htC, add_zero]
      have : T' < t := by
        simp only [hC, mem_Icc, not_and, not_le] at htC; exact htC ht0.le
      rw [hpT t ⟨(le_max_left _ _).trans_lt this, htω⟩, zero_mul]
      positivity
  calc ∑ t ∈ uniformAngles ω (n i), p t * m i t
      ≤ ∑ t ∈ uniformAngles ω (n i), |P| * (ω / n i * |B| + C.indicator (e i) t) :=
        Finset.sum_le_sum hterm
    _ = |P| * (ω / n i * (uniformAngles ω (n i)).card * |B| +
          ∑ t ∈ uniformAngles ω (n i), C.indicator (e i) t) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ |P| * (ω * |B| + 1) := by
        gcongr
        exact step_mul_card_le hω hin

/-- From `∫ p dν ≤ lim inf_i s_i` (in `EReal`) and an eventual upper bound on `s_i`:
finiteness and the `ε`-form. -/
theorem ereal_liminf_aux {A : ℝ≥0∞} {s : ℕ → ℝ} {R : ℝ} (hR : ∀ᶠ i in atTop, s i ≤ R)
    (h : (A : EReal) ≤ liminf (fun i => (s i : EReal)) atTop) :
    A ≠ ∞ ∧ ∀ ε > 0, ∀ᶠ i in atTop, A.toReal ≤ s i + ε := by
  have h1 : liminf (fun i => (s i : EReal)) atTop ≤ R :=
    liminf_le_of_frequently_le' (hR.mono fun i hi => EReal.coe_le_coe_iff.2 hi).frequently
  have hA : A ≠ ∞ := by
    intro hA
    rw [hA, EReal.coe_ennreal_top] at h
    exact absurd (h.trans h1) (not_le.2 (EReal.coe_lt_top R))
  refine ⟨hA, fun ε hε => ?_⟩
  have h2 : ((A.toReal - ε : ℝ) : EReal) < liminf (fun i => (s i : EReal)) atTop := by
    refine lt_of_lt_of_le ?_ h
    rw [← EReal.coe_ennreal_toReal hA]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  filter_upwards [eventually_lt_of_lt_liminf h2] with i hi
  have := EReal.coe_lt_coe_iff.1 hi
  linarith

/-- **Lemma 7.3.1, variant (7.1).** Let `U = [0, ω)` and let `ν` be a measure. Assume the side
bounds (`SideBounds`) and the limsup hypothesis (`LimsupBound`) for a bounded measurable `b`, and
(7.1): for each nonnegative continuous `p` compactly supported in `U` (`IsTest`),
`∫ p dν ≤ lim inf_i Σ_t p(t) m_i(t)`, the lim inf taken in `EReal`. Then `ν|_U ≤ b(x) dx`.
We also record `b ≥ 0` a.e. on `U` and the signed bound `ν(A) ≤ ∫_A b` for measurable
`A ⊆ U`. -/
theorem lem731_variant {ω : ℝ} (hω : 0 < ω) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {m b e : ℕ → ℝ → ℝ} {bl : ℝ → ℝ} {M : ℝ} (hbl : Measurable bl) (hM : ∀ x, |bl x| ≤ M)
    (hbe : SideBounds ω n m b e) (hlim : LimsupBound ω n b bl) {ν : Measure ℝ}
    (h71 : ∀ p, IsTest ω p → ((∫⁻ x in Ico 0 ω, ENNReal.ofReal (p x) ∂ν : ℝ≥0∞) : EReal) ≤
      liminf (fun i => ((∑ t ∈ uniformAngles ω (n i), p t * m i t : ℝ) : EReal)) atTop) :
    ν.restrict (Ico 0 ω) ≤
        (volume.restrict (Ico 0 ω)).withDensity (fun x => ENNReal.ofReal (bl x)) ∧
      (∀ᵐ x ∂volume, x ∈ Ico 0 ω → 0 ≤ bl x) ∧
      ∀ A ⊆ Ico 0 ω, MeasurableSet A → ν A ≠ ∞ ∧ (ν A).toReal ≤ ∫ z in A, bl z := by
  have htest : ∀ p, IsTest ω p → ∫⁻ x in Ico 0 ω, ENNReal.ofReal (p x) ∂ν ≠ ∞ ∧
      (∫⁻ x in Ico 0 ω, ENNReal.ofReal (p x) ∂ν).toReal ≤ ∫ x in Ico 0 ω, p x * bl x := by
    intro p hp
    obtain ⟨R, hR⟩ := sum_bound hω hn hbe hp
    obtain ⟨hfin, hε⟩ := ereal_liminf_aux hR (h71 p hp)
    exact ⟨hfin, test_ineq hω hn hbl hM hbe hlim hp hε⟩
  exact upgrade hω hbl hM dense_univ fun x _ y _ _ hyω => variant_interval hbl hM htest hyω

/-! ## Lemma 7.3.1, the surface area form -/

/-- The pullback `σ_K^α` of `σ_K` along the shift `α(t) = t + c`:
`σ_K^α(A) = σ_K(α(A))` (see `sigmaShift_apply`). -/
def sigmaShift (K : Set ℝ²) (c : ℝ) : Measure ℝ := (sigmaK K).map (fun φ => φ - c)

theorem sigmaShift_apply (K : Set ℝ²) (c : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    sigmaShift K c A = sigmaK K ((· + c) '' A) := by
  rw [sigmaShift, Measure.map_apply (by fun_prop : Measurable fun φ : ℝ => φ - c) hA]
  congr 1
  ext φ
  simp only [mem_preimage, mem_image]
  constructor
  · intro h; exact ⟨φ - c, h, by ring⟩
  · rintro ⟨t, ht, rfl⟩; simpa using ht

/-- The node values of the indicator of `(a, y] ∩ U` converge at every `x ∈ U`. -/
theorem tendsto_indicator_node {ω : ℝ} (hω : 0 < ω) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (a y : ℝ) {x : ℝ} (hx : x ∈ Ico 0 ω) :
    Tendsto (fun i => (Ioc a y ∩ Ico 0 ω).indicator (1 : ℝ → ℝ) (ω / n i * ⌊x / (ω / n i)⌋))
      atTop (𝓝 ((Ioc a y ∩ Ico 0 ω).indicator (1 : ℝ → ℝ) x)) := by
  have hT := tendsto_node hω hn x
  have hU : ∀ᶠ i in atTop, ω / n i * (⌊x / (ω / n i)⌋ : ℝ) ∈ Ico 0 ω ∧
      ω / n i * (⌊x / (ω / n i)⌋ : ℝ) ≤ x := by
    filter_upwards [eventually_step_pos hω hn] with i hi
    exact ⟨⟨node_nonneg hi hx.1, (node_le hi x).trans_lt hx.2⟩, node_le hi x⟩
  refine tendsto_const_nhds.congr' ?_
  by_cases hxa : x ∈ Ioc a y
  · filter_upwards [hU, hT.eventually (lt_mem_nhds hxa.1)] with i hi ha
    have h1 : x ∈ Ioc a y ∩ Ico 0 ω := ⟨hxa, hx⟩
    have h2 : ω / n i * (⌊x / (ω / n i)⌋ : ℝ) ∈ Ioc a y ∩ Ico 0 ω :=
      ⟨⟨ha, hi.2.trans hxa.2⟩, hi.1⟩
    rw [indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, Pi.one_apply]
  · rw [indicator_of_notMem (fun h => hxa h.1)]
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hxa
    rcases hxa with h | h
    · filter_upwards [hU] with i hi
      rw [indicator_of_notMem (fun h' => by linarith [h'.1.1, hi.2])]
    · filter_upwards [hT.eventually (lt_mem_nhds h)] with i hi
      rw [indicator_of_notMem (fun h' => by linarith [h'.1.2])]

theorem sigmaK_singleton_ne_top {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) (p : ℝ) :
    sigmaK K {p} ≠ ∞ :=
  ne_top_of_le_ne_top (sigmaK_Ioc_ne_top hK hne (p - 1) p) (measure_mono fun z hz => by
    rw [mem_singleton_iff.1 hz]; exact ⟨by linarith, le_rfl⟩)

/-- **Lemma 7.3.1** (From sides to curvature), for a general shift `α(t) = t + c`. Let
`U = [0, ω)`. Let compact nonempty sets `K_i` converge to `K` in the Hausdorff distance, with
uniform meshes of step `δ_i = ω/n_i → 0`. Assume that on `α([0, ω))` the measures `σ_{K_i}` are
supported at the interior mesh nodes, and that a fixed open arc `(c − η, c)` immediately
preceding `α(0) = c` carries no mass. Write `m_i(t) = σ_{K_i}({α(t)})`. Assume the side bounds
`SideBounds` and the limsup hypothesis `LimsupBound` for a bounded measurable `b`. Then
`σ_K^α|_U ≤ b(x) dx`; we also record `b ≥ 0` a.e. on `U` and the signed bound
`σ_K^α(A) ≤ ∫_A b` for measurable `A ⊆ U`. -/
theorem lem731_shift {ω c : ℝ} (hω : 0 < ω) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {K : Set ℝ²} {Ks : ℕ → Set ℝ²} (hKs : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty)
    (hK : IsCompact K) (hne : K.Nonempty)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0))
    (hsupp : ∀ i, sigmaK (Ks i) ((· + c) '' Ico 0 ω \ (· + c) '' ↑(uniformAngles ω (n i))) = 0)
    (hempty : ∃ η > 0, ∀ i, sigmaK (Ks i) (Ioo (c - η) c) = 0)
    {b e : ℕ → ℝ → ℝ} {bl : ℝ → ℝ} {M : ℝ} (hbl : Measurable bl) (hM : ∀ x, |bl x| ≤ M)
    (hbe : SideBounds ω n (fun i t => (sigmaK (Ks i) {t + c}).toReal) b e)
    (hlim : LimsupBound ω n b bl) :
    (sigmaShift K c).restrict (Ico 0 ω) ≤
        (volume.restrict (Ico 0 ω)).withDensity (fun x => ENNReal.ofReal (bl x)) ∧
      (∀ᵐ x ∂volume, x ∈ Ico 0 ω → 0 ≤ bl x) ∧
      ∀ A ⊆ Ico 0 ω, MeasurableSet A →
        sigmaShift K c A ≠ ∞ ∧ (sigmaShift K c A).toReal ≤ ∫ z in A, bl z := by
  obtain ⟨η, hη, hη0⟩ := hempty
  set m : ℕ → ℝ → ℝ := fun i t => (sigmaK (Ks i) {t + c}).toReal with hm
  set D := {x : ℝ | edgeLength K (x + c) = 0} with hDdef
  have hD : Dense D := by
    have h1 : {x : ℝ | edgeLength K (x + c) ≠ 0}.Countable :=
      (countable_edgeLength_ne_zero hK hne).preimage (add_left_injective c)
    have h2 := h1.dense_compl ℝ
    have h3 : {x : ℝ | edgeLength K (x + c) ≠ 0}ᶜ = D := by
      ext x; simp [hDdef]
    rwa [h3] at h2
  refine upgrade hω hbl hM hD fun x hx y hy hxy hyω => ?_
  set U := Ico (0 : ℝ) ω with hU
  set J := Ioc x y ∩ U with hJ
  have hJm : MeasurableSet J := measurableSet_Ioc.inter measurableSet_Ico
  rw [sigmaShift_apply K c hJm]
  by_cases hy0 : y < 0
  · have hJe : J = ∅ := by
      ext z; simp only [hJ, hU, mem_inter_iff, mem_Ioc, mem_Ico, mem_empty_iff_false,
        iff_false, not_and]
      intro _ h1 h2; linarith
    simp [hJe]
  push Not at hy0
  obtain ⟨x', hx'D, hx'y, hJsub, hcover⟩ : ∃ x' ∈ D, x' ≤ y ∧
      (· + c) '' J ⊆ Ioc (x' + c) (y + c) ∧
      Ioc (x' + c) (y + c) ⊆ Ioo (c - η) c ∪ (· + c) '' J := by
    by_cases hx0 : 0 ≤ x
    · refine ⟨x, hx, hxy.le, ?_, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
      · intro φ hφ
        right
        exact ⟨φ - c, ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩,
          by linarith [hφ.1], by linarith [hφ.2]⟩, by ring⟩
    · push Not at hx0
      obtain ⟨x', hx'D, hx'1, hx'2⟩ := hD.exists_between (show max x (-η) < 0 from
        max_lt hx0 (by linarith))
      have hx'η : -η < x' := (le_max_right _ _).trans_lt hx'1
      refine ⟨x', hx'D, by linarith, ?_, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨by linarith [ht.2.1], by linarith [ht.1.2]⟩
      · intro φ hφ
        by_cases hφc : φ < c
        · left; exact ⟨by linarith [hφ.1], hφc⟩
        · right
          push Not at hφc
          exact ⟨φ - c, ⟨⟨by linarith, by linarith [hφ.2]⟩, by linarith,
            by linarith [hφ.2]⟩, by ring⟩
  have hfin : sigmaK K ((· + c) '' J) ≠ ∞ :=
    ne_top_of_le_ne_top (sigmaK_Ioc_ne_top hK hne _ _) (measure_mono hJsub)
  refine ⟨hfin, ?_⟩
  have hle1 : (sigmaK K ((· + c) '' J)).toReal ≤ (sigmaK K (Ioc (x' + c) (y + c))).toReal :=
    ENNReal.toReal_mono (sigmaK_Ioc_ne_top hK hne _ _) (measure_mono hJsub)
  have hT := tendsto_sigmaK_Ioc hKs hKsne hK hne hHaus (by linarith : x' + c ≤ y + c) hx'D hy
  set w : ℝ → ℝ := J.indicator (1 : ℝ → ℝ) with hw
  have hnodes : ∀ i, (sigmaK (Ks i) (Ioc (x' + c) (y + c))).toReal ≤
      ∑ t ∈ uniformAngles ω (n i), w t * m i t := by
    intro i
    set F := (uniformAngles ω (n i)).filter (· ∈ J) with hF
    have hsub : Ioc (x' + c) (y + c) ⊆ Ioo (c - η) c ∪
        (((· + c) '' Ico 0 ω \ (· + c) '' ↑(uniformAngles ω (n i))) ∪
          ⋃ t ∈ F, {t + c}) := by
      intro φ hφ
      rcases hcover hφ with h | ⟨t, ht, rfl⟩
      · exact Or.inl h
      · right
        by_cases htn : t ∈ uniformAngles ω (n i)
        · right
          exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨htn, ht⟩)) rfl
        · left
          refine ⟨⟨t, ht.2, rfl⟩, ?_⟩
          rintro ⟨s, hs, hst⟩
          have : s = t := by simpa using hst
          exact htn (this ▸ hs)
    have hle : sigmaK (Ks i) (Ioc (x' + c) (y + c)) ≤ ∑ t ∈ F, sigmaK (Ks i) {t + c} := by
      calc sigmaK (Ks i) (Ioc (x' + c) (y + c))
          ≤ sigmaK (Ks i) (Ioo (c - η) c ∪
              (((· + c) '' Ico 0 ω \ (· + c) '' ↑(uniformAngles ω (n i))) ∪
                ⋃ t ∈ F, {t + c})) := measure_mono hsub
        _ ≤ sigmaK (Ks i) (Ioo (c - η) c) +
              (sigmaK (Ks i) ((· + c) '' Ico 0 ω \ (· + c) '' ↑(uniformAngles ω (n i))) +
                sigmaK (Ks i) (⋃ t ∈ F, {t + c})) :=
            (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
        _ = sigmaK (Ks i) (⋃ t ∈ F, {t + c}) := by rw [hη0 i, hsupp i, zero_add, zero_add]
        _ ≤ ∑ t ∈ F, sigmaK (Ks i) {t + c} := measure_biUnion_finset_le _ _
    have hsumfin : ∑ t ∈ F, sigmaK (Ks i) {t + c} ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun t _ => sigmaK_singleton_ne_top (hKs i) (hKsne i) _
    calc (sigmaK (Ks i) (Ioc (x' + c) (y + c))).toReal
        ≤ (∑ t ∈ F, sigmaK (Ks i) {t + c}).toReal := ENNReal.toReal_mono hsumfin hle
      _ = ∑ t ∈ F, m i t := ENNReal.toReal_sum fun t _ =>
          sigmaK_singleton_ne_top (hKs i) (hKsne i) _
      _ = ∑ t ∈ uniformAngles ω (n i), w t * m i t := by
          rw [hF, Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases htJ : t ∈ J
          · rw [if_pos htJ, hw, indicator_of_mem htJ, Pi.one_apply, one_mul]
          · rw [if_neg htJ, hw, indicator_of_notMem htJ, zero_mul]
  -- the weighted limsup
  set C := Icc 0 y with hC
  have hCU : C ⊆ U := fun z hz => ⟨hz.1, hz.2.trans_lt hyω⟩
  have hJC : J ⊆ C := fun z hz => ⟨hz.2.1, hz.1.2⟩
  obtain ⟨B, N, hCb, he⟩ := hbe C isCompact_Icc hCU
  have hw0 : ∀ z, 0 ≤ w z := fun z => by
    by_cases hz : z ∈ J
    · rw [hw, indicator_of_mem hz]; exact zero_le_one
    · rw [hw, indicator_of_notMem hz]
  have hw1 : ∀ z, w z ≤ 1 := fun z => by
    by_cases hz : z ∈ J
    · rw [hw, indicator_of_mem hz]; rfl
    · rw [hw, indicator_of_notMem hz]; exact zero_le_one
  have hwm : AEStronglyMeasurable w (volume.restrict U) :=
    (measurable_const.indicator hJm).aestronglyMeasurable
  have hwC : ∀ t, w t ≠ 0 → t ∈ C := fun t ht => by
    by_contra h
    exact ht (by rw [hw, indicator_of_notMem fun h' => h (hJC h')])
  have hwlim : ∀ᵐ z ∂volume, z ∈ U →
      Tendsto (fun i => w (ω / n i * ⌊z / (ω / n i)⌋)) atTop (𝓝 (w z)) :=
    Eventually.of_forall fun z hz => tendsto_indicator_node hω hn x y hz
  have hlims := weighted_limsup hω hn hbl hM hw0 hw1 hwm hwC hCb he hlim hwlim
  have hint : ∫ z in U, w z * bl z = ∫ z in J, bl z := by
    have h1 : ∀ z, w z * bl z = J.indicator bl z := fun z => by
      by_cases hz : z ∈ J
      · rw [hw, indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, one_mul]
      · rw [hw, indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    simp_rw [h1]
    rw [setIntegral_indicator hJm, inter_eq_right.2 inter_subset_right]
  refine hle1.trans ?_
  rw [← hint]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine le_of_tendsto hT ?_
  filter_upwards [hlims ε hε] with i hi
  exact (hnodes i).trans hi

/-- **Lemma 7.3.1** (From sides to curvature), in the arm coordinate `α(t) = t + π/2 − θ` of
the acute hallway. Here `σ_K^α = sigmaShift K (π/2 − θ)`, so `σ_K^α(A) = σ_K(α(A))`. -/
theorem lem731 {θ ω : ℝ} (hω : 0 < ω) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {K : Set ℝ²} {Ks : ℕ → Set ℝ²} (hKs : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty)
    (hK : IsCompact K) (hne : K.Nonempty)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0))
    (hsupp : ∀ i, sigmaK (Ks i) (al θ '' Ico 0 ω \ al θ '' ↑(uniformAngles ω (n i))) = 0)
    (hempty : ∃ η > 0, ∀ i, sigmaK (Ks i) (Ioo (al θ 0 - η) (al θ 0)) = 0)
    {b e : ℕ → ℝ → ℝ} {bl : ℝ → ℝ} {M : ℝ} (hbl : Measurable bl) (hM : ∀ x, |bl x| ≤ M)
    (hbe : SideBounds ω n (fun i t => (sigmaK (Ks i) {al θ t}).toReal) b e)
    (hlim : LimsupBound ω n b bl) :
    (sigmaShift K (π / 2 - θ)).restrict (Ico 0 ω) ≤
        (volume.restrict (Ico 0 ω)).withDensity (fun x => ENNReal.ofReal (bl x)) ∧
      (∀ᵐ x ∂volume, x ∈ Ico 0 ω → 0 ≤ bl x) ∧
      ∀ A ⊆ Ico 0 ω, MeasurableSet A → sigmaShift K (π / 2 - θ) A ≠ ∞ ∧
        (sigmaShift K (π / 2 - θ) A).toReal ≤ ∫ z in A, bl z := by
  have hal : al θ = (· + (π / 2 - θ)) := rfl
  have h0 : al θ 0 = π / 2 - θ := by simp [al]
  rw [hal] at hsupp hbe
  rw [h0] at hempty
  exact lem731_shift hω hn hKs hKsne hK hne hHaus hsupp hempty hbl hM hbe hlim

end L731

end AngledSofa.Paper
