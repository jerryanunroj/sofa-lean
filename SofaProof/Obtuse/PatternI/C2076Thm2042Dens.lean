import SofaProof.Obtuse.PatternI.C2076ArmsMain
import SofaProof.Obtuse.PatternI.C2076Len4
import Sofa.AbsCont

/-!
# Theorem 20.4.2: from length bounds to densities

The proof of Theorem 20.4.2 compares the full surface area measure `σ_K` with the exposed
measure: "The length omitted from the two open normal arcs in forming `σ_{K,exp}` is at most
`H¹(Γ°_K ∩ cl N(K)) = 0`. Thus Theorem 20.2.3 applies to the full surface area measure there.
Its bounded density excludes atoms …"

Here we do this in the normal variable `ψ`, for a closed arc `[lo, hi]` of normals on which the
length of the boundary pieces is bounded by the integral of a bounded measurable `ρ`:
`H¹(⋃_{ψ ∈ [x, y]} e_K(ψ)) ≤ ∫_x^y ρ` for `lo ≤ x ≤ y ≤ hi`. The lower bound
`H¹(⋃_{ψ ∈ [x, y]} e_K(ψ)) ≥ (cos δ − δ tan δ) σ_K([x, y])`, `δ = y − x < π/2`
(`hausdorffMeasure_normSet_Icc_ge`, which needs no interior), then gives:

* `ac_Icc_of_length_le`: `σ_K` is absolutely continuous on `[lo, hi]` (no atoms);
* `ae_rnDeriv_le_of_length_le`: its density is at most `ρ⁺` almost everywhere on `(lo, hi)`
  (Lebesgue differentiation along closed balls, `Besicovitch.ae_tendsto_rnDeriv`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.Dens

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

variable {K : Set ℝ²}

/-! ## `σ_K` on closed intervals -/

/-- `σ_K([x, y]) = |e_K(x)| + σ_K((x, y])`. -/
theorem sigmaK_Icc_eq (hK : IsCompact K) (hne : K.Nonempty) {x y : ℝ} (hxy : x ≤ y) :
    sigmaK K (Icc x y) = ENNReal.ofReal (arcFn K y - arcFn K x + edgeLength K x) := by
  have hd : Disjoint ({x} : Set ℝ) (Ioc x y) := by
    rw [disjoint_singleton_left]; exact fun h => lt_irrefl x h.1
  rw [← Ioc_insert_left hxy, insert_eq, measure_union hd measurableSet_Ioc, sigmaK_singleton hK hne,
    sigmaK_Ioc hK hne, ← ENNReal.ofReal_add (edgeLength_nonneg hK hne x)
      (by linarith [arcFn_mono hK hne hxy])]
  ring_nf

/-- **The lower length bound**, inverted: `σ_K([x, y]) ≤ H¹(⋃_{[x, y]} e_K)/(cos δ − δ tan δ)`. -/
theorem sigmaK_Icc_le (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K) {x y : ℝ}
    (hxy : x ≤ y) (hδ : y - x < π / 2) (he : 0 < errF (y - x)) {M : ℝ≥0∞}
    (hH : Measure.hausdorffMeasure 1 (normPre K (Icc x y)) ≤ M) :
    sigmaK K (Icc x y) ≤ ENNReal.ofReal (1 / errF (y - x)) * M := by
  have h3 := hausdorffMeasure_normSet_Icc_ge hK hne hcv hxy hδ
  rw [sigmaK_Icc_eq hK hne hxy]
  set S := arcFn K y - arcFn K x + edgeLength K x
  have h3' : ENNReal.ofReal (errF (y - x) * S) ≤ M := le_trans h3 hH
  calc ENNReal.ofReal S = ENNReal.ofReal (1 / errF (y - x)) * ENNReal.ofReal (errF (y - x) * S) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    _ ≤ ENNReal.ofReal (1 / errF (y - x)) * M := mul_le_mul_right h3' _

/-- `cos δ − δ tan δ > 1/2` for small `δ ≥ 0`. -/
theorem exists_errF_gt : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < π / 2 ∧ ∀ δ, 0 ≤ δ → δ ≤ δ₀ → 1 / 2 < errF δ := by
  have h := tendsto_errF.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, (min_le_right _ _).trans_lt
    (by linarith [pi_gt_three]), fun δ h0 h1 => hεP ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith [min_le_left (ε / 2) 1]

/-! ## Absolute continuity -/

/-- A local Lipschitz-type bound `σ_K([x, y]) ≤ C (y − x)` on short subintervals of `[lo, hi]`
makes `σ_K` absolutely continuous on `[lo, hi]`. -/
theorem ac_Icc_of_local (hK : IsCompact K) (hne : K.Nonempty) {lo hi C δ₀ : ℝ} (hlohi : lo ≤ hi)
    (hC : 0 ≤ C) (hδ₀ : 0 < δ₀)
    (h : ∀ x y, lo ≤ x → x ≤ y → y ≤ hi → y - x ≤ δ₀ →
      sigmaK K (Icc x y) ≤ ENNReal.ofReal (C * (y - x))) :
    (sigmaK K).restrict (Icc lo hi) ≪ volume := by
  -- the Lipschitz bound on all of `[lo, hi]`, by chaining
  have hloc : ∀ x y, lo ≤ x → x ≤ y → y ≤ hi → y - x ≤ δ₀ →
      arcFn K y - arcFn K x ≤ C * (y - x) := by
    intro x y hx hxy hy hd
    have h1 := h x y hx hxy hy hd
    have h2 : (sigmaK K (Ioc x y)).toReal ≤ (sigmaK K (Icc x y)).toReal :=
      ENNReal.toReal_mono (h1.trans_lt ENNReal.ofReal_lt_top).ne
        (measure_mono Ioc_subset_Icc_self)
    have h3 : (sigmaK K (Icc x y)).toReal ≤ C * (y - x) :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC (by linarith)) h1
    rw [sigmaK_Ioc_toReal hK hne hxy] at h2
    linarith
  set D : ℝ → ℝ := fun t => C * max lo (min t hi) - arcFn K (max lo (min t hi)) with hD
  have hmono : Monotone D := by
    refine monotone_of_locally hδ₀ fun a b hab hb => ?_
    have hca := clamp_mem_Icc hlohi a
    have hcb := clamp_mem_Icc hlohi b
    have hm := clamp_le_clamp (lo := lo) (hi := hi) hab
    have hs := clamp_sub_le (lo := lo) (hi := hi) hab
    have := hloc _ _ hca.1 hm hcb.2 (by linarith)
    simp only [hD]
    linarith
  have hlip : ∀ a b : ℝ, lo ≤ a → a ≤ b → b ≤ hi → arcFn K b - arcFn K a ≤ C * (b - a) := by
    intro a b ha hab hb
    have := hmono hab
    simp only [hD, min_eq_left (hab.trans hb), min_eq_left hb, max_eq_right ha,
      max_eq_right (ha.trans hab)] at this
    linarith
  have hIoc := sigmaK_restrict_ac hK hne hlohi hC hlip
  have hlo : sigmaK K {lo} = 0 := by
    have := h lo lo le_rfl le_rfl hlohi (by linarith)
    rwa [Icc_self, sub_self, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at this
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.restrict_apply hA]
  have hsub : A ∩ Icc lo hi ⊆ {lo} ∪ A ∩ Ioc lo hi := by
    rintro z ⟨hzA, hz⟩
    rcases eq_or_lt_of_le hz.1 with he | hlt
    · exact Or.inl he.symm
    · exact Or.inr ⟨hzA, hlt, hz.2⟩
  have h2 : sigmaK K (A ∩ Ioc lo hi) = 0 := by
    have := hIoc h0; rwa [Measure.restrict_apply hA] at this
  refine measure_mono_null hsub (measure_union_null hlo h2)

/-- Absolute continuity on the pieces of a countable cover gives it on the union. -/
theorem ac_of_subset_iUnion {S : Set ℝ} {T : ℕ → Set ℝ} (hS : S ⊆ ⋃ n, T n)
    (h : ∀ n, (sigmaK K).restrict (T n) ≪ volume) : (sigmaK K).restrict S ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.restrict_apply hA]
  refine measure_mono_null (inter_subset_inter_right _ hS) ?_
  rw [inter_iUnion]
  exact measure_iUnion_null fun n => by
    have := h n h0; rwa [Measure.restrict_apply hA] at this

theorem ac_union {S T : Set ℝ} (hS : (sigmaK K).restrict S ≪ volume)
    (hT : (sigmaK K).restrict T ≪ volume) : (sigmaK K).restrict (S ∪ T) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.restrict_apply hA, inter_union_distrib_left]
  have h1 := hS h0; have h2 := hT h0
  rw [Measure.restrict_apply hA] at h1 h2
  exact measure_union_null h1 h2

/-! ## The length hypothesis -/

/-- **The length hypothesis on `[lo, hi]`**: for `lo ≤ x ≤ y ≤ hi`, the boundary piece with
normals in `[x, y]` has length at most `∫_x^y ρ`, for a bounded measurable `ρ`. -/
structure LengthLe (K : Set ℝ²) (lo hi : ℝ) (ρ : ℝ → ℝ) : Prop where
  meas : Measurable ρ
  bdd : ∃ C, ∀ t, |ρ t| ≤ C
  le : ∀ x y, lo ≤ x → x ≤ y → y ≤ hi →
    Measure.hausdorffMeasure 1 (normPre K (Icc x y)) ≤ ENNReal.ofReal (∫ s in x..y, ρ s)

theorem LengthLe.intervalIntegrable {lo hi : ℝ} {ρ : ℝ → ℝ} (h : LengthLe K lo hi ρ) (x y : ℝ) :
    IntervalIntegrable ρ volume x y := by
  obtain ⟨C, hC⟩ := h.bdd
  exact intervalIntegrable_of_bdd h.meas hC x y

/-- Under the length hypothesis, `σ_K([x, y]) ≤ (cos δ − δ tan δ)⁻¹ ∫_x^y ρ⁺`. -/
theorem LengthLe.sigmaK_le (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K) {lo hi : ℝ}
    {ρ : ℝ → ℝ} (h : LengthLe K lo hi ρ) {x y : ℝ} (hx : lo ≤ x) (hxy : x ≤ y) (hy : y ≤ hi)
    (hδ : y - x < π / 2) (he : 0 < errF (y - x)) :
    sigmaK K (Icc x y) ≤
      ENNReal.ofReal (1 / errF (y - x)) * ENNReal.ofReal (∫ s in x..y, max (ρ s) 0) := by
  refine sigmaK_Icc_le hK hne hcv hxy hδ he ((h.le x y hx hxy hy).trans ?_)
  refine ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_on hxy
    (h.intervalIntegrable x y) ?_ fun s _ => le_max_left _ _)
  obtain ⟨C, hC⟩ := h.bdd
  exact intervalIntegrable_of_bdd (h.meas.max measurable_const)
    (C := |C|) (fun t => by
      rw [abs_le]; constructor
      · linarith [le_max_right (ρ t) 0, abs_nonneg C]
      · exact max_le ((le_abs_self _).trans ((hC t).trans (le_abs_self C))) (abs_nonneg C)) x y

/-- **No atoms**: under the length hypothesis, `σ_K` is absolutely continuous on `[lo, hi]`. -/
theorem ac_Icc_of_length_le (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K) {lo hi : ℝ}
    (hlohi : lo ≤ hi) {ρ : ℝ → ℝ} (h : LengthLe K lo hi ρ) :
    (sigmaK K).restrict (Icc lo hi) ≪ volume := by
  obtain ⟨δ₀, hδ0, hδπ, hδe⟩ := exists_errF_gt
  obtain ⟨C, hC⟩ := h.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ac_Icc_of_local hK hne hlohi (by positivity : 0 ≤ 2 * C) hδ0 fun x y hx hxy hy hd => ?_
  have he := hδe (y - x) (by linarith) hd
  refine (h.sigmaK_le hK hne hcv hx hxy hy (by linarith) (by linarith)).trans ?_
  have hint : ∫ s in x..y, max (ρ s) 0 ≤ C * (y - x) := by
    have := intervalIntegral.integral_mono_on hxy
      (intervalIntegrable_of_bdd (h.meas.max measurable_const) (C := C) (fun t => by
        rw [abs_le]; constructor
        · linarith [le_max_right (ρ t) 0]
        · exact max_le ((le_abs_self _).trans (hC t)) hC0) x y)
      (intervalIntegrable_const (c := C)) (fun s _ => max_le ((le_abs_self _).trans (hC s)) hC0)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have h1 : 1 / errF (y - x) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ ∫ s in x..y, max (ρ s) 0 :=
    intervalIntegral.integral_nonneg hxy fun s _ => le_max_right _ _
  calc 1 / errF (y - x) * ∫ s in x..y, max (ρ s) 0 ≤ 2 * (C * (y - x)) :=
        mul_le_mul h1 hint h0 (by norm_num)
    _ = 2 * C * (y - x) := by ring

/-! ## The density bound -/

/-- **The density bound**: under the length hypothesis on `[lo, hi]`, the density of `σ_K` is
at most `ρ⁺` almost everywhere on `(lo, hi)`. -/
theorem ae_rnDeriv_le_of_length_le (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K)
    {lo hi : ℝ} {ρ : ℝ → ℝ} (h : LengthLe K lo hi ρ) :
    ∀ᵐ ψ, ψ ∈ Ioo lo hi → (sigmaK K).rnDeriv volume ψ ≤ ENNReal.ofReal (max (ρ ψ) 0) := by
  obtain ⟨C, hC⟩ := h.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set g : ℝ → ℝ := fun s => max (ρ s) 0 with hg
  have hgm : Measurable g := h.meas.max measurable_const
  have hg0 : ∀ s, 0 ≤ g s := fun s => le_max_right _ _
  have hgC : ∀ s, g s ≤ C := fun s => max_le ((le_abs_self _).trans (hC s)) hC0
  have hgi : ∀ x y, IntervalIntegrable g volume x y := fun x y =>
    intervalIntegrable_of_bdd hgm (C := C) (fun t => by
      rw [abs_of_nonneg (hg0 t)]; exact hgC t) x y
  set W : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (g s) with hW
  have hWle : W ≤ C.toNNReal • volume := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [hW, withDensity_apply _ hs, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
      ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x _ => ENNReal.ofReal_le_ofReal (hgC x)
  have : IsLocallyFiniteMeasure W := Measure.isLocallyFiniteMeasure_of_le hWle
  have hWI : ∀ x y, x ≤ y → W (Icc x y) = ENNReal.ofReal (∫ s in x..y, g s) := by
    intro x y hxy
    rw [hW, withDensity_apply _ measurableSet_Icc, intervalIntegral.integral_of_le hxy,
      ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal]
    · exact (hgi x y).1.mono_set Ioo_subset_Ioc_self |>.congr_set_ae Ioo_ae_eq_Icc.symm
    · exact Eventually.of_forall hg0
  -- `1/(cos 2r − 2r tan 2r) → 1`
  have hE : Tendsto (fun r : ℝ => ENNReal.ofReal (1 / errF (2 * r))) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    have h3 := (tendsto_errF.comp h2).inv₀ one_ne_zero
    have h4 := ENNReal.tendsto_ofReal h3
    simp only [inv_one, ENNReal.ofReal_one] at h4
    refine h4.congr fun r => ?_
    simp [Function.comp, one_div]
  obtain ⟨δ₀, hδ0, hδπ, hδe⟩ := exists_errF_gt
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (sigmaK K) volume,
    Besicovitch.ae_tendsto_rnDeriv W volume,
    Measure.rnDeriv_withDensity volume (hgm.ennreal_ofReal)] with ψ h1 h2 h3 hψ
  rw [hW] at h2
  rw [h3] at h2
  have h4 := ENNReal.Tendsto.mul hE (Or.inl one_ne_zero) h2 (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at h4
  refine le_of_tendsto_of_tendsto h1 h4 ?_
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min (min (ψ - lo) (hi - ψ)) (δ₀ / 2) := by
    refine Ioo_mem_nhdsGT (lt_min (lt_min (by linarith [hψ.1]) (by linarith [hψ.2]))
      (by linarith)) |> Filter.mem_of_superset <| fun r hr => hr.2
  filter_upwards [hr, self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  have hra : r < ψ - lo := (hr.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hrb : r < hi - ψ := (hr.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hrd : r < δ₀ / 2 := hr.trans_le (min_le_right _ _)
  simp only [Real.closedBall_eq_Icc]
  have hle : ψ - r ≤ ψ + r := by linarith
  have hlen : ψ + r - (ψ - r) = 2 * r := by ring
  have he := hδe (2 * r) (by linarith) (by linarith)
  have hσ := h.sigmaK_le hK hne hcv (x := ψ - r) (y := ψ + r) (by linarith) hle (by linarith)
    (by rw [hlen]; linarith) (by rw [hlen]; linarith)
  rw [hlen] at hσ
  rw [← hWI _ _ hle] at hσ
  calc sigmaK K (Icc (ψ - r) (ψ + r)) / volume (Icc (ψ - r) (ψ + r))
      ≤ ENNReal.ofReal (1 / errF (2 * r)) * W (Icc (ψ - r) (ψ + r)) /
          volume (Icc (ψ - r) (ψ + r)) := ENNReal.div_le_div_right hσ _
    _ = ENNReal.ofReal (1 / errF (2 * r)) *
          ((volume.withDensity fun s => ENNReal.ofReal (g s)) (Icc (ψ - r) (ψ + r)) /
            volume (Icc (ψ - r) (ψ + r))) := by rw [mul_div_assoc]

end AngledSofa.Obtuse.PatternI.C2076.Dens
