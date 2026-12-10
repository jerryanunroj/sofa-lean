import SofaProof.Obtuse.PatternI.C2063Arc
import SofaProof.Obtuse.PatternI.C2063Jac
import SofaProof.Obtuse.PatternI.C2063Geo

/-!
# Theorem 20.6.3: the polar coordinates of the layers

The proof of Theorem 20.6.3 measures the added or removed layer in polar coordinates about a
fixed `o ∈ int K`: "Every boundary point has the form `p = o + r e` [...] Consequently the polar
area element of the added or removed layer, divided by `|d − 1|`, tends to `w(n) dH¹(p)`." We
use the coordinates `Ψ(x, s) = o + (1 + s)(γ(x) − o)`, `γ` the arc-length parametrization of
`∂K`, with Jacobian `(1 + s) |(γ(x) − o) · u_{φ(x)}|` (`C2063Jac.lean`). This file sets up the
common part.

## Main statements

* `L2063.Gset`: an open-interval set of full measure in `I` on which `γ` is injective and
  `γ'(x) = v_{φ(x)}`; `L2063.volume_Iarc_diff_Gset`, `L2063.hasDerivAt_of_mem`.
* `L2063.jac`, `L2063.sec`: the Jacobian and its integral over a section `{s | (x, s) ∈ S}`;
  `L2063.lintegral_eq`, `L2063.sec_le`, `L2063.sec_ge`.
* `L2063.interior_nonempty`: a maximizing cap has interior points.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal NNReal

namespace L2063

open A2063 J2063 G2063

variable {K : Set ℝ²}

/-- A monotone, hence measurable, extension of the normal angle `φ` from `I` to `ℝ`. -/
def phiM (K : Set ℝ²) (x : ℝ) : ℝ := phiA K (clampA K x)

/-- The points of `(arcFn a, arcFn b)` where `γ'(x) = v_{φ(x)}` may fail. -/
def bad (K : Set ℝ²) : Set ℝ :=
  {x | ¬ (x ∈ Ioo (arcFn K na) (arcFn K nb) →
    HasDerivAt (gam K na nb) (v (phiOf K na nb x)) x)}

/-- The good parameters: interior, off the non-injectivity set `D`, and with `γ' = v_φ`. -/
def Gset (K : Set ℝ²) : Set ℝ :=
  Ioo (arcFn K na) (arcFn K nb) \ (Dset K ∪ toMeasurable volume (bad K))

/-- The Jacobian `(1 + s) |(γ(x) − o) · u_{φ(x)}|` of `Ψ(x, s) = o + (1 + s)(γ(x) − o)`. -/
def jac (K : Set ℝ²) (o : ℝ²) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + p.2) * |⟪gamC K p.1 - o, u (phiM K p.1)⟫|)

/-- The integral of the Jacobian over the section `{s | (x, s) ∈ S}`. -/
def sec (S : Set (ℝ × ℝ)) (K : Set ℝ²) (o : ℝ²) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, S.indicator (jac K o) (x, s)

theorem phiM_eq (hK : IsCompact K) (hne : K.Nonempty) {x : ℝ} (hx : x ∈ Iarc K) :
    phiM K x = phiA K x := by
  rw [phiM, clampA_eq hK hne hx]

theorem measurable_phiM (hK : IsCompact K) (hne : K.Nonempty) : Measurable (phiM K) := by
  refine Monotone.measurable fun x y hxy => ?_
  show phiOf K na nb _ ≤ phiOf K na nb _
  exact phiOf_mono hK hne na_le_nb (max_le_max le_rfl (min_le_min_right _ hxy))
    (clampA_mem hK hne y).2

theorem continuous_Psi (hK : IsCompact K) (hne : K.Nonempty) (o : ℝ²) :
    Continuous (Psi (gamC K) o) :=
  continuous_const.add ((continuous_const.add continuous_snd).smul
    (((continuous_gamC hK hne).comp continuous_fst).sub continuous_const))

theorem measurable_jac (hK : IsCompact K) (hne : K.Nonempty) (o : ℝ²) :
    Measurable (jac K o) := by
  have hφ := measurable_phiM hK hne
  have hγ := (continuous_gamC hK hne).measurable
  have h1 : Measurable fun p : ℝ × ℝ => ⟪gamC K p.1 - o, u (phiM K p.1)⟫ :=
    ((hγ.comp measurable_fst).sub_const o).inner
      (continuous_u.measurable.comp (hφ.comp measurable_fst))
  exact ENNReal.measurable_ofReal.comp
    ((measurable_const.add measurable_snd).mul (continuous_abs.measurable.comp h1))

theorem measurable_sec (hK : IsCompact K) (hne : K.Nonempty) (o : ℝ²) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) : Measurable (sec S K o) :=
  ((measurable_jac hK hne o).indicator hS).lintegral_prod_right'

/-- Tonelli for the layer: `∫_S J = ∫ sec_S`. -/
theorem lintegral_eq (hK : IsCompact K) (hne : K.Nonempty) (o : ℝ²) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) : ∫⁻ p in S, jac K o p = ∫⁻ x, sec S K o x := by
  rw [← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod _ ((measurable_jac hK hne o).indicator hS).aemeasurable]
  rfl

/-- A section inside `[a, b]` with Jacobian at most `c` has weight at most `c (b − a)`. -/
theorem sec_le {S : Set (ℝ × ℝ)} {o : ℝ²} {x a b : ℝ} {c : ℝ≥0∞}
    (h : ∀ s, (x, s) ∈ S → s ∈ Icc a b ∧ jac K o (x, s) ≤ c) :
    sec S K o x ≤ c * ENNReal.ofReal (b - a) := by
  rw [← Real.volume_Icc, ← lintegral_indicator_const measurableSet_Icc]
  refine lintegral_mono fun s => ?_
  by_cases hs : (x, s) ∈ S
  · rw [indicator_of_mem hs, indicator_of_mem (h s hs).1]
    exact (h s hs).2
  · rw [indicator_of_notMem hs]; exact bot_le

/-- A section containing `(a, b]` with Jacobian at least `c` has weight at least `c (b − a)`. -/
theorem sec_ge {S : Set (ℝ × ℝ)} {o : ℝ²} {x a b : ℝ} {c : ℝ≥0∞}
    (h : ∀ s ∈ Ioc a b, (x, s) ∈ S ∧ c ≤ jac K o (x, s)) :
    c * ENNReal.ofReal (b - a) ≤ sec S K o x := by
  rw [← Real.volume_Ioc, ← lintegral_indicator_const measurableSet_Ioc]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ Ioc a b
  · rw [indicator_of_mem hs, indicator_of_mem (h s hs).1]
    exact (h s hs).2
  · rw [indicator_of_notMem hs]; exact bot_le

theorem Gset_subset : Gset K ⊆ Iarc K \ Dset K := fun _ hx =>
  ⟨Ioo_subset_Icc_self hx.1, fun hD => hx.2 (Or.inl hD)⟩

theorem Gset_subset_Iarc : Gset K ⊆ Iarc K := fun _ hx =>
  (Gset_subset hx).1

/-- `Ψ(x, s) = γ(x) + s (γ(x) − o)`. -/
theorem Psi_eq (o : ℝ²) (x s : ℝ) :
    Psi (gamC K) o (x, s) = gamC K x + s • (gamC K x - o) := by
  simp only [Psi, add_smul, one_smul]; abel

section Body

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hint : (interior K).Nonempty)
include hK hcv hint

theorem measurableSet_Gset : MeasurableSet (Gset K) :=
  measurableSet_Ioo.diff ((Dset_meas_null hK hcv hint).1.union (measurableSet_toMeasurable _ _))

theorem volume_Iarc_diff_Gset : volume (Iarc K \ Gset K) = 0 := by
  have hne := hne' hK hcv hint
  have hbad : volume (bad K) = 0 := ae_iff.1 (gam_hasDerivAt_ae hK hne na_le_nb)
  have hsub : Iarc K \ Gset K ⊆ ({arcFn K na, arcFn K nb} ∪ Dset K) ∪
      toMeasurable volume (bad K) := by
    rintro x ⟨hxI, hxG⟩
    by_cases hx : x ∈ Ioo (arcFn K na) (arcFn K nb)
    · have h : x ∈ Dset K ∪ toMeasurable volume (bad K) := by
        by_contra h; exact hxG ⟨hx, h⟩
      rcases h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
    · refine Or.inl (Or.inl ?_)
      rcases hxI with ⟨h1, h2⟩
      rcases h1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      rcases h2.eq_or_lt with h2 | h2
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ hx
  refine measure_mono_null hsub (measure_union_null (measure_union_null ?_
    (Dset_meas_null hK hcv hint).2) ?_)
  · exact ((countable_singleton _).insert _).measure_zero _
  · rw [measure_toMeasurable]; exact hbad

/-- On `G`, `γ'(x) = v_{φ(x)}`. -/
theorem hasDerivAt_of_mem {x : ℝ} (hx : x ∈ Gset K) :
    HasDerivAt (gamC K) (v (phiM K x)) x := by
  have hne := hne' hK hcv hint
  have hxI : x ∈ Ioo (arcFn K na) (arcFn K nb) := hx.1
  have hnb : x ∉ bad K := fun h => hx.2 (Or.inr (subset_toMeasurable _ _ h))
  have hd : HasDerivAt (gam K na nb) (v (phiOf K na nb x)) x := not_not.1 hnb hxI
  have heq : gamC K =ᶠ[𝓝 x] gam K na nb := by
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
    exact gamC_eq hK hne (Ioo_subset_Icc_self hy)
  rw [phiM_eq hK hne (Ioo_subset_Icc_self hxI)]
  exact hd.congr_of_eventuallyEq heq

/-- On `G`, the outer normal of `γ(x)` is unique. -/
theorem normal_of_mem {x : ℝ} (hx : x ∈ Gset K) {ψ : ℝ} (hψ : gamC K x ∈ edge K ψ) :
    u ψ = u (phiM K x) := by
  have hne := hne' hK hcv hint
  have hxI : x ∈ Iarc K := Gset_subset_Iarc hx
  have hd := hasDerivAt_of_mem hK hcv hint hx
  rw [phiM_eq hK hne hxI] at hd ⊢
  exact normal_unique hK hcv hint hx.1 hd hψ

theorem mem_edge {x : ℝ} (hx : x ∈ Iarc K) : gamC K x ∈ edge K (phiM K x) := by
  have hne := hne' hK hcv hint
  rw [phiM_eq hK hne hx]; exact gamC_mem_edge hK hne hcv hx

theorem mem_frontier {x : ℝ} (hx : x ∈ Iarc K) : gamC K x ∈ frontier K :=
  edge_frontier hK (mem_edge hK hcv hint hx)

/-- The speed `(γ(x) − o) · u_{φ(x)}` is positive. -/
theorem speed_pos {o : ℝ²} (ho : o ∈ interior K) {x : ℝ} (hx : x ∈ Iarc K) :
    0 < ⟪gamC K x - o, u (phiM K x)⟫ := by
  have := T2063.inner_lt_of_mem_interior hK ho (mem_edge hK hcv hint hx)
  rw [inner_sub_left]; linarith

/-- `Ψ` is injective on `G × (−1, ∞)`. -/
theorem injOn_Psi {o : ℝ²} (ho : o ∈ interior K) {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, p.1 ∈ Gset K ∧ -1 < p.2) : InjOn (Psi (gamC K) o) S := by
  intro p hp q hq h
  have hp' := hS p hp
  have hq' := hS q hq
  have hpI := Gset_subset_Iarc hp'.1
  have hqI := Gset_subset_Iarc hq'.1
  obtain ⟨h1, h2⟩ := ray_inj hcv hK.isClosed ho (mem_frontier hK hcv hint hpI)
    (mem_frontier hK hcv hint hqI) (by linarith [hp'.2]) (by linarith [hq'.2]) h
  have hx : p.1 = q.1 := injOn hK hcv hint (Gset_subset hp'.1)
    (Gset_subset hq'.1) h2
  exact Prod.ext hx (by linarith)

end Body

/-- A maximizing cap has interior points. -/
theorem interior_nonempty {θ : ℝ} (hK : IsCapI θ K) (h0 : π / 2 < θ) (hπ : θ < π)
    (harea : areaI θ K = muI θ) : (interior K).Nonempty := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  refine E2023.interior_nonempty_of_volume hK.convex hK.isCompact ?_
  calc (0 : ℝ≥0∞) < muI θ := muI_pos hs
    _ = areaI θ K := harea.symm
    _ ≤ volume K := measure_mono sdiff_subset

end L2063

end AngledSofa.Obtuse.PatternI.C2076
