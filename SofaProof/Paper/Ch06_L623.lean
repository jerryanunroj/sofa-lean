import SofaProof.Paper.Ch02_L234
import SofaProof.Acute.PolyMax
import Sofa.SigmaLimit
import Sofa.Hausdorff
import Sofa.WedgeCover
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Lemma 6.2.3 (closedness of `K_Θ` and continuity of `A_Θ`), as printed

**Lemma 6.2.3.** If `K_i ∈ K_Θ` and `K_i → K` in `d_H`, then `K ∈ K_Θ`. Also `K ↦ A_Θ(K)` is
continuous on `K_Θ`.

Here `K_Θ` is the class of polygon caps with angle set `Θ` (`Acute.IsPolyCapθ`, Definition 6.2.1)
and `A_Θ(K) = |C_Θ(K)| − |N_Θ(K)|` (`Acute.polyAreaθ`).

## Statements

* `lem623_isPolyCap`: closedness along any filter. The limit `L` is only assumed to be a
  nonempty compact set, which is the space where `d_H` is a metric (Lean's `hausdorffDist` takes
  a junk value otherwise). Its convexity, the cap conditions and the polygon cap condition are
  all proved. The angle set is any `Θ` with `IsAngleSet ω Θ`, and the angles satisfy
  `0 < ω ≤ θ < π`, which contains the range `0 < ω ≤ θ ≤ π/2` of Chapter 6.
* `lem623_tendsto_polyArea`: sequential continuity of `A_Θ` on `K_Θ`, under `PolySetupθ θ ω Θ`
  (the setting of Section 6.2).
* `polyCapClass`, `lem623_isClosed`, `lem623_continuousOn`: the same two facts in the metric
  space `NonemptyCompacts ℝ²` with the Hausdorff distance: `K_Θ` is closed and `A_Θ` is
  continuous on it.

## Proof (as printed)

Put `N_Θ = Θ⋄ ∪ (Φ + π)` (`polyCapAnglesθ`), extended `2π`-periodically (`lem623_per`). Each gap
is shorter than `π` (`lem623_gap`). By Lemma 2.3.4 (`lem234`) each `σ_{K_i}` is supported on
`N_Θ`, so its weak limit is too (`lem623_sigma_null`, via `Sofa.tendsto_sigmaK_Ioc`). The support
values at the fixed normals pass to the limit. Applying Lemma 2.3.4 in reverse gives the polygon
cap condition. The continuity of `A_Θ` is `Acute.tendsto_areaH_of_tendstoθ` through
`Acute.polyAreaθ_eq_areaHθ`, since `|h_{K_i} − h_K| ≤ d_H(K_i, K)` (C1).

The printed proof also rules out a degenerate limit (a point or a segment). Here this is not
needed: Lemma 2.3.4 applies to every nonempty compact convex set.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute Metric
open scoped RealInnerProductSpace ENNReal

variable {θ ω : ℝ} {Θ : Finset ℝ}

/-! ## The periodic angle set -/

/-- The `2π`-periodic extension `{ψ | ∃ k ∈ ℤ, ψ + 2πk ∈ A}` of a set of angles. -/
def lem623_per (A : Set ℝ) : Set ℝ := {ψ | ∃ k : ℤ, ψ + k * (2 * π) ∈ A}

theorem lem623_subset_per (A : Set ℝ) : A ⊆ lem623_per A := fun a ha => ⟨0, by simpa using ha⟩

theorem lem623_per_periodic (A : Set ℝ) (x : ℝ) :
    x + 2 * π ∈ lem623_per A ↔ x ∈ lem623_per A := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by push_cast; convert hk using 1; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - 1, by push_cast; convert hk using 1; ring⟩

theorem lem623_per_isClosed {A : Set ℝ} (hA : A.Finite) : IsClosed (lem623_per A) := by
  have : lem623_per A = ⋃ a ∈ A, (fun ψ => cos (ψ - a)) ⁻¹' {1} := by
    ext ψ
    simp only [lem623_per, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_singleton_iff,
      Real.cos_eq_one_iff, exists_prop]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, -k, by push_cast; ring⟩
    · rintro ⟨a, ha, n, hn⟩
      refine ⟨-n, ?_⟩
      rw [show ψ + ((-n : ℤ) : ℝ) * (2 * π) = a by push_cast; linarith]
      exact ha
  rw [this]
  exact hA.isClosed_biUnion fun a _ => isClosed_singleton.preimage (by fun_prop)

theorem lem623_supportFn_add_int_mul (S : Set ℝ²) (t : ℝ) (k : ℤ) :
    supportFn S (t + k * (2 * π)) = supportFn S t := by
  unfold supportFn proj; rw [u_add_int_mul_two_pi]

theorem lem623_iInter_per (A : Set ℝ) (K : Set ℝ²) :
    ⋂ ψ ∈ lem623_per A, hpLe ψ (supportFn K ψ) = ⋂ φ ∈ A, hpLe φ (supportFn K φ) := by
  apply subset_antisymm
  · exact biInter_subset_biInter_left (lem623_subset_per A)
  · refine subset_iInter₂ fun ψ hψ => ?_
    obtain ⟨k, hk⟩ := hψ
    refine (biInter_subset_of_mem hk).trans ?_
    intro p hp
    simp only [hpLe, mem_ofPred_eq, u_add_int_mul_two_pi, lem623_supportFn_add_int_mul] at hp ⊢
    exact hp

theorem lem623_polyCapAnglesθ_finite (θ ω : ℝ) (Θ : Finset ℝ) :
    (polyCapAnglesθ θ ω Θ).Finite := by
  unfold polyCapAnglesθ diamondθ
  refine (((Θ.finite_toSet.image _).union (Θ.finite_toSet.image _)).union ?_).union ?_
  · exact (finite_singleton _).insert _
  · exact (finite_singleton _).insert _

theorem lem623_pi_div_two_mem (θ ω : ℝ) (Θ : Finset ℝ) : π / 2 ∈ polyCapAnglesθ θ ω Θ :=
  Or.inl (Or.inr (Or.inr rfl))

/-- Every gap of the periodic extension of `N_Θ = Θ⋄ ∪ (Φ + π)` is shorter than `π`, for
`0 < ω ≤ θ < π`: the four normals `α(t₀) < π/2 < β(t₀) < 3π/2 < α(t₀) + 2π` already have
consecutive differences below `π`, for any `t₀ ∈ Θ`. -/
theorem lem623_gap (hωθ : ω ≤ θ) (hθ : θ < π) (hΘ : IsAngleSet ω Θ) {a b : ℝ}
    (hg : IsGap (lem623_per (polyCapAnglesθ θ ω Θ)) a b) : b - a < π := by
  obtain ⟨t0, ht0⟩ := hΘ.1
  obtain ⟨h0, h0ω⟩ := hΘ.2 t0 ht0
  have hA0 : al θ t0 ∈ polyCapAnglesθ θ ω Θ := Or.inl (Or.inl (Or.inl ⟨t0, ht0, rfl⟩))
  have hA1 := lem623_pi_div_two_mem θ ω Θ
  have hA2 : be t0 ∈ polyCapAnglesθ θ ω Θ := Or.inl (Or.inl (Or.inr ⟨t0, ht0, rfl⟩))
  have hA3 : 3 * π / 2 ∈ polyCapAnglesθ θ ω Θ := Or.inr (Or.inr rfl)
  have hal : al θ t0 = t0 + (π / 2 - θ) := rfl
  have hbe : be t0 = t0 + π / 2 := rfl
  have hshift : ∀ p ∈ polyCapAnglesθ θ ω Θ, ∀ k : ℤ,
      p + k * (2 * π) ∈ lem623_per (polyCapAnglesθ θ ω Θ) := fun p hp k =>
    ⟨-k, by push_cast; rwa [show p + k * (2 * π) + -(k : ℝ) * (2 * π) = p by ring]⟩
  by_contra hcon
  push Not at hcon
  have hfree : ∀ e ∈ lem623_per (polyCapAnglesθ θ ω Θ), a < e → e < a + π → False :=
    fun e he h1 h2 => hg.2.2.2 e ⟨h1, by linarith⟩ he
  have hpi := pi_pos
  set k := ⌊(a - al θ t0) / (2 * π)⌋ with hk
  have hk1 : (k : ℝ) * (2 * π) ≤ a - al θ t0 := by
    have := Int.floor_le ((a - al θ t0) / (2 * π))
    rwa [le_div_iff₀ (by positivity)] at this
  have hk2 : a - al θ t0 < (k : ℝ) * (2 * π) + 2 * π := by
    have := Int.lt_floor_add_one ((a - al θ t0) / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  rw [hal] at hk1 hk2
  by_cases c1 : a - k * (2 * π) < π / 2
  · exact hfree _ (hshift _ hA1 k) (by linarith) (by linarith)
  by_cases c2 : a - k * (2 * π) < be t0
  · exact hfree _ (hshift _ hA2 k) (by linarith) (by rw [hbe] at c2 ⊢; linarith)
  rw [hbe] at c2
  by_cases c3 : a - k * (2 * π) < 3 * π / 2
  · exact hfree _ (hshift _ hA3 k) (by linarith) (by linarith)
  refine hfree _ (hshift _ hA0 (k + 1)) ?_ ?_ <;> rw [hal] <;> push_cast <;> linarith

/-! ## Weak convergence on open sets -/

/-- **(C4)**, in the form used here: if `K_i → L` in `d_H` and every `σ_{K_i}` vanishes on an
open set `U`, then so does `σ_L`. -/
theorem lem623_sigma_null {ι : Type*} {l : Filter ι} [l.NeBot] {Ks : ι → Set ℝ²} {L : Set ℝ²}
    (hKs : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty) (hL : IsCompact L)
    (hLne : L.Nonempty) (hlim : Tendsto (fun i => hausdorffDist (Ks i) L) l (𝓝 0))
    {U : Set ℝ} (hU : IsOpen U) (h0 : ∀ i, sigmaK (Ks i) U = 0) : sigmaK L U = 0 := by
  have hdense : Dense {t : ℝ | edgeLength L t ≠ 0}ᶜ :=
    (countable_edgeLength_ne_zero hL hLne).dense_compl ℝ
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨c, hc, hcI⟩ := hdense.exists_between (show x - ε < x by linarith)
  obtain ⟨d, hd, hdI⟩ := hdense.exists_between (show x < x + ε by linarith)
  have hcd : c ≤ d := by linarith [hcI.2, hdI.1]
  have hsub : Ioc c d ⊆ U := fun y hy => hball (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hcI.1, hy.1], by linarith [hdI.2, hy.2]⟩)
  have hc0 : edgeLength L c = 0 := by simpa using hc
  have hd0 : edgeLength L d = 0 := by simpa using hd
  have hlimI := tendsto_sigmaK_Ioc hKs hKsne hL hLne hlim hcd hc0 hd0
  have hz : ∀ i, (sigmaK (Ks i) (Ioc c d)).toReal = 0 := fun i => by
    rw [measure_mono_null hsub (h0 i), ENNReal.toReal_zero]
  simp only [hz] at hlimI
  have hval := tendsto_nhds_unique hlimI tendsto_const_nhds
  refine ⟨Ioc c d, mem_nhdsWithin_of_mem_nhds
    (mem_of_superset (Ioo_mem_nhds hcI.2 hdI.1) Ioo_subset_Ioc_self), ?_⟩
  rcases (ENNReal.toReal_eq_zero_iff _).1 hval with h | h
  · exact h
  · exact absurd h measure_Ioc_lt_top.ne

/-! ## Lemma 6.2.3 -/

/-- **Lemma 6.2.3**, first part: `K_Θ` is closed under Hausdorff limits. If polygon caps `K_i`
with angle set `Θ` converge in `d_H` to a nonempty compact set `L`, then `L` is a polygon cap
with angle set `Θ`. Valid for `0 < ω ≤ θ < π` (Chapter 6 uses `θ ≤ π/2`). -/
theorem lem623_isPolyCap (hω : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ < π) (hΘ : IsAngleSet ω Θ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {Ks : ι → Set ℝ²} {L : Set ℝ²}
    (hKs : ∀ i, IsPolyCapθ θ ω Θ (Ks i)) (hLc : IsCompact L) (hLne : L.Nonempty)
    (hlim : Tendsto (fun i => hausdorffDist (Ks i) L) l (𝓝 0)) :
    IsPolyCapθ θ ω Θ L := by
  have hE : IsClosed (lem623_per (polyCapAnglesθ θ ω Θ)) :=
    lem623_per_isClosed (lem623_polyCapAnglesθ_finite θ ω Θ)
  have hEne : (lem623_per (polyCapAnglesθ θ ω Θ)).Nonempty :=
    ⟨π / 2, lem623_subset_per _ (lem623_pi_div_two_mem θ ω Θ)⟩
  have hper := lem623_per_periodic (polyCapAnglesθ θ ω Θ)
  have hgap : ∀ a b, IsGap (lem623_per (polyCapAnglesθ θ ω Θ)) a b → b - a < π :=
    fun a b hg => lem623_gap hωθ hθ hΘ hg
  have hσ : ∀ i, sigmaK (Ks i) (lem623_per (polyCapAnglesθ θ ω Θ))ᶜ = 0 := by
    intro i
    have h1 : Ks i = ⋂ ψ ∈ lem623_per (polyCapAnglesθ θ ω Θ), hpLe ψ (supportFn (Ks i) ψ) := by
      rw [lem623_iInter_per]; exact (hKs i).2
    exact ((lem234 (hKs i).1.isCompact (hKs i).1.convex (hKs i).1.nonempty hE hEne hper
      hgap).out 0 1).1 h1
  have hLconv : Convex ℝ L := convex_of_tendsto_hausdorffDist (fun i => (hKs i).1.convex)
    (fun i => (hKs i).1.isCompact.isBounded) (fun i => (hKs i).1.nonempty) hLc.isClosed
    hLc.isBounded hlim
  have hσL := lem623_sigma_null (fun i => (hKs i).1.isCompact) (fun i => (hKs i).1.nonempty)
    hLc hLne hlim hE.isOpen_compl hσ
  have hLE := ((lem234 hLc hLconv hLne hE hEne hper hgap).out 1 0).1 hσL
  rw [lem623_iInter_per] at hLE
  have hconv : ∀ s : ℝ, Tendsto (fun i => supportFn (Ks i) s) l (𝓝 (supportFn L s)) := by
    intro s
    have hb : ∀ i, |supportFn (Ks i) s - supportFn L s| ≤ hausdorffDist (Ks i) L :=
      fun i => abs_supportFn_sub_le_hausdorffDist (hKs i).1.isCompact hLc (hKs i).1.nonempty
        hLne s
    have := squeeze_zero_norm' (Eventually.of_forall fun i => by
      rw [Real.norm_eq_abs]; exact hb i) hlim
    exact tendsto_sub_nhds_zero_iff.1 this
  have hval : ∀ (s c : ℝ), (∀ i, supportFn (Ks i) s = c) → supportFn L s = c := by
    intro s c hs
    have hts := hconv s
    simp only [hs] at hts
    exact tendsto_nhds_unique hts tendsto_const_nhds
  refine ⟨⟨hLconv, hLc, hLne, hval _ _ fun i => (hKs i).1.supp_end,
    hval _ _ fun i => (hKs i).1.supp_top, hval _ _ fun i => (hKs i).1.supp_end_pi,
    hval _ _ fun i => (hKs i).1.supp_floor, ?_⟩, hLE⟩
  refine subset_antisymm (fun p hp => mem_iInter₂.2 fun s _ => le_supportFn hLc hp s) ?_
  calc ⋂ φ ∈ capN θ ω, hpLe φ (supportFn L φ)
      ⊆ ⋂ φ ∈ polyCapAnglesθ θ ω Θ, hpLe φ (supportFn L φ) :=
        biInter_subset_biInter_left (polyCapAnglesθ_subset_capN hΘ hω.le)
    _ = L := hLE.symm

/-- **Lemma 6.2.3**, second part (sequential form): `A_Θ` is continuous on `K_Θ`. If `K_i → L`
in `d_H`, with `K_i` (eventually) and `L` polygon caps with angle set `Θ`, then
`A_Θ(K_i) → A_Θ(L)`. -/
theorem lem623_tendsto_polyArea (hP : PolySetupθ θ ω Θ) {Ks : ℕ → Set ℝ²} {L : Set ℝ²}
    (hKs : ∀ᶠ i in atTop, IsPolyCapθ θ ω Θ (Ks i)) (hL : IsPolyCapθ θ ω Θ L)
    (hlim : Tendsto (fun i => hausdorffDist (Ks i) L) atTop (𝓝 0)) :
    Tendsto (fun i => polyAreaθ θ ω Θ (Ks i)) atTop (𝓝 (polyAreaθ θ ω Θ L)) := by
  rw [polyAreaθ_eq_areaHθ hP hL.1]
  have h := tendsto_areaH_of_tendstoθ hP (hs := fun i => supportFn (Ks i)) (h := supportFn L)
    (c := fun i => hausdorffDist (Ks i) L) (fun _ => hausdorffDist_nonneg) ?_ hlim
  · refine h.congr' ?_
    filter_upwards [hKs] with i hi
    exact (polyAreaθ_eq_areaHθ hP hi.1).symm
  · filter_upwards [hKs, hlim.eventually (eventually_le_nhds zero_lt_one)] with i hi hi1
    exact ⟨fun s _ => abs_supportFn_sub_le_hausdorffDist hi.1.isCompact hL.1.isCompact
      hi.1.nonempty hL.1.nonempty s, hi1⟩

/-! ## The metric-space form -/

open TopologicalSpace in
/-- The class `K_Θ` of polygon caps with angle set `Θ`, as a subset of the space of nonempty
compact subsets of `ℝ²` with the Hausdorff distance. -/
def polyCapClass (θ ω : ℝ) (Θ : Finset ℝ) : Set (NonemptyCompacts ℝ²) :=
  {K | IsPolyCapθ θ ω Θ (K : Set ℝ²)}

open TopologicalSpace in
theorem lem623_tendsto_hausdorffDist {Ks : ℕ → NonemptyCompacts ℝ²} {L : NonemptyCompacts ℝ²}
    (h : Tendsto Ks atTop (𝓝 L)) :
    Tendsto (fun i => hausdorffDist (Ks i : Set ℝ²) (L : Set ℝ²)) atTop (𝓝 0) := by
  have := (tendsto_iff_dist_tendsto_zero).1 h
  simpa only [NonemptyCompacts.dist_eq] using this

/-- **Lemma 6.2.3**, first part (metric-space form): `K_Θ` is closed in `(NonemptyCompacts ℝ², d_H)`,
for `0 < ω ≤ θ < π`. -/
theorem lem623_isClosed (hω : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ < π) (hΘ : IsAngleSet ω Θ) :
    IsClosed (polyCapClass θ ω Θ) := by
  refine isSeqClosed_iff_isClosed.1 fun Ks L hKs hlim => ?_
  exact lem623_isPolyCap hω hωθ hθ hΘ hKs L.isCompact L.nonempty
    (lem623_tendsto_hausdorffDist hlim)

open TopologicalSpace in
/-- **Lemma 6.2.3**, second part (metric-space form): `K ↦ A_Θ(K)` is continuous on `K_Θ`. -/
theorem lem623_continuousOn (hP : PolySetupθ θ ω Θ) :
    ContinuousOn (fun K : NonemptyCompacts ℝ² => polyAreaθ θ ω Θ (K : Set ℝ²))
      (polyCapClass θ ω Θ) := by
  intro L hL
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro Ks hKs
  rw [tendsto_nhdsWithin_iff] at hKs
  exact lem623_tendsto_polyArea hP hKs.2 hL (lem623_tendsto_hausdorffDist hKs.1)

/-- **Lemma 6.2.3**, both parts. -/
theorem lem623 (hP : PolySetupθ θ ω Θ) :
    IsClosed (polyCapClass θ ω Θ) ∧
      ContinuousOn (fun K : TopologicalSpace.NonemptyCompacts ℝ² => polyAreaθ θ ω Θ (K : Set ℝ²))
        (polyCapClass θ ω Θ) :=
  ⟨lem623_isClosed hP.setup.ω_pos hP.setup.ω_le hP.setup.θ_lt_pi hP.angles,
    lem623_continuousOn hP⟩

end AngledSofa.Paper
