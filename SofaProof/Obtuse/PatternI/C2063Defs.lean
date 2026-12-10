import SofaProof.Obtuse.PatternI.C2076Thm2063
import SofaProof.Obtuse.PatternI.Ch20Ext
import SofaProof.Obtuse.PatternI.C2076Exp2023Poly

/-!
# Theorem 20.6.3: the one-sided variations from the side analysis and the layer limits

The proof of Theorem 20.6.3 obtains `V'_-(1) = L_e` and `V'_+(1) = L_e + L_z` in two steps.

* **The layer limits** ("The speed of the boundary"): "Fix `o ∈ int K`. [...] Consequently the
  polar area element of the added or removed layer, divided by `|d − 1|`, tends to
  `w(n) dH¹(p)`. The uniform bounds permit dominated convergence after restricting this layer to
  the complement of the fixed niche, once we determine which side of `p` survives on almost
  every ray." [...] "The floor has speed zero". So `V'_+(1)` is at least the length of the
  boundary points above the floor whose outer side survives on the ray from `o`, and `V'_-(1)` is
  at most the length of those whose inner side survives. These are the open Props
  `LayerOut2063` and `LayerIn2063`.
* **Which side survives?** "Away from `cl N` both sides survive, and in `N` neither does."
  (proved here: `N` is open). At marginal points: "Fix a direction `v` with `n · v > 0`. [...]
  This contradicts `n · v > 0`. If `n · v < 0`, [...] `p + εv ∈ W(u + λε)` for all sufficiently
  small `ε > 0`. Taking `v = e` and `v = −e` shows that only the outer side survives at marginal
  points." This is `Side2063`; its printed proof rests on Lemma 20.6.2.

Here we prove `Outer2063` from `Side2063` and `LayerOut2063` (`outer2063_of`), and `Inner2063`
from `Side2063` and `LayerIn2063` (`inner2063_of`).

## Main definitions

* `outSide θ K o`, `inSide θ K o`: the points of `Γ* = ∂K ∩ {z₂ > 0}` whose outer side survives
  on the ray from `o` (eventually off `N`), and those whose inner side survives (not eventually
  in `N`).
* `Side2063`, `LayerOut2063`, `LayerIn2063`: the open steps.

## Main statements

* `outer2063_of : Side2063 → LayerOut2063 → Outer2063`.
* `inner2063_of : Side2063 → LayerIn2063 → Inner2063`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

/-- The points of `Γ* = ∂K ∩ {z₂ > 0}` at which the outer side survives on the ray from `o`:
`p + s (p − o) ∉ N` for all small `s > 0` (proof of Theorem 20.6.3, "Which side survives?"). -/
def outSide (θ : ℝ) (K : Set ℝ²) (o : ℝ²) : Set ℝ² :=
  {p | p ∈ frontier K ∧ 0 < p 1 ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • (p - o) ∉ nicheI θ K}

/-- The points of `Γ* = ∂K ∩ {z₂ > 0}` at which the inner side survives on the ray from `o`:
it is not true that `p − s (p − o) ∈ N` for all small `s > 0` (proof of Theorem 20.6.3,
"Which side survives?"). -/
def inSide (θ : ℝ) (K : Set ℝ²) (o : ℝ²) : Set ℝ² :=
  {p | p ∈ frontier K ∧ 0 < p 1 ∧ ¬ ∀ᶠ s in 𝓝[>] (0 : ℝ), p - s • (p - o) ∈ nicheI θ K}

/-- **Which side survives at marginal points** (proof of Theorem 20.6.3): "Take a marginal point
as in Lemma 20.6.2. All active parameters are interior since `p₂ > 0`. Fix a direction `v` with
`n · v > 0`. If `p + εv ∈ W(u_ε)` along a sequence `ε ↓ 0`, [...] This contradicts `n · v > 0`.
If `n · v < 0`, fix any active `u`. [...] Differentiability of `q` and continuity of the wall
normals give `p + εv ∈ W(u + λε)` for all sufficiently small `ε > 0`."

For `H¹`-a.e. marginal point `p` there is an outer normal `n = u_ν` at `p` such that
`p + εv ∉ N` for small `ε > 0` when `n · v > 0`, and `p + εv ∈ N` for small `ε > 0` when
`n · v < 0`. The hypotheses are those of Lemma 20.6.2. -/
def Side2063 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    1 / sin θ < floorLen K →
    ∀ᵐ p ∂(Measure.hausdorffMeasure 1).restrict (Zset θ K), ∃ ν : ℝ, p ∈ edge K ν ∧
      ∀ v : ℝ², (0 < ⟪v, u ν⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • v ∉ nicheI θ K) ∧
        (⟪v, u ν⟫ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • v ∈ nicheI θ K)

/-- **The outward layer** (proof of Theorem 20.6.3, "The speed of the boundary"): "Fix
`o ∈ int K`. [...] Consequently the polar area element of the added or removed layer, divided by
`|d − 1|`, tends to `w(n) dH¹(p)`. The uniform bounds permit dominated convergence after
restricting this layer to the complement of the fixed niche, once we determine which side of `p`
survives on almost every ray." Here `w = 1` above the floor, so the rays on which the outer side
survives contribute at least their length to `V'_+(1)`: for every `c` below the length of
`outSide θ K o`, `V(d) − V(1) ≥ c (d − 1)` for all `d > 1` close to `1`. Stated for some
`o ∈ int K`, with the standing hypotheses of Section 20.6. -/
def LayerOut2063 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    areaI θ K = muI θ → 1 / sin θ < floorLen K → ∃ o ∈ interior K,
    ∀ c : ℝ≥0∞, c < Measure.hausdorffMeasure 1 (outSide θ K o) →
      ∀ᶠ d in 𝓝[>] (1 : ℝ), c * ENNReal.ofReal (d - 1) ≤ Vd θ K d - Vd θ K 1

/-- **The inward layer** (proof of Theorem 20.6.3, "The speed of the boundary"): the same
dominated convergence for `d ↑ 1`. "The floor has speed zero", and on a ray whose inner side does
not survive the removed layer eventually lies in `N`; so for every `c` above the length of
`inSide θ K o`, `V(1) − V(d) ≤ c (1 − d)` for all `d < 1` close to `1`. Stated for some
`o ∈ int K`, with the standing hypotheses of Section 20.6. -/
def LayerIn2063 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    areaI θ K = muI θ → 1 / sin θ < floorLen K → ∃ o ∈ interior K,
    ∀ c : ℝ≥0∞, Measure.hausdorffMeasure 1 (inSide θ K o) < c →
      ∀ᶠ d in 𝓝[<] (1 : ℝ), Vd θ K 1 - Vd θ K d ≤ c * ENNReal.ofReal (1 - d)

namespace T2063

variable {θ : ℝ} {K : Set ℝ²}

theorem measurableSet_Zset (θ : ℝ) (K : Set ℝ²) : MeasurableSet (Zset θ K) := by
  refine (isClosed_frontier.measurableSet.inter ?_).inter
    (isClosed_closure.measurableSet.diff (isOpen_nicheI θ K).measurableSet)
  exact (isOpen_lt continuous_const (by fun_prop)).measurableSet

theorem disjoint_Eset_Zset (θ : ℝ) (K : Set ℝ²) : Disjoint (Eset θ K) (Zset θ K) := by
  rw [Set.disjoint_left]
  rintro p ⟨-, hp⟩ ⟨-, hc, -⟩
  exact hp hc

/-- A point of the interior lies strictly below every supporting line. -/
theorem inner_lt_of_mem_interior (hK : IsCompact K) {o p : ℝ²} (ho : o ∈ interior K) {ν : ℝ}
    (hp : p ∈ edge K ν) : ⟪o, u ν⟫ < ⟪p, u ν⟫ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ho)
  have hq : o + (ε / 2) • u ν ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith)
  have h1 := le_supportFn hK hq ν
  have h2 : ⟪p, u ν⟫ = supportFn K ν := hp.2
  rw [inner_add_left, real_inner_smul_left, inner_u_u] at h1
  linarith

/-- The ray `s ↦ p + s w` tends to `p` as `s ↓ 0`. -/
theorem tendsto_ray (p w : ℝ²) :
    Tendsto (fun s : ℝ => p + s • w) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
  have : Tendsto (fun s : ℝ => p + s • w) (𝓝 (0 : ℝ)) (𝓝 (p + (0 : ℝ) • w)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
  rw [zero_smul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The bad set of `Side2063` is null. -/
theorem side_bad_null (hS : Side2063) (h0 : π / 2 < θ) (h1 : θ ≤ θc) (hK : IsCapI θ K)
    (hg : IsGrounded K) (hlen : 1 / sin θ < floorLen K) :
    Measure.hausdorffMeasure 1 (Zset θ K ∩ {p | ¬ ∃ ν : ℝ, p ∈ edge K ν ∧
      ∀ v : ℝ², (0 < ⟪v, u ν⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • v ∉ nicheI θ K) ∧
        (⟪v, u ν⟫ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • v ∈ nicheI θ K)}) = 0 := by
  have h := hS θ h0 h1 K hK hg hlen
  rw [ae_iff, Measure.restrict_apply' (measurableSet_Zset θ K)] at h
  rw [inter_comm]
  exact h

end T2063

open T2063 in
/-- **The outward variation** of Theorem 20.6.3 from the side analysis and the layer limit:
"Away from `cl N` both sides survive [...] only the outer side survives at marginal points", so
the exposed and the marginal contact both lie in `outSide`, up to a null set. -/
theorem outer2063_of (hS : Side2063) (hL : LayerOut2063) : Outer2063 := by
  intro θ h0 h1 K hK hg harea hlen c hc
  obtain ⟨o, ho, hlay⟩ := hL θ h0 h1 K hK hg harea hlen
  refine hlay c (hc.trans_le ?_)
  set P : ℝ² → Prop := fun p => ∃ ν : ℝ, p ∈ edge K ν ∧
      ∀ v : ℝ², (0 < ⟪v, u ν⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • v ∉ nicheI θ K) ∧
        (⟪v, u ν⟫ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • v ∈ nicheI θ K) with hP
  have hnull : Measure.hausdorffMeasure 1 (Zset θ K ∩ {p | ¬ P p}) = 0 :=
    side_bad_null hS h0 h1 hK hg hlen
  have hsub : Eset θ K ∪ Zset θ K ⊆ outSide θ K o ∪ (Zset θ K ∩ {p | ¬ P p}) := by
    rintro p (⟨⟨hpf, hp1⟩, hpc⟩ | hpZ)
    · refine Or.inl ⟨hpf, hp1, ?_⟩
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • (p - o) ∈ (closure (nicheI θ K))ᶜ :=
        tendsto_ray p (p - o) (isClosed_closure.isOpen_compl.mem_nhds hpc)
      filter_upwards [hev] with s hs hN
      exact hs (subset_closure hN)
    · by_cases hPp : P p
      · obtain ⟨ν, hν, hside⟩ := hPp
        obtain ⟨⟨hpf, hp1⟩, -⟩ := hpZ
        refine Or.inl ⟨hpf, hp1, ?_⟩
        refine (hside (p - o)).1 ?_
        have := inner_lt_of_mem_interior hK.isCompact ho hν
        rw [inner_sub_left]; linarith
      · exact Or.inr ⟨hpZ, hPp⟩
  calc Measure.hausdorffMeasure 1 (Eset θ K) + Measure.hausdorffMeasure 1 (Zset θ K)
      = Measure.hausdorffMeasure 1 (Eset θ K ∪ Zset θ K) :=
        (measure_union (disjoint_Eset_Zset θ K) (measurableSet_Zset θ K)).symm
    _ ≤ Measure.hausdorffMeasure 1 (outSide θ K o ∪ (Zset θ K ∩ {p | ¬ P p})) :=
        measure_mono hsub
    _ ≤ Measure.hausdorffMeasure 1 (outSide θ K o) +
          Measure.hausdorffMeasure 1 (Zset θ K ∩ {p | ¬ P p}) := measure_union_le _ _
    _ = Measure.hausdorffMeasure 1 (outSide θ K o) := by rw [hnull, add_zero]

open T2063 in
/-- **The inward variation** of Theorem 20.6.3 from the side analysis and the layer limit:
"in `N` neither [side survives] [...] only the outer side survives at marginal points", so the
points whose inner side survives lie in the exposed set `Γ* ∖ cl N`, up to a null set. -/
theorem inner2063_of (hS : Side2063) (hL : LayerIn2063) : Inner2063 := by
  intro θ h0 h1 K hK hg harea hlen c hc
  obtain ⟨o, ho, hlay⟩ := hL θ h0 h1 K hK hg harea hlen
  refine hlay c (lt_of_le_of_lt ?_ hc)
  set P : ℝ² → Prop := fun p => ∃ ν : ℝ, p ∈ edge K ν ∧
      ∀ v : ℝ², (0 < ⟪v, u ν⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • v ∉ nicheI θ K) ∧
        (⟪v, u ν⟫ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • v ∈ nicheI θ K) with hP
  have hnull : Measure.hausdorffMeasure 1 (Zset θ K ∩ {p | ¬ P p}) = 0 :=
    side_bad_null hS h0 h1 hK hg hlen
  have hsub : inSide θ K o ⊆ Eset θ K ∪ (Zset θ K ∩ {p | ¬ P p}) := by
    rintro p ⟨hpf, hp1, hin⟩
    by_cases hpc : p ∈ closure (nicheI θ K)
    · by_cases hpN : p ∈ nicheI θ K
      · exfalso
        apply hin
        have := tendsto_ray p (-(p - o)) ((isOpen_nicheI θ K).mem_nhds hpN)
        filter_upwards [this] with s hs
        change p + s • -(p - o) ∈ nicheI θ K at hs
        rwa [smul_neg, ← sub_eq_add_neg] at hs
      · refine Or.inr ⟨⟨⟨hpf, hp1⟩, hpc, hpN⟩, ?_⟩
        rintro ⟨ν, hν, hside⟩
        apply hin
        have hlt : ⟪-(p - o), u ν⟫ < 0 := by
          have := inner_lt_of_mem_interior hK.isCompact ho hν
          rw [inner_neg_left, inner_sub_left]; linarith
        filter_upwards [(hside (-(p - o))).2 hlt] with s hs
        rwa [smul_neg, ← sub_eq_add_neg] at hs
    · exact Or.inl ⟨⟨hpf, hp1⟩, hpc⟩
  calc Measure.hausdorffMeasure 1 (inSide θ K o)
      ≤ Measure.hausdorffMeasure 1 (Eset θ K ∪ (Zset θ K ∩ {p | ¬ P p})) := measure_mono hsub
    _ ≤ Measure.hausdorffMeasure 1 (Eset θ K) +
          Measure.hausdorffMeasure 1 (Zset θ K ∩ {p | ¬ P p}) := measure_union_le _ _
    _ = Measure.hausdorffMeasure 1 (Eset θ K) := by rw [hnull, add_zero]

end AngledSofa.Obtuse.PatternI.C2076
