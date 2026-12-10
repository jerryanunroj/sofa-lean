import SofaProof.Acute.Reduction

/-!
# Lemma 5.4.2: the upper boundary of an ω-cap

**Lemma 5.4.2.** `δK` is connected, and `K \ δK` is the interior of `K` relative to `Υ`. In
particular, if `p ∈ δK` then every neighborhood of `p` meets `Υ \ K`.

Here `K` is an ω-cap (`Acute.IsCapθ θ ω K`, Definition 5.3.1) under the standing assumptions
`0 < ω ≤ θ ≤ π/2` of Part II (`Acute.Setup θ ω`), `δK = Acute.upperBdryθ θ ω K`
(Definition 5.4.1) and `Υ = Acute.fanθ θ ω`. The interior of `K` relative to `Υ` is the set of
`z ∈ K` having a neighborhood `U` with `U ∩ Υ ⊆ K` (`relInteriorIn`).

This is the angled form of Baek's Propositions 2.5.1 and 2.5.2 (sofa-formal's
`Sofa.IsCap.upperBdry_eq_relFrontier` and `Sofa.IsCap.isConnected_upperBdry`).

## Proof (as printed)

* `δK` is a union of edges over an interval of normals, hence connected
  (`Sofa.isPreconnected_biUnion_edge`).
* Inside `Υ` the only constraints on `K` are `p · u_φ ≤ h_K(φ)`, `φ ∈ J`. At a point of
  `K \ δK` all of them are strict, uniformly by compactness of `J`
  (`Acute.IsCapθ.exists_ball_of_not_mem_edges`).
* Conversely, for `z ∈ e_K(φ)` with `φ ∈ [α(0), β(ω)]`, the ray `z + λ u_φ` stays in `Υ`
  (`Acute.Setup.add_smul_u_mem_fanθ`) and leaves `K` for every `λ > 0`.

## Main statements

* `Acute.IsCapθ.isConnected_upperBdryθ`, `Acute.IsCapθ.sdiff_upperBdryθ_eq`,
  `Acute.IsCapθ.frequently_fan_not_mem`; together `Acute.lem542`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa Filter Topology
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-- The interior of `K` relative to a set `Υ`: the points of `K` with a neighborhood `U` such
that `U ∩ Υ ⊆ K`. -/
def relInteriorIn (Υ K : Set ℝ²) : Set ℝ² := {z ∈ K | ∃ U ∈ 𝓝 z, U ∩ Υ ⊆ K}

namespace IsCapθ

variable (hs : Setup θ ω) (hK : IsCapθ θ ω K)
include hs hK

/-- **Lemma 5.4.2**, first assertion: `δK` is connected. -/
theorem isConnected_upperBdryθ : IsConnected (upperBdryθ θ ω K) := by
  refine ⟨?_, isPreconnected_biUnion_edge hK.isCompact hK.convex hK.nonempty _ _⟩
  obtain ⟨z, hz⟩ := edge_nonempty hK.isCompact hK.nonempty (π / 2)
  exact ⟨z, edge_subset_upperBdryθ hs.pi_div_two_mem_Icc hz⟩

/-- A point of `δK` can be pushed out of `K` inside `Υ` by arbitrarily small moves. -/
theorem exists_fan_not_mem_of_mem_upperBdryθ {z : ℝ²} (hz : z ∈ upperBdryθ θ ω K) {m : ℝ}
    (hm : 0 < m) : ∃ q ∈ fanθ θ ω, dist q z < m ∧ q ∉ K := by
  obtain ⟨φ, hφ, hzφ⟩ := mem_iUnion₂.1 hz
  refine ⟨z + (m / 2) • u φ,
    hs.add_smul_u_mem_fanθ (hK.subset_fanθ hzφ.1) hφ (by positivity), ?_,
    add_smul_u_not_mem hK.isCompact hzφ (by positivity)⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  linarith

/-- **Lemma 5.4.2**, second assertion: `K \ δK` is the interior of `K` relative to `Υ`. -/
theorem sdiff_upperBdryθ_eq : K \ upperBdryθ θ ω K = relInteriorIn (fanθ θ ω) K := by
  ext z
  constructor
  · rintro ⟨hzK, hzδ⟩
    have hne : ∀ φ ∈ capJ θ ω, z ∉ edge K φ := fun φ hφ hzt =>
      hzδ (edge_subset_upperBdryθ (capJ_subset_Icc hs hφ) hzt)
    obtain ⟨m, hm, hball⟩ := hK.exists_ball_of_not_mem_edges hs hzK hne
    exact ⟨hzK, Metric.ball z m, Metric.ball_mem_nhds z hm, fun q hq => hball q hq.2 hq.1⟩
  · rintro ⟨hzK, U, hU, hUK⟩
    refine ⟨hzK, fun hzδ => ?_⟩
    obtain ⟨m, hm, hmU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨q, hq, hqd, hqK⟩ := exists_fan_not_mem_of_mem_upperBdryθ hs hK hzδ hm
    exact hqK (hUK ⟨hmU hqd, hq⟩)

/-- **Lemma 5.4.2**, last assertion: if `p ∈ δK` then every neighborhood of `p` meets
`Υ \ K`. -/
theorem frequently_fan_not_mem {p : ℝ²} (hp : p ∈ upperBdryθ θ ω K) {U : Set ℝ²}
    (hU : U ∈ 𝓝 p) : (U ∩ (fanθ θ ω \ K)).Nonempty := by
  obtain ⟨m, hm, hmU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨q, hq, hqd, hqK⟩ := exists_fan_not_mem_of_mem_upperBdryθ hs hK hp hm
  exact ⟨q, hmU hqd, hq, hqK⟩

end IsCapθ

/-- **Lemma 5.4.2.** Let `0 < ω ≤ θ ≤ π/2` and let `K` be an ω-cap. Then `δK` is connected,
`K \ δK` is the interior of `K` relative to `Υ`, and every neighborhood of a point of `δK`
meets `Υ \ K`. -/
theorem lem542 (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    IsConnected (upperBdryθ θ ω K) ∧
      K \ upperBdryθ θ ω K = relInteriorIn (fanθ θ ω) K ∧
      ∀ p ∈ upperBdryθ θ ω K, ∀ U ∈ 𝓝 p, (U ∩ (fanθ θ ω \ K)).Nonempty :=
  ⟨hK.isConnected_upperBdryθ hs, hK.sdiff_upperBdryθ_eq hs,
    fun _ hp _ hU => hK.frequently_fan_not_mem hs hp hU⟩

end AngledSofa.Acute
