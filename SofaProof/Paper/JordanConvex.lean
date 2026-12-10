import SofaProof.Paper.JordanCurve

/-!
# The complement of a compact convex set in the plane

The complement of a nonempty compact convex set `K ⊂ ℝ²` is connected and unbounded
(`Jordan.isConnected_compl_convex`): every point outside `K` lies in an open half-plane missing
`K` (Hahn–Banach), and every such half-plane meets the far region `outSquare R`, which is
connected.
-/

noncomputable section

namespace AngledSofa.Jordan

open Real Set Filter Topology Bornology Metric
open Sofa hiding toC norm_toC toC_re toC_im
open AngledSofa.Wind

/-- **The complement of a nonempty compact convex set in the plane is connected.** -/
theorem isConnected_compl_convex {K : Set ℝ²} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hne : K.Nonempty) : IsConnected Kᶜ := by
  obtain ⟨R, hR⟩ := exists_outSquare_disjoint hKc.isBounded
  have hsub : outSquare R ⊆ Kᶜ := fun p hp hpK => Set.disjoint_left.1 hR hpK hp
  obtain ⟨x0, hx0⟩ := outSquare_nonempty R
  have key : Kᶜ ⊆ connectedComponentIn Kᶜ x0 := by
    intro p hp
    obtain ⟨f, u, hfK, hfp⟩ := geometric_hahn_banach_closed_point hK hKc.isClosed hp
    set Hs : Set ℝ² := {z | u < f z}
    have hHc : Convex ℝ Hs := (convex_Ioi u).linear_preimage f.toLinearMap
    have hHK : Hs ⊆ Kᶜ := fun z hz hzK => lt_asymm (hfK z hzK) hz
    obtain ⟨a, ha⟩ := hne
    have hmeet : (Hs ∩ outSquare R).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hem
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_of_disjoint_outSquare hem)
      set v := p - a
      have hfv : 0 < f v := by simp only [v, map_sub]; linarith [hfK a ha]
      have hv : 0 < ‖v‖ := norm_pos_iff.2 fun h => by rw [h, map_zero] at hfv; exact lt_irrefl _ hfv
      set t := (|C| + ‖p‖ + 1) / ‖v‖
      have ht : 0 ≤ t := div_nonneg (by positivity) hv.le
      have hz : p + t • v ∈ Hs := by
        show u < f (p + t • v)
        rw [map_add, map_smul, smul_eq_mul]
        nlinarith
      have h1 := hC _ hz
      have h2 : ‖t • v‖ ≤ ‖p + t • v‖ + ‖p‖ := by
        have := norm_sub_le (p + t • v) p
        rwa [add_sub_cancel_left] at this
      rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hv.ne'] at h2
      linarith [le_abs_self C]
    obtain ⟨w, hwH, hwO⟩ := hmeet
    have hpre : IsPreconnected (Hs ∪ outSquare R) :=
      hHc.isPreconnected.union w hwH hwO (isPreconnected_outSquare R)
    exact hpre.subset_connectedComponentIn (Or.inr hx0) (union_subset hHK hsub) (Or.inl hfp)
  have hc : connectedComponentIn Kᶜ x0 = Kᶜ :=
    (connectedComponentIn_subset _ _).antisymm key
  exact ⟨⟨x0, hsub hx0⟩, hc ▸ isPreconnected_connectedComponentIn⟩

/-- The complement of a bounded set in the plane is unbounded. -/
theorem not_isBounded_compl {K : Set ℝ²} (hK : IsBounded K) : ¬ IsBounded Kᶜ := by
  obtain ⟨R, hR⟩ := exists_outSquare_disjoint hK
  exact not_isBounded_of_outSquare_subset fun p hp hpK => Set.disjoint_left.1 hR hpK hp

end AngledSofa.Jordan
