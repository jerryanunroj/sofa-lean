import SofaStatement.Tests
import SofaStatement.MainTheorem

/-!
# Normalization of the moving-sofa problem

The manuscript allows an initial translation of a compact connected set.
The Lean motion predicate starts at the identity on an already placed closed set.
Every point must pass through the intersection of the two closed arms. This gives
a uniform bound on the starting set and proves compactness for every admissible angle.
-/

noncomputable section
namespace AngledSofa
open MeasureTheory Real Set
open scoped unitInterval ENNReal

theorem IsMovingSofa.continuous_point {θ : ℝ} {s : Set ℝ²} {m : I → E(2)}
    (h : IsMovingSofa θ s m) (p : ℝ²) : Continuous fun t => m t p := by
  have hc := continuous_induced_rng.mp h.continuous
  have hd := (ContinuousAffineMap.decompLinearIsometryEquiv ℝ ℝ ℝ² ℝ²).continuous.comp hc
  have h0 : Continuous (fun t => m t 0) := hd.fst
  have h1 : Continuous (fun t => (m t).toAffineIsometry.toContinuousAffineMap.contLinear p) :=
    continuous_clm_apply.mp hd.snd p
  have he : ∀ t, (m t).toAffineIsometry.toContinuousAffineMap.contLinear p = m t p - m t 0 :=
    fun t => by simpa using ((m t).toAffineIsometry.toContinuousAffineMap).contLinear_map_vsub p 0
  simpa only [he, Pi.add_def, sub_add_cancel] using h1.add h0

theorem IsMovingSofa.passes_corner {θ : ℝ} {s : Set ℝ²} {m : I → E(2)}
    (h : IsMovingSofa θ s m) {p : ℝ²} (hp : p ∈ s) :
    ∃ t, m t p ∈ cornerRhombus θ := by
  have hc := h.continuous_point p
  have h0 : m 0 p ∈ firstArm θ := by rw [h.zero]; exact h.initial hp
  have h1 : m 1 p ∈ secondArm θ := h.final ⟨p, hp, rfl⟩
  obtain ⟨t, -, ht⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ (α := I))
    _ _ ((isClosed_firstArm θ).preimage hc) ((isClosed_secondArm θ).preimage hc)
    (fun t _ => h.subset_hallway t ⟨p, hp, rfl⟩)
    ⟨0, mem_univ _, h0⟩ ⟨1, mem_univ _, h1⟩
  exact ⟨t, ht⟩

theorem IsMovingSofa.isCompact {θ : ℝ} {s : Set ℝ²} {m : I → E(2)}
    (h : IsMovingSofa θ s m) (h₀ : 0 < θ) (h₁ : θ < π) : IsCompact s := by
  have hsq : IsCompact unitSquare := by
    rw [unitSquare, ← OrthonormalBasis.coe_toBasis]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.parallelepiped.isCompact
  have hr : IsCompact (cornerRhombus θ) := by
    rw [← shear_image_unitSquare (sin_pos_of_pos_of_lt_pi h₀ h₁).ne']
    exact hsq.image (shear θ).continuous_of_finiteDimensional
  obtain ⟨C, hC⟩ := hr.exists_bound_of_continuousOn continuous_id'.continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn (h.continuous_point 0).continuousOn
  refine (isCompact_closedBall (0 : ℝ²) (C + D)).of_isClosed_subset h.isClosed ?_
  intro p hp
  obtain ⟨t, ht⟩ := h.passes_corner hp
  rw [Metric.mem_closedBall, ← (m t).isometry.dist_eq p 0]
  exact (dist_triangle _ 0 _).trans (add_le_add (by simpa using hC _ ht)
    (by simpa using hD t (mem_univ _)))

theorem IsMovingSofa.toPaper {θ : ℝ} {s : Set ℝ²} {m : I → E(2)}
    (h : IsMovingSofa θ s m) (h₀ : 0 < θ) (h₁ : θ < π) : IsPaperSofa θ s := by
  refine ⟨h.isConnected.nonempty, h.isCompact h₀ h₁, h.isConnected, 0, m, ?_⟩
  simpa using h

theorem volume_translate (s : Set ℝ²) (v : ℝ²) : volume ((fun z => z + v) '' s) = volume s := by
  have he : (fun z => z + v) '' s = (fun z => z + -v) ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hz
      exact ⟨z + -v, hz, by simp⟩
  rw [he, measure_preimage_add_right]

theorem paperConstant_eq_sofaConstant {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) :
    paperConstant θ = sofaConstant θ := by
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    obtain ⟨-, -, -, v, m, hm⟩ := hs
    exact (volume_translate s v).symm.trans_le hm.volume_le_sofaConstant
  · refine iSup₂_le fun s hs => ?_
    obtain ⟨m, hm⟩ := hs
    exact le_iSup₂ (α := ℝ≥0∞) s (hm.toPaper h₀ h₁)

/-- A change of starting position preserves exact congruence to any candidate. -/
theorem congruent_translate_iff (s u : Set ℝ²) (v : ℝ²) :
    (∃ g : E(2), (fun z => z + v) '' s = g '' u) ↔ ∃ g : E(2), s = g '' u := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.trans (AffineIsometryEquiv.vaddConst ℝ (-v)), ?_⟩
    rw [AffineIsometryEquiv.coe_trans]
    change s = (fun z => g z + -v) '' u
    rw [← image_image (fun z : ℝ² => z + -v) g u, ← hg, image_image]
    change s = (fun z => z + v + -v) '' s
    simp
  · rintro ⟨g, rfl⟩
    exact ⟨g.trans (AffineIsometryEquiv.vaddConst ℝ v), image_image _ _ _⟩

end AngledSofa
