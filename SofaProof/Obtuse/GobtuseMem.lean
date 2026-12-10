import SofaProof.Obtuse.Interfaces
import SofaProof.ThreePhase.ThetaC
import SofaProof.ThreePhase.G3Mono

/-!
# The obtuse optimal sofa lies in the relaxed class `S_I`

For `0 < θ < π`, every sofa `sofaOfArm θ f` of the specification lies in the relaxed class
`S_I = S([0, θ])` of Definition 3.1.2: it is compact, contained in the strip `P = {0 ≤ y ≤ 1}`,
and for each `t ∈ [0, θ]` it is contained in the hallway `L_t` with outer corner
`outerCorner θ f t`. The proof reads the hallway form `sofaOfArm_eq_hallAt` directly and needs no
motion.

## Main statements

* `isBounded_sofaOfArm`, `isCompact_sofaOfArm`.
* `sofaOfArm_mem_classI`: `sofaOfArm θ f ∈ classI θ` for `0 < θ < π`.
* `gobtuseMem`: `Gobtuse θ ∈ classI θ` for `π/2 < θ ≤ θc` (the field `ObtuseRest.gobtuseMem`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-- For `0 < θ < π` the sofa `sofaOfArm θ f` is bounded: it lies in the first arm and in the
second arm of the final hallway. -/
theorem isBounded_sofaOfArm (h0 : 0 < θ) (hπ : θ < π) (f : ℝ → ℝ) :
    Bornology.IsBounded (sofaOfArm θ f) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  set c := ⟪outerCorner θ f θ, u (be θ)⟫
  refine isBounded_iff_forall_norm_le.2 ⟨((1 + |cos θ| + |c|) / sin θ) + 1, fun p hp => ?_⟩
  rw [sofaOfArm_eq_hallAt hs.ne'] at hp
  obtain ⟨⟨h1, h2⟩, -⟩ := hp
  rw [mem_firstArm] at h1
  have h3 : ⟪p, u (be θ)⟫ ≤ c := h2.2.2
  rw [inner_u_be] at h3
  obtain ⟨hA, hB, hC⟩ := h1
  refine norm_le_add_of_abs_coord_le ?_ (abs_le.2 ⟨by linarith, hC⟩)
  have hc1 : p 1 * cos θ ≤ |cos θ| := by
    calc p 1 * cos θ ≤ |p 1 * cos θ| := le_abs_self _
      _ = |p 1| * |cos θ| := abs_mul _ _
      _ ≤ 1 * |cos θ| := by
          gcongr; exact abs_le.2 ⟨by linarith, hC⟩
      _ = |cos θ| := one_mul _
  have hc2 : -|cos θ| ≤ p 1 * cos θ := by
    have : |p 1 * cos θ| ≤ |cos θ| := by
      rw [abs_mul]; nlinarith [abs_nonneg (cos θ), abs_le.2 ⟨(by linarith : -1 ≤ p 1), hC⟩]
    linarith [neg_abs_le (p 1 * cos θ)]
  have hcc := le_abs_self c
  have hcn := neg_abs_le c
  have hK : 0 ≤ (1 + |cos θ| + |c|) / sin θ :=
    div_nonneg (by positivity) hs.le
  rw [abs_le]
  constructor
  · have e1 : -(1 + |cos θ| + |c|) ≤ p 0 * sin θ := by linarith
    have e2 : -(1 + |cos θ| + |c|) / sin θ ≤ p 0 := by rw [div_le_iff₀ hs]; exact e1
    rw [neg_div] at e2
    linarith
  · have e1 : p 0 * sin θ ≤ 1 + |cos θ| + |c| := by linarith [abs_nonneg c]
    have e2 : p 0 ≤ (1 + |cos θ| + |c|) / sin θ := by rw [le_div_iff₀ hs]; exact e1
    linarith

theorem isCompact_sofaOfArm (h0 : 0 < θ) (hπ : θ < π) (f : ℝ → ℝ) :
    IsCompact (sofaOfArm θ f) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_sofaOfArm θ f) (isBounded_sofaOfArm h0 hπ f)

/-- **Every specification sofa `sofaOfArm θ f` lies in `S_I`** (Definition 3.1.2), for
`0 < θ < π`. -/
theorem sofaOfArm_mem_classI (h0 : 0 < θ) (hπ : θ < π) (f : ℝ → ℝ) :
    sofaOfArm θ f ∈ classI θ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  refine ⟨isCompact_sofaOfArm h0 hπ f, fun p hp => ?_, fun t ht => ⟨outerCorner θ f t, ?_⟩⟩
  · have h1 := sofaOfArm_subset_firstArm θ f hp
    rw [mem_firstArm] at h1
    exact ⟨h1.2.1, h1.2.2⟩
  · intro p hp
    rw [sofaOfArm_eq_hallAt hs] at hp
    exact mem_iInter₂.1 hp.2 t ht

/-- **`Gobtuse θ ∈ S_I`** for `π/2 < θ ≤ θc` (the field `ObtuseRest.gobtuseMem`). Both branches
of `Gobtuse` are specification sofas `sofaOfArm θ f`. -/
theorem gobtuseMem : ∀ θ, π / 2 < θ → θ ≤ θc → Gobtuse θ ∈ classI θ := by
  intro θ h1 h2
  have h0 : 0 < θ := lt_trans (by positivity) h1
  have hπ : θ < π := h2.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  unfold Gobtuse
  split_ifs
  · exact sofaOfArm_mem_classI h0 hπ _
  · exact sofaOfArm_mem_classI h0 hπ _

end AngledSofa.Obtuse
