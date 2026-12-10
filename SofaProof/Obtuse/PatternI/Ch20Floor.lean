import SofaProof.Obtuse.PatternI.Thm2094
import SofaProof.ThreeSofa.Floor
import SofaProof.ThreeSofa.Params
import SofaProof.FiveSofa.ObtuseMoves
import SofaProof.Theta3.Gap

/-!
# A floor point of `G_θ`

The proof of Theorem 20.9.4 uses a point of `G_θ` on the floor `y = 0` (the floor contacts of
the candidate, Proposition 13.3.5). We supply one.

* On the three-phase range `θ₂ ≤ θ ≤ θc`, with no further hypotheses: the left end
  `E_D(0) = (τ − g(0), 0)` of the base of the niche lies in the three-phase sofa
  (`ThreeSofa.Hyp.ED_mem`). It uses (T1), (T2) and `θ ≤ 5π/6`. These hold because
  `θc < β = arccos(−3/4)` (Theorem 13.6.1(e) and `Theta3.θc_lt_β'`).
* On the five-phase range `π/2 < θ < θ₂`: the same point `E_D(0)` of the niche boundary `Σ`,
  from the curve facts `FiveSofa.ObtuseSigma θ` of Theorem 13.5.4. That input is already an
  input of the assembly (`obtuseSigma`).

## Main statements

* `three_floor`: the three-phase floor point.
* `five_floor`: the five-phase floor point from `ObtuseSigma`.
* `gobtuse_floor`: `∃ p ∈ Gobtuse θ, p 1 = 0` for `π/2 < θ ≤ θc`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa

/-- On `[θ₂, θc]` the three-phase sofa `G_θ` has a point on the floor. -/
theorem three_floor {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) : ∃ p ∈ Gobtuse θ, p 1 = 0 := by
  have hβ : θ ≤ Theta3.β := hc.trans (Theta3.θc_lt_β' ThreePhaseMatch.g3StrictAnti).le
  have hθ := ThreeSofa.mem_range_of_le h2 hβ
  obtain ⟨hgt, hlt, -⟩ := ThreePhaseMatch.mem_range_bounds hθ
  have hs := ThreePhaseMatch.threePhaseAngle_spec hgt hlt
  have H : ThreeSofa.Hyp θ (threePhaseAngle θ) := ⟨hgt, hlt, hs⟩
  obtain ⟨h1, h1'⟩ := ThreeSofa.T1_of_mem hθ h2 hs
  have hT2 := ThreeSofa.T2_of_le_β h2 hβ hs
  have h56 : θ ≤ 5 * π / 6 := by linarith [Theta3.β_le, pi_lt_d2]
  rw [Gobtuse_of_le h2]
  exact ⟨_, H.ED_mem h1 h1' hT2 h56, by simp⟩

/-- On `(π/2, θ₂)` the five-phase sofa `G_θ` has a point on the floor, given the curve facts of
Theorem 13.5.4 (`FiveSofa.ObtuseSigma`). -/
theorem five_floor {θ : ℝ} (h2 : θ < θ₂) (hσ : FiveSofa.ObtuseSigma θ) :
    ∃ p ∈ Gobtuse θ, p 1 = 0 := by
  obtain ⟨a, b, D⟩ := hσ
  rw [Gobtuse_of_lt h2, obtuseFivePhaseSofa]
  set f := obtuseFivePhaseArm θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1
    (obtuseFivePhaseConstants θ).2.2
  set p := FiveSofa.pt (FiveSofa.ED1 θ f 0) (FiveSofa.ED2 θ f 0)
  have hp : p ∈ FiveSofa.SigmaData.ΓL θ f (obtuseFivePhaseConstants θ).1
      (obtuseFivePhaseConstants θ).2.1 :=
    Or.inl ⟨0, ⟨le_rfl, D.hψ.le⟩, rfl⟩
  obtain ⟨hpa, hp1, hpw⟩ := D.ΓL_facts hp
  refine ⟨p, ?_, by simp [p, FiveSofa.ED2_zero_gen]⟩
  rw [FiveSofa.mem_sofaOfArm_iff' D.h0 D.hs.ne' D.hf]
  exact ⟨D.rect _ hpa _ hp1, hpw⟩

/-- **A floor point of `G_θ`** for `π/2 < θ ≤ θc`, given the five-phase curve facts below
`θ₂`. -/
theorem gobtuse_floor (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ p ∈ Gobtuse θ, p 1 = 0 := by
  intro θ h0 hc
  rcases lt_or_ge θ θ₂ with h | h
  · exact five_floor h (hσ θ h0 h)
  · exact three_floor h hc

end AngledSofa.Obtuse.PatternI
