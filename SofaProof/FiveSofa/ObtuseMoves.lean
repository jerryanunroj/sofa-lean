import SofaProof.FiveSofa.SigmaAssembly
import SofaProof.Obtuse.Main

/-!
# The obtuse five-phase sofa is a moving sofa (Theorem 13.5.4, reduction)

`SigmaData.isMovingSofa`: a sofa `sofaOfArm θ f` whose niche boundary satisfies `SigmaData`
(see `SigmaAssembly.lean`) is a moving sofa, by `isMovingSofa_sofaOfArm`.  Hence
`Obtuse.FiveMoves` follows from `SigmaData` for the five-phase constants at every angle of
`(π/2, θ₂)` (`fiveMoves_of_sigma`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set

variable {θ : ℝ} {f : ℝ → ℝ}

/-- The rotation path of a continuous arm is continuous (adapted from
`Setup.continuousOn_pathOfArm` in `Connected.lean`, which proves it for the acute arm). -/
theorem continuousOn_pathOfArm_of_continuous (hf : Continuous f) :
    ContinuousOn (pathOfArm θ f) (Icc 0 θ) := by
  have hY1 := continuous_Y1 (θ := θ) hf
  have hY2 := continuous_Y2 (θ := θ) hf
  have e : pathOfArm θ f = fun t =>
      !₂[Y1 θ f t * cos (-t) - Y2 θ f t * sin (-t), Y1 θ f t * sin (-t) + Y2 θ f t * cos (-t)] -
        !₂[tan (θ / 2), 1] := by
    funext t
    have : outerCorner θ f t = !₂[Y1 θ f t, Y2 θ f t] := by
      ext i; fin_cases i <;> rfl
    rw [pathOfArm, this, rotation_apply_coord, Real.Angle.cos_coe, Real.Angle.sin_coe]
  rw [e]
  exact Continuous.continuousOn (by fun_prop)

theorem SigmaData.isMovingSofa {φ ψ a b : ℝ} (D : SigmaData θ f φ ψ a b) :
    ∃ m, IsMovingSofa θ (sofaOfArm θ f) m :=
  isMovingSofa_sofaOfArm D.h0.le (continuousOn_pathOfArm_of_continuous D.hf) D.isConnected

/-- `SigmaData` for the five-phase constants at the angle `θ`. -/
def ObtuseSigma (θ : ℝ) : Prop :=
  ∃ a b, SigmaData θ (obtuseFivePhaseArm θ (obtuseFivePhaseConstants θ).1
    (obtuseFivePhaseConstants θ).2.1 (obtuseFivePhaseConstants θ).2.2)
    (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1 a b

/-- **`Obtuse.FiveMoves` from the niche-boundary data.** -/
theorem fiveMoves_of_sigma (h : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ) :
    Obtuse.FiveMoves := by
  intro θ h0 h1
  obtain ⟨a, b, D⟩ := h θ h0 h1
  exact D.isMovingSofa

end FiveSofa

end AngledSofa
