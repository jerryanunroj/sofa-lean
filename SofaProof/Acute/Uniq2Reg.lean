import SofaProof.Acute.UniqMain
import SofaProof.Acute.Uniq2RegOne
import SofaProof.Acute.Uniq2RegFive

/-!
# Corollary 12.4.3: `G_θ` is regularly closed

`cor1243Reg_of` discharges the named input `Cor1243Reg` of Theorem 12.5.1, from the parameter
claims `AcuteParameters` (which give `FivePhaseSpec` for the selected five-phase constants).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set

/-- **Corollary 12.4.3** (first claim): for `0 < θ ≤ π/2`, `G_θ` is regularly closed. -/
theorem cor1243Reg_of (pa : AcuteParameters) : Cor1243Reg := by
  intro θ h0 h1
  rcases le_or_gt θ φStar with hφ | hφ
  · rw [G_of_le hφ]
    exact OnePhase.closure_interior_onePhaseSofa h0 hφ
  · rw [G_of_lt hφ]
    exact FiveSofa.RA.closure_interior_fivePhaseSofa_of_spec hφ h1
      (fivePhaseSpec_fivePhaseConstants pa hφ h1)

end AngledSofa.Acute
