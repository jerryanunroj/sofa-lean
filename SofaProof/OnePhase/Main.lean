import SofaProof.OnePhase.Connected
import SofaProof.OnePhase.Area

/-!
# The one-phase sofa: the lower bound of Theorem 8.1.3

For `0 < θ ≤ φ*` the one-phase sofa `S_θ` is a moving sofa in the hallway of angle `θ`
(`onePhaseSofa_isMovingSofa`) and has area `A₁(θ)` (`volume_onePhaseSofa`).  Together they give
`A₁(θ) ≤ α_max(θ)`, the lower-bound half of Theorem 8.1.3.
-/

namespace AngledSofa

namespace OnePhase

open MeasureTheory

/-- **Theorem 8.1.3** (construction): for `0 < θ ≤ φ*`, the one-phase sofa is a moving sofa
of area `A₁(θ)`. -/
theorem onePhaseSofa_spec (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ φStar) :
    (∃ m, IsMovingSofa θ (onePhaseSofa θ) m) ∧
      volume (onePhaseSofa θ) = ENNReal.ofReal (A₁ θ) :=
  ⟨onePhaseSofa_isMovingSofa θ h0 h1, volume_onePhaseSofa θ h0 h1⟩

end OnePhase

end AngledSofa
