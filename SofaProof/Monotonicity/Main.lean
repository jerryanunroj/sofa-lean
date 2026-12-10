import SofaProof.Monotonicity.Glue
import SofaProof.Monotonicity.OnePhase
import SofaProof.Monotonicity.Teardrop

/-!
# Corollary 22.2.1 (Monotonicity in the angle), assembled

`monotonicity_of_branches` reduces `MonotonicityStatement` (Corollary 22.2.1) to the bounds of
the specification and the three branches not proved here:

* `h₅`: the acute five-phase branch `φ* ≤ θ ≤ π / 2`;
* `hG5`: the obtuse five-phase branch `π / 2 ≤ θ ≤ θ₂` (Section 16.5.2);
* `hG3`: the three-phase branch `θ₂ ≤ θ ≤ θc` (Lemma 15.3.1).

The one-phase branch (`h₁_of`) and the teardrop branch (`hT_of`, from Lemma 14.3.2) are proved
in `OnePhase.lean` and `Teardrop.lean`.
-/

namespace AngledSofa.Monotonicity

open Set Real

theorem monotonicity_of_branches (pa : AcuteParameters) (ba : AcuteBounds)
    (po : ObtuseParameters) (bo : ObtuseBounds)
    (h₅ : StrictAntiOn sofaConstant (Icc φStar (π / 2)))
    (hG5 : StrictAntiOn sofaConstant (Icc (π / 2) θ₂))
    (hG3 : StrictAntiOn sofaConstant (Icc θ₂ θc)) : MonotonicityStatement :=
  monotonicity_of (h₁_of pa ba) h₅ hG5 hG3 (hT_of po bo)

end AngledSofa.Monotonicity
