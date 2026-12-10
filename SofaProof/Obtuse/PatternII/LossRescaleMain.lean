import SofaProof.Obtuse.PatternII.AreaXi
import SofaProof.Obtuse.PatternII.Midpoint
import SofaProof.Obtuse.PatternII.EdgeBound

/-!
# Pattern II: Proposition 17.9.3 and Theorem 17.9.4

* `prop1793`: **Proposition 17.9.3** (loss under rescaling), from Theorem 17.4.2 for `ξ ≥ 0`
  (`CrossingsXi.thm1742Xi`), Lemma 17.9.2 (`LossRescale.lem1792`) and the edge estimate `(⋆)`
  of Lemma 14.2.3 (`LossRescale.edgeStar`), assembled by `LossRescale.prop1793_of`.
* `thm1794`: **Theorem 17.9.4**, from Proposition 17.9.3 by `thm1794_of`.
-/

namespace AngledSofa.Obtuse

/-- **Proposition 17.9.3** (loss under rescaling). -/
theorem prop1793 : Prop1793 :=
  LossRescale.prop1793_of CrossingsXi.thm1742Xi LossRescale.lem1792 LossRescale.edgeStar

/-- **Theorem 17.9.4**. -/
theorem thm1794 : Thm1794 := thm1794_of prop1793

end AngledSofa.Obtuse
