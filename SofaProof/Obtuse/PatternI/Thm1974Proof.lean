import SofaProof.Obtuse.PatternI.Thm1974Main
import SofaProof.Obtuse.PatternI.Thm1974Cut
import SofaProof.Obtuse.PatternI.Thm1974Gain

/-!
# Theorem 19.7.4 (full sets), proved

`thm1974 : Thm1974`, from the assembly `T1974.thm1974_of` (`Thm1974Main.lean`), the area of the
corner cut of Proposition 3.3.4(c) (`T1974.cutArea`, `Thm1974Cut.lean`) and Lemma 19.7.2
(`T1974.lem1972`, `Thm1974Gain.lean`).
-/

namespace AngledSofa.Obtuse.PatternI

/-- **Theorem 19.7.4** (full sets). -/
theorem thm1974 : Thm1974 := T1974.thm1974_of T1974.cutArea T1974.lem1972

end AngledSofa.Obtuse.PatternI
