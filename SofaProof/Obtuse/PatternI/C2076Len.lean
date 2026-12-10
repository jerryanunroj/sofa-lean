import SofaProof.Obtuse.PatternI.C2076Len4
import SofaProof.Obtuse.PatternI.C2076Props

/-!
# The length–measure identity `Len2011`

`len2011 : Len2011`: for a convex body `K` (compact, convex, with interior) and `a ≤ b ≤ a + 2π`,
`H¹(normPre K (a, b]) = σ_K((a, b])` (Section 20.2.2). The proof is
`hausdorffMeasure_normSet_Ioc` (`C2076Len1.lean`–`C2076Len4.lean`); `normSet` is `normPre`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set MeasureTheory Sofa

theorem normSet_eq_normPre (K : Set ℝ²) (V : Set ℝ) : normSet K V = normPre K V := rfl

theorem len2011 : Len2011 := by
  intro K hK hcv hint a b hab hb2
  rw [← normSet_eq_normPre]
  exact hausdorffMeasure_normSet_Ioc hK hcv hint hab hb2

end AngledSofa.Obtuse.PatternI.C2076
