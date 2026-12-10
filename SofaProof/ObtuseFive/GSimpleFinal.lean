import SofaProof.ObtuseFive.GSimpleTestV

/-!
# Lemma 16.4.2, first statement: simplicity of the Gerver-type roots

The three test inequalities of Lemma A.2.1 hold at every Gerver root over `[π/2, θ₂)`
(`gerver_projection`, `gerver_testA`, `gerver_testV`), so `GerverCrossingTest'` holds and the
Jacobian of the Gerver-type system is nonsingular at every root.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set

/-- **The test inequalities of Lemma A.2.1 at the Gerver roots** (proof of Lemma 16.4.2). -/
theorem gerverCrossingTest' : GerverCrossingTest' := fun _ hθ _ _ _ hroot =>
  ⟨gerver_projection hθ hroot, gerver_testA hθ hroot, gerver_testV hθ hroot⟩

/-- **Lemma 16.4.2, first statement**: the Jacobian of the Gerver-type system is nonsingular at
every root over `[π/2, θ₂)`. -/
theorem gerverSimple : GerverSimple := gerverSimple_of_test' gerverCrossingTest'

end AngledSofa.ObtuseFive
