import SofaProof.Assembly

/-!
# The main theorem

`AngledSofa.fullStatement` proves the target `AngledSofa.FullStatement` of
`SofaStatement/`: the answer to the moving sofa problem in hallways of every angle, as stated in
the main theorem of the paper. It assembles `fullStatement_of_rest` (`SofaProof/Assembly.lean`)
with `obtuseRestInputs`, which records that no input of the assembly remains open.
-/

namespace AngledSofa

/-- The main theorem of the paper, in the form of the specification `FullStatement`. -/
theorem fullStatement : FullStatement := fullStatement_of_rest obtuseRestInputs

end AngledSofa
