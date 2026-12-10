import SofaProof.Teardrop.Moves
import SofaProof.Teardrop.AreaFormula
import SofaProof.Teardrop.AreaVolume
import SofaProof.Teardrop.Shape

/-!
# The teardrop (Chapter 14): summary

Paper results and their Lean counterparts (all in namespace `AngledSofa.Teardrop`; most
results about a fixed angle are stated under `h : Angle θ`, i.e. `π / 2 ≤ θ < π`):

* Lemma 14.1.4 (`X ≤ π/2`): `Angle.X_le_pi_div_two`, via `Angle.X_le_α` (proof of
  Lemma 14.2.2).
* Lemma 14.1.5 (contact vectors): `hasDerivAt_R1x`, `hasDerivAt_R1y`, `hasDerivAt_R2x`,
  `hasDerivAt_R2y`, and the closed forms `three_Ax`, `three_Ay`, `three_Cx`, `three_Cy`.
* Lemma 14.1.6 (the radii): `hasDerivAt_ρA`, `hasDerivAt_ρC` (in `SofaStatement.TestsObtuse`),
  `Angle.integral_ρA_mul_sin`, `Angle.ρA_end`, `Angle.ρC_zero`.
* Lemma 14.1.7 (contact relations): `Angle.Ax_sub_qx`, `Angle.Ay_sub_qy`, `Angle.Cx_sub_qx`,
  `Angle.Cy_sub_qy`, `Angle.q_end`, `Angle.A_end_one`, `Angle.C_zero_eq`.
* Lemma 14.2.3 (edges and minimum radius): `Angle.m_nonneg`, `Angle.ρA_zero_pos`,
  `Angle.ρA_ge_zero`, `Angle.edge_length`.
* Lemmas 14.2.4, 14.2.5 and "Admissibility in Theorem 14.1.3" (the supporting half-planes):
  `Angle.W1_A_le` … `Angle.W2_q_le`, `Angle.NQ_A_nonneg`, `Angle.NQ_C_nonneg`,
  `Angle.NQ_q_nonneg`, the turning of `q'` (`cross_Q_Q'`, `Angle.κ_mono`), and
  `Angle.teardrop_subset_fits`.
* Lemma 14.1.1 and Theorem 14.1.3 (moving sofa): `isMovingSofa_placedTeardrop`, `tearMoves`.
* Theorem 14.1.3, equation (14.1): `Angle.sin_mul_Tarea`; (14.9)–(14.10):
  `Angle.Tarea_eq_integral`, `Angle.integral_ρA`; the boundary integral `Angle.integral_xdy`.
* Theorem 14.1.3, the area `|T| = Tarea θ`: `TeardropAreaIdentity` (area of the hull equals
  the boundary integral) is `teardropAreaIdentity_all` (`AreaVolume.lean`: horizontal slices
  of the hull are the intervals `[xL(y), xR(y)]` (`Angle.slice_eq`), Tonelli
  (`volume_eq_lintegral_slices`) and the change of variables `y = Ay(u)`, `Cy(u)`, `qy(u)`
  (`Angle.integral_slices`)); hence `tearArea` and `obtuseBounds_tearArea'`.
* Shape invariants (`Shape.lean`), for distinguishing the teardrop from other sofas: convexity
  (`convex_teardrop`), compactness (`isCompact_teardrop`), the vertical extent
  (`Angle.vertical_extent`), slices of length at least `ℓ = s ρA(0)` (`Angle.slice_length_ge`,
  `Angle.slice_segment`), the two horizontal edges of length `ℓ` (Lemma 14.2.3;
  `Angle.upper_edge_subset`, `Angle.lower_edge_subset`) and `Angle.Tarea_pos`.
-/

namespace AngledSofa.Teardrop

open Real MeasureTheory

/-- The field `tearMoves` of `AngledSofa.ObtuseBounds`, proved. -/
theorem obtuseBounds_tearMoves :
    ∀ θ : ℝ, π / 2 ≤ θ → θ < π → ∃ m, IsMovingSofa θ (placedTeardrop θ) m :=
  tearMoves

/-- The field `tearArea` of `AngledSofa.ObtuseBounds`, conditional on the area identity. -/
theorem obtuseBounds_tearArea
    (hId : ∀ θ : ℝ, π / 2 ≤ θ → θ < π → TeardropAreaIdentity θ) :
    ∀ θ : ℝ, π / 2 ≤ θ → θ < π → volume (teardrop θ) = ENNReal.ofReal (Tarea θ) :=
  tearArea_of_identity hId

/-- The field `tearArea` of `AngledSofa.ObtuseBounds`, proved unconditionally. -/
theorem obtuseBounds_tearArea' :
    ∀ θ : ℝ, π / 2 ≤ θ → θ < π → volume (teardrop θ) = ENNReal.ofReal (Tarea θ) :=
  obtuseBounds_tearArea teardropAreaIdentity_all

end AngledSofa.Teardrop
