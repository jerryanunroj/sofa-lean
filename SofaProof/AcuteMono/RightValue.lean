import SofaProof.AcuteMono.Limits
import SofaProof.AcuteMono.RA.Area
import SofaProof.AcuteMono.RA.Height
import SofaProof.FiveSofa.PhiBound

/-!
# Theorem 10.4.1 ("Value") at the right angle

`FiveSofa.volume_fivePhaseSofa` computes the area of the five-phase sofa for `0 < θ < π / 2`.
The files `AcuteMono/RA/*.lean` repeat that computation for `0 < θ ≤ π / 2`: at `θ = π / 2`
the cosines `cos t` and `cos (θ - t)` vanish at the ends of `[0, θ]`, and `f(0) = τ`, so
`F(0) = G(θ) = 0`; every step that used these strictly only needs them in the interior
(`FiveSofa.RA.volume_fivePhaseSofa`).  Proposition A.5.1 at `π / 2` follows in the same way
(`FiveSofa.RA.fiveHeight`), from the bound `2 φ + π ≤ 3 θ` of
`FiveSofa.two_mul_add_pi_le_of_root`, which already holds for `θ ≤ π / 2`.

This closes `AcuteMono.FiveAreaValueRight`.
-/

noncomputable section

namespace AngledSofa

namespace AcuteMono

open Real Set MeasureTheory FivePhase

/-- The constants at `π / 2` satisfy the five-phase specification. -/
theorem fivePhaseSpec_pi_div_two :
    FivePhaseSpec (π / 2) (fivePhaseConstants (π / 2)).1 (fivePhaseConstants (π / 2)).2.1
      (fivePhaseConstants (π / 2)).2.2 :=
  FivePhase.fivePhaseSpec_of_gerverTypeRoot le_rfl
    (acuteTriple_fivePhaseConstants φStar_lt_pi_div_two' le_rfl)

/-- **Proposition A.5.1 at `π / 2`**: the core of the five-phase cap stays below the ceiling. -/
theorem fiveHeight_pi_div_two :
    FiveSofa.FiveHeight (π / 2) (fivePhaseConstants (π / 2)).1 (fivePhaseConstants (π / 2)).2.1
      (fivePhaseConstants (π / 2)).2.2 :=
  FiveSofa.RA.fiveHeight (by positivity) le_rfl fivePhaseSpec_pi_div_two
    (FiveSofa.two_mul_add_pi_le_of_root φStar_lt_pi_div_two' le_rfl
      (acuteTriple_fivePhaseConstants φStar_lt_pi_div_two' le_rfl))

/-- **Theorem 10.4.1 ("Value") at `θ = π / 2`**: the area of the five-phase sofa at the right
angle is `area5 (π / 2)`. -/
theorem fiveAreaValueRight : FiveAreaValueRight := by
  unfold FiveAreaValueRight
  rw [FiveSofa.RA.volume_fivePhaseSofa (by positivity) le_rfl fivePhaseSpec_pi_div_two
    fiveHeight_pi_div_two]
  rfl

/-- **`FiveAreaLimitRight`**, unconditionally. -/
theorem fiveAreaLimitRight : FiveAreaLimitRight := fiveAreaLimitRight_of fiveAreaValueRight

end AcuteMono

end AngledSofa
