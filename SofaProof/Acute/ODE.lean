import SofaProof.Acute.Interfaces
import SofaProof.Acute.ODEComparison
import SofaProof.Acute.ODEMeanSpeed

/-!
# Lemmas 7.4.1 and 7.4.2 (track T3′)

This file discharges the Chapter 7 analytic interfaces of `SofaProof/Acute/Interfaces.lean`:

* `lemma741 : Lemma741`: **Lemma 7.4.1** (quarter-turn comparison), main part;
* `lemma741Eq : Lemma741Eq`: **Lemma 7.4.1**, equality case `T = T*`;
* `lemma742 : Lemma742`: **Lemma 7.4.2** (mean speed of a projected arc).

The analysis is in `SofaProof/Acute/ODEComparison.lean` (Lemma 7.4.1) and
`SofaProof/Acute/ODEMeanSpeed.lean` (Lemma 7.4.2), which depend only on Mathlib.
-/

namespace AngledSofa.Acute

open Real Set

/-- **Lemma 7.4.1** (quarter-turn comparison), main part. -/
theorem lemma741 : Lemma741 :=
  fun a b T U V hb hT0 hU hV hnn hU0 hVT hdU hdV hT =>
    ODE.quarterTurn_zero a b T U V hb hT0 hU hV hnn hU0 hVT hdU hdV hT

/-- **Lemma 7.4.1** (quarter-turn comparison), equality case. -/
theorem lemma741Eq : Lemma741Eq :=
  fun a b T U V hb hT0 hU hV hnn hU0 hVT hdU hdV hab hT hne =>
    ODE.quarterTurn_eq a b T U V hb hT0 hU hV hnn hU0 hVT hdU hdV hab hT hne

theorem meanM_eq_Mz : meanM = ODE.Mz := rfl

/-- **Lemma 7.4.2** (mean speed of a projected arc). -/
theorem lemma742 : Lemma742 := by
  unfold Lemma742
  rw [meanM_eq_Mz]
  exact ODE.meanSpeed

end AngledSofa.Acute
