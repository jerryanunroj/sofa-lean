import SofaStatement.MainTheorem

/-!
# Gluing strict monotonicity on adjacent intervals (Corollary 22.2.1)

Corollary 22.2.1 ("Monotonicity in the angle") asserts that the optimal area `µ = sofaConstant`
is strictly decreasing on `(0, θc]` and strictly increasing on `[θc, π)`. Its proof treats each
branch of optimal shapes separately and then "joins the intervals". Since `sofaConstant` is a
single function, joining two pieces that share an endpoint needs no continuity: strict
monotonicity on `(a, b]` and on `[b, c]` gives strict monotonicity on `(a, c]` directly. The
general lemmas below hold for arbitrary endpoints (an interval with reversed endpoints is empty or
contained in the other piece), so the reduction `monotonicity_of` needs no parameter facts.

The five hypotheses of `monotonicity_of` are the five branches of the proof of
Corollary 22.2.1:

* `h₁`: the one-phase branch `0 < θ ≤ φ*` (Main Theorem (a));
* `h₅`: the acute five-phase branch `φ* ≤ θ ≤ π / 2` (Main Theorem (b));
* `hG5`: the obtuse five-phase branch `π / 2 ≤ θ ≤ θ₂` (Section 16.5.2);
* `hG3`: the three-phase branch `θ₂ ≤ θ ≤ θc` (Lemma 15.3.1);
* `hT`: the teardrop branch `θc ≤ θ < π` (Lemma 14.3.2).
-/

namespace AngledSofa.Monotonicity

open Set

section General

variable {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β}

/-- Strict antitonicity on `(a, b]` and on `[b, c]` gives strict antitonicity on `(a, c]`. -/
theorem strictAntiOn_Ioc_of_Ioc_Icc {a b c : α} (h₁ : StrictAntiOn f (Ioc a b))
    (h₂ : StrictAntiOn f (Icc b c)) : StrictAntiOn f (Ioc a c) := by
  rcases le_or_gt b a with hba | hab
  · exact h₂.mono fun x hx => ⟨hba.trans hx.1.le, hx.2⟩
  rcases le_or_gt c b with hcb | hbc
  · exact h₁.mono fun x hx => ⟨hx.1, hx.2.trans hcb⟩
  refine (h₁.union h₂ (isGreatest_Ioc hab) (isLeast_Icc hbc.le)).mono ?_
  intro x hx
  rcases le_or_gt x b with hxb | hbx
  · exact Or.inl ⟨hx.1, hxb⟩
  · exact Or.inr ⟨hbx.le, hx.2⟩

/-- Strict antitonicity on `[a, b]` and on `[b, c]` gives strict antitonicity on `[a, c]`. -/
theorem strictAntiOn_Icc_of_Icc_Icc {a b c : α} (h₁ : StrictAntiOn f (Icc a b))
    (h₂ : StrictAntiOn f (Icc b c)) : StrictAntiOn f (Icc a c) := by
  rcases le_or_gt b a with hba | hab
  · exact h₂.mono fun x hx => ⟨hba.trans hx.1, hx.2⟩
  rcases le_or_gt c b with hcb | hbc
  · exact h₁.mono fun x hx => ⟨hx.1, hx.2.trans hcb⟩
  refine (h₁.union h₂ (isGreatest_Icc hab.le) (isLeast_Icc hbc.le)).mono ?_
  intro x hx
  rcases le_or_gt x b with hxb | hbx
  · exact Or.inl ⟨hx.1, hxb⟩
  · exact Or.inr ⟨hbx.le, hx.2⟩

/-- Strict monotonicity on `(a, b]` and on `[b, c]` gives strict monotonicity on `(a, c]`. -/
theorem strictMonoOn_Ioc_of_Ioc_Icc {a b c : α} (h₁ : StrictMonoOn f (Ioc a b))
    (h₂ : StrictMonoOn f (Icc b c)) : StrictMonoOn f (Ioc a c) :=
  (strictAntiOn_Ioc_of_Ioc_Icc (β := βᵒᵈ) h₁.dual_right h₂.dual_right).dual_right

/-- Strict monotonicity on `[a, b]` and on `[b, c]` gives strict monotonicity on `[a, c]`. -/
theorem strictMonoOn_Icc_of_Icc_Icc {a b c : α} (h₁ : StrictMonoOn f (Icc a b))
    (h₂ : StrictMonoOn f (Icc b c)) : StrictMonoOn f (Icc a c) :=
  (strictAntiOn_Icc_of_Icc_Icc (β := βᵒᵈ) h₁.dual_right h₂.dual_right).dual_right

end General

open Real

/-- Reduction of Corollary 22.2.1 to its branches. The decreasing part `(0, θc]` is joined
from the one-phase branch, the acute five-phase branch, the obtuse five-phase branch and the
three-phase branch; the increasing part `[θc, π)` is the teardrop branch. -/
theorem monotonicity_of
    (h₁ : StrictAntiOn sofaConstant (Ioc 0 φStar))
    (h₅ : StrictAntiOn sofaConstant (Icc φStar (π / 2)))
    (hG5 : StrictAntiOn sofaConstant (Icc (π / 2) θ₂))
    (hG3 : StrictAntiOn sofaConstant (Icc θ₂ θc))
    (hT : StrictMonoOn sofaConstant (Ico θc π)) : MonotonicityStatement :=
  ⟨strictAntiOn_Ioc_of_Ioc_Icc (strictAntiOn_Ioc_of_Ioc_Icc
    (strictAntiOn_Ioc_of_Ioc_Icc h₁ h₅) hG5) hG3, hT⟩

end AngledSofa.Monotonicity
