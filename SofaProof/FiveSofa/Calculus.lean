import Mathlib

/-!
# Calculus lemmas for the five-phase sofa

The five-phase arm is continuous and piecewise smooth.  We use:

* monotonicity on a closed interval from the sign of a derivative on the open interval, and
  gluing of monotonicity across a common endpoint;
* the fundamental theorem of calculus for a continuous function that is differentiable off a
  countable set (`MeasureTheory.integral_eq_of_hasDerivAt_off_countable`);
* the fact that a function whose derivative changes sign at most once, from positive to
  negative, takes its minimum over a closed interval at an end (the argument of Lemma 8.5.1).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set MeasureTheory

theorem strictMonoOn_Icc_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hc
    (fun x hx => (hd x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun x hx => h x (by rwa [interior_Icc] at hx))

theorem monotoneOn_Icc_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
    (fun x hx => (hd x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun x hx => h x (by rwa [interior_Icc] at hx))

theorem antitoneOn_Icc_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
    (fun x hx => (hd x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun x hx => h x (by rwa [interior_Icc] at hx))

theorem strictAntiOn_Icc_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, f' x < 0) :
    StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hc
    (fun x hx => (hd x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun x hx => h x (by rwa [interior_Icc] at hx))

/-- Strict monotonicity on two adjacent closed intervals glues. -/
theorem StrictMonoOn.Icc_glue {f : ℝ → ℝ} {a b c : ℝ} (h₁ : StrictMonoOn f (Icc a b))
    (h₂ : StrictMonoOn f (Icc b c)) (hab : a ≤ b) (hbc : b ≤ c) :
    StrictMonoOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hyb
  · exact h₁ ⟨hx.1, by linarith⟩ ⟨hy.1, hyb⟩ hxy
  rcases le_total x b with hxb | hxb
  · rcases eq_or_lt_of_le hxb with e | e
    · rw [e] at hxy ⊢; exact h₂ ⟨le_rfl, hbc⟩ ⟨hyb, hy.2⟩ hxy
    · rcases eq_or_lt_of_le hyb with e' | e'
      · rw [← e']; exact h₁ ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ e
      · exact (h₁ ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ e).trans (h₂ ⟨le_rfl, hbc⟩ ⟨hyb, hy.2⟩ e')
  · exact h₂ ⟨hxb, hx.2⟩ ⟨hyb, hy.2⟩ hxy

/-- The fundamental theorem of calculus for a continuous function that is differentiable off a
countable set. -/
theorem integral_eq_sub_of_deriv_off {h h' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    (hc : Continuous h) (hd : ∀ x ∉ S, HasDerivAt h (h' x) x) {a b : ℝ}
    (hi : IntervalIntegrable h' volume a b) : ∫ x in a..b, h' x = h b - h a :=
  integral_eq_of_hasDerivAt_off_countable h h' hS hc.continuousOn
    (fun x hx => hd x hx.2) hi

/-- A continuous function differentiable off a countable set, with nonnegative integrable
derivative on `[a, b]`, does not decrease from `a` to `b`. -/
theorem le_of_deriv_off {h h' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) (hc : Continuous h)
    (hd : ∀ x ∉ S, HasDerivAt h (h' x) x) {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable h' volume a b) (hpos : ∀ x ∈ Icc a b, 0 ≤ h' x) : h a ≤ h b := by
  have := integral_eq_sub_of_deriv_off hS hc hd hi
  have h0 : 0 ≤ ∫ x in a..b, h' x := intervalIntegral.integral_nonneg hab hpos
  linarith

/-- **Minimum at an end.**  If the derivative of `h` on `(a, b)` never becomes positive again
after being nonpositive, the minimum of `h` over `[a, b]` is attained at an end. -/
theorem min_le_of_sign_once {h h' : ℝ → ℝ} {a b x : ℝ} (hc : ContinuousOn h (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivAt h (h' y) y)
    (hsign : ∀ y z, y ∈ Ioo a b → z ∈ Ioo a b → y ≤ z → h' y ≤ 0 → h' z ≤ 0)
    (hx : x ∈ Icc a b) : min (h a) (h b) ≤ h x := by
  by_cases hpos : ∀ y ∈ Ioo a x, 0 ≤ h' y
  · have hm : MonotoneOn h (Icc a x) :=
      monotoneOn_Icc_of_deriv (hc.mono (Icc_subset_Icc le_rfl hx.2))
        (fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩) hpos
    exact (min_le_left _ _).trans (hm ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1)
  · push Not at hpos
    obtain ⟨y, hy, hy'⟩ := hpos
    have hm : AntitoneOn h (Icc x b) :=
      antitoneOn_Icc_of_deriv (hc.mono (Icc_subset_Icc hx.1 le_rfl))
        (fun z hz => hd z ⟨hx.1.trans_lt hz.1, hz.2⟩)
        (fun z hz => hsign y z ⟨hy.1, hy.2.trans_le hx.2⟩ ⟨hx.1.trans_lt hz.1, hz.2⟩
          (hy.2.le.trans hz.1.le) hy'.le)
    exact (min_le_right _ _).trans (hm ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2)

end FiveSofa

end AngledSofa
