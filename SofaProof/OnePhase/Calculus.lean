import Mathlib

/-!
# Elementary calculus lemmas for the one-phase sofa

Monotonicity on a closed interval from the sign of a derivative that exists everywhere, and the
fact that a function whose derivative is antitone attains its minimum over a closed interval at
an end (the argument of Lemma 8.5.1).
-/

noncomputable section

namespace AngledSofa

namespace OnePhase

open Real Set

theorem monotoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (by rwa [interior_Icc])

theorem antitoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (by rwa [interior_Icc])

theorem strictMonoOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (by rwa [interior_Icc])

theorem strictAntiOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, f' x < 0) :
    StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (by rwa [interior_Icc])

/-- **A function with antitone derivative takes its minimum over `[a, b]` at an end.**  If
`h x < h a` and `h x < h b`, the mean value theorem gives a negative slope on `[a, x]` and a
positive slope on `[x, b]`, which an antitone derivative forbids. -/
theorem min_le_of_antitoneOn_deriv {h h' : ℝ → ℝ} {a b x : ℝ}
    (hd : ∀ y, HasDerivAt h (h' y) y) (hanti : AntitoneOn h' (Icc a b)) (hx : x ∈ Icc a b) :
    min (h a) (h b) ≤ h x := by
  by_contra hlt
  rw [not_le] at hlt
  have hxa : h x < h a := lt_of_lt_of_le hlt (min_le_left _ _)
  have hxb : h x < h b := lt_of_lt_of_le hlt (min_le_right _ _)
  have hax : a < x := by
    rcases eq_or_lt_of_le hx.1 with e | e
    · rw [e] at hxa; exact absurd hxa (lt_irrefl _)
    · exact e
  have hxb' : x < b := by
    rcases eq_or_lt_of_le hx.2 with e | e
    · rw [e] at hxb; exact absurd hxb (lt_irrefl _)
    · exact e
  obtain ⟨ξ₁, hξ₁, e₁⟩ := exists_hasDerivAt_eq_slope h h' hax
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  obtain ⟨ξ₂, hξ₂, e₂⟩ := exists_hasDerivAt_eq_slope h h' hxb'
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  have h1 : h' ξ₁ < 0 := by
    rw [e₁]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have h2 : 0 < h' ξ₂ := by
    rw [e₂]; exact div_pos (by linarith) (by linarith)
  have h3 : h' ξ₂ ≤ h' ξ₁ :=
    hanti ⟨hξ₁.1.le, by linarith [hξ₁.2]⟩ ⟨by linarith [hξ₂.1, hξ₁.2], hξ₂.2.le⟩
      (by linarith [hξ₁.2, hξ₂.1])
  linarith

theorem monotoneOn_Icc_of_hasDerivAt' {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) (by rwa [interior_Icc])

theorem antitoneOn_Icc_of_hasDerivAt' {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) (by rwa [interior_Icc])

end OnePhase

end AngledSofa
