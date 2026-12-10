import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polynomial bounds for `sin` and `cos` on `[0, ∞)`

The Taylor bounds of degrees four to seven, obtained by integrating `cos ≤ 1` repeatedly. They are
used for the explicit computation at the right angle (`NoObtuseRight.lean`).
-/

namespace AngledSofa.ObtuseFive

open Real Set

/-- A function vanishing at `0` with a nonnegative derivative on `[0, ∞)` is nonnegative there. -/
theorem nonneg_of_hasDerivAt {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) (h0 : g 0 = 0)
    (hg' : ∀ x, 0 ≤ x → 0 ≤ g' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have hdiff : Differentiable ℝ g := fun t => (hd t).differentiableAt
  have hm : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun t ht => by
        rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hg' t (le_of_lt ht))
  have := hm (mem_Ici.mpr le_rfl) hx hx
  rwa [h0] at this

theorem cos_le_four {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := nonneg_of_hasDerivAt (g := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
    (g' := fun t => -t + t ^ 3 / 6 + sin t)
    (fun t => by
      have := ((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (hasDerivAt_cos t)
      exact this.congr_deriv (by simp; ring))
    (by simp) (fun t ht => by have := sin_ge_sub_cube ht; linarith) hx
  linarith

theorem sin_le_five {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := nonneg_of_hasDerivAt (g := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
    (g' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
    (fun t => by
      have := (((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
        ((hasDerivAt_pow 5 t).div_const 120)).fun_sub (hasDerivAt_sin t)
      exact this.congr_deriv (by simp; ring))
    (by simp) (fun t ht => by have := cos_le_four ht; linarith) hx
  linarith

theorem cos_ge_six {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := nonneg_of_hasDerivAt
    (g := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (g' := fun t => -sin t + (t - t ^ 3 / 6 + t ^ 5 / 120))
    (fun t => by
      have := (hasDerivAt_cos t).fun_sub (((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub ((hasDerivAt_pow 6 t).div_const 720))
      exact this.congr_deriv (by simp; ring))
    (by simp) (fun t ht => by have := sin_le_five ht; linarith) hx
  linarith

theorem sin_ge_seven {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have := nonneg_of_hasDerivAt
    (g := fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (g' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => by
      have := (hasDerivAt_sin t).fun_sub ((((hasDerivAt_id t).fun_sub
        ((hasDerivAt_pow 3 t).div_const 6)).fun_add ((hasDerivAt_pow 5 t).div_const 120)).fun_sub
        ((hasDerivAt_pow 7 t).div_const 5040))
      exact this.congr_deriv (by simp; ring))
    (by simp) (fun t ht => by have := cos_ge_six ht; linarith) hx
  linarith

end AngledSofa.ObtuseFive
