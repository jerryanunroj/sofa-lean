import SofaProof.Obtuse.PatternI.S1959Defs

/-!
# The descent time `t*` (Lemma 19.5.2)

**Lemma 19.5.2** states `t* = −(2s/u) log s ≤ u` with `u = |c|`. This is `tStarI_le`; it
reduces to `−2s log s ≤ 1 − s²` for `0 < s ≤ 1`. We also record `u < θ − π/2 < θ/2` for
`π/2 < θ < π`, which the proof of Proposition 19.5.9 uses.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set

/-- `−2s log s ≤ 1 − s²` for `0 < s ≤ 1`. -/
theorem neg_two_mul_log_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    -(2 * s * Real.log s) ≤ 1 - s ^ 2 := by
  let f : ℝ → ℝ := fun x => 1 - x ^ 2 + 2 * x * Real.log x
  have hcont : ContinuousOn f (Ioc 0 1) := by
    apply ContinuousOn.add (by fun_prop)
    apply ContinuousOn.mul (by fun_prop)
    exact continuousOn_log.mono fun x hx => (ne_of_gt hx.1)
  have hanti : AntitoneOn f (Ioc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hcont
    · intro x hx
      rw [interior_Ioc] at hx
      have hx0 : x ≠ 0 := ne_of_gt hx.1
      exact ((differentiableAt_const _).sub (differentiableAt_pow 2)).add
        ((differentiableAt_const _).mul differentiableAt_id |>.mul
          (differentiableAt_log hx0)) |>.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hx0 : x ≠ 0 := ne_of_gt hx.1
      have hd : HasDerivAt f (-(2 * x) + (2 * Real.log x + 2 * x * x⁻¹)) x := by
        have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
          simpa using (hasDerivAt_pow 2 x).const_sub 1
        have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        have h3 := h2.mul (hasDerivAt_log hx0)
        exact h1.add h3
      rw [hd.deriv]
      have := Real.log_le_sub_one_of_pos hx.1
      field_simp
      nlinarith
  have := hanti ⟨hs0, hs1⟩ ⟨one_pos, le_rfl⟩ hs1
  simp only [f, one_pow, Real.log_one, mul_zero, add_zero, sub_self] at this
  linarith

variable {θ : ℝ}

theorem sin_pos_of_obtuse (hθ1 : π / 2 < θ) (hθπ : θ < π) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ

theorem abs_cos_pos_of_obtuse (hθ1 : π / 2 < θ) (hθπ : θ < π) : 0 < |cos θ| := by
  have : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith [pi_pos])
  rw [abs_of_neg this]; linarith

/-- `u = |cos θ| = sin(θ − π/2) < θ − π/2`. -/
theorem abs_cos_lt_delta (hθ1 : π / 2 < θ) (hθπ : θ < π) : |cos θ| < θ - π / 2 := by
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith [pi_pos])
  have h : |cos θ| = sin (θ - π / 2) := by
    rw [abs_of_neg hc, sin_sub_pi_div_two]
  rw [h]
  exact sin_lt (by linarith)

theorem delta_lt_half (hθπ : θ < π) : θ - π / 2 < θ / 2 := by linarith

/-- **Lemma 19.5.2**: `t* = −(2s/u) log s ≤ u`. -/
theorem tStarI_le (hθ1 : π / 2 < θ) (hθπ : θ < π) : tStarI θ ≤ |cos θ| := by
  have hs := sin_pos_of_obtuse hθ1 hθπ
  have hu := abs_cos_pos_of_obtuse hθ1 hθπ
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have key := neg_two_mul_log_le hs hs1
  have hu2 : |cos θ| ^ 2 = 1 - sin θ ^ 2 := by
    rw [sq_abs]; linarith [sin_sq_add_cos_sq θ]
  unfold tStarI
  rw [show -(2 * sin θ / |cos θ|) * Real.log (sin θ) = -(2 * sin θ * Real.log (sin θ)) / |cos θ|
    by ring, div_le_iff₀ hu]
  nlinarith

end AngledSofa.Obtuse.PatternI
