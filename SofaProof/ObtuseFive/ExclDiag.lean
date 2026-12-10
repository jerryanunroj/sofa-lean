import SofaProof.ObtuseFive.RootsClosedRed
import SofaProof.ObtuseFive.SharpTheta2

/-!
# No Gerver match on the diagonal `φ = ψ` (Lemma 16.4.2, second statement)

Lemma 16.4.2: "There is no match on `φ = ψ` with `0 < φ < H∗`."  The proof in the paper:
"The diagonal `φ = ψ` is impossible by the identity in (A.6). The bracket is positive. We have
`sin χ > sin φ`, and if `χ > π/2` then `φ < η`, `sin χ ≥ s` and both `sin φ` and `-su cos χ` are
at most `a < s/2`."

On the diagonal the correction of phase IV vanishes and the arm on `[φ, χ]`, `χ = θ - φ`, is the
middle profile `fMid`, which solves `s F' = 1 + c F` for `F = (f - τ)/s`.  Integrating this
equation against `sin (χ - x)` gives the identity (A.6) for the tangential component
`T = s R - c I` of the matching vector:

  `T(φ, φ) = -2 sin φ (sin χ - sin φ + p cos χ)`,  `p = s u = f(φ) - τ`

(`diag_T_identity`).  At a match `T = 0`, so the bracket vanishes.  The bracket is positive:

* `p > 0` by the relaxed sign argument (`gerver_relaxed`);
* `p < s` (that is, `u < 1`): otherwise the reflected arm `G - 1`, whose weighted form
  `e^{k(t - φ)} (G - 1)` strictly decreases, would be positive on `(φ, χ)` and the sine moment
  could not vanish (`diag_p_lt`);
* if `cos χ ≥ 0` then `sin χ - sin φ = 2 sin (θ/2 - φ) cos (θ/2) > 0`;
* if `cos χ < 0` then `χ > π/2`, `φ < η = θ - π/2`, `sin χ ≥ s`, `sin φ < a`, `s cos χ ≥ -a`,
  and `s > 2 a` since `a = -cos θ < 7/20` on `[π/2, θ₂]` (`neg_cos_lt_of_le_θ₂`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology intervalIntegral
open AngledSofa.FivePhase

/-- The antiderivative used for (A.6): its derivative is `(G(t) - 1) sin (θ - (t - φ))` with
`G(t) = (fMid (θ - t) - τ) / s`. -/
theorem hasDerivAt_diagB {θ φ lam : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => (fMid θ φ lam (θ - t) - tan (θ / 2)) * sin (t - φ) - cos (t - φ) -
        cos (θ - (t - φ)))
      (((fMid θ φ lam (θ - t) - tan (θ / 2)) / sin θ - 1) *
        (sin θ * cos (t - φ) - cos θ * sin (t - φ))) t := by
  have h2 : HasDerivAt (fun t => fMid θ φ lam (θ - t))
      (-(cos θ / sin θ * fMid θ φ lam (θ - t) + tan (θ / 2) / sin θ)) t := by
    have := (hasDerivAt_fMid θ φ lam (θ - t)).comp_const_sub θ t
    simpa using this
  have hS : HasDerivAt (fun t => sin (t - φ)) (cos (t - φ)) t := by
    simpa using ((hasDerivAt_id t).sub_const φ).sin
  have hC : HasDerivAt (fun t => cos (t - φ)) (-sin (t - φ)) t := by
    simpa using ((hasDerivAt_id t).sub_const φ).cos
  have hC2 : HasDerivAt (fun t => cos (θ - (t - φ))) (sin (θ - (t - φ))) t := by
    have := ((hasDerivAt_id t).sub_const φ).const_sub θ
    simpa using this.cos
  have h3 := (((h2.sub_const (tan (θ / 2))).mul hS).sub hC).sub hC2
  refine h3.congr_deriv ?_
  rw [sin_sub θ (t - φ), tan_half_eq hs]
  field_simp
  linear_combination (sin (t - φ)) * sin_sq_add_cos_sq θ

/-- **The identity (A.6)** for the tangential component `T = s R - c I` on the diagonal. -/
theorem diag_T_identity {θ φ lam : ℝ} (hs : sin θ ≠ 0) (hφ : 0 ≤ φ) (hφθ : φ ≤ θ / 2) :
    sin θ * momentR θ φ φ lam - cos θ * momentI θ φ φ lam =
      -2 * sin φ * (sin (θ - φ) - sin φ + (fI θ lam φ - tan (θ / 2)) * cos (θ - φ)) := by
  obtain ⟨-, h2⟩ := armG_split (lam := lam) hφ le_rfl hφθ
  set y : ℝ → ℝ := fun t => (fMid θ φ lam (θ - t) - tan (θ / 2)) / sin θ - 1 with hy
  have hyc : Continuous y := by
    have : Continuous fun t => fMid θ φ lam t :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_fMid θ φ lam x).continuousAt
    simp only [hy]; fun_prop
  have hI : momentI θ φ φ lam = ∫ t in φ..θ - φ, y t * sin (t - φ) := by
    rw [momentI]
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [h2 t ht, yM, hy]
  have hR : momentR θ φ φ lam = (∫ t in φ..θ - φ, y t * cos (t - φ)) -
      (fI θ lam φ - tan (θ / 2)) := by
    rw [momentR]
    congr 1
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [h2 t ht, yM, hy]
  have hcomb : sin θ * (∫ t in φ..θ - φ, y t * cos (t - φ)) -
      cos θ * (∫ t in φ..θ - φ, y t * sin (t - φ)) =
      ∫ t in φ..θ - φ, y t * (sin θ * cos (t - φ) - cos θ * sin (t - φ)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine integral_congr fun t _ => ?_
    ring
  have hFTC : (∫ t in φ..θ - φ, y t * (sin θ * cos (t - φ) - cos θ * sin (t - φ))) =
      ((fMid θ φ lam (θ - (θ - φ)) - tan (θ / 2)) * sin (θ - φ - φ) - cos (θ - φ - φ) -
        cos (θ - (θ - φ - φ))) -
      ((fMid θ φ lam (θ - φ) - tan (θ / 2)) * sin (φ - φ) - cos (φ - φ) -
        cos (θ - (φ - φ))) := by
    refine integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_diagB (lam := lam) hs t)
      ((hyc.mul (by fun_prop)).intervalIntegrable _ _)
  set p := fI θ lam φ - tan (θ / 2) with hp
  rw [hI, hR, mul_sub, sub_right_comm, hcomb, hFTC]
  rw [show θ - (θ - φ) = φ by ring, fMid_self, ← hp]
  simp only [sub_self, sin_zero, cos_zero, sub_zero, mul_zero]
  have hA : sin (θ - φ - φ) = sin (θ - φ) * cos φ - cos (θ - φ) * sin φ := sin_sub _ _
  have hB : cos (θ - φ - φ) = cos (θ - φ) * cos φ + sin (θ - φ) * sin φ := cos_sub _ _
  have hC : cos (θ - (θ - φ - φ)) = cos φ * cos φ - sin φ * sin φ := by
    rw [show θ - (θ - φ - φ) = φ + φ by ring, cos_add]
  have hD : sin θ = sin (θ - φ) * cos φ + cos (θ - φ) * sin φ := by
    rw [← sin_add]; ring_nf
  have hE : cos θ = cos (θ - φ) * cos φ - sin (θ - φ) * sin φ := by
    rw [← cos_add]; ring_nf
  rw [hA, hB, hC, hD, hE]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq φ

/-- **`u < 1` on the diagonal**: at a diagonal match, `f(φ) - τ < s`. -/
theorem diag_p_lt {θ φ lam : ℝ} (hθ₁ : θ < 2 * π / 3) (hφ : 0 < φ)
    (hφθ : φ < θ / 2) (hI : momentI θ φ φ lam = 0) :
    fI θ lam φ - tan (θ / 2) < sin θ := by
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc1 : -(1 / 2) < cos θ :=
    ThreePhaseMatch.cos_gt_of_lt_two_pi_div_three (by linarith [pi_pos]) hθ₁
  by_contra hle
  push Not at hle
  obtain ⟨-, h2⟩ := armG_split (lam := lam) hφ.le le_rfl hφθ.le
  set y : ℝ → ℝ := fun t => (fMid θ φ lam (θ - t) - tan (θ / 2)) / sin θ - 1 with hy
  have hyc : Continuous y := by
    have : Continuous fun t => fMid θ φ lam t :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_fMid θ φ lam x).continuousAt
    simp only [hy]; fun_prop
  -- the weighted reflected arm strictly decreases
  have hanti : StrictAnti fun t => exp (cos θ / sin θ * (t - φ)) * y t := by
    refine strictAnti_of_hasDerivAt_neg (fun t => hasDerivAt_wM (lam := lam) hs.ne' t)
      fun t => ?_
    have : 0 < 1 + cos θ := by linarith
    have := exp_pos (cos θ / sin θ * (t - φ))
    have : 0 < 1 / sin θ := by positivity
    nlinarith [mul_pos (mul_pos this (exp_pos (cos θ / sin θ * (t - φ)))) (by linarith :
      (0 : ℝ) < 1 + cos θ)]
  have hend : 0 ≤ exp (cos θ / sin θ * ((θ - φ) - φ)) * y (θ - φ) := by
    apply mul_nonneg (exp_pos _).le
    simp only [hy]
    rw [show θ - (θ - φ) = φ by ring, fMid_self]
    rw [sub_nonneg, le_div_iff₀ hs]
    linarith
  have hpos : ∀ t ∈ Ioo φ (θ - φ), 0 < y t * sin (t - φ) := by
    intro t ht
    have h1 : 0 < exp (cos θ / sin θ * (t - φ)) * y t := lt_of_le_of_lt hend (hanti ht.2)
    have h3 : 0 < y t := pos_of_mul_pos_right h1 (exp_pos _).le
    have h4 : 0 < sin (t - φ) :=
      sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
    positivity
  have hint : 0 < ∫ t in φ..θ - φ, y t * sin (t - φ) :=
    intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _) hpos
      (by linarith)
  have hI' : momentI θ φ φ lam = ∫ t in φ..θ - φ, y t * sin (t - φ) := by
    rw [momentI]
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [h2 t ht, yM, hy]
  linarith

/-- The bracket of (A.6) is positive on `[π/2, θ₂]` when `0 ≤ p < s`. -/
theorem diag_bracket_pos {θ φ p : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₂ : θ ≤ θ₂) (hφ : 0 < φ)
    (hφθ : φ < θ / 2) (hp0 : 0 ≤ p) (hps : p < sin θ) :
    0 < sin (θ - φ) - sin φ + p * cos (θ - φ) := by
  have hθ₁ : θ < 2 * π / 3 := lt_of_le_of_lt hθ₂ θ₂_lt_two_pi_div_three
  have ha := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ₀ hθ₂
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
  rcases le_or_gt 0 (cos (θ - φ)) with hc | hc
  · have h1 : 0 < sin (θ - φ) - sin φ := by
      rw [sin_sub_sin]
      have e1 : (θ - φ - φ) / 2 = θ / 2 - φ := by ring
      have e2 : (θ - φ + φ) / 2 = θ / 2 := by ring
      rw [e1, e2]
      have a1 : 0 < sin (θ / 2 - φ) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
      have a2 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
      positivity
    have := mul_nonneg hp0 hc
    linarith
  · have hχ : π / 2 < θ - φ := by
      by_contra hle
      push Not at hle
      have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hle⟩
      linarith
    have h1 : sin θ ≤ sin (θ - φ) := by
      rw [← sin_pi_sub θ, ← sin_pi_sub (θ - φ)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
    have h2 : sin φ < -cos θ := by
      rw [← sin_sub_pi_div_two]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
        (by linarith)
    have h3 : cos θ ≤ cos (θ - φ) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hπ.le (by linarith)
    have h4 : sin θ * cos (θ - φ) < p * cos (θ - φ) := mul_lt_mul_of_neg_right hps hc
    have h5 : sin θ * cos θ ≤ sin θ * cos (θ - φ) := mul_le_mul_of_nonneg_left h3 hs.le
    have hsc := sin_sq_add_cos_sq θ
    have h6 : 2 * -cos θ < sin θ := by nlinarith
    have h7 : cos θ ≤ sin θ * cos θ := by nlinarith [sin_le_one θ]
    linarith

/-- **Lemma 16.4.2, second statement**: there is no Gerver match on the diagonal `φ = ψ`,
`0 < φ < θ / 2`, for `π/2 ≤ θ < θ₂`. -/
theorem gerverDiagExcl : GerverDiagExcl := by
  intro θ hθ φ lam hφ hφθ hM
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans θ₂_lt_two_pi_div_three
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) hπ
  have hJ : fIV θ φ φ lam (θ - φ) = gI θ lam φ := hM.1
  obtain ⟨hI, hR⟩ :=
    (matching_iff hs.ne' (by linarith) (continuous_fivePhaseArm le_rfl (by linarith) hJ)).mp hM.2
  obtain ⟨hu, -⟩ := gerver_relaxed hθ.1 hθ₁ hφ.le le_rfl hφθ hJ hI hR
  have hp0 : 0 ≤ fI θ lam φ - tan (θ / 2) := by
    have := (div_pos_iff_of_pos_right hs).mp hu
    exact this.le
  have hps := diag_p_lt hθ₁ hφ hφθ hI
  have hT := diag_T_identity (lam := lam) hs.ne' hφ.le hφθ.le
  rw [hI, hR, mul_zero, mul_zero, sub_zero] at hT
  have hb := diag_bracket_pos hθ.1 hθ.2.le hφ hφθ hp0 hps
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos])
  have : 0 < 2 * sin φ * (sin (θ - φ) - sin φ + (fI θ lam φ - tan (θ / 2)) * cos (θ - φ)) := by
    positivity
  linarith

end AngledSofa.ObtuseFive
