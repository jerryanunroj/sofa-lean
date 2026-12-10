import SofaProof.FivePhase.Residual

/-!
# Two of the edge conditions of Appendix A

* `Tres_diag_neg`: on the diagonal `φ = ψ` the residual `T` is negative, by the identity
  (A.6) of Step 4 of Section A.2.1: `T(φ, φ) = -2 sin φ (sin χ - sin φ + d cos χ)`, `χ = θ - φ`.
* `Nres_origin_neg`: at the origin `N = N₁(θ) = (c + E_k(θ) / s - 2) / s` (Section A.1.1),
  which is negative for `φ* < θ ≤ π / 2` by Lemma 8.6.1 (taken as the hypothesis
  `ζ(θ) < 0` when `θ < π / 2`; see Lemma A.1.2).
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral

theorem hasDerivAt_F0 (θ φ x : ℝ) :
    HasDerivAt (F0 θ φ) (cos θ / sin θ * F0 θ φ x + 1) x :=
  hasDerivAt_linODE _ continuous_const _ _ _

theorem F0_self (θ φ : ℝ) : F0 θ φ φ = 0 := linODE_self _ _ _ _

/-- `k F₀(t) = e^{k (t - φ)} - 1`. -/
theorem mul_F0 (θ φ t : ℝ) :
    cos θ / sin θ * F0 θ φ t = exp (cos θ / sin θ * (t - φ)) - 1 := by
  rw [F0, linODE_def, ← mul_integral_exp]
  simp

/-! ## The diagonal -/

theorem Bcoef_diag (θ φ : ℝ) :
    Bcoef θ φ φ (θ - φ) = exp (cos θ / sin θ * (θ - 2 * φ)) := by
  rw [Bcoef, linODE_self]
  ring_nf

/-- On the diagonal the offset is positive (Step 4 of Section A.2.1). -/
theorem dOf_diag_pos {θ φ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ : 0 < φ)
    (hφH : φ < θ / 2) : 0 < dOf θ φ φ := by
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hπ
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hcχ : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hC := Ccoef_nonneg (θ := θ) (φ := φ) (ψ := φ) hs le_rfl (by linarith)
  have hm : 0 < sin (θ - φ) - Bcoef θ φ φ (θ - φ) * sin φ := by
    rw [Bcoef_diag]
    have hI := integral_exp_mul_sin hs.ne' φ
    have hpos : 0 < ∫ y in φ..θ - φ, exp (cos θ / sin θ * (y - φ)) * sin y :=
      intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun y hy => mul_pos (exp_pos _)
          (sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2]))) (by linarith)
    rw [hI] at hpos
    have := (mul_pos_iff_of_pos_left hs).mp hpos
    linarith
  rw [dOf]
  apply div_pos _ hm
  have : 0 ≤ 1 - cos φ := by linarith [cos_le_one φ]
  nlinarith [mul_nonneg hC hsφ.le]

/-- **Identity (A.6)**: `T(φ, φ) = -2 sin φ (sin χ - sin φ + d cos χ)`. -/
theorem Tres_diag {θ φ : ℝ} (hs : sin θ ≠ 0) (h2φ : φ ≤ θ - φ) :
    Tres θ φ φ =
      -2 * sin φ * (sin (θ - φ) - sin φ + dOf θ φ φ * cos (θ - φ)) := by
  set d := dOf θ φ φ
  set k := cos θ / sin θ
  -- `s F` on the middle phase
  set Gx : ℝ → ℝ := fun x => exp (k * (x - φ)) * d + F0 θ φ x with hGx
  have hcongr : ∀ x ∈ Set.uIcc φ (θ - φ),
      (Fx θ φ φ d x - 1) * sin (x + φ) = (Gx x / sin θ - 1) * sin (x + φ) := by
    intro x hx
    rw [Fx, if_pos]
    rw [Set.uIcc_of_le h2φ] at hx; exact hx.2
  have hA : ∫ x in φ..θ - φ, (Gx x / sin θ - 1) * sin (x + φ) =
      (-(Gx (θ - φ) * sin (θ - φ - (θ - φ))) + cos (θ - φ - (θ - φ)) + cos (θ - φ + φ)) -
        (-(Gx φ * sin (θ - φ - φ)) + cos (θ - φ - φ) + cos (φ + φ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -(Gx x * sin (θ - φ - x)) + cos (θ - φ - x) + cos (x + φ))
      (fun x _ => ?_) (Continuous.intervalIntegrable ?_ _ _)
    · have hG : HasDerivAt Gx (k * Gx x + 1) x := by
        have h1 : HasDerivAt (fun x => exp (k * (x - φ)) * d)
            (exp (k * (x - φ)) * (k * 1) * d) x :=
          ((((hasDerivAt_id' x).sub_const φ).const_mul k).exp).mul_const d
        refine (h1.add (hasDerivAt_F0 θ φ x)).congr_deriv ?_
        simp only [hGx]; ring
      have h2 : HasDerivAt (fun x => sin (θ - φ - x)) (cos (θ - φ - x) * -1) x :=
        ((hasDerivAt_id' x).const_sub (θ - φ)).sin
      have h3 : HasDerivAt (fun x => cos (θ - φ - x)) (-sin (θ - φ - x) * -1) x :=
        ((hasDerivAt_id' x).const_sub (θ - φ)).cos
      have h4 : HasDerivAt (fun x => cos (x + φ)) (-sin (x + φ) * 1) x :=
        ((hasDerivAt_id' x).add_const φ).cos
      refine (((hG.mul h2).neg.add h3).add h4).congr_deriv ?_
      have e : sin (x + φ) = sin θ * cos (θ - φ - x) - cos θ * sin (θ - φ - x) := by
        rw [← sin_sub]; ring_nf
      rw [e]
      simp only [k]
      field_simp
      ring
    · have := continuous_F0 θ φ
      simp only [hGx]; fun_prop
  rw [Tres, intervalIntegral.integral_congr hcongr, hA]
  have hG0 : Gx φ = d := by simp only [hGx, sub_self, mul_zero, exp_zero, F0_self]; ring
  rw [hG0]
  have e1 : sin (θ - φ - φ) = sin (θ - φ) * cos φ - cos (θ - φ) * sin φ := sin_sub _ _
  have e2 : cos (θ - φ - φ) = cos (θ - φ) * cos φ + sin (θ - φ) * sin φ := cos_sub _ _
  have e3 : sin θ = sin (θ - φ) * cos φ + cos (θ - φ) * sin φ := by
    rw [← sin_add]; ring_nf
  have e4 : cos (θ - φ + φ) = cos (θ - φ) * cos φ - sin (θ - φ) * sin φ := cos_add _ _
  have e5 : cos (φ + φ) = cos φ ^ 2 - sin φ ^ 2 := by rw [cos_add]; ring
  rw [e1, e2, e4, e5, e3, sub_self, sin_zero, cos_zero]
  linear_combination (-1) * sin_sq_add_cos_sq φ

/-- **Step 4 of Section A.2.1, the diagonal**: `T(φ, φ) < 0` for `0 < φ < θ / 2`. -/
theorem Tres_diag_neg {θ φ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ : 0 < φ)
    (hφH : φ < θ / 2) : Tres θ φ φ < 0 := by
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hπ
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hcχ : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hd := dOf_diag_pos hθ₀ hθ hφ hφH
  have hsin : sin φ < sin (θ - φ) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  rw [Tres_diag hs.ne' (by linarith)]
  have : 0 < sin (θ - φ) - sin φ + dOf θ φ φ * cos (θ - φ) := by
    nlinarith [mul_pos hd hcχ]
  nlinarith [mul_pos hsφ this]

/-! ## The origin -/

/-- **The residual at the origin** (Section A.1.1): `N(0, 0) = (c + E_k(θ) / s - 2) / s`
with `E_k(θ) = F₀(θ) = ∫_0^θ e^{k x} dx`. -/
theorem Nres_origin {θ : ℝ} (hs : sin θ ≠ 0) (hθ : 0 ≤ θ) :
    Nres θ 0 0 = (cos θ + F0 θ 0 θ / sin θ - 2) / sin θ := by
  set k := cos θ / sin θ
  have hd : dOf θ 0 0 = cos θ / sin θ := by
    rw [dOf]; simp
  rw [Nres, hd]
  set d := cos θ / sin θ
  set Gx : ℝ → ℝ := fun x => exp (k * (x - 0)) * d + F0 θ 0 x with hGx
  have hcongr : ∀ x ∈ Set.uIcc 0 (θ - 0),
      (Fx θ 0 0 d x - 1) * cos (x + 0) = (Gx x / sin θ - 1) * cos x := by
    intro x hx
    rw [Fx, if_pos, add_zero]
    rw [Set.uIcc_of_le (by linarith)] at hx; exact hx.2
  have hA : ∫ x in (0 : ℝ)..θ - 0, (Gx x / sin θ - 1) * cos x =
      (Gx (θ - 0) * cos (θ - (θ - 0)) + sin (θ - (θ - 0)) - sin (θ - 0)) -
        (Gx 0 * cos (θ - 0) + sin (θ - 0) - sin 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Gx x * cos (θ - x) + sin (θ - x) - sin x)
      (fun x _ => ?_) (Continuous.intervalIntegrable ?_ _ _)
    · have hG : HasDerivAt Gx (k * Gx x + 1) x := by
        have h1 : HasDerivAt (fun x => exp (k * (x - 0)) * d)
            (exp (k * (x - 0)) * (k * 1) * d) x :=
          ((((hasDerivAt_id' x).sub_const 0).const_mul k).exp).mul_const d
        refine (h1.add (hasDerivAt_F0 θ 0 x)).congr_deriv ?_
        simp only [hGx]; ring
      have h2 : HasDerivAt (fun x => cos (θ - x)) (-sin (θ - x) * -1) x :=
        ((hasDerivAt_id' x).const_sub θ).cos
      have h3 : HasDerivAt (fun x => sin (θ - x)) (cos (θ - x) * -1) x :=
        ((hasDerivAt_id' x).const_sub θ).sin
      refine (((hG.mul h2).add h3).sub (hasDerivAt_sin x)).congr_deriv ?_
      have e : cos x = cos θ * cos (θ - x) + sin θ * sin (θ - x) := by
        rw [← cos_sub]; ring_nf
      rw [e]
      simp only [k]
      field_simp
      ring
    · have := continuous_F0 θ 0
      simp only [hGx]; fun_prop
  rw [intervalIntegral.integral_congr hcongr, hA]
  have hG0 : Gx 0 = d := by simp only [hGx, sub_self, mul_zero, exp_zero, F0_self]; ring
  have hGθ : Gx (θ - 0) = exp (k * θ) * d + F0 θ 0 θ := by simp only [hGx, sub_zero]
  rw [hG0, hGθ]
  have hk := mul_F0 θ 0 θ
  simp only [sub_zero, sub_self, cos_zero, sin_zero] at hk ⊢
  have hexp : exp (k * θ) = 1 + k * F0 θ 0 θ := by linarith
  rw [hexp]
  simp only [d, k]
  field_simp
  linear_combination (F0 θ 0 θ - 2 * sin θ) * sin_sq_add_cos_sq θ

/-- **Lemma A.1.2**: `N(0, 0) = N₁(θ) < 0` for `φ* < θ ≤ π / 2`.  For `θ < π / 2` the input
is the sign `ζ(θ) < 0` of Lemma 8.6.1, taken as a hypothesis; at `θ = π / 2` the value is
`π / 2 - 2`. -/
theorem Nres_origin_neg {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2)
    (hζ : θ < π / 2 → θ * (cos θ / sin θ) - log (1 + 2 * cos θ - cos θ ^ 2) < 0) :
    Nres θ 0 0 < 0 := by
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hπ
  rw [Nres_origin hs.ne' hθ₀.le]
  apply div_neg_of_neg_of_pos _ hs
  rcases hθ.lt_or_eq with hlt | heq
  · have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
    have hc1 : cos θ < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hθ hθ₀
      simpa using this
    have hk := mul_F0 θ 0 θ
    rw [sub_zero] at hk
    have hpos : 0 < 1 + 2 * cos θ - cos θ ^ 2 := by nlinarith
    have hX : exp (cos θ / sin θ * θ) < 1 + 2 * cos θ - cos θ ^ 2 := by
      have := hζ hlt
      rw [← exp_log hpos]
      exact exp_lt_exp.mpr (by linarith [mul_comm θ (cos θ / sin θ)])
    have e : F0 θ 0 θ / sin θ = (exp (cos θ / sin θ * θ) - 1) / cos θ := by
      rw [eq_div_iff hc.ne', ← hk]
      field_simp
    rw [e]
    have : (exp (cos θ / sin θ * θ) - 1) / cos θ < 2 - cos θ := by
      rw [div_lt_iff₀ hc]; nlinarith
    linarith
  · subst heq
    have hF : F0 (π / 2) 0 (π / 2) = π / 2 := by
      rw [F0, linODE_def]; simp
    rw [hF, cos_pi_div_two, sin_pi_div_two]
    linarith [pi_lt_d2]

end AngledSofa.FivePhase
