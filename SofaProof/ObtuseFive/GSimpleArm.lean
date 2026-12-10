import SofaProof.ObtuseFive.GSimpleProj

/-!
# Arm facts at the Gerver roots for the test inequalities of Lemma A.2.1

Used by the proof of Lemma 16.4.2 ("We check (A.2.x) on the whole Gerver triangle"):
* the response of the arm to the offset, `q = ∂_d F`, is `e^{k(x - φ)}/s` on phase III and
  `B(x)/s` on phase IV, with `0 < B ≤ 1 + (ψ - φ)/(2s)` (`c ≤ 0`; the paper's
  "`0 < p ≤ 1 + d/(2s)`");
* `𝒱_T`, `𝒱_N` (Lean `TdOf`, `NdOf`) are the projections of `q`;
* `u < 1 < v`, hence `u/v < 1` (the paper's "`0 < u/v < 1`").
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase

/-- **The phase IV response to the offset**: `0 < B(x) ≤ 1 + (ψ - φ)/(2s)` on `[θ - ψ, χ]`. -/
theorem Bcoef_bounds {θ φ ψ x : ℝ} (hs : 0 < sin θ) (hc : cos θ ≤ 0) (hφψ : φ + ψ ≤ θ)
    (hx1 : θ - ψ ≤ x) (hx2 : x ≤ θ - φ) :
    0 < Bcoef θ φ ψ x ∧ Bcoef θ φ ψ x ≤ 1 + (ψ - φ) / (2 * sin θ) := by
  set k := cos θ / sin θ with hk
  have hk0 : k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hs.le
  have e : Bcoef θ φ ψ x = exp (k * (x - (θ - ψ))) * exp (k * (θ - ψ - φ)) +
      ∫ t in θ - ψ..x, exp (k * (x - t)) * (exp (k * (θ - t - φ)) / (2 * sin θ)) := rfl
  have hcont : Continuous fun t => exp (k * (x - t)) * (exp (k * (θ - t - φ)) / (2 * sin θ)) := by
    fun_prop
  have h0 : 0 ≤ ∫ t in θ - ψ..x, exp (k * (x - t)) * (exp (k * (θ - t - φ)) / (2 * sin θ)) :=
    intervalIntegral.integral_nonneg hx1 fun t _ => by positivity
  have h1 : (∫ t in θ - ψ..x, exp (k * (x - t)) * (exp (k * (θ - t - φ)) / (2 * sin θ))) ≤
      ∫ t in θ - ψ..x, 1 / (2 * sin θ) := by
    refine intervalIntegral.integral_mono_on hx1 (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun t ht => ?_
    have a1 : exp (k * (x - t)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hk0
      (by linarith [ht.2]))
    have a2 : exp (k * (θ - t - φ)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hk0
      (by linarith [ht.2]))
    have a3 : 0 < 1 / (2 * sin θ) := by positivity
    calc exp (k * (x - t)) * (exp (k * (θ - t - φ)) / (2 * sin θ))
        = exp (k * (x - t)) * exp (k * (θ - t - φ)) * (1 / (2 * sin θ)) := by ring
      _ ≤ 1 * 1 * (1 / (2 * sin θ)) := by gcongr
      _ = 1 / (2 * sin θ) := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have b1 : exp (k * (x - (θ - ψ))) * exp (k * (θ - ψ - φ)) ≤ 1 := by
    rw [← exp_add, exp_le_one_iff, ← mul_add]
    exact mul_nonpos_of_nonpos_of_nonneg hk0 (by linarith)
  have b2 : (x - (θ - ψ)) * (1 / (2 * sin θ)) ≤ (ψ - φ) / (2 * sin θ) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨?_, ?_⟩
  · rw [e]; positivity
  · rw [e]; linarith

/-- `∂_d F`: `Fx` is affine in the offset. -/
theorem Fx_affine (θ φ ψ d x : ℝ) :
    Fx θ φ ψ d x = Fx θ φ ψ 0 x + d * (Fx θ φ ψ 1 x - Fx θ φ ψ 0 x) := by
  unfold Fx; split_ifs <;> ring

theorem qd_of_le {θ φ ψ x : ℝ} (hx : x ≤ θ - ψ) :
    Fx θ φ ψ 1 x - Fx θ φ ψ 0 x = exp (cos θ / sin θ * (x - φ)) / sin θ := by
  rw [Fx_of_le hx, Fx_of_le hx, midArm, midArm]; ring

theorem qd_of_ge {θ φ ψ x : ℝ} (hx : θ - ψ ≤ x) :
    Fx θ φ ψ 1 x - Fx θ φ ψ 0 x = Bcoef θ φ ψ x / sin θ := by
  rw [Fx_of_ge hx, Fx_of_ge hx]; ring

theorem continuous_qd (θ φ ψ : ℝ) : Continuous fun x => Fx θ φ ψ 1 x - Fx θ φ ψ 0 x :=
  (continuous_Fx θ φ ψ 1).sub (continuous_Fx θ φ ψ 0)

/-- `𝒱_T` (Lean `TdOf`) as the projection of the response `q = ∂_d F`. -/
theorem TdOf_eq_integral {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    TdOf θ φ ψ = (∫ x in ψ..θ - φ, (Fx θ φ ψ 1 x - Fx θ φ ψ 0 x) * sin (x + φ)) - sin θ := by
  have h1 := Tgen_eq_TC hs hφψ hψ 1
  have h0 := Tgen_eq_TC hs hφψ hψ 0
  have hadd := TC_add θ φ ψ 0 1
  rw [zero_add, one_mul] at hadd
  have hF1 := continuous_Fx θ φ ψ 1
  have hF0 := continuous_Fx θ φ ψ 0
  have e : (∫ x in ψ..θ - φ, (Fx θ φ ψ 1 x - Fx θ φ ψ 0 x) * sin (x + φ)) =
      (∫ x in ψ..θ - φ, (Fx θ φ ψ 1 x - 1) * sin (x + φ)) -
        ∫ x in ψ..θ - φ, (Fx θ φ ψ 0 x - 1) * sin (x + φ) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; ring
  rw [e]
  linarith

/-- `𝒱_N` (Lean `NdOf`) as the projection of the response `q = ∂_d F`. -/
theorem NdOf_eq_integral {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    NdOf θ φ ψ = (∫ x in ψ..θ - φ, (Fx θ φ ψ 1 x - Fx θ φ ψ 0 x) * cos (x + φ)) - cos θ := by
  have h1 := Ngen_eq_NC hs hφψ hψ 1
  have h0 := Ngen_eq_NC hs hφψ hψ 0
  have hadd := NC_add θ φ ψ 0 1
  rw [zero_add, one_mul] at hadd
  have hF1 := continuous_Fx θ φ ψ 1
  have hF0 := continuous_Fx θ φ ψ 0
  have e : (∫ x in ψ..θ - φ, (Fx θ φ ψ 1 x - Fx θ φ ψ 0 x) * cos (x + φ)) =
      (∫ x in ψ..θ - φ, (Fx θ φ ψ 1 x - 1) * cos (x + φ)) -
        ∫ x in ψ..θ - φ, (Fx θ φ ψ 0 x - 1) * cos (x + φ) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x; ring
  rw [e]
  linarith

/-- Bounds on the response `q = ∂_d F` on `[ψ, χ]`: `0 < q ≤ (1 + (ψ - φ)/(2s))/s`. -/
theorem qd_bounds {θ φ ψ x : ℝ} (hs : 0 < sin θ) (hc : cos θ ≤ 0) (hφψ : φ ≤ ψ)
    (hψ : φ + ψ ≤ θ) (hx1 : ψ ≤ x) (hx2 : x ≤ θ - φ) :
    0 < Fx θ φ ψ 1 x - Fx θ φ ψ 0 x ∧
      Fx θ φ ψ 1 x - Fx θ φ ψ 0 x ≤ (1 + (ψ - φ) / (2 * sin θ)) / sin θ := by
  rcases le_total x (θ - ψ) with h | h
  · rw [qd_of_le h]
    refine ⟨by positivity, ?_⟩
    have : exp (cos θ / sin θ * (x - φ)) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc hs.le) (by linarith))
    have : 0 ≤ (ψ - φ) / (2 * sin θ) := div_nonneg (by linarith) (by positivity)
    gcongr; linarith
  · rw [qd_of_ge h]
    obtain ⟨h1, h2⟩ := Bcoef_bounds hs hc hψ h hx2
    exact ⟨div_pos h1 hs, by gcongr⟩

theorem hasDerivAt_F3 (θ φ d x : ℝ) (hs : sin θ ≠ 0) :
    HasDerivAt (fun x => midArm θ φ d x / sin θ)
      ((1 + cos θ * (midArm θ φ d x / sin θ)) / sin θ) x := by
  refine ((hasDerivAt_midArm θ φ d x).div_const (sin θ)).congr_deriv ?_
  field_simp; ring

theorem hasDerivAt_F4 (θ φ ψ d x : ℝ) (hs : sin θ ≠ 0) :
    HasDerivAt (fun x => (d * Bcoef θ φ ψ x + Ccoef θ φ ψ x) / sin θ)
      ((cos θ * ((d * Bcoef θ φ ψ x + Ccoef θ φ ψ x) / sin θ) +
        (1 + midArm θ φ d (θ - x) / sin θ) / 2) / sin θ) x := by
  refine ((((hasDerivAt_Bcoef θ φ ψ x).const_mul d).add
    (hasDerivAt_Ccoef θ φ ψ x)).div_const (sin θ)).congr_deriv ?_
  simp only [midArm]; field_simp; ring

/-- Under `f' ≥ k (f - 1)`, `e^{-k x} (f - 1)` increases on `[x₀, x₁]`. -/
theorem expmul_mono {f f' : ℝ → ℝ} {k x₀ x₁ : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Ioo x₀ x₁, k * (f x - 1) ≤ f' x) :
    MonotoneOn (fun x => exp (-(k * x)) * (f x - 1)) (Icc x₀ x₁) := by
  have hD : ∀ x, HasDerivAt (fun x => exp (-(k * x)) * (f x - 1))
      (exp (-(k * x)) * (-k) * (f x - 1) + exp (-(k * x)) * f' x) x := by
    intro x
    have h1 : HasDerivAt (fun x => exp (-(k * x))) (exp (-(k * x)) * (-k)) x := by
      have := ((hasDerivAt_id x).const_mul k).neg
      simpa using this.exp
    exact h1.mul ((hd x).sub_const 1)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => (hD x).hasDerivWithinAt)
    fun x hx => ?_
  rw [interior_Icc] at hx
  have := hb x hx
  have he := exp_pos (-(k * x))
  nlinarith

/-- **`u < 1 < v` at every Gerver root over `[π/2, θ₂)`**: `d < s < b`. This gives the paper's
"`0 < u/v < 1`" in the proof of Lemma 16.4.2. -/
theorem gerver_u_lt_v {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) : dOf θ φ ψ < sin θ ∧ sin θ < bOf θ φ ψ := by
  obtain ⟨-, hNC, hTC, hd0, hb0⟩ := gerver_root_facts hθ hroot
  have hh := gerver_h_pos hθ hroot
  have hθ₁ := hθ.2.trans θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  obtain ⟨hs86, -, hc1, hc0, -, -, -⟩ := obtuse_trig hθ.1 hθ₁
  have hs : 0 < sin θ := by linarith
  have hψ' : ψ < θ - ψ := by linarith
  set d := dOf θ φ ψ
  have hmid : midArm θ φ d ψ < sin θ := by
    rw [hf, sub_pos, div_lt_one hs] at hh; exact hh
  refine ⟨?_, ?_⟩
  · have := midArm_lt_of_le hs (by linarith) hmid hφψ.le
    rwa [midArm, sub_self, mul_zero, exp_zero, one_mul, F0, linODE_self, add_zero] at this
  · by_contra hcon
    push Not at hcon
    have hT : Tres θ φ ψ = 0 := by
      rw [Tres, Tgen_eq_TC hs.ne' hφψ.le hψ'.le]; exact hTC
    have hN : Nres θ φ ψ = 0 := by
      rw [Nres, Ngen_eq_NC hs.ne' hφψ.le hψ'.le]; exact hNC
    have hP := proj_TN θ φ ψ
    rw [hT, hN, mul_zero, mul_zero, sub_zero] at hP
    set k := cos θ / sin θ with hk
    have hE3 := expmul_mono (k := k) (x₀ := ψ) (x₁ := θ - ψ)
      (fun x => hasDerivAt_F3 θ φ d x hs.ne') fun x _ => by
        rw [hk]
        have : cos θ / sin θ * (midArm θ φ d x / sin θ - 1) =
            (1 + cos θ * (midArm θ φ d x / sin θ)) / sin θ - (1 + cos θ) / sin θ := by
          field_simp; ring
        rw [this]
        have : 0 ≤ (1 + cos θ) / sin θ := div_nonneg (by linarith) hs.le
        linarith
    have hE4 := expmul_mono (k := k) (x₀ := θ - ψ) (x₁ := θ - φ)
      (fun x => hasDerivAt_F4 θ φ ψ d x hs.ne') fun x hx => by
        rw [hk]
        have hG : 0 ≤ midArm θ φ d (θ - x) / sin θ :=
          div_nonneg (midArm_nonneg hd0.le (by linarith [hx.2])) hs.le
        set F := (d * Bcoef θ φ ψ x + Ccoef θ φ ψ x) / sin θ
        have : cos θ / sin θ * (F - 1) =
            (cos θ * F + (1 + midArm θ φ d (θ - x) / sin θ) / 2) / sin θ -
              ((1 + midArm θ φ d (θ - x) / sin θ) / 2 + cos θ) / sin θ := by
          field_simp; ring
        rw [this]
        have : 0 ≤ ((1 + midArm θ φ d (θ - x) / sin θ) / 2 + cos θ) / sin θ :=
          div_nonneg (by linarith) hs.le
        linarith
    -- `F ≤ 1` on `[ψ, χ]`
    have hχ : Fx θ φ ψ d (θ - φ) ≤ 1 := by
      rw [Fx_of_ge (by linarith), div_le_one hs]; exact hcon
    have h34 : midArm θ φ d (θ - ψ) / sin θ =
        (d * Bcoef θ φ ψ (θ - ψ) + Ccoef θ φ ψ (θ - ψ)) / sin θ := by
      rw [← Fx_of_le le_rfl, ← Fx_of_ge le_rfl]
    have hle : ∀ x ∈ Icc ψ (θ - φ), Fx θ φ ψ d x - 1 ≤ 0 := by
      have h4 : ∀ x ∈ Icc (θ - ψ) (θ - φ), Fx θ φ ψ d x - 1 ≤ 0 := by
        intro x hx
        have := hE4 hx ⟨by linarith, le_rfl⟩ hx.2
        simp only at this
        rw [Fx_of_ge (by linarith)] at hχ
        rw [Fx_of_ge hx.1]
        have he := exp_pos (-(k * x))
        have : exp (-(k * (θ - φ))) * ((d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) /
            sin θ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
        by_contra hc'
        push Not at hc'
        have := mul_pos he hc'
        linarith
      intro x hx
      rcases le_total x (θ - ψ) with h | h
      · have := hE3 ⟨hx.1, h⟩ ⟨by linarith, le_rfl⟩ h
        simp only at this
        have h4' := h4 (θ - ψ) ⟨le_rfl, by linarith⟩
        rw [Fx_of_ge le_rfl, ← h34] at h4'
        rw [Fx_of_le h]
        have he := exp_pos (-(k * x))
        have : exp (-(k * (θ - ψ))) * (midArm θ φ d (θ - ψ) / sin θ - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h4'
        by_contra hc'
        push Not at hc'
        have := mul_pos he hc'
        linarith
      · exact h4 x ⟨h, hx.2⟩
    have hF := continuous_Fx θ φ ψ d
    have hint : (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x - ψ)) ≤ 0 := by
      have := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun x => (Fx θ φ ψ d x - 1) * sin (x - ψ)) (g := fun _ => (0 : ℝ))
        (show ψ ≤ θ - φ by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((continuous_const (y := (0 : ℝ))).intervalIntegrable _ _) fun x hx =>
          mul_nonpos_of_nonpos_of_nonneg (hle x hx)
            (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos]))
      simpa using this
    have hsL : 0 < sin (θ - (φ + ψ)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have := mul_pos hd0 hsL
    linarith

end AngledSofa.ObtuseFive
