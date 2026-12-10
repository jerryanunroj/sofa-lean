import SofaProof.ObtuseFive.GSimpleH

/-!
# The projection inequality at the Gerver roots (Lemma A.2.2, Lemma 16.4.2)

The proof of Lemma 16.4.2 checks the middle inequality `u sin σ < v sin L` of Lemma A.2.1
through Lemma A.2.2 ("Projection of the matching vector"). On the obtuse side the reflected
arm need not increase, so the paper first shows `F - 1 ≤ v` on `[ψ, χ]` ("the projection of
Lemma A.2.2 still applies even if `Y` initially increases").

We follow that argument in the variable `x ∈ [ψ, χ]`, with `a = -cos θ ∈ [0, 1/2)`.
On phase III, `s F' = 1 + c F`. On phase IV, `s F' = c F + (1 + G)/2` with the reflected middle
arm `G(x) = F(θ - x) ∈ [0, 1]`, where `G ≤ 1` comes from `h > 0`.
1. `F(x) - 1 ≤ A (x - ψ)` with `A = (1 + c)/s`, starting from `F(ψ) = 1 - h < 1`.
2. `F + B (x - ψ)^2 / 2` increases, with `B = -c (1 + c)/s^2 ≤ 1/3`, so
   `F(x) ≤ v + B L^2 / 2 < v + 1`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase

/-- A Gronwall-type barrier: under `f' ≤ A - κ (f - 1)` the function
`e^{κ (x - ψ)} (f - 1 - A (x - ψ))` decreases on `[x₀, x₁]`, for `ψ ≤ x₀`. -/
theorem barrier_anti {f f' : ℝ → ℝ} {κ A ψ x₀ x₁ : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hψ : ψ ≤ x₀)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x ∈ Ioo x₀ x₁, f' x ≤ A - κ * (f x - 1)) :
    AntitoneOn (fun x => exp (κ * (x - ψ)) * (f x - 1 - A * (x - ψ))) (Icc x₀ x₁) := by
  have hD : ∀ x, HasDerivAt (fun x => exp (κ * (x - ψ)) * (f x - 1 - A * (x - ψ)))
      (exp (κ * (x - ψ)) * κ * (f x - 1 - A * (x - ψ)) + exp (κ * (x - ψ)) * (f' x - A)) x := by
    intro x
    have h1 : HasDerivAt (fun x => exp (κ * (x - ψ))) (exp (κ * (x - ψ)) * κ) x := by
      have := ((hasDerivAt_id x).sub_const ψ).const_mul κ
      simpa using this.exp
    have h2 : HasDerivAt (fun x => f x - 1 - A * (x - ψ)) (f' x - A) x := by
      have := (((hd x).sub_const 1).sub (((hasDerivAt_id x).sub_const ψ).const_mul A))
      simp only [mul_one] at this
      exact this
    exact h1.mul h2
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => (hD x).hasDerivWithinAt)
    fun x hx => ?_
  rw [interior_Icc] at hx
  have hb' := hb x hx
  have he := exp_pos (κ * (x - ψ))
  have hx0 : 0 ≤ x - ψ := by linarith [hx.1]
  have : κ * (f x - 1 - A * (x - ψ)) + (f' x - A) ≤ 0 := by nlinarith [mul_nonneg hκ (mul_nonneg hA hx0)]
  nlinarith

/-- Under `f' ≥ -B (x - ψ)`, the function `f + B (x - ψ)^2 / 2` increases on `[x₀, x₁]`. -/
theorem quad_mono {f f' : ℝ → ℝ} {B ψ x₀ x₁ : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Ioo x₀ x₁, -(B * (x - ψ)) ≤ f' x) :
    MonotoneOn (fun x => f x + B * (x - ψ) ^ 2 / 2) (Icc x₀ x₁) := by
  have hD : ∀ x, HasDerivAt (fun x => f x + B * (x - ψ) ^ 2 / 2) (f' x + B * (x - ψ)) x := by
    intro x
    have h2 := ((((hasDerivAt_id x).sub_const ψ).pow 2).const_mul B).div_const 2
    refine ((hd x).add h2).congr_deriv ?_
    simp only [id]; ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => (hD x).hasDerivWithinAt)
    fun x hx => ?_
  rw [interior_Icc] at hx
  linarith [hb x hx]

theorem hasDerivAt_Bcoef (θ φ ψ x : ℝ) :
    HasDerivAt (Bcoef θ φ ψ) (cos θ / sin θ * Bcoef θ φ ψ x +
      exp (cos θ / sin θ * (θ - x - φ)) / (2 * sin θ)) x :=
  hasDerivAt_linODE _ (by fun_prop) _ _ _

theorem hasDerivAt_Ccoef (θ φ ψ x : ℝ) :
    HasDerivAt (Ccoef θ φ ψ) (cos θ / sin θ * Ccoef θ φ ψ x +
      (F0 θ φ (θ - x) / (2 * sin θ) + 1 / 2)) x :=
  hasDerivAt_linODE _ (by have := continuous_F0 θ φ; fun_prop) _ _ _

/-- The middle arm stays below `s` on `[φ, ψ]` once `F(ψ) < 1` (for `c > -1`). -/
theorem midArm_lt_of_le {θ φ d ψ t : ℝ} (hs : 0 < sin θ) (hc : -1 < cos θ)
    (hψ : midArm θ φ d ψ < sin θ) (ht : t ≤ ψ) : midArm θ φ d t < sin θ := by
  set k := cos θ / sin θ with hk'
  have hD : ∀ x, HasDerivAt (fun x => exp (-(k * x)) * (midArm θ φ d x - sin θ))
      (exp (-(k * x)) * (1 + cos θ)) x := by
    intro x
    have h1 : HasDerivAt (fun x => exp (-(k * x))) (exp (-(k * x)) * (-k)) x := by
      have := ((hasDerivAt_id x).const_mul k).neg
      simpa using this.exp
    have h2 := (hasDerivAt_midArm θ φ d x).sub_const (sin θ)
    refine (h1.mul h2).congr_deriv ?_
    simp only [hk']; field_simp; ring
  have hmono : Monotone fun x => exp (-(k * x)) * (midArm θ φ d x - sin θ) :=
    monotone_of_deriv_nonneg (fun x => (hD x).differentiableAt) fun x => by
      rw [(hD x).deriv]; exact mul_nonneg (exp_pos _).le (by linarith)
  have h := hmono ht
  simp only at h
  have h0 : exp (-(k * ψ)) * (midArm θ φ d ψ - sin θ) < 0 :=
    mul_neg_of_pos_of_neg (exp_pos _) (by linarith)
  by_contra hcon
  push Not at hcon
  have := mul_nonneg (exp_pos (-(k * t))).le (sub_nonneg.mpr hcon)
  linarith

/-- **`F ≤ v + 1` on `[ψ, χ]`** (proof of Lemma 16.4.2: "the projection of Lemma A.2.2 still
applies even if `Y` initially increases"). -/
theorem Fx_le_v_add_one {θ φ ψ d : ℝ} (hs : 0 < sin θ) (hc1 : -(1 / 2) < cos θ)
    (hc0 : cos θ ≤ 0) (hθ : θ < 2.1) (hφ : 0 < φ) (hφψ : φ < ψ) (hψ : ψ < θ - ψ) (hd : 0 ≤ d)
    (hh : midArm θ φ d ψ < sin θ) :
    ∀ x ∈ Icc ψ (θ - φ), Fx θ φ ψ d x ≤ (d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) / sin θ + 1 := by
  set s := sin θ with hsd
  set c := cos θ with hcd
  set k := c / s with hk
  have hks : k * s = c := by simp only [hk]; field_simp
  set A := (1 + c) / s with hA
  set κ := -c / s with hκ
  set B := κ * A with hB
  have hA0 : 0 ≤ A := div_nonneg (by linarith) hs.le
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) hs.le
  have hB0 : 0 ≤ B := mul_nonneg hκ0 hA0
  -- the two pieces
  set F3 : ℝ → ℝ := fun x => midArm θ φ d x / s with hF3
  set F4 : ℝ → ℝ := fun x => (d * Bcoef θ φ ψ x + Ccoef θ φ ψ x) / s with hF4
  set F3' : ℝ → ℝ := fun x => (k * midArm θ φ d x + 1) / s
  set F4' : ℝ → ℝ := fun x => (d * (k * Bcoef θ φ ψ x + exp (k * (θ - x - φ)) / (2 * s)) +
    (k * Ccoef θ φ ψ x + (F0 θ φ (θ - x) / (2 * s) + 1 / 2))) / s
  have hd3 : ∀ x, HasDerivAt F3 (F3' x) x := fun x => (hasDerivAt_midArm θ φ d x).div_const s
  have hd4 : ∀ x, HasDerivAt F4 (F4' x) x := fun x =>
    (((hasDerivAt_Bcoef θ φ ψ x).const_mul d).add (hasDerivAt_Ccoef θ φ ψ x)).div_const s
  -- `s F3' = 1 + c F3`
  have e3 : ∀ x, F3' x = (1 + c * F3 x) / s := by
    intro x; simp only [F3', F3, hk]; field_simp; ring
  -- `s F4' = c F4 + (1 + G)/2`, `G = midArm (θ - x) / s`
  have e4 : ∀ x, F4' x = (c * F4 x + (1 + midArm θ φ d (θ - x) / s) / 2) / s := by
    intro x; simp only [F4', F4, midArm, hk, hsd, hcd]
    field_simp; ring
  have hG : ∀ x ∈ Ioo (θ - ψ) (θ - φ), 0 ≤ midArm θ φ d (θ - x) ∧ midArm θ φ d (θ - x) ≤ s := by
    intro x hx
    refine ⟨midArm_nonneg hd (by linarith [hx.2]), ?_⟩
    exact (midArm_lt_of_le hs (by linarith) hh (by linarith [hx.1])).le
  have h34 : F3 (θ - ψ) = F4 (θ - ψ) := by
    simp only [F3, F4]; rw [← Fx_of_le le_rfl, ← Fx_of_ge le_rfl]
  -- Step 1: `F - 1 ≤ A (x - ψ)`
  have hQ3 := barrier_anti (f := F3) (κ := κ) (A := A) (ψ := ψ) (x₀ := ψ) (x₁ := θ - ψ) hκ0 hA0
    le_rfl hd3 fun x _ => by
      rw [e3]; simp only [hA, hκ]; field_simp; ring_nf; rfl
  have hQ4 := barrier_anti (f := F4) (κ := κ) (A := A) (ψ := ψ) (x₀ := θ - ψ) (x₁ := θ - φ) hκ0
    hA0 (by linarith) hd4 fun x hx => by
      rw [e4]
      have hG' := hG x hx
      have h1 : (c * F4 x + (1 + midArm θ φ d (θ - x) / s) / 2) ≤ c * F4 x + 1 := by
        have : midArm θ φ d (θ - x) / s ≤ 1 := (div_le_one hs).mpr hG'.2
        linarith
      calc (c * F4 x + (1 + midArm θ φ d (θ - x) / s) / 2) / s ≤ (c * F4 x + 1) / s :=
            div_le_div_of_nonneg_right h1 hs.le
        _ = A - κ * (F4 x - 1) := by simp only [hA, hκ]; field_simp; ring
  have hF3ψ : F3 ψ - 1 < 0 := by
    simp only [F3]; rw [sub_neg, div_lt_one hs]; exact hh
  have hup3 : ∀ x ∈ Icc ψ (θ - ψ), F3 x - 1 ≤ A * (x - ψ) := by
    intro x hx
    have h := hQ3 ⟨le_rfl, by linarith⟩ hx hx.1
    simp only [sub_self, mul_zero, exp_zero, one_mul] at h
    have he := exp_pos (κ * (x - ψ))
    by_contra hcon
    push Not at hcon
    have := mul_pos he (sub_pos.mpr hcon)
    nlinarith
  have hup4 : ∀ x ∈ Icc (θ - ψ) (θ - φ), F4 x - 1 ≤ A * (x - ψ) := by
    intro x hx
    have h := hQ4 ⟨le_rfl, by linarith⟩ hx hx.1
    have h' := hQ3 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    simp only [sub_self, mul_zero, exp_zero, one_mul] at h h'
    rw [← h34] at h
    have he := exp_pos (κ * (x - ψ))
    by_contra hcon
    push Not at hcon
    have := mul_pos he (sub_pos.mpr hcon)
    nlinarith
  -- Step 2: `F + B (x - ψ)^2 / 2` increases
  have hR3 := quad_mono (f := F3) (B := B) (ψ := ψ) (x₀ := ψ) (x₁ := θ - ψ) hd3 fun x hx => by
    rw [e3]
    have hu := hup3 x ⟨hx.1.le, hx.2.le⟩
    have : c * (F3 x - 1) ≥ c * (A * (x - ψ)) := mul_le_mul_of_nonpos_left hu hc0
    rw [le_div_iff₀ hs]
    have eB : -(B * (x - ψ)) * s = c * (A * (x - ψ)) := by
      simp only [hB, hκ]; field_simp
    rw [eB]; nlinarith
  have hR4 := quad_mono (f := F4) (B := B) (ψ := ψ) (x₀ := θ - ψ) (x₁ := θ - φ) hd4 fun x hx => by
    rw [e4]
    have hu := hup4 x ⟨hx.1.le, hx.2.le⟩
    have : c * (F4 x - 1) ≥ c * (A * (x - ψ)) := mul_le_mul_of_nonpos_left hu hc0
    have hG' := hG x hx
    have hg0 : 0 ≤ midArm θ φ d (θ - x) / s := div_nonneg hG'.1 hs.le
    rw [le_div_iff₀ hs]
    have eB : -(B * (x - ψ)) * s = c * (A * (x - ψ)) := by
      simp only [hB, hκ]; field_simp
    rw [eB]; nlinarith
  -- `B L^2 / 2 ≤ 1`
  have hBL : B * (θ - φ - ψ) ^ 2 / 2 ≤ 1 := by
    have hsq : s ^ 2 = (1 - c) * (1 + c) := by
      have := sin_sq_add_cos_sq θ; simp only [s, c] at this ⊢; nlinarith
    have eB : B = -c / (1 - c) := by
      simp only [hB, hκ, hA]
      have h1c : 0 < 1 + c := by linarith
      have h1c' : 0 < 1 - c := by linarith
      field_simp; rw [hsq]; ring
    have hB3 : B ≤ 1 / 3 := by
      rw [eB, div_le_iff₀ (by linarith)]; linarith
    have hL0 : 0 ≤ θ - φ - ψ := by linarith
    have hL : (θ - φ - ψ) ^ 2 ≤ 2.1 ^ 2 := by
      have : θ - φ - ψ ≤ 2.1 := by linarith
      nlinarith
    nlinarith
  have hend : F4 (θ - φ) + B * ((θ - φ) - ψ) ^ 2 / 2 ≤
      (d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) / s + 1 := by
    simp only [F4]
    have : (θ - φ) - ψ = θ - φ - ψ := rfl
    linarith
  intro x hx
  rcases le_total x (θ - ψ) with hx3 | hx4
  · rw [Fx_of_le hx3]
    have h1 := hR3 ⟨hx.1, hx3⟩ ⟨by linarith, le_rfl⟩ hx3
    have h2 := hR4 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    simp only at h1 h2
    rw [h34] at h1
    have : 0 ≤ B * (x - ψ) ^ 2 / 2 := by positivity
    show F3 x ≤ _
    linarith
  · rw [Fx_of_ge hx4]
    have h2 := hR4 ⟨hx4, hx.2⟩ ⟨by linarith, le_rfl⟩ hx.2
    simp only at h2
    have : 0 ≤ B * (x - ψ) ^ 2 / 2 := by positivity
    show F4 x ≤ _
    linarith

/-- **The projection inequality at every Gerver root over `[π/2, θ₂)`** (the middle inequality
of Lemma A.2.1, checked via Lemma A.2.2 in the proof of Lemma 16.4.2). -/
theorem gerver_projection {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    dOf θ φ ψ * sin (φ + ψ) < bOf θ φ ψ * sin (θ - (φ + ψ)) := by
  obtain ⟨-, hNC, hTC, hd0, hb0⟩ := gerver_root_facts hθ hroot
  have hh := gerver_h_pos hθ hroot
  have hθ₁ := hθ.2.trans θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  obtain ⟨hs86, -, hc1, hc0, -, -, -⟩ := obtuse_trig hθ.1 hθ₁
  have hs : 0 < sin θ := by linarith
  have hπ : θ < π := by linarith [pi_pos]
  have h21 : θ < 2.1 := by linarith [pi_lt_d2]
  have hψ' : ψ < θ - ψ := by linarith
  set d := dOf θ φ ψ
  set b := bOf θ φ ψ with hbdef
  have hmid : midArm θ φ d ψ < sin θ := by
    rw [hf, sub_pos, div_lt_one hs] at hh; exact hh
  have hT : Tres θ φ ψ = 0 := by
    rw [Tres, Tgen_eq_TC hs.ne' hφψ.le hψ'.le]; exact hTC
  have hN : Nres θ φ ψ = 0 := by
    rw [Nres, Ngen_eq_NC hs.ne' hφψ.le hψ'.le]; exact hNC
  have hP := proj_TN θ φ ψ
  rw [hT, hN, mul_zero, mul_zero, sub_zero] at hP
  set L := θ - (φ + ψ) with hL
  have hbound := Fx_le_v_add_one hs hc1 hc0 h21 hφ hφψ hψ' hd0.le hmid
  set v := b / sin θ with hv
  have hF := continuous_Fx θ φ ψ d
  have hle : (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x - ψ)) ≤
      ∫ x in ψ..θ - φ, v * sin (x - ψ) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have h1 := hbound x hx
    have h2 : 0 ≤ sin (x - ψ) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
    have : Fx θ φ ψ d x - 1 ≤ v := by
      have : bOf θ φ ψ = d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ) := rfl
      rw [hv, hbdef, this]; linarith
    exact mul_le_mul_of_nonneg_right this h2
  have hconst : (∫ x in ψ..θ - φ, v * sin (x - ψ)) = v * (1 - cos L) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun x => sin x), integral_sin, sub_self, cos_zero]
    rw [hL]; ring_nf
  rw [hconst] at hle
  have hL0 : 0 < L := by rw [hL]; linarith
  have hLπ : L < π := by rw [hL]; linarith
  have hsL : 0 < sin L := sin_pos_of_pos_of_lt_pi hL0 hLπ
  have hcL : 0 < 1 + cos L := by
    nlinarith [sin_sq_add_cos_sq L, neg_one_le_cos L, cos_le_one L]
  have hsq : sin L ^ 2 = (1 - cos L) * (1 + cos L) := by nlinarith [sin_sq_add_cos_sq L]
  have hlt' : d * sin L ≤ v * (1 - cos L) := by linarith
  have h1 : d * sin L * (1 + cos L) ≤ v * sin L ^ 2 := by
    rw [hsq]; nlinarith
  have h2 : d * (1 + cos L) ≤ v * sin L := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h3 : d * sin θ * (1 + cos L) ≤ b * sin L := by
    have := mul_le_mul_of_nonneg_right h2 hs.le
    have e : v * sin L * sin θ = b * sin L := by rw [hv]; field_simp
    nlinarith
  have hσ : sin (φ + ψ) = sin θ * cos L - cos θ * sin L := by
    rw [hL, ← sin_sub]; ring_nf
  have h4 : d * sin (φ + ψ) < d * sin θ * (1 + cos L) := by
    rw [hσ]
    have hsL1 := sin_le_one L
    have h6 := mul_le_mul_of_nonneg_left hsL1 (neg_nonneg.mpr hc0)
    have : -cos θ * sin L < sin θ := by linarith
    have h5 := mul_lt_mul_of_pos_left this hd0
    linarith
  linarith

end AngledSofa.ObtuseFive
