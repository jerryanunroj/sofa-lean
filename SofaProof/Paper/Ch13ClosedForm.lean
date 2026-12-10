import SofaProof.ObtuseFive.Reduce
import SofaProof.FivePhase.Reduce

/-!
# Lemma 13.5.3: closed form of the matching equations

The matching equations (R, I) of Section 13.5 are two moments of `G − 1` over `[φ, θ − ψ]`.
Lemma 13.5.3 evaluates them using only data at the cuts, by integrating the arm equations once
in the rotating frame. Vectors in the plane are complex numbers: `u_t = e^{it}`,
`v_t = i u_t`, `e = u_{t−θ}`.

* `hasDerivAt_bracket`, `integral_eq_bracket`: on an interval where `sG' = −cG − H` and
  `j = sH' − cH` is constant, `∫ (G − 1) e = [−sG u_t − sH e + (1 − j) v_{t−θ}]`.
* `j_half`, `j_one`: `j = (1 − c)/2` for `H = (1 + F)/2`, and `j = −c` for `H = 1`.
* `moments_iff`: (R, I) are the components of `∫ (G − 1) e` in the frame at `φ − θ`.
* `lemma_13_5_3_obtuse`: the obtuse type (`ψ ≥ θ/2`, one interval), for `momentRO`, `momentIO`.
* `lemma_13_5_3_gerver`: the Gerver type (`φ < ψ < θ − ψ`, split at `ψ`), for `momentR`,
  `momentI`.
-/

noncomputable section

namespace AngledSofa

namespace Ch13

open Real Set intervalIntegral

/-- The unit vector `u_t = (cos t, sin t)`, as the complex number `e^{it}`. -/
def uC (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma hasDerivAt_uC (t : ℝ) : HasDerivAt uC (Complex.I * uC t) t := by
  have h := ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => rfl)
  simp [uC]; ring

lemma uC_sub (t θ : ℝ) : uC (t - θ) = uC t * ((cos θ : ℂ) - sin θ * Complex.I) := by
  unfold uC
  rw [show ((t - θ : ℝ) : ℂ) * Complex.I = t * Complex.I + (-θ : ℝ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_mul_I (((-θ : ℝ)) : ℂ)]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- The bracket `−sG u_t − sH e + (1 − j) v_{t−θ}` of Lemma 13.5.3, with `e = u_{t−θ}` and
`v_{t−θ} = i u_{t−θ}`. -/
def bracket (θ j : ℝ) (G H : ℝ → ℝ) (t : ℝ) : ℂ :=
  -((sin θ * G t : ℝ) : ℂ) * uC t - ((sin θ * H t : ℝ) : ℂ) * uC (t - θ) +
    ((1 - j : ℝ) : ℂ) * (Complex.I * uC (t - θ))

/-- **The rotating-frame primitive** (proof of Lemma 13.5.3): on an interval where
`sG' = −cG − H` and `sH' − cH = j` is constant, `(G − 1) e` has primitive the bracket. -/
theorem hasDerivAt_bracket {θ j : ℝ} {G H : ℝ → ℝ} {t G' H' : ℝ}
    (hG : HasDerivAt G G' t) (hG' : sin θ * G' = -cos θ * G t - H t)
    (hH : HasDerivAt H H' t) (hH' : sin θ * H' - cos θ * H t = j) :
    HasDerivAt (bracket θ j G H) (((G t - 1 : ℝ) : ℂ) * uC (t - θ)) t := by
  have hu := hasDerivAt_uC t
  have he : HasDerivAt (fun t => uC (t - θ)) (Complex.I * uC (t - θ)) t :=
    (hasDerivAt_uC (t - θ)).comp_sub_const t θ
  have h1 := ((hG.const_mul (sin θ)).ofReal_comp.neg).mul hu
  have h2 := ((hH.const_mul (sin θ)).ofReal_comp).mul he
  have h3 := (he.const_mul Complex.I).const_mul ((1 - j : ℝ) : ℂ)
  refine ((h1.sub h2).add h3).congr_deriv ?_
  rw [uC_sub]
  have hsc := sin_sq_add_cos_sq θ
  set S := sin θ
  set C := cos θ
  have hG'' : ((S * G' : ℝ) : ℂ) = ((-C * G t - H t : ℝ) : ℂ) := by rw [hG']
  have hH'' : ((S * H' : ℝ) : ℂ) = ((j + C * H t : ℝ) : ℂ) := by congr 1; linarith
  have hsc' : ((S ^ 2 + C ^ 2 : ℝ) : ℂ) = 1 := by rw [hsc]; simp
  simp only [Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at hG'' hH'' hsc' ⊢
  linear_combination (-(uC t)) * hG'' - (uC t * ((C : ℂ) - S * Complex.I)) * hH'' -
    (uC t * (H t : ℂ)) * hsc' + (((1 - j : ℂ)) * (uC t * ((C : ℂ) - S * Complex.I)) +
      uC t * (H t : ℂ) * (S : ℂ) ^ 2) * Complex.I_sq

/-- **Lemma 13.5.3**, one interval: if `sG' = −cG − H` and `sH' − cH = j` on `[a, b]`, then
`∫_a^b (G − 1) e dt = [−sG u_t − sH e + (1 − j) v_{t−θ}]_a^b`. -/
theorem integral_eq_bracket {θ j a b : ℝ} {G H G' H' : ℝ → ℝ} (hab : a ≤ b)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (G' t) t)
    (hG' : ∀ t ∈ Icc a b, sin θ * G' t = -cos θ * G t - H t)
    (hH : ∀ t ∈ Icc a b, HasDerivAt H (H' t) t)
    (hH' : ∀ t ∈ Icc a b, sin θ * H' t - cos θ * H t = j) :
    ∫ t in a..b, ((G t - 1 : ℝ) : ℂ) * uC (t - θ) = bracket θ j G H b - bracket θ j G H a := by
  have hcont : ContinuousOn G (Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  apply integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact hasDerivAt_bracket (hG t ht) (hG' t ht) (hH t ht) (hH' t ht)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply ContinuousOn.mul
    · exact Complex.continuous_ofReal.comp_continuousOn (hcont.sub continuousOn_const)
    · exact (by unfold uC; fun_prop : Continuous fun t : ℝ => uC (t - θ)).continuousOn

/-- `j` is constant on each interval (Lemma 13.5.3): with `sF' = 1 + cF`, the choice
`H = (1 + F)/2` gives `j = (1 − c)/2`, and `H = 1` gives `j = −c`. -/
theorem j_half {θ : ℝ} {F : ℝ → ℝ} {t F' : ℝ} (hF : sin θ * F' = 1 + cos θ * F t) :
    sin θ * (F' / 2) - cos θ * ((1 + F t) / 2) = (1 - cos θ) / 2 := by
  linear_combination hF / 2

theorem j_one (θ : ℝ) : sin θ * 0 - cos θ * 1 = -cos θ := by ring

/-- The two moments `(R, I)` are the components of `∫ (G − 1) e` in the frame at `φ − θ`:
`(R, I)` holds exactly when `∫_φ^b (G − 1) e = sF(φ) u_{φ−θ}`. -/
theorem moments_iff {θ φ b X : ℝ} {G : ℝ → ℝ}
    (hG : IntervalIntegrable G MeasureTheory.volume φ b) :
    ((∫ t in φ..b, (G t - 1) * cos (t - φ)) = X ∧ (∫ t in φ..b, (G t - 1) * sin (t - φ)) = 0) ↔
      (∫ t in φ..b, ((G t - 1 : ℝ) : ℂ) * uC (t - θ)) = (X : ℂ) * uC (φ - θ) := by
  have hc : IntervalIntegrable (fun t => G t - 1) MeasureTheory.volume φ b :=
    hG.sub intervalIntegrable_const
  have hic : IntervalIntegrable (fun t => (G t - 1) * cos (t - φ)) MeasureTheory.volume φ b :=
    hc.mul_continuousOn (by fun_prop : Continuous fun t => cos (t - φ)).continuousOn
  have his : IntervalIntegrable (fun t => (G t - 1) * sin (t - φ)) MeasureTheory.volume φ b :=
    hc.mul_continuousOn (by fun_prop : Continuous fun t => sin (t - φ)).continuousOn
  have hcc : IntervalIntegrable (fun t => (((G t - 1) * cos (t - φ) : ℝ) : ℂ))
      MeasureTheory.volume φ b := ⟨hic.1.ofReal, hic.2.ofReal⟩
  have hcs : IntervalIntegrable (fun t => (((G t - 1) * sin (t - φ) : ℝ) : ℂ) * Complex.I)
      MeasureTheory.volume φ b := (show IntervalIntegrable (fun t => (((G t - 1) * sin (t - φ) : ℝ) : ℂ))
      MeasureTheory.volume φ b from ⟨his.1.ofReal, his.2.ofReal⟩).mul_const _
  have hsplit : ∀ t, ((G t - 1 : ℝ) : ℂ) * uC (t - θ) = uC (φ - θ) *
      ((((G t - 1) * cos (t - φ) : ℝ) : ℂ) + (((G t - 1) * sin (t - φ) : ℝ) : ℂ) * Complex.I) := by
    intro t
    have e : uC (t - θ) = uC (φ - θ) * uC (t - φ) := by
      unfold uC; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e]
    unfold uC
    rw [Complex.exp_mul_I (((t - φ : ℝ)) : ℂ), ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hcc hcs, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hu : uC (φ - θ) ≠ 0 := Complex.exp_ne_zero _
  rw [mul_comm (X : ℂ), mul_right_inj' hu]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨h1, h2⟩

/-- A complex integrand that agrees on `[a, b]` with one built from a continuous function is
interval integrable. -/
theorem intervalIntegrable_of_eqOn {θ a b : ℝ} {G G₀ : ℝ → ℝ} (hab : a ≤ b)
    (h0 : ContinuousOn G₀ (Icc a b)) (h : EqOn G G₀ (Icc a b)) :
    IntervalIntegrable (fun t => ((G t - 1 : ℝ) : ℂ) * uC (t - θ)) MeasureTheory.volume a b ∧
      IntervalIntegrable G MeasureTheory.volume a b := by
  have hG : ContinuousOn G (Icc a b) := h0.congr h
  constructor
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (Complex.continuous_ofReal.comp_continuousOn (hG.sub continuousOn_const)).mul
      (by unfold uC; fun_prop : Continuous fun t : ℝ => uC (t - θ)).continuousOn
  · exact hG.intervalIntegrable_of_Icc hab

/-- `τ (1 + c) = s` for `0 < θ < π`. -/
theorem tau_mul {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) : tan (θ / 2) * (1 + cos θ) = sin θ := by
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have e2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  rw [tan_eq_sin_div_cos, e1, e2]
  field_simp
  ring

/-! ### The obtuse type (one interval) -/

/-- `G = (g − τ)/s` on `[φ, θ − ψ]` for the obtuse type, with `g = gII`. -/
def GO (θ φ lam t : ℝ) : ℝ := (gII θ φ lam t - tan (θ / 2)) / sin θ

/-- `H = (1 + F)/2` with `F = (fMid − τ)/s`. -/
def HO (θ φ lam t : ℝ) : ℝ := (1 + (fMid θ φ lam t - tan (θ / 2)) / sin θ) / 2

/-- **Lemma 13.5.3, obtuse type.** Here `ψ ≥ θ/2`, so `ψ` is not interior to `[φ, θ − ψ]` and
there is one interval, with `H = (1 + F)/2` and `j = (1 − c)/2`. The matching equations
(R, I) (`momentRO = 0`, `momentIO = 0`) are equivalent to the closed form
`[−sG u_t − sH e + (1 − j) v_{t−θ}]_φ^{θ−ψ} = sF(φ) u_{φ−θ}`. -/
theorem lemma_13_5_3_obtuse {θ φ ψ lam : ℝ} (h0 : 0 < θ) (h1 : θ < π) (hφ : φ ≤ θ - ψ) :
    (ObtuseFive.momentRO θ φ ψ lam = 0 ∧ ObtuseFive.momentIO θ φ ψ lam = 0) ↔
      bracket θ ((1 - cos θ) / 2) (GO θ φ lam) (HO θ φ lam) (θ - ψ) -
          bracket θ ((1 - cos θ) / 2) (GO θ φ lam) (HO θ φ lam) φ =
        ((fI θ lam φ - tan (θ / 2) : ℝ) : ℂ) * uC (φ - θ) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hτ := tau_mul h0 h1
  have hGc : Continuous (GO θ φ lam) := by
    unfold GO; have := continuous_gII θ φ lam; fun_prop
  have key := moments_iff (θ := θ) (X := fI θ lam φ - tan (θ / 2))
    (hGc.continuousOn.intervalIntegrable_of_Icc hφ)
  rw [integral_eq_bracket (j := (1 - cos θ) / 2) (G := GO θ φ lam) (H := HO θ φ lam) hφ
    (G' := fun t => (-(cos θ / sin θ) * gII θ φ lam t +
        (1 / 2 - tan (θ / 2) / (2 * sin θ) - fMid θ φ lam t / (2 * sin θ))) / sin θ)
    (H' := fun t => ((cos θ / sin θ * fMid θ φ lam t + tan (θ / 2) / sin θ) / sin θ) / 2)
    (fun t _ => ((hasDerivAt_gII θ φ lam t).sub_const _).div_const _)
    (fun t _ => by unfold GO HO; field_simp; linear_combination (-2 : ℝ) * hτ)
    (fun t _ => (((hasDerivAt_fMid θ φ lam t).sub_const _).div_const _ |>.const_add 1).div_const 2)
    (fun t _ => by unfold HO; field_simp; linear_combination (1 : ℝ) * hτ)] at key
  unfold ObtuseFive.momentRO ObtuseFive.momentIO
  rw [sub_eq_zero]
  exact key

/-! ### The Gerver type (two intervals, split at `ψ`) -/

/-- `G` on `[φ, ψ]` for the Gerver type: `g(t) = f(θ − t)` lies in phase IV. -/
def G₁ (θ φ ψ lam t : ℝ) : ℝ := (fIV θ φ ψ lam (θ - t) - tan (θ / 2)) / sin θ

/-- `G` on `[ψ, θ − ψ]` for the Gerver type: `g(t) = f(θ − t)` lies in phase III. -/
def G₂ (θ φ lam t : ℝ) : ℝ := (fMid θ φ lam (θ - t) - tan (θ / 2)) / sin θ

/-- **Lemma 13.5.3, Gerver type.** Here `φ < ψ < θ − ψ`, so `[φ, θ − ψ]` is split at `ψ`:
on `[φ, ψ]`, `H = (1 + F)/2` and `j = (1 − c)/2`; on `[ψ, θ − ψ]`, `H = 1` and `j = −c`.
The matching equations (R, I) (`momentR = 0`, `momentI = 0`) are equivalent to the sum of the
two brackets, each with the values from its own interval, being `sF(φ) u_{φ−θ}`. -/
theorem lemma_13_5_3_gerver {θ φ ψ lam : ℝ} (h0 : 0 < θ) (h1 : θ < π) (hφψ : φ < ψ)
    (hψ : ψ < θ - ψ) :
    (FivePhase.momentR θ φ ψ lam = 0 ∧ FivePhase.momentI θ φ ψ lam = 0) ↔
      (bracket θ ((1 - cos θ) / 2) (G₁ θ φ ψ lam) (HO θ φ lam) ψ -
          bracket θ ((1 - cos θ) / 2) (G₁ θ φ ψ lam) (HO θ φ lam) φ) +
        (bracket θ (-cos θ) (G₂ θ φ lam) (fun _ => 1) (θ - ψ) -
          bracket θ (-cos θ) (G₂ θ φ lam) (fun _ => 1) ψ) =
        ((fI θ lam φ - tan (θ / 2) : ℝ) : ℂ) * uC (φ - θ) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hτ := tau_mul h0 h1
  have hfIV : Continuous (fIV θ φ ψ lam) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_fIV θ φ ψ lam t).continuousAt
  have hfM := continuous_fMid θ φ lam
  have hG₁c : Continuous (G₁ θ φ ψ lam) := by unfold G₁; fun_prop
  have hG₂c : Continuous (G₂ θ φ lam) := by unfold G₂; fun_prop
  have e1 : EqOn (FivePhase.armG θ φ ψ lam) (G₁ θ φ ψ lam) (Icc φ ψ) := by
    intro t ht
    unfold FivePhase.armG G₁
    congr 2
    rcases eq_or_lt_of_le ht.2 with h | h
    · subst h
      rw [fivePhaseArm_of_mid (by linarith) le_rfl, fIV_self]
    · exact fivePhaseArm_of_IV (by linarith) (by linarith) (by linarith [ht.1])
  have e2 : EqOn (FivePhase.armG θ φ ψ lam) (G₂ θ φ lam) (Icc ψ (θ - ψ)) := by
    intro t ht
    unfold FivePhase.armG G₂
    rw [fivePhaseArm_of_mid (by linarith [ht.2]) (by linarith [ht.1])]
  obtain ⟨i1, j1⟩ := intervalIntegrable_of_eqOn (θ := θ) hφψ.le hG₁c.continuousOn e1
  obtain ⟨i2, j2⟩ := intervalIntegrable_of_eqOn (θ := θ) hψ.le hG₂c.continuousOn e2
  have key := moments_iff (θ := θ) (X := fI θ lam φ - tan (θ / 2)) (j1.trans j2)
  rw [← integral_add_adjacent_intervals i1 i2,
    integral_congr (g := fun t => ((G₁ θ φ ψ lam t - 1 : ℝ) : ℂ) * uC (t - θ))
      (fun t ht => by rw [uIcc_of_le hφψ.le] at ht; simp only [e1 ht]),
    integral_congr (a := ψ) (b := θ - ψ) (g := fun t => ((G₂ θ φ lam t - 1 : ℝ) : ℂ) * uC (t - θ))
      (fun t ht => by rw [uIcc_of_le hψ.le] at ht; simp only [e2 ht]),
    integral_eq_bracket (j := (1 - cos θ) / 2) (G := G₁ θ φ ψ lam) (H := HO θ φ lam) hφψ.le
      (G' := fun t => -(cos θ / sin θ * fIV θ φ ψ lam (θ - t) +
        ((fMid θ φ lam (θ - (θ - t)) + tan (θ / 2)) / (2 * sin θ) - 1 / 2)) / sin θ)
      (H' := fun t => ((cos θ / sin θ * fMid θ φ lam t + tan (θ / 2) / sin θ) / sin θ) / 2)
      (fun t _ => (((hasDerivAt_fIV θ φ ψ lam (θ - t)).comp_const_sub θ t).sub_const _).div_const _)
      (fun t _ => by unfold G₁ HO; rw [sub_sub_cancel]; field_simp;
                     linear_combination (-2 : ℝ) * hτ)
      (fun t _ => (((hasDerivAt_fMid θ φ lam t).sub_const _).div_const _ |>.const_add 1).div_const 2)
      (fun t _ => by unfold HO; field_simp; linear_combination (1 : ℝ) * hτ),
    integral_eq_bracket (j := -cos θ) (G := G₂ θ φ lam) (H := fun _ => 1) hψ.le
      (G' := fun t => -(cos θ / sin θ * fMid θ φ lam (θ - t) + tan (θ / 2) / sin θ) / sin θ)
      (H' := fun _ => 0)
      (fun t _ => (((hasDerivAt_fMid θ φ lam (θ - t)).comp_const_sub θ t).sub_const _).div_const _)
      (fun t _ => by unfold G₂; field_simp; linear_combination (-1 : ℝ) * hτ)
      (fun t _ => hasDerivAt_const _ _)
      (fun t _ => by ring)] at key
  unfold FivePhase.momentR FivePhase.momentI
  rw [sub_eq_zero]
  exact key

end Ch13

end AngledSofa
