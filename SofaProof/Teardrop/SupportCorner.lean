import SofaProof.Teardrop.Support

/-!
# Why the teardrop fits: the supporting half-plane at the inner corner

For `t ∈ [0, γ]` let `N(t) = ρA e₁ + ρC e₂ = J q'(t)`.  We prove that every point `z` of the
three boundary curves satisfies `N(t) · (z - q(t)) ≥ 0` (the supporting half-plane at `q(t)` in
"Admissibility in Theorem 14.1.3").  Since both coefficients of `N` are positive, this
half-plane misses the open inner wedge of `L(t, q(t))`.

The key input is that the tangent `q'` of the corner path turns monotonically (proof of
Lemma 14.2.4): `q' × q'' = 3 ρA² + 3 ρC² + 4 c ρA ρC - ρA - ρC ≥ 0`, which is
`|z|² + |z|² (arg z)'` in the paper's notation, nonnegative because `ρA + ρC ≥ 2 / (2 + c)`.
Since `q'` stays in the open lower half-plane, its slope `κ = q'ₓ / (-q'_y)` is then
monotone, and `q'(t) × q'(x) = q'_y(t) q'_y(x) (κ(x) - κ(t))` has the sign of `x - t`.
-/

noncomputable section

namespace AngledSofa.Teardrop

open Real Set

set_option linter.unusedSectionVars false

/-- The derivative of `ρA`, from (14.2). -/
def dA (θ t : ℝ) : ℝ := (2 * ρC θ t + cos θ * ρA θ t - 1) / sin θ
/-- The derivative of `ρC`, from (14.2). -/
def dC (θ t : ℝ) : ℝ := (1 - 2 * ρA θ t - cos θ * ρC θ t) / sin θ

theorem hasDerivAt_Qx {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (Qx θ) (-(dA θ t * cos (θ + t) - ρA θ t * sin (θ + t)) -
      (dC θ t * cos t - ρC θ t * sin t)) t := by
  have hc : HasDerivAt (fun x => cos (θ + x)) (-sin (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).cos
  have := ((hasDerivAt_ρA hs t).mul hc).neg.sub ((hasDerivAt_ρC hs t).mul (hasDerivAt_cos t))
  exact this.congr_deriv (by unfold dA dC; ring)

theorem hasDerivAt_Qy {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (Qy θ) (-(dA θ t * sin (θ + t) + ρA θ t * cos (θ + t)) -
      (dC θ t * sin t + ρC θ t * cos t)) t := by
  have hsn : HasDerivAt (fun x => sin (θ + x)) (cos (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).sin
  have := ((hasDerivAt_ρA hs t).mul hsn).neg.sub ((hasDerivAt_ρC hs t).mul (hasDerivAt_sin t))
  exact this.congr_deriv (by unfold dA dC; ring)

/-- `q' × q'' = 3 ρA² + 3 ρC² + 4 c ρA ρC - ρA - ρC` (proof of Lemma 14.2.4). -/
theorem cross_Q_Q' {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    Qx θ t * (-(dA θ t * sin (θ + t) + ρA θ t * cos (θ + t)) -
      (dC θ t * sin t + ρC θ t * cos t)) -
    Qy θ t * (-(dA θ t * cos (θ + t) - ρA θ t * sin (θ + t)) -
      (dC θ t * cos t - ρC θ t * sin t)) =
    3 * ρA θ t ^ 2 + 3 * ρC θ t ^ 2 + 4 * cos θ * ρA θ t * ρC θ t - ρA θ t - ρC θ t := by
  have e1 := sin_sq_add_cos_sq (θ + t)
  have e2 := sin_sq_add_cos_sq t
  have e3 : cos (θ + t) * cos t + sin (θ + t) * sin t = cos θ := by
    rw [← cos_sub]; ring_nf
  have e4 : sin (θ + t) * cos t - cos (θ + t) * sin t = sin θ := by
    rw [← sin_sub]; ring_nf
  have hdA : sin θ * dA θ t = 2 * ρC θ t + cos θ * ρA θ t - 1 := by
    unfold dA; field_simp
  have hdC : sin θ * dC θ t = 1 - 2 * ρA θ t - cos θ * ρC θ t := by
    unfold dC; field_simp
  unfold Qx Qy
  linear_combination ρA θ t ^ 2 * e1 + ρC θ t ^ 2 * e2 + 2 * ρA θ t * ρC θ t * e3 +
    (ρC θ t * dA θ t - ρA θ t * dC θ t) * e4 + ρC θ t * hdA - ρA θ t * hdC

/-- The slope `κ = q'ₓ / (-q'_y)` of the tangent of the corner path. -/
def κ (θ t : ℝ) : ℝ := Qx θ t / -Qy θ t

namespace Angle

variable {θ : ℝ} (h : Angle θ)
include h

theorem cross_Q_Q'_nonneg {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    0 ≤ 3 * ρA θ t ^ 2 + 3 * ρC θ t ^ 2 + 4 * cos θ * ρA θ t * ρC θ t - ρA θ t - ρC θ t := by
  have hp := h.ρA_add_ρC_ge ht.1 ht.2
  have h2 := two_add_cos_pos θ
  have hc := h.cos_nonpos
  have hc1 := h.neg_one_lt_cos
  have hA := h.ρA_pos ht.1 ht.2
  have hC := h.ρC_pos ht.1 ht.2
  set p := ρA θ t + ρC θ t with hpdef
  have hp2 : 2 ≤ (2 + cos θ) * p := by
    rw [div_le_iff₀ h2] at hp; linarith
  have hq : 0 ≤ (3 + 2 * cos θ) * p - 2 := by nlinarith
  have e : 3 * ρA θ t ^ 2 + 3 * ρC θ t ^ 2 + 4 * cos θ * ρA θ t * ρC θ t - ρA θ t - ρC θ t =
      p * ((3 + 2 * cos θ) * p - 2) / 2 + (3 - 2 * cos θ) / 2 * (ρA θ t - ρC θ t) ^ 2 := by
    rw [hpdef]; ring
  rw [e]
  have : 0 ≤ (3 - 2 * cos θ) / 2 * (ρA θ t - ρC θ t) ^ 2 := by
    have : 0 ≤ 3 - 2 * cos θ := by linarith
    positivity
  have : 0 ≤ p * ((3 + 2 * cos θ) * p - 2) / 2 := by
    have : 0 ≤ p := by linarith
    positivity
  linarith

theorem hasDerivAt_κ {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    HasDerivAt (κ θ) ((3 * ρA θ t ^ 2 + 3 * ρC θ t ^ 2 + 4 * cos θ * ρA θ t * ρC θ t -
      ρA θ t - ρC θ t) / (-Qy θ t) ^ 2) t := by
  have hq := (h.Qy_neg ht).ne
  have := (hasDerivAt_Qx h.sin_ne t).div (hasDerivAt_Qy h.sin_ne t).neg (neg_ne_zero.2 hq)
  refine this.congr_deriv ?_
  rw [← cross_Q_Q' h.sin_ne t]
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem κ_mono {t x : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hx : x ∈ Icc 0 (π - θ)) (htx : t ≤ x) :
    κ θ t ≤ κ θ x :=
  le_of_hasDerivAt_nonneg htx (fun _ hy => h.hasDerivAt_κ ⟨ht.1.trans hy.1, hy.2.trans hx.2⟩)
    (fun _ hy => div_nonneg (h.cross_Q_Q'_nonneg ⟨ht.1.trans hy.1, hy.2.trans hx.2⟩)
      (sq_nonneg _))

/-- `q'(t) × q'(x) = q'_y(t) q'_y(x) (κ(x) - κ(t))`. -/
theorem cross_QQ_eq {t x : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hx : x ∈ Icc 0 (π - θ)) :
    Qx θ t * Qy θ x - Qy θ t * Qx θ x = Qy θ t * Qy θ x * (κ θ x - κ θ t) := by
  have h1 := (h.Qy_neg ht).ne
  have h2 := (h.Qy_neg hx).ne
  unfold κ
  field_simp
  ring

/-- The function `u ↦ N(t) · q(u)`, minimized at `u = t`. -/
def Gq (θ t u : ℝ) : ℝ := Lq θ (-Qy θ t) (Qx θ t) u

theorem Gq_ge {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    Gq θ t t ≤ Gq θ t u := by
  have hd : ∀ x, HasDerivAt (fun u => -Gq θ t u)
      (-(Qx θ t * Qy θ x - Qy θ t * Qx θ x)) x := fun x => by
    have := (hasDerivAt_Lq θ (-Qy θ t) (Qx θ t) x).neg
    refine this.congr_deriv ?_
    unfold Qx Qy; ring
  have := le_of_deriv_sign (f := fun u => -Gq θ t u) ht hu (fun x _ => hd x) ?_ ?_
  · linarith
  · intro x hx hxt
    rw [h.cross_QQ_eq ht hx]
    have := mul_pos_of_neg_of_neg (h.Qy_neg ht) (h.Qy_neg hx)
    have := h.κ_mono hx ht hxt
    nlinarith
  · intro x hx htx
    rw [h.cross_QQ_eq ht hx]
    have := mul_pos_of_neg_of_neg (h.Qy_neg ht) (h.Qy_neg hx)
    have := h.κ_mono ht hx htx
    nlinarith

theorem NQ_q_nonneg {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    0 ≤ NQ θ t (qx θ u) (qy θ u) := by
  have e : NQ θ t (qx θ u) (qy θ u) = Gq θ t u - Gq θ t t := by
    unfold NQ Gq Lq; ring
  rw [e]; linarith [h.Gq_ge ht hu]

/-- `N(t) · (A(γ) - q(0)) = ℓ (-q'_y(t)) ≥ 0`: the upper edge. -/
theorem LA_end_eq (p r : ℝ) :
    LA θ p r (π - θ) = Lq θ p r 0 + p * (sin θ * ρA θ 0) := by
  unfold LA Lq; rw [h.Ax_end, h.Ay_end, qx_zero, qy_zero]; ring

/-- The lower edge. -/
theorem LC_zero_eq (p r : ℝ) :
    LC θ p r 0 = Lq θ p r (π - θ) + p * (sin θ * ρA θ 0) := by
  unfold LC Lq; rw [h.Cx_zero, h.Cy_zero, h.qx_end, h.qy_end]; ring

/-- The supporting half-plane at `q(t)`, with margin: `N(t) · (A(u) - q(t)) ≥ ℓ |q'_y(t)|`. -/
theorem NQ_A_ge {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    -Qy θ t * (sin θ * ρA θ 0) ≤ NQ θ t (Ax θ u) (Ay θ u) := by
  set ax := Qx θ t
  set ay := Qy θ t
  have hay : ay < 0 := h.Qy_neg ht
  have hℓ := h.edge_length.2.2
  have e : NQ θ t (Ax θ u) (Ay θ u) = LA θ (-ay) ax u - Gq θ t t := by
    unfold NQ Gq LA Lq; ring
  rw [e]
  have hpℓ : 0 ≤ -ay * (sin θ * ρA θ 0) := mul_nonneg (by linarith) hℓ.le
  -- The two routes around the boundary.
  have hend : Gq θ t t + -ay * (sin θ * ρA θ 0) ≤ LA θ (-ay) ax (π - θ) := by
    rw [h.LA_end_eq]
    have : Gq θ t t ≤ Lq θ (-ay) ax 0 := h.Gq_ge ht h.zero_mem_Icc
    linarith
  have hdA : ∀ x, HasDerivAt (LA θ (-ay) ax) (ρA θ x * (ax * sin (θ + x) - ay * cos (θ + x))) x :=
    fun x => (hasDerivAt_LA θ (-ay) ax x).congr_deriv (by ring)
  -- The identity `h(x) sin(θ+u) - h(u) sin(θ+x) = -q'_y(t) sin(u - x)`.
  have hid : ∀ x, (ax * sin (θ + x) - ay * cos (θ + x)) * sin (θ + u) -
      (ax * sin (θ + u) - ay * cos (θ + u)) * sin (θ + x) = -ay * sin (u - x) := fun x => by
    rw [show u - x = (θ + u) - (θ + x) by ring, sin_sub]; ring
  rcases hu.2.eq_or_lt with hγ | hγ
  · rw [hγ]; linarith
  have hsu : 0 < sin (θ + u) := h.sin_theta_add_pos hu.1 hγ
  by_cases hsign : ax * sin (θ + u) - ay * cos (θ + u) ≤ 0
  · -- Backward route: `A(u) → A(γ) → q(0) → q(t)`.
    have : LA θ (-ay) ax (π - θ) ≤ LA θ (-ay) ax u := by
      refine le_of_hasDerivAt_nonpos hu.2 (fun x _ => hdA x) fun x hx => ?_
      have hx' : x ∈ Icc 0 (π - θ) := ⟨hu.1.trans hx.1, hx.2⟩
      have h1 := hid x
      have h2 := h.sin_theta_add_nonneg (y := x) (by linarith [hx'.1, h.gamma_pos]) hx'.2
      have h3 : sin (u - x) ≤ 0 := h.sin_sub_nonpos hu hx' hx.1
      have h4 : (ax * sin (θ + x) - ay * cos (θ + x)) * sin (θ + u) ≤ 0 := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hsign h2]
      have h5 : ax * sin (θ + x) - ay * cos (θ + x) ≤ 0 := by
        by_contra hc; push Not at hc; nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (h.ρA_pos hx'.1 hx'.2).le h5
    linarith
  · -- Forward route: `q(t) → q(γ) → C(0) → C(γ) = A(0) → A(u)`.
    push Not at hsign
    have hpos : ∀ x ∈ Icc 0 u, 0 ≤ ax * sin (θ + x) - ay * cos (θ + x) := fun x hx => by
      have hx' : x ∈ Icc 0 (π - θ) := ⟨hx.1, hx.2.trans hu.2⟩
      have h1 := hid x
      have h2 := h.sin_theta_add_nonneg (y := x) (by linarith [hx'.1, h.gamma_pos]) hx'.2
      have h3 : 0 ≤ sin (u - x) := h.sin_sub_nonneg hu hx' hx.2
      have h4 : 0 ≤ (ax * sin (θ + x) - ay * cos (θ + x)) * sin (θ + u) := by
        nlinarith [mul_nonneg hsign.le h2]
      by_contra hc; push Not at hc; nlinarith
    have hFA : 0 ≤ LA θ (-ay) ax u := by
      rw [← LA_zero θ (-ay) ax]
      exact le_of_hasDerivAt_nonneg hu.1 (fun x _ => hdA x) fun x hx =>
        mul_nonneg (h.ρA_pos hx.1 (hx.2.trans hu.2)).le (hpos x hx)
    have hax : 0 ≤ ax := by
      have := hpos 0 ⟨le_rfl, hu.1⟩
      rw [add_zero] at this
      have hc := h.cos_nonpos
      have hs := h.sin_pos
      by_contra hc'; push Not at hc'; nlinarith [mul_nonneg_of_nonpos_of_nonpos hay.le hc]
    have hFC : LC θ (-ay) ax 0 ≤ 0 := by
      have hFC' : LC θ (-ay) ax 0 ≤ LC θ (-ay) ax (π - θ) := by
        refine le_of_hasDerivAt_nonneg h.gamma_pos.le (fun x _ => hasDerivAt_LC θ _ _ x)
          fun x hx => ?_
        have := h.sin_nonneg' hx
        have := h.cos_nonneg' hx
        have := h.ρC_pos hx.1 hx.2
        have : 0 ≤ -ay * cos x + ax * sin x := by nlinarith
        positivity
      rwa [LC_end] at hFC'
    rw [h.LC_zero_eq] at hFC
    have : Gq θ t t ≤ Lq θ (-ay) ax (π - θ) := h.Gq_ge ht h.gamma_mem_Icc
    linarith

/-- The supporting half-plane at `q(t)`, with margin: `N(t) · (C(u) - q(t)) ≥ ℓ |q'_y(t)|`. -/
theorem NQ_C_ge {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    -Qy θ t * (sin θ * ρA θ 0) ≤ NQ θ t (Cx θ u) (Cy θ u) := by
  set ax := Qx θ t
  set ay := Qy θ t
  have hay : ay < 0 := h.Qy_neg ht
  have hℓ := h.edge_length.2.2
  have e : NQ θ t (Cx θ u) (Cy θ u) = LC θ (-ay) ax u - Gq θ t t := by
    unfold NQ Gq LC Lq; ring
  rw [e]
  have hpℓ : 0 ≤ -ay * (sin θ * ρA θ 0) := mul_nonneg (by linarith) hℓ.le
  have hstart : Gq θ t t + -ay * (sin θ * ρA θ 0) ≤ LC θ (-ay) ax 0 := by
    rw [h.LC_zero_eq]
    have : Gq θ t t ≤ Lq θ (-ay) ax (π - θ) := h.Gq_ge ht h.gamma_mem_Icc
    linarith
  have hdC : ∀ x, HasDerivAt (LC θ (-ay) ax) (ρC θ x * (ax * sin x - ay * cos x)) x :=
    fun x => (hasDerivAt_LC θ (-ay) ax x).congr_deriv (by ring)
  have hid : ∀ x, (ax * sin x - ay * cos x) * sin u - (ax * sin u - ay * cos u) * sin x =
      -ay * sin (u - x) := fun x => by
    rw [sin_sub]; ring
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  have hsu : 0 < sin u := h.sin_pos' h0 hu.2
  by_cases hsign : 0 ≤ ax * sin u - ay * cos u
  · -- Forward route: `q(t) → q(γ) → C(0) → C(u)`.
    have : LC θ (-ay) ax 0 ≤ LC θ (-ay) ax u := by
      refine le_of_hasDerivAt_nonneg hu.1 (fun x _ => hdC x) fun x hx => ?_
      have hx' : x ∈ Icc 0 (π - θ) := ⟨hx.1, hx.2.trans hu.2⟩
      have h1 := hid x
      have h2 := h.sin_nonneg' hx'
      have h3 : 0 ≤ sin (u - x) := h.sin_sub_nonneg hu hx' hx.2
      have h4 : 0 ≤ (ax * sin x - ay * cos x) * sin u := by
        nlinarith [mul_nonneg hsign h2]
      have h5 : 0 ≤ ax * sin x - ay * cos x := by
        by_contra hc; push Not at hc; nlinarith
      exact mul_nonneg (h.ρC_pos hx'.1 hx'.2).le h5
    linarith
  · -- Backward route: `C(u) → C(γ) = A(0) → A(γ) → q(0) → q(t)`.
    push Not at hsign
    have hFC : 0 ≤ LC θ (-ay) ax u := by
      rw [← LC_end θ (-ay) ax]
      refine le_of_hasDerivAt_nonpos hu.2 (fun x _ => hdC x) fun x hx => ?_
      have hx' : x ∈ Icc 0 (π - θ) := ⟨hu.1.trans hx.1, hx.2⟩
      have h1 := hid x
      have h2 := h.sin_nonneg' hx'
      have h3 : sin (u - x) ≤ 0 := h.sin_sub_nonpos hu hx' hx.1
      have h4 : (ax * sin x - ay * cos x) * sin u ≤ 0 := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hsign.le h2]
      have h5 : ax * sin x - ay * cos x ≤ 0 := by
        by_contra hc; push Not at hc; nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (h.ρC_pos hx'.1 hx'.2).le h5
    have hax : ax < 0 := by
      have := h.cos_nonneg' hu
      by_contra hc'; push Not at hc'; nlinarith [mul_nonneg hc' hsu.le]
    have hFA : LA θ (-ay) ax (π - θ) ≤ 0 := by
      rw [← LA_zero θ (-ay) ax]
      refine le_of_hasDerivAt_nonpos h.gamma_pos.le (fun x _ => hasDerivAt_LA θ _ _ x)
        fun x hx => ?_
      have h2 := h.sin_theta_add_nonneg (y := x) (by linarith [hx.1, h.gamma_pos]) hx.2
      have h3 := h.cos_theta_add_nonpos hx
      have := h.ρA_pos hx.1 hx.2
      have : -ay * cos (θ + x) + ax * sin (θ + x) ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (h.ρA_pos hx.1 hx.2).le this
    rw [h.LA_end_eq] at hFA
    have : Gq θ t t ≤ Lq θ (-ay) ax 0 := h.Gq_ge ht h.zero_mem_Icc
    linarith

theorem NQ_A_nonneg {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    0 ≤ NQ θ t (Ax θ u) (Ay θ u) :=
  (mul_pos (neg_pos.2 (h.Qy_neg ht)) h.edge_length.2.2).le.trans (h.NQ_A_ge ht hu)

theorem NQ_C_nonneg {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    0 ≤ NQ θ t (Cx θ u) (Cy θ u) :=
  (mul_pos (neg_pos.2 (h.Qy_neg ht)) h.edge_length.2.2).le.trans (h.NQ_C_ge ht hu)

end Angle

end AngledSofa.Teardrop
