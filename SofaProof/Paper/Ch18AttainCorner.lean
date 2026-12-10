import SofaProof.Paper.Ch18AttainSupport

/-!
# Corollary 18.7.1, part 4: the supporting half-plane at the inner corner

For `t ∈ [0, ϰ]` let `N(t) = ϱ_A e₁ + ϱ_C e₂ = J q'(t)`. Every generator `z` of the body bounded
by `Γ_{d*}` satisfies `N(t) · (z − q(t)) ≥ 0` (`NQ_*_nonneg`): "the supporting normal at `q(t)` is
a linear combination of `e₁(t)`, `e₂(t)` with strictly negative coefficients. Thus every
`z ∈ S` satisfies `(ϱ_A e₁ + ϱ_C e₂) · (z − q) ≥ 0`, which excludes the open wedge" (proof of
Corollary 18.7.1).

As for the teardrop (`Teardrop/SupportCorner.lean`), the key input is that the tangent of the
corner path turns monotonically (the computation of Lemma 14.2.4):
`q' × q'' = 3ϱ_A² + 3ϱ_C² + 4cϱ_Aϱ_C − ϱ_A − ϱ_C ≥ 0`, nonnegative because
`ϱ_A + ϱ_C ≥ 2/(2 + c)`. The four segments enter through their end points: `A(ϰ) − q(0)` and
`C(0) − q(ϰ)` both equal `(ℓ_ε (1 + cos ε), −ℓ_ε sin ε)`, `P⁺ = q(0) + (ℓ_ε, 0)` and
`P⁻ = q(ϰ) + ℓ_ε (cos ε, −sin ε)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.Attain

open Real Set PartialQ
open Teardrop (le_of_hasDerivAt_nonneg le_of_hasDerivAt_nonpos le_of_deriv_sign)

set_option linter.unusedSectionVars false

/-- `q'(t)₁ = −(ϱ_A cos(θ + t) + ϱ_C cos t)`. -/
def Qx (θ ε t : ℝ) : ℝ := -(rhoAK θ ε t * cos (θ + t)) - rhoCK θ ε t * cos t
/-- `q'(t)₂ = −(ϱ_A sin(θ + t) + ϱ_C sin t)`. -/
def Qy (θ ε t : ℝ) : ℝ := -(rhoAK θ ε t * sin (θ + t)) - rhoCK θ ε t * sin t

/-- `N(t) · (z − q(t))`, `N = ϱ_A e₁ + ϱ_C e₂`, i.e. `q'(t) × (z − q(t))`. -/
def NQ (θ ε t zx zy : ℝ) : ℝ := Qx θ ε t * (zy - qsy θ ε t) - Qy θ ε t * (zx - qsx θ ε t)

theorem NQ_eq (θ ε t zx zy : ℝ) :
    NQ θ ε t zx zy = rhoAK θ ε t * W1 θ ε t zx zy + rhoCK θ ε t * W2 θ ε t zx zy := by
  unfold NQ W1 W2 Qx Qy; ring

/-- The derivative of `ϱ_A`, from Proposition 18.5.1(a). -/
def dA (θ ε t : ℝ) : ℝ := (2 * rhoCK θ ε t + cos θ * rhoAK θ ε t - 1) / sin θ
/-- The derivative of `ϱ_C`, from Proposition 18.5.1(a). -/
def dC (θ ε t : ℝ) : ℝ := (-2 * rhoAK θ ε t - cos θ * rhoCK θ ε t + 1) / sin θ

/-- The slope `q'₁ / (−q'₂)` of the tangent of the corner path. -/
def slope (θ ε t : ℝ) : ℝ := Qx θ ε t / -Qy θ ε t

variable {θ ε : ℝ}

namespace Std

variable (h : Std θ ε)
include h

theorem hasDerivAt_Qx (t : ℝ) :
    HasDerivAt (Qx θ ε) (-(dA θ ε t * cos (θ + t) - rhoAK θ ε t * sin (θ + t)) -
      (dC θ ε t * cos t - rhoCK θ ε t * sin t)) t := by
  have hc : HasDerivAt (fun x => cos (θ + x)) (-sin (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).cos
  have := ((hasDerivAt_rhoAK ε h.angle t).mul hc).neg.sub
    ((hasDerivAt_rhoCK ε h.angle t).mul (hasDerivAt_cos t))
  exact this.congr_deriv (by unfold dA dC; ring)

theorem hasDerivAt_Qy (t : ℝ) :
    HasDerivAt (Qy θ ε) (-(dA θ ε t * sin (θ + t) + rhoAK θ ε t * cos (θ + t)) -
      (dC θ ε t * sin t + rhoCK θ ε t * cos t)) t := by
  have hsn : HasDerivAt (fun x => sin (θ + x)) (cos (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).sin
  have := ((hasDerivAt_rhoAK ε h.angle t).mul hsn).neg.sub
    ((hasDerivAt_rhoCK ε h.angle t).mul (hasDerivAt_sin t))
  exact this.congr_deriv (by unfold dA dC; ring)

/-- `q' × q'' = 3ϱ_A² + 3ϱ_C² + 4cϱ_Aϱ_C − ϱ_A − ϱ_C` (as in the proof of Lemma 14.2.4). -/
theorem cross_Q_Q' (t : ℝ) :
    Qx θ ε t * (-(dA θ ε t * sin (θ + t) + rhoAK θ ε t * cos (θ + t)) -
      (dC θ ε t * sin t + rhoCK θ ε t * cos t)) -
    Qy θ ε t * (-(dA θ ε t * cos (θ + t) - rhoAK θ ε t * sin (θ + t)) -
      (dC θ ε t * cos t - rhoCK θ ε t * sin t)) =
    3 * rhoAK θ ε t ^ 2 + 3 * rhoCK θ ε t ^ 2 + 4 * cos θ * rhoAK θ ε t * rhoCK θ ε t -
      rhoAK θ ε t - rhoCK θ ε t := by
  have hs := h.angle.sin_ne
  have e1 := sin_sq_add_cos_sq (θ + t)
  have e2 := sin_sq_add_cos_sq t
  have e3 : cos (θ + t) * cos t + sin (θ + t) * sin t = cos θ := by
    rw [← cos_sub]; ring_nf
  have e4 : sin (θ + t) * cos t - cos (θ + t) * sin t = sin θ := by
    rw [← sin_sub]; ring_nf
  have hdA : sin θ * dA θ ε t = 2 * rhoCK θ ε t + cos θ * rhoAK θ ε t - 1 := by
    unfold dA; field_simp
  have hdC : sin θ * dC θ ε t = -2 * rhoAK θ ε t - cos θ * rhoCK θ ε t + 1 := by
    unfold dC; field_simp
  unfold Qx Qy
  linear_combination rhoAK θ ε t ^ 2 * e1 + rhoCK θ ε t ^ 2 * e2 +
    2 * rhoAK θ ε t * rhoCK θ ε t * e3 +
    (rhoCK θ ε t * dA θ ε t - rhoAK θ ε t * dC θ ε t) * e4 + rhoCK θ ε t * hdA -
    rhoAK θ ε t * hdC

theorem cross_Q_Q'_nonneg {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    0 ≤ 3 * rhoAK θ ε t ^ 2 + 3 * rhoCK θ ε t ^ 2 + 4 * cos θ * rhoAK θ ε t * rhoCK θ ε t -
      rhoAK θ ε t - rhoCK θ ε t := by
  have hp := h.rhoA_add_rhoC_ge ht
  have h2 := Teardrop.two_add_cos_pos θ
  have hc := h.cos_neg
  have hc1 := h.angle.neg_one_lt_cos
  set p := rhoAK θ ε t + rhoCK θ ε t with hpdef
  have hp2 : 2 ≤ (2 + cos θ) * p := by
    rw [div_le_iff₀ h2] at hp; linarith
  have hq : 0 ≤ (3 + 2 * cos θ) * p - 2 := by nlinarith
  have e : 3 * rhoAK θ ε t ^ 2 + 3 * rhoCK θ ε t ^ 2 + 4 * cos θ * rhoAK θ ε t * rhoCK θ ε t -
      rhoAK θ ε t - rhoCK θ ε t =
      p * ((3 + 2 * cos θ) * p - 2) / 2 + (3 - 2 * cos θ) / 2 *
        (rhoAK θ ε t - rhoCK θ ε t) ^ 2 := by
    rw [hpdef]; ring
  rw [e]
  have : 0 ≤ (3 - 2 * cos θ) / 2 * (rhoAK θ ε t - rhoCK θ ε t) ^ 2 := by
    have : 0 ≤ 3 - 2 * cos θ := by linarith
    positivity
  have : 0 ≤ p * ((3 + 2 * cos θ) * p - 2) / 2 := by
    have : 0 ≤ p := by have := h.rhoAK_pos ht; have := h.rhoCK_pos ht; linarith
    positivity
  linarith

theorem Qy_neg' {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : Qy θ ε t < 0 := h.Qy_neg ht

theorem hasDerivAt_slope {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    HasDerivAt (slope θ ε) ((3 * rhoAK θ ε t ^ 2 + 3 * rhoCK θ ε t ^ 2 +
      4 * cos θ * rhoAK θ ε t * rhoCK θ ε t - rhoAK θ ε t - rhoCK θ ε t) / (-Qy θ ε t) ^ 2) t := by
  have hq := (h.Qy_neg' ht).ne
  have := (h.hasDerivAt_Qx t).div (h.hasDerivAt_Qy t).neg (neg_ne_zero.2 hq)
  refine this.congr_deriv ?_
  rw [← h.cross_Q_Q' t]
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem slope_mono {t x : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hx : x ∈ Icc 0 (kap θ ε))
    (htx : t ≤ x) : slope θ ε t ≤ slope θ ε x :=
  le_of_hasDerivAt_nonneg htx (fun _ hy => h.hasDerivAt_slope ⟨ht.1.trans hy.1, hy.2.trans hx.2⟩)
    (fun _ hy => div_nonneg (h.cross_Q_Q'_nonneg ⟨ht.1.trans hy.1, hy.2.trans hx.2⟩)
      (sq_nonneg _))

theorem cross_QQ_eq {t x : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hx : x ∈ Icc 0 (kap θ ε)) :
    Qx θ ε t * Qy θ ε x - Qy θ ε t * Qx θ ε x =
      Qy θ ε t * Qy θ ε x * (slope θ ε x - slope θ ε t) := by
  have h1 := (h.Qy_neg' ht).ne
  have h2 := (h.Qy_neg' hx).ne
  unfold slope
  field_simp
  ring

/-- The function `u ↦ N(t) · q(u)`, minimized at `u = t`. -/
def Gq (θ ε t u : ℝ) : ℝ := Lq θ ε (-Qy θ ε t) (Qx θ ε t) u

theorem Gq_ge {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    Gq θ ε t t ≤ Gq θ ε t u := by
  have hd : ∀ x, HasDerivAt (fun u => -Gq θ ε t u)
      (-(Qx θ ε t * Qy θ ε x - Qy θ ε t * Qx θ ε x)) x := fun x => by
    have := (h.hasDerivAt_Lq (-Qy θ ε t) (Qx θ ε t) x).neg
    refine this.congr_deriv ?_
    unfold Qx Qy; ring
  have := le_of_deriv_sign (f := fun u => -Gq θ ε t u) ht hu (fun x _ => hd x) ?_ ?_
  · linarith
  · intro x hx hxt
    rw [h.cross_QQ_eq ht hx]
    have := mul_pos_of_neg_of_neg (h.Qy_neg' ht) (h.Qy_neg' hx)
    have := h.slope_mono hx ht hxt
    nlinarith
  · intro x hx htx
    rw [h.cross_QQ_eq ht hx]
    have := mul_pos_of_neg_of_neg (h.Qy_neg' ht) (h.Qy_neg' hx)
    have := h.slope_mono ht hx htx
    nlinarith

theorem NQ_q_nonneg {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    0 ≤ NQ θ ε t (qsx θ ε u) (qsy θ ε u) := by
  have e : NQ θ ε t (qsx θ ε u) (qsy θ ε u) = Gq θ ε t u - Gq θ ε t t := by
    unfold NQ Gq Lq; ring
  rw [e]; linarith [h.Gq_ge ht hu]

/-- `−q'₁ sin ε − q'₂ cos ε = ϱ_A sin(θ + t + ε) + ϱ_C sin(t + ε) ≥ 0`. -/
theorem slide_nonneg {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    0 ≤ -(Qx θ ε t * sin ε) - Qy θ ε t * cos ε := by
  have e : -(Qx θ ε t * sin ε) - Qy θ ε t * cos ε =
      rhoAK θ ε t * sin (θ + t + ε) + rhoCK θ ε t * sin (t + ε) := by
    unfold Qx Qy; rw [sin_add (θ + t), sin_add t]; ring
  rw [e]
  have := mul_nonneg (h.rhoAK_pos ht).le (h.sin_theta_add_eps_nonneg ht)
  have := mul_nonneg (h.rhoCK_pos ht).le (h.sin_add_eps_nonneg ht)
  linarith

/-- The displacement of the two pairs of segments:
`A(ϰ) = q(0) + (ℓ(1 + cos ε), −ℓ sin ε)`. -/
theorem LA_kap_eq (p r : ℝ) : LA θ ε p r (kap θ ε) =
    Lq θ ε p r 0 + ellII θ ε * (p * (1 + cos ε) - r * sin ε) := by
  unfold LA Lq; rw [h.Ax_kap, h.Ay_kap, qsx_zero, qsy_zero]; ring

/-- `C(0) = q(ϰ) + (ℓ(1 + cos ε), −ℓ sin ε)`. -/
theorem LC_zero_eq (p r : ℝ) : LC θ ε p r 0 =
    Lq θ ε p r (kap θ ε) + ellII θ ε * (p * (1 + cos ε) - r * sin ε) := by
  unfold LC Lq; rw [h.Cx_zero, h.Cy_zero, h.qsx_kap, h.qsy_kap]; ring

theorem edge_nonneg {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    0 ≤ ellII θ ε * (-Qy θ ε t * (1 + cos ε) - Qx θ ε t * sin ε) := by
  have := h.slide_nonneg ht
  have := h.Qy_neg' ht
  exact mul_nonneg h.ell_pos.le (by linarith)

theorem NQ_A_nonneg {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    0 ≤ NQ θ ε t (Ax θ ε u) (Ay θ ε u) := by
  set ax := Qx θ ε t
  set ay := Qy θ ε t
  have hay : ay < 0 := h.Qy_neg' ht
  have e : NQ θ ε t (Ax θ ε u) (Ay θ ε u) = LA θ ε (-ay) ax u - Gq θ ε t t := by
    unfold NQ Gq LA Lq; ring
  rw [e]
  have hE := h.edge_nonneg ht
  have hend : Gq θ ε t t ≤ LA θ ε (-ay) ax (kap θ ε) := by
    rw [h.LA_kap_eq]
    have : Gq θ ε t t ≤ Lq θ ε (-ay) ax 0 := h.Gq_ge ht h.zero_mem
    linarith
  have hdA : ∀ x, HasDerivAt (LA θ ε (-ay) ax)
      (rhoAK θ ε x * (ax * sin (θ + x) - ay * cos (θ + x))) x :=
    fun x => (h.hasDerivAt_LA (-ay) ax x).congr_deriv (by ring)
  have hid : ∀ x, (ax * sin (θ + x) - ay * cos (θ + x)) * sin (θ + u) -
      (ax * sin (θ + u) - ay * cos (θ + u)) * sin (θ + x) = -ay * sin (u - x) := fun x => by
    rw [show u - x = (θ + u) - (θ + x) by ring, sin_sub]; ring
  have hsu : 0 < sin (θ + u) := h.sin_theta_add_pos hu
  by_cases hsign : ax * sin (θ + u) - ay * cos (θ + u) ≤ 0
  · -- Backward route: `A(u) → A(ϰ) → P⁺ → q(0) → q(t)`.
    have : LA θ ε (-ay) ax (kap θ ε) ≤ LA θ ε (-ay) ax u := by
      refine le_of_hasDerivAt_nonpos hu.2 (fun x _ => hdA x) fun x hx => ?_
      have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hu.1.trans hx.1, hx.2⟩
      have h1 := hid x
      have h2 := (h.sin_theta_add_pos hx').le
      have h3 : sin (u - x) ≤ 0 := h.sin_sub_nonpos hu hx' hx.1
      have h4 : (ax * sin (θ + x) - ay * cos (θ + x)) * sin (θ + u) ≤ 0 := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hsign h2]
      have h5 : ax * sin (θ + x) - ay * cos (θ + x) ≤ 0 := by
        by_contra hc; push Not at hc; nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (h.rhoAK_pos hx').le h5
    linarith
  · -- Forward route: `q(t) → q(ϰ) → P⁻ → C(0) → C(ϰ) = A(0) → A(u)`.
    push Not at hsign
    have hpos : ∀ x ∈ Icc 0 u, 0 ≤ ax * sin (θ + x) - ay * cos (θ + x) := fun x hx => by
      have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hx.1, hx.2.trans hu.2⟩
      have h1 := hid x
      have h2 := (h.sin_theta_add_pos hx').le
      have h3 : 0 ≤ sin (u - x) := h.sin_sub_nonneg hu hx' hx.2
      have h4 : 0 ≤ (ax * sin (θ + x) - ay * cos (θ + x)) * sin (θ + u) := by
        nlinarith [mul_nonneg hsign.le h2]
      by_contra hc; push Not at hc; nlinarith
    have hFA : LA θ ε (-ay) ax 0 ≤ LA θ ε (-ay) ax u :=
      le_of_hasDerivAt_nonneg hu.1 (fun x _ => hdA x) fun x hx =>
        mul_nonneg (h.rhoAK_pos ⟨hx.1, hx.2.trans hu.2⟩).le (hpos x hx)
    have hax : 0 ≤ ax := by
      have := hpos 0 ⟨le_rfl, hu.1⟩
      rw [add_zero] at this
      have hc := h.cos_neg
      have hs := h.sin_pos
      by_contra hc'; push Not at hc'; nlinarith [mul_pos_of_neg_of_neg hay hc]
    have hFC : LC θ ε (-ay) ax 0 ≤ LC θ ε (-ay) ax (kap θ ε) := by
      refine le_of_hasDerivAt_nonneg h.kap_pos.le (fun x _ => h.hasDerivAt_LC _ _ x)
        fun x hx => ?_
      have := h.sin_nonneg' hx
      have := h.cos_nonneg' hx
      have := h.rhoCK_pos hx
      have : 0 ≤ -ay * cos x + ax * sin x := by nlinarith
      positivity
    rw [h.LC_kap, h.LC_zero_eq] at hFC
    have : Gq θ ε t t ≤ Lq θ ε (-ay) ax (kap θ ε) := h.Gq_ge ht h.kap_mem
    linarith

theorem NQ_C_nonneg {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    0 ≤ NQ θ ε t (Cx θ ε u) (Cy θ ε u) := by
  set ax := Qx θ ε t
  set ay := Qy θ ε t
  have hay : ay < 0 := h.Qy_neg' ht
  have e : NQ θ ε t (Cx θ ε u) (Cy θ ε u) = LC θ ε (-ay) ax u - Gq θ ε t t := by
    unfold NQ Gq LC Lq; ring
  rw [e]
  have hE := h.edge_nonneg ht
  have hstart : Gq θ ε t t ≤ LC θ ε (-ay) ax 0 := by
    rw [h.LC_zero_eq]
    have : Gq θ ε t t ≤ Lq θ ε (-ay) ax (kap θ ε) := h.Gq_ge ht h.kap_mem
    linarith
  have hdC : ∀ x, HasDerivAt (LC θ ε (-ay) ax) (rhoCK θ ε x * (ax * sin x - ay * cos x)) x :=
    fun x => (h.hasDerivAt_LC (-ay) ax x).congr_deriv (by ring)
  have hid : ∀ x, (ax * sin x - ay * cos x) * sin u - (ax * sin u - ay * cos u) * sin x =
      -ay * sin (u - x) := fun x => by
    rw [sin_sub]; ring
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi h0 (by linarith [hu.2, h.kap_lt, pi_pos])
  by_cases hsign : 0 ≤ ax * sin u - ay * cos u
  · -- Forward route: `q(t) → q(ϰ) → P⁻ → C(0) → C(u)`.
    have : LC θ ε (-ay) ax 0 ≤ LC θ ε (-ay) ax u := by
      refine le_of_hasDerivAt_nonneg hu.1 (fun x _ => hdC x) fun x hx => ?_
      have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hx.1, hx.2.trans hu.2⟩
      have h1 := hid x
      have h2 := h.sin_nonneg' hx'
      have h3 : 0 ≤ sin (u - x) := h.sin_sub_nonneg hu hx' hx.2
      have h4 : 0 ≤ (ax * sin x - ay * cos x) * sin u := by
        nlinarith [mul_nonneg hsign h2]
      have h5 : 0 ≤ ax * sin x - ay * cos x := by
        by_contra hc; push Not at hc; nlinarith
      exact mul_nonneg (h.rhoCK_pos hx').le h5
    linarith
  · -- Backward route: `C(u) → C(ϰ) = A(0) → A(ϰ) → P⁺ → q(0) → q(t)`.
    push Not at hsign
    have hFC : LC θ ε (-ay) ax (kap θ ε) ≤ LC θ ε (-ay) ax u := by
      refine le_of_hasDerivAt_nonpos hu.2 (fun x _ => hdC x) fun x hx => ?_
      have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hu.1.trans hx.1, hx.2⟩
      have h1 := hid x
      have h2 := h.sin_nonneg' hx'
      have h3 : sin (u - x) ≤ 0 := h.sin_sub_nonpos hu hx' hx.1
      have h4 : (ax * sin x - ay * cos x) * sin u ≤ 0 := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hsign.le h2]
      have h5 : ax * sin x - ay * cos x ≤ 0 := by
        by_contra hc; push Not at hc; nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (h.rhoCK_pos hx').le h5
    have hax : ax < 0 := by
      have := h.cos_nonneg' hu
      by_contra hc'; push Not at hc'; nlinarith [mul_nonneg hc' hsu.le]
    have hFA : LA θ ε (-ay) ax (kap θ ε) ≤ LA θ ε (-ay) ax 0 := by
      refine le_of_hasDerivAt_nonpos h.kap_pos.le (fun x _ => h.hasDerivAt_LA _ _ x)
        fun x hx => ?_
      have h2 := (h.sin_theta_add_pos hx).le
      have h3 := h.cos_theta_add_nonpos hx
      have : -ay * cos (θ + x) + ax * sin (θ + x) ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (h.rhoAK_pos hx).le this
    rw [h.LA_kap_eq, ← h.LC_kap] at hFA
    have : Gq θ ε t t ≤ Lq θ ε (-ay) ax 0 := h.Gq_ge ht h.zero_mem
    linarith

/-- `P⁺ = q(0) + (ℓ_ε, 0)`. -/
theorem NQ_Pp_nonneg {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : 0 ≤ NQ θ ε t 0 (1 / 2) := by
  have h1 := h.NQ_q_nonneg ht h.zero_mem
  rw [qsx_zero, qsy_zero] at h1
  have e : NQ θ ε t 0 (1 / 2) = NQ θ ε t (-ellII θ ε) (1 / 2) + ellII θ ε * (-Qy θ ε t) := by
    unfold NQ; ring
  have := mul_pos h.ell_pos (neg_pos.2 (h.Qy_neg' ht))
  linarith

/-- `P⁻ = q(ϰ) + ℓ_ε (cos ε, −sin ε)`. -/
theorem NQ_Pm_nonneg {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    0 ≤ NQ θ ε t (-tan (ε / 2)) (-(1 / 2)) := by
  have h1 := h.NQ_q_nonneg ht h.kap_mem
  rw [h.qsx_kap, h.qsy_kap] at h1
  have e : NQ θ ε t (-tan (ε / 2)) (-(1 / 2)) =
      NQ θ ε t (-tan (ε / 2) - ellII θ ε * cos ε) (-(1 / 2) + ellII θ ε * sin ε) +
        ellII θ ε * (-(Qx θ ε t * sin ε) - Qy θ ε t * cos ε) := by
    unfold NQ; ring
  have := mul_nonneg h.ell_pos.le (h.slide_nonneg ht)
  linarith

end Std

end AngledSofa.Obtuse.Attain
