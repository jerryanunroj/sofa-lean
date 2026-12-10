import SofaProof.ThreePhase.ThetaC

/-!
# The second switch `θ₃`: the speed comparison (Theorem 13.6.1(c))

Theorem 13.6.1(c) concerns `λs² − 1 = s² G(0)` at the matching root `t₁ = threePhaseAngle θ` of
Theorem 13.6.1(a); here `λ = lam3 θ t₁` is the phase-I constant of the specification
(`m₃_eq_sq_mul_G0` checks `s² G(0) = λ s² − 1` with `G = (g - τ)/s` and `g = g_I`).

Write `c = cos θ`, `s = sin θ`, `b = 1/2 - c`, `d = -c - 1/2` and, at a trial switch `t`,
`w = b cos t - 1/2`. The paper's normalized speed is `u_I(t) = w / (s sin t)` (proof of
Theorem 13.6.1(a)), and `U = u_I(t₁) = 1 + G₁` is the matched speed (`Uspeed`). We use:

* `sq_lam_mul`: `(λ s²)² = U² s⁴ + (c² - c) s²`, the identity `λ = W(U)`,
  `W(u)² = u² + 𝖺/(1 - 𝖺)` of the proof of Theorem 13.6.1(a), multiplied by `s⁴`.
* A comparison of the matched speed with a trial speed `u`, avoiding the implicit function
  theorem as in `Theta2.lean`: let `t` be the trial switch with `u_I(t) = u`, i.e.
  `F_u(t) = b cos t - u s sin t - 1/2 = 0`, and `h = θ/2 - t`. Then
  `Pm(t) = s sin t ((u - 1) D(h) - S₁(h))` (`Pm_of_Fu_zero`), so by the sign of the residual
  `Pm` around its root, `U > u` if `(u - 1) D(h) < S₁(h)` (the arms have not yet met at the
  midpoint) and `U < u` if `(u - 1) D(h) > S₁(h)` (`Fu_root_pos`, `Fu_root_neg`). This is the
  sign of the excess time `H₃(θ, u)` of (15.13) in the variable `t`.
* `U > 1` for every obtuse angle (`one_lt_Fu`; "at every match `u > 1`").
* Bounds on the meeting function `S₁ / C₀`: `S₁ ≥ 3h C₀ / (3 + κ₃² h²)` (`S₁_ge_pade`) and,
  for `κ₃² ≥ 0`, `S₁ ≤ h C₀` (`S₁_le_mul_C₀` of `Theta2.lean`).
-/

noncomputable section

namespace AngledSofa

open Real Set Filter Topology

namespace Theta3

open ThreePhaseMatch

/-- `λ s² − 1 = s² G(0)` at the matching root (Theorem 13.6.1(c)). -/
def m₃ (θ : ℝ) : ℝ := lam3 θ (threePhaseAngle θ) * sin θ ^ 2 - 1

/-- The matched speed `U = u_I(t₁) = 1 + G₁` of the proof of Theorem 13.6.1(a). -/
def Uspeed (θ : ℝ) : ℝ :=
  (bb θ * cos (threePhaseAngle θ) - 1 / 2) / (sin θ * sin (threePhaseAngle θ))

/-- `F_u(θ, t) = b cos t - u s sin t - 1/2`; its zero is the trial switch with `u_I = u`. -/
def Fu (u θ t : ℝ) : ℝ := bb θ * cos t - u * sin θ * sin t - 1 / 2

/-- `s² G(0) = λ s² − 1`, with `G = (g - τ)/s` and `g = g_I` in phase I. -/
lemma m₃_eq_sq_mul_G0 {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) :
    sin θ ^ 2 * ((gI θ (lam3 θ (threePhaseAngle θ)) 0 - tan (θ / 2)) / sin θ) = m₃ θ := by
  have hs := sin_pos' hθ1 hθ2
  have hc := one_add_cos_pos hθ1 hθ2
  have hτ := tan_half_mul' hθ1 hθ2
  have hτ' : tan (θ / 2) = sin θ / (1 + cos θ) := by field_simp; linarith
  have h1 := sin_sq_add_cos_sq θ
  unfold m₃ gI
  rw [hτ']
  simp only [sin_zero, cos_zero, sub_zero, neg_zero, zero_div]
  field_simp
  linear_combination (-2 : ℝ) * h1

lemma Fu_strictAntiOn {u θ : ℝ} (hs : 0 < sin θ) (hb : 0 < bb θ) (hu : 0 ≤ u) :
    StrictAntiOn (Fu u θ) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  have h1 : cos y < cos x :=
    cos_lt_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2, pi_pos]) hxy
  have h2 : sin x < sin y :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, pi_pos]) hy.2 hxy
  have : u * sin θ * sin x ≤ u * sin θ * sin y :=
    mul_le_mul_of_nonneg_left h2.le (mul_nonneg hu hs.le)
  unfold Fu
  nlinarith

section Obtuse

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

lemma bb_pos : 0 < bb θ := by unfold bb; linarith [cos_neg' hθ1 hθ2]

lemma Fu_half_neg {u : ℝ} (hu : 1 ≤ u) : Fu u θ (θ / 2) < 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hx := cos_half_pos hθ1 hθ2
  have hx' : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have h1 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have h2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  have h3 := sin_sq_add_cos_sq (θ / 2)
  have hw : bb θ * cos (θ / 2) - 1 / 2 - sin θ * sin (θ / 2) = -(1 + cos (θ / 2)) / 2 := by
    unfold bb; rw [h1, h2]; linear_combination (-2 * cos (θ / 2)) * h3
  have : sin θ * sin (θ / 2) ≤ u * sin θ * sin (θ / 2) := by
    have := mul_pos hs hx'; nlinarith
  unfold Fu
  have : 0 < (1 + cos (θ / 2)) / 2 := by positivity
  linarith

/-- The trial switch with `u_I = u` exists in `(0, θ/2)` for `u ≥ 1`. -/
lemma exists_Fu_root {u : ℝ} (hu : 1 ≤ u) : ∃ t ∈ Ioo 0 (θ / 2), Fu u θ t = 0 := by
  have h0 : 0 < Fu u θ 0 := by
    unfold Fu bb; simp; linarith [cos_neg' hθ1 hθ2]
  have hcont : Continuous (Fu u θ) := by unfold Fu; fun_prop
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ θ / 2 by linarith [pi_pos])
    hcont.continuousOn ⟨(Fu_half_neg hθ1 hθ2 hu).le, h0.le⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, ht0⟩
  · rintro rfl; linarith
  · rintro rfl; linarith [Fu_half_neg hθ1 hθ2 hu]

omit hθ1 hθ2 in
lemma Pm_of_Fu_zero {u t : ℝ} (hF : Fu u θ t = 0) :
    Pm θ t = sin θ * sin t * ((u - 1) * Dm θ (θ / 2 - t) - S₁ θ (θ / 2 - t)) := by
  unfold Fu at hF
  unfold Pm
  linear_combination Dm θ (θ / 2 - t) * hF

lemma root_mem : threePhaseAngle θ ∈ Ioo 0 (θ / 2) :=
  ((spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)).1

/-- If the arms have not met at the midpoint at the trial speed `u`, the matched speed exceeds
`u`: `F_u(t₁) > 0`. -/
lemma Fu_root_pos {u t : ℝ} (hu : 0 ≤ u) (ht : t ∈ Ioo 0 (θ / 2)) (hF : Fu u θ t = 0)
    (hlt : (u - 1) * Dm θ (θ / 2 - t) < S₁ θ (θ / 2 - t)) :
    0 < Fu u θ (threePhaseAngle θ) := by
  have hs := sin_pos' hθ1 hθ2
  have h1 := threePhaseAngle_spec hθ1 hθ2
  have hr := root_mem hθ1 hθ2
  have hσ : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  have hP : Pm θ t < 0 := by
    rw [Pm_of_Fu_zero hF]
    exact mul_neg_of_pos_of_neg (mul_pos hs hσ) (by linarith)
  have hlt' : threePhaseAngle θ < t := by
    rcases lt_trichotomy (threePhaseAngle θ) t with h' | h' | h'
    · exact h'
    · rw [← h', ((spec_iff hθ1 hθ2).1 h1).2] at hP; exact absurd hP (lt_irrefl _)
    · exact absurd (Pm_pos_of_lt_root hθ1 hθ2 h1 ht.1 h') (not_lt.2 hP.le)
  have := Fu_strictAntiOn hs (bb_pos hθ1 hθ2) hu ⟨hr.1.le, by linarith [hr.2, pi_pos]⟩
    ⟨ht.1.le, by linarith [ht.2, pi_pos]⟩ hlt'
  linarith

/-- If the arms have met before the midpoint at the trial speed `u`, the matched speed is
below `u`: `F_u(t₁) < 0`. -/
lemma Fu_root_neg {u t : ℝ} (hu : 0 ≤ u) (ht : t ∈ Ioo 0 (θ / 2)) (hF : Fu u θ t = 0)
    (hgt : S₁ θ (θ / 2 - t) < (u - 1) * Dm θ (θ / 2 - t)) :
    Fu u θ (threePhaseAngle θ) < 0 := by
  have hs := sin_pos' hθ1 hθ2
  have h1 := threePhaseAngle_spec hθ1 hθ2
  have hr := root_mem hθ1 hθ2
  have hσ : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  have hP : 0 < Pm θ t := by
    rw [Pm_of_Fu_zero hF]
    exact mul_pos (mul_pos hs hσ) (by linarith)
  have hlt' : t < threePhaseAngle θ := by
    rcases lt_trichotomy t (threePhaseAngle θ) with h' | h' | h'
    · exact h'
    · rw [h', ((spec_iff hθ1 hθ2).1 h1).2] at hP; exact absurd hP (lt_irrefl _)
    · exact absurd (Pm_neg_of_root_lt hθ1 hθ2 h1 ht.2 h') (not_lt.2 hP.le)
  have := Fu_strictAntiOn hs (bb_pos hθ1 hθ2) hu ⟨ht.1.le, by linarith [ht.2, pi_pos]⟩
    ⟨hr.1.le, by linarith [hr.2, pi_pos]⟩ hlt'
  linarith

/-- At every match `U > 1` (proof of Theorem 13.6.1(a)). -/
lemma one_lt_Fu : 0 < Fu 1 θ (threePhaseAngle θ) := by
  obtain ⟨t, ht, hF⟩ := exists_Fu_root hθ1 hθ2 le_rfl
  refine Fu_root_pos hθ1 hθ2 zero_le_one ht hF ?_
  have := S₁_pos (sin_pos' hθ1 hθ2).ne' (show 0 < θ / 2 - t by linarith [ht.2])
    (by linarith [ht.1])
  linarith

lemma Fu_root_iff {u : ℝ} :
    0 < Fu u θ (threePhaseAngle θ) ↔ u < Uspeed θ := by
  have hs := sin_pos' hθ1 hθ2
  have hr := root_mem hθ1 hθ2
  have hσ : 0 < sin (threePhaseAngle θ) :=
    sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
  unfold Fu Uspeed
  rw [lt_div_iff₀ (mul_pos hs hσ)]
  constructor <;> intro h <;> linarith

lemma Fu_root_neg_iff {u : ℝ} :
    Fu u θ (threePhaseAngle θ) < 0 ↔ Uspeed θ < u := by
  have hs := sin_pos' hθ1 hθ2
  have hr := root_mem hθ1 hθ2
  have hσ : 0 < sin (threePhaseAngle θ) :=
    sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
  unfold Fu Uspeed
  rw [div_lt_iff₀ (mul_pos hs hσ)]
  constructor <;> intro h <;> linarith

lemma one_lt_Uspeed : 1 < Uspeed θ := (Fu_root_iff hθ1 hθ2).1 (one_lt_Fu hθ1 hθ2)

/-- `(λ s²)² = U² s⁴ + (c² − c) s²` at the matching root. -/
lemma sq_lam_mul :
    (lam3 θ (threePhaseAngle θ) * sin θ ^ 2) ^ 2 =
      Uspeed θ ^ 2 * sin θ ^ 4 + (cos θ ^ 2 - cos θ) * sin θ ^ 2 := by
  have hs := sin_pos' hθ1 hθ2
  have hr := root_mem hθ1 hθ2
  have hσ : 0 < sin (threePhaseAngle θ) := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
  have h2 := sin_sq_add_cos_sq (threePhaseAngle θ)
  have hσ' := hσ.ne'
  have hs' := hs.ne'
  unfold Uspeed lam3 bb
  field_simp
  linear_combination (-4 * cos θ * (cos θ - 1)) * h2

lemma lam_mul_pos : 0 < lam3 θ (threePhaseAngle θ) * sin θ ^ 2 := by
  have hs := sin_pos' hθ1 hθ2
  have hr := root_mem hθ1 hθ2
  have hσ : 0 < sin (threePhaseAngle θ) :=
    sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
  have hc := cos_neg' hθ1 hθ2
  have := cos_le_one (threePhaseAngle θ)
  unfold lam3
  apply mul_pos (div_pos (by linarith) (by positivity)) (by positivity)

/-- `λ s² > 1` once the matched speed exceeds `u` with `u² s⁴ + (c² − c) s² ≥ 1`. -/
lemma m₃_pos_of {u : ℝ} (hu : 0 ≤ u) (hU : 0 < Fu u θ (threePhaseAngle θ))
    (hg : 1 ≤ u ^ 2 * sin θ ^ 4 + (cos θ ^ 2 - cos θ) * sin θ ^ 2) : 0 < m₃ θ := by
  have hU' := (Fu_root_iff hθ1 hθ2).1 hU
  have hsq := sq_lam_mul hθ1 hθ2
  have hp := lam_mul_pos hθ1 hθ2
  have hs := sin_pos' hθ1 hθ2
  have hU2 : u ^ 2 < Uspeed θ ^ 2 := by nlinarith
  have h4 : 0 < sin θ ^ 4 := by positivity
  have : 1 < (lam3 θ (threePhaseAngle θ) * sin θ ^ 2) ^ 2 := by
    rw [hsq]; nlinarith
  unfold m₃
  nlinarith

/-- `λ s² < 1` once the matched speed is below `u` with `u² s⁴ + (c² − c) s² ≤ 1`. -/
lemma m₃_neg_of {u : ℝ} (hU : Fu u θ (threePhaseAngle θ) < 0)
    (hg : u ^ 2 * sin θ ^ 4 + (cos θ ^ 2 - cos θ) * sin θ ^ 2 ≤ 1) : m₃ θ < 0 := by
  have hU' := (Fu_root_neg_iff hθ1 hθ2).1 hU
  have h1 := one_lt_Uspeed hθ1 hθ2
  have hsq := sq_lam_mul hθ1 hθ2
  have hp := lam_mul_pos hθ1 hθ2
  have hs := sin_pos' hθ1 hθ2
  have hU2 : Uspeed θ ^ 2 < u ^ 2 := by nlinarith
  have h4 : 0 < sin θ ^ 4 := by positivity
  have : (lam3 θ (threePhaseAngle θ) * sin θ ^ 2) ^ 2 < 1 := by
    rw [hsq]; nlinarith
  unfold m₃
  nlinarith

end Obtuse

/-! ## Bounds on the meeting function `S₁ / C₀` -/

lemma C₀_pos_of_lt {θ h : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (h0 : 0 ≤ h) (hh : h < π / 2) :
    0 < C₀ θ h := C₀_pos_small hθ1 hθ2 h0 hh

/-- For `κ₃² ≤ 0`, `h C₀(h) ≤ S₁(h)`. -/
lemma mul_C₀_le_S₁ {θ h : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : kappa3Sq θ ≤ 0)
    (h0 : 0 ≤ h) (hh : h < π) : h * C₀ θ h ≤ S₁ θ h := by
  have hs := (sin_pos' hθ1 hθ2).ne'
  let E : ℝ → ℝ := fun x => S₁ θ x - x * C₀ θ x
  have hd : ∀ x, HasDerivAt E (-(x * kappa3Sq θ * S₁ θ x)) x := by
    intro x
    have := (hasDerivAt_S₁ θ x).sub ((hasDerivAt_id x).mul (hasDerivAt_C₀ θ x))
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hmono : MonotoneOn E (Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have := S₁_nonneg hs hx.1.le (by linarith [hx.2])
    have : 0 ≤ x * (-kappa3Sq θ) * S₁ θ x := by
      have := hx.1.le; have : 0 ≤ -kappa3Sq θ := by linarith
      positivity
    linarith
  have := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [E, S₁_zero, C₀_zero, zero_mul, sub_zero] at this
  linarith

/-- The Padé-type lower bound `(3 + κ₃² h²) S₁(h) ≥ 3h C₀(h)` (the solution `y = S₁/C₀` of
`y' = 1 − κ₃² y²` satisfies `y ≥ 3h/(3 + κ₃² h²)`). -/
lemma S₁_ge_pade {θ h : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (h0 : 0 ≤ h) (hh : h < π) :
    3 * h * C₀ θ h ≤ (3 + kappa3Sq θ * h ^ 2) * S₁ θ h := by
  let E : ℝ → ℝ := fun x => (3 + kappa3Sq θ * x ^ 2) * S₁ θ x - 3 * x * C₀ θ x
  have hd : ∀ x, HasDerivAt E (kappa3Sq θ * x * (x * C₀ θ x - S₁ θ x)) x := by
    intro x
    have h1 : HasDerivAt (fun x => 3 + kappa3Sq θ * x ^ 2) (kappa3Sq θ * (2 * x)) x := by
      have := ((hasDerivAt_pow 2 x).const_mul (kappa3Sq θ)).const_add 3
      refine this.congr_deriv ?_; push_cast; ring
    have h2 : HasDerivAt (fun x => 3 * x) 3 x := by
      simpa using (hasDerivAt_id x).const_mul 3
    have := (h1.mul (hasDerivAt_S₁ θ x)).sub (h2.mul (hasDerivAt_C₀ θ x))
    refine this.congr_deriv ?_
    ring
  have hmono : MonotoneOn E (Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    rcases le_or_gt 0 (kappa3Sq θ) with hK | hK
    · have := S₁_le_mul_C₀ hK hx.1.le
      have : 0 ≤ kappa3Sq θ * x := mul_nonneg hK hx.1.le
      nlinarith
    · have := mul_C₀_le_S₁ hθ1 hθ2 hK.le hx.1.le (by linarith [hx.2])
      have : kappa3Sq θ * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK.le hx.1.le
      nlinarith
  have := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [E, S₁_zero, C₀_zero] at this
  linarith

end Theta3

end AngledSofa
