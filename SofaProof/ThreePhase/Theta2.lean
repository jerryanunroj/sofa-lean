import SofaProof.ThreePhase.Match

/-!
# The angle `θ₂`: Theorem 13.6.1(b)

We prove the specification field `ObtuseParameters.secondUnique : ∃! x, Theta2Spec x`
(`theta2_existsUnique`) and the sign statement of Theorem 13.6.1(b): with
`m₂(θ) = 1 - G₁(θ)` at the matching root `t₁ = threePhaseAngle θ` of Theorem 13.6.1(a),
`m₂ < 0` on `I₃` to the left of `θ₂` and `m₂ > 0` to its right (`m₂_neg_of_lt`,
`m₂_pos_of_gt`, `m₂_θ₂`, `m₂_eq_zero_iff_eq`).  We also get `arccos (-1/3) < θ₂ < 120°`
(`θ₂_bounds`).

The route differs from the paper's (Lemmas 15.2.2 and 15.2.3); it works only at the speed
`u = 2` and avoids the implicit function theorem.  Write `c = cos θ`, `s = sin θ`,
`b = 1/2 - c`, `d = -c - 1/2`.

* `G₁ = 1` means `u_I(t₁) = 2`, i.e. `F₂(θ, t₁) = b cos t₁ - 2 s sin t₁ - 1/2 = 0`.  Its root
  in `(0, θ/2)` is the explicit `t₂ = tTwo θ`; put `h₂ = θ/2 - t₂`.  Since the residual `P` of
  `Match.lean` is positive left of `t₁` and negative right of it, the sign of `m₂` is the sign
  of `P(θ, t₂) = s sin t₂ Γ₂(θ)` with `Γ₂ = s C₀(h₂) - (1 - d) S₁(h₂)`.
* `h₂` strictly decreases with `θ` (`hTwo_strictAnti`): at fixed `h`,
  `∂_θ F₂(θ, θ/2 - h) = -(1/4 + 3c/2) sin (θ/2 - h) > 0` for `c < -1/6`.
* For `120° ≤ θ ≤ arccos (-4/5)` (`κ₃² ≥ 0`) we have `S₁ ≤ h C₀`, `h₂ ≤ h₂(120°) < π/4` and
  `π/4 < s/(1 - d)`, so `Γ₂ > 0` (`Γ₂_pos_right`).
* For `θ < 120°` (`κ₃² < 0`) the sign of `Γ₂` is the sign of `T - h₂`, where
  `T = ∫₀^{s/(1-d)} dy/(1 - κ₃² y²)` is the meeting time `s J₃(2)` of Lemma 15.2.1.  The
  integrand and the upper limit increase with `θ`, so `T` increases (`Tm_mono`).  Hence a
  nonnegative value of `Γ₂` forces positive values to its right (`Γ₂_pos_of_nonneg`).
* At the left endpoint `Γ₂(arccos (-1/3)) < 0` (`Γ₂_arccos_third_neg`), the comparison
  `H₃(Θ(1/3), 2) < 0` of Lemma 15.2.3: `h₂ > π/4 - 0.0014 > T`, with explicit Taylor bounds.
* `Γ₂` is continuous on `(π/2, π)` (`continuousOn_Γ₂`), so the intermediate value theorem
  gives the zero.
-/

noncomputable section

namespace AngledSofa

open Real Set Filter Topology

namespace ThreePhaseMatch

section Signs

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

/-- To the left of the matching root the residual is positive. -/
lemma Pm_pos_of_lt_root {t₁ t : ℝ} (h1 : ThreePhaseSpec θ t₁) (ht : 0 < t) (htt : t < t₁) :
    0 < Pm θ t := by
  by_contra hle
  push Not at hle
  obtain ⟨⟨h10, h11⟩, _⟩ := (spec_iff hθ1 hθ2).1 h1
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' ht.le (continuous_Pm θ).continuousOn
    (show (0 : ℝ) ∈ Icc (Pm θ t) (Pm θ 0) from ⟨hle, (Pm_zero_pos hθ1 hθ2).le⟩)
  have hz0' : z ≠ 0 := by rintro rfl; linarith [Pm_zero_pos hθ1 hθ2]
  have hzs : ThreePhaseSpec θ z :=
    (spec_iff hθ1 hθ2).2 ⟨⟨lt_of_le_of_ne hz.1 (Ne.symm hz0'), by linarith [hz.2]⟩, hz0⟩
  have := (existsUnique_of_obtuse hθ1 hθ2).unique hzs h1
  linarith [hz.2]

/-- To the right of the matching root the residual is negative. -/
lemma Pm_neg_of_root_lt {t₁ t : ℝ} (h1 : ThreePhaseSpec θ t₁) (ht : t < θ / 2) (htt : t₁ < t) :
    Pm θ t < 0 := by
  by_contra hle
  push Not at hle
  obtain ⟨⟨h10, h11⟩, _⟩ := (spec_iff hθ1 hθ2).1 h1
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' ht.le (continuous_Pm θ).continuousOn
    (show (0 : ℝ) ∈ Icc (Pm θ (θ / 2)) (Pm θ t) from ⟨(Pm_half_neg hθ1 hθ2).le, hle⟩)
  have hz0' : z ≠ θ / 2 := by rintro rfl; linarith [Pm_half_neg hθ1 hθ2]
  have hzs : ThreePhaseSpec θ z :=
    (spec_iff hθ1 hθ2).2 ⟨⟨by linarith [hz.1], lt_of_le_of_ne hz.2 hz0'⟩, hz0⟩
  have := (existsUnique_of_obtuse hθ1 hθ2).unique hzs h1
  linarith [hz.1]

end Signs

/-! ## The switch at speed `u = 2`

`G₁ = 1` means `u_I(t₁) = 2`, that is `b cos t₁ - 1/2 = 2 s sin t₁`. -/

/-- `F₂(θ, t) = b cos t - 2 s sin t - 1/2`; its zero `t₂` is the trial switch with `u_I = 2`. -/
def F₂ (θ t : ℝ) : ℝ := bb θ * cos t - 2 * sin θ * sin t - 1 / 2

lemma F₂_strictAntiOn {θ : ℝ} (hs : 0 < sin θ) (hb : 0 < bb θ) :
    StrictAntiOn (F₂ θ) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  have h1 : cos y < cos x :=
    cos_lt_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2, pi_pos]) hxy
  have h2 : sin x < sin y :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, pi_pos]) hy.2 hxy
  unfold F₂
  nlinarith

/-- The explicit trial switch: `t₂ = 2 arctan (𝖺 / (2s + √(4s² + 𝖺(1 + 𝖺))))`, `𝖺 = -c`. -/
def tTwo (θ : ℝ) : ℝ :=
  2 * arctan (-cos θ / (2 * sin θ + sqrt (4 * sin θ ^ 2 - cos θ * (1 - cos θ))))


lemma cos_two_arctan (x : ℝ) : cos (2 * arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  have h := cos_arctan x
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 : sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt h1.le
  rw [cos_two_mul, h]
  field_simp
  rw [h2]; ring

lemma sin_two_arctan (x : ℝ) : sin (2 * arctan x) = 2 * x / (1 + x ^ 2) := by
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 : sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt h1.le
  rw [sin_two_mul, sin_arctan, cos_arctan]
  field_simp
  rw [h2]

section TTwo

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

/-- The argument of the arctangent in `tTwo`. -/
lemma tTwo_arg_bounds :
    0 < -cos θ / (2 * sin θ + sqrt (4 * sin θ ^ 2 - cos θ * (1 - cos θ))) ∧
      -cos θ / (2 * sin θ + sqrt (4 * sin θ ^ 2 - cos θ * (1 - cos θ))) < 1 := by
  have hs := sin_pos' hθ1 hθ2
  have hc := cos_neg' hθ1 hθ2
  have hR : -cos θ ≤ sqrt (4 * sin θ ^ 2 - cos θ * (1 - cos θ)) := by
    apply le_sqrt_of_sq_le; nlinarith
  have hden : 0 < 2 * sin θ + sqrt (4 * sin θ ^ 2 - cos θ * (1 - cos θ)) := by linarith
  refine ⟨div_pos (by linarith) hden, (div_lt_one hden).2 (by linarith)⟩

lemma F₂_tTwo : F₂ θ (tTwo θ) = 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hc := cos_neg' hθ1 hθ2
  set R := sqrt (4 * sin θ ^ 2 - cos θ * (1 - cos θ)) with hRdef
  have hR2 : R ^ 2 = 4 * sin θ ^ 2 - cos θ * (1 - cos θ) := sq_sqrt (by nlinarith)
  have hR0 : 0 ≤ R := sqrt_nonneg _
  have hden : 0 < 2 * sin θ + R := by linarith
  unfold F₂ tTwo bb
  rw [cos_two_arctan, sin_two_arctan]
  rw [← hRdef]
  have h1 : 0 < 1 + (-cos θ / (2 * sin θ + R)) ^ 2 := by positivity
  field_simp
  linear_combination (-2 * cos θ) * hR2

lemma tTwo_pos : 0 < tTwo θ := by
  unfold tTwo
  have := arctan_pos.2 (tTwo_arg_bounds hθ1 hθ2).1
  linarith

lemma tTwo_lt_pi_div_two : tTwo θ < π / 2 := by
  unfold tTwo
  have := arctan_lt_arctan_iff.2 (tTwo_arg_bounds hθ1 hθ2).2
  rw [arctan_one] at this
  linarith

lemma F₂_half_neg : F₂ θ (θ / 2) < 0 := by
  have hx := cos_half_pos hθ1 hθ2
  have hs := sin_pos' hθ1 hθ2
  have h1 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have h2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  have h3 := sin_sq_add_cos_sq (θ / 2)
  have hsx : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hw : bb θ * cos (θ / 2) - 1 / 2 - sin θ * sin (θ / 2) = -(1 + cos (θ / 2)) / 2 := by
    unfold bb; rw [h1, h2]; linear_combination (-2 * cos (θ / 2)) * h3
  have : F₂ θ (θ / 2) = -(1 + cos (θ / 2)) / 2 - sin θ * sin (θ / 2) := by
    unfold F₂; linarith
  rw [this]
  have : 0 < sin θ * sin (θ / 2) := by positivity
  linarith

lemma tTwo_lt_half : tTwo θ < θ / 2 := by
  have hs := sin_pos' hθ1 hθ2
  have hb : 0 < bb θ := by unfold bb; linarith [cos_neg' hθ1 hθ2]
  by_contra hle
  push Not at hle
  have h := (F₂_strictAntiOn hs hb).antitoneOn ⟨by linarith [pi_pos], by linarith⟩
    ⟨(tTwo_pos hθ1 hθ2).le, (tTwo_lt_pi_div_two hθ1 hθ2).le⟩ hle
  rw [F₂_tTwo hθ1 hθ2] at h
  linarith [F₂_half_neg hθ1 hθ2]

end TTwo


/-! ## The sign of `m₂ = 1 - G₁` -/

/-- `m₂(θ) = 1 - G₁(θ)` with `G₁ = (g_I(t₁) - τ)/s` at the matching root `t₁ = threePhaseAngle θ`
(Theorem 13.6.1(b)). -/
def m₂ (θ : ℝ) : ℝ :=
  1 - (gI θ (lam3 θ (threePhaseAngle θ)) (threePhaseAngle θ) - tan (θ / 2)) / sin θ

/-- The sign carrier of `m₂`: `Γ(θ) = s C₀(h₂) - (1 - d) S₁(h₂)` with `h₂ = θ/2 - t₂`.  It is
`D(h₂) - S₁(h₂)`, so `Γ > 0` says that the middle arms have not yet met at the midpoint when
the incoming speed is `2`. -/
def Γ₂ (θ : ℝ) : ℝ :=
  sin θ * C₀ θ (θ / 2 - tTwo θ) - (1 - dd θ) * S₁ θ (θ / 2 - tTwo θ)

/-- `h₂ = θ/2 - t₂`. -/
def hTwo (θ : ℝ) : ℝ := θ / 2 - tTwo θ

section Link

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

lemma one_sub_G_mul {t : ℝ} (ht : 0 < t) (ht' : t < π) :
    sin θ * sin t * (1 - (gI θ (lam3 θ t) t - tan (θ / 2)) / sin θ) = -F₂ θ t := by
  have hs := sin_pos' hθ1 hθ2
  have hσ : 0 < sin t := sin_pos_of_pos_of_lt_pi ht ht'
  have hE := gI_lam3 hσ.ne' hs.ne' (one_add_cos_pos hθ1 hθ2).ne' (tan_half_mul' hθ1 hθ2)
  unfold F₂
  field_simp
  linear_combination (-2) * hE

lemma Pm_tTwo : Pm θ (tTwo θ) = sin θ * sin (tTwo θ) * Γ₂ θ := by
  have h := F₂_tTwo hθ1 hθ2
  unfold F₂ at h
  unfold Pm Γ₂ Dm
  linear_combination (sin θ * C₀ θ (θ / 2 - tTwo θ) + dd θ * S₁ θ (θ / 2 - tTwo θ)) * h

lemma threePhaseAngle_spec : ThreePhaseSpec θ (threePhaseAngle θ) := by
  obtain ⟨t, ht, -⟩ := existsUnique_of_obtuse hθ1 hθ2
  exact Classical.epsilon_spec ⟨t, ht⟩

lemma sin_tTwo_pos : 0 < sin (tTwo θ) :=
  sin_pos_of_pos_of_lt_pi (tTwo_pos hθ1 hθ2) (by linarith [tTwo_lt_pi_div_two hθ1 hθ2, pi_pos])

lemma m₂_pos_of_Γ₂_pos (h : 0 < Γ₂ θ) : 0 < m₂ θ := by
  have hs := sin_pos' hθ1 hθ2
  have hb : 0 < bb θ := by unfold bb; linarith [cos_neg' hθ1 hθ2]
  have h1 := threePhaseAngle_spec hθ1 hθ2
  set t₁ := threePhaseAngle θ with ht₁
  obtain ⟨⟨h10, h11⟩, _⟩ := (spec_iff hθ1 hθ2).1 h1
  have hP : 0 < Pm θ (tTwo θ) := by
    rw [Pm_tTwo hθ1 hθ2]; have := sin_tTwo_pos hθ1 hθ2; positivity
  have hlt : tTwo θ < t₁ := by
    rcases lt_trichotomy (tTwo θ) t₁ with h' | h' | h'
    · exact h'
    · rw [h', ((spec_iff hθ1 hθ2).1 h1).2] at hP; exact absurd hP (lt_irrefl _)
    · exact absurd (Pm_neg_of_root_lt hθ1 hθ2 h1 (tTwo_lt_half hθ1 hθ2) h') (not_lt.2 hP.le)
  have hF : F₂ θ t₁ < 0 := by
    have := F₂_strictAntiOn hs hb ⟨(tTwo_pos hθ1 hθ2).le, (tTwo_lt_pi_div_two hθ1 hθ2).le⟩
      ⟨h10.le, by linarith [pi_pos]⟩ hlt
    rwa [F₂_tTwo hθ1 hθ2] at this
  have hm := one_sub_G_mul hθ1 hθ2 h10 (by linarith)
  have hσ : 0 < sin θ * sin t₁ := mul_pos hs (sin_pos_of_pos_of_lt_pi h10 (by linarith))
  unfold m₂
  rw [← ht₁]
  by_contra hle
  push Not at hle
  have := mul_nonpos_of_nonneg_of_nonpos hσ.le hle
  linarith

lemma m₂_neg_of_Γ₂_neg (h : Γ₂ θ < 0) : m₂ θ < 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hb : 0 < bb θ := by unfold bb; linarith [cos_neg' hθ1 hθ2]
  have h1 := threePhaseAngle_spec hθ1 hθ2
  set t₁ := threePhaseAngle θ with ht₁
  obtain ⟨⟨h10, h11⟩, _⟩ := (spec_iff hθ1 hθ2).1 h1
  have hP : Pm θ (tTwo θ) < 0 := by
    rw [Pm_tTwo hθ1 hθ2]; have := sin_tTwo_pos hθ1 hθ2
    exact mul_neg_of_pos_of_neg (by positivity) h
  have hlt : t₁ < tTwo θ := by
    rcases lt_trichotomy (tTwo θ) t₁ with h' | h' | h'
    · exact absurd (Pm_pos_of_lt_root hθ1 hθ2 h1 (tTwo_pos hθ1 hθ2) h') (not_lt.2 hP.le)
    · rw [h', ((spec_iff hθ1 hθ2).1 h1).2] at hP; exact absurd hP (lt_irrefl _)
    · exact h'
  have hF : 0 < F₂ θ t₁ := by
    have := F₂_strictAntiOn hs hb ⟨h10.le, by linarith [pi_pos]⟩
      ⟨(tTwo_pos hθ1 hθ2).le, (tTwo_lt_pi_div_two hθ1 hθ2).le⟩ hlt
    rwa [F₂_tTwo hθ1 hθ2] at this
  have hm := one_sub_G_mul hθ1 hθ2 h10 (by linarith)
  have hσ : 0 < sin θ * sin t₁ := mul_pos hs (sin_pos_of_pos_of_lt_pi h10 (by linarith))
  unfold m₂
  rw [← ht₁]
  by_contra hle
  push Not at hle
  have := mul_nonneg hσ.le hle
  linarith

/-- The inner condition of `Theta2Spec` is the vanishing of `Γ₂`. -/
lemma theta2_cond_iff :
    (∃ t₁, ThreePhaseSpec θ t₁ ∧ gI θ (lam3 θ t₁) t₁ - tan (θ / 2) = sin θ) ↔ Γ₂ θ = 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hb : 0 < bb θ := by unfold bb; linarith [cos_neg' hθ1 hθ2]
  have hσ2 := sin_tTwo_pos hθ1 hθ2
  constructor
  · rintro ⟨t, ht, hG⟩
    obtain ⟨⟨h10, h11⟩, hPt⟩ := (spec_iff hθ1 hθ2).1 ht
    have hm := one_sub_G_mul hθ1 hθ2 h10 (by linarith)
    rw [hG, div_self hs.ne', sub_self, mul_zero] at hm
    have hF : F₂ θ t = 0 := by linarith
    have heq : t = tTwo θ := (F₂_strictAntiOn hs hb).injOn ⟨h10.le, by linarith [pi_pos]⟩
      ⟨(tTwo_pos hθ1 hθ2).le, (tTwo_lt_pi_div_two hθ1 hθ2).le⟩ (by rw [hF, F₂_tTwo hθ1 hθ2])
    rw [heq, Pm_tTwo hθ1 hθ2] at hPt
    have : 0 < sin θ * sin (tTwo θ) := by positivity
    exact (mul_eq_zero.1 hPt).resolve_left this.ne'
  · intro h
    refine ⟨tTwo θ, (spec_iff hθ1 hθ2).2 ⟨⟨tTwo_pos hθ1 hθ2, tTwo_lt_half hθ1 hθ2⟩, ?_⟩, ?_⟩
    · rw [Pm_tTwo hθ1 hθ2, h, mul_zero]
    · have hm := one_sub_G_mul hθ1 hθ2 (tTwo_pos hθ1 hθ2)
        (by linarith [tTwo_lt_pi_div_two hθ1 hθ2, pi_pos])
      rw [F₂_tTwo hθ1 hθ2, neg_zero] at hm
      have : 0 < sin θ * sin (tTwo θ) := by positivity
      have h2 := (mul_eq_zero.1 hm).resolve_left this.ne'
      have h3 : (gI θ (lam3 θ (tTwo θ)) (tTwo θ) - tan (θ / 2)) / sin θ = 1 := by linarith
      field_simp at h3
      linarith

lemma m₂_eq_zero_iff : m₂ θ = 0 ↔ Γ₂ θ = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy (Γ₂ θ) 0 with h' | h' | h'
    · linarith [m₂_neg_of_Γ₂_neg hθ1 hθ2 h']
    · exact h'
    · linarith [m₂_pos_of_Γ₂_pos hθ1 hθ2 h']
  · intro h
    obtain ⟨t, ht, hG⟩ := (theta2_cond_iff hθ1 hθ2).2 h
    have := (existsUnique_of_obtuse hθ1 hθ2).unique ht (threePhaseAngle_spec hθ1 hθ2)
    unfold m₂
    rw [← this, hG, div_self (sin_pos' hθ1 hθ2).ne', sub_self]

end Link


/-! ## Continuity of `Γ₂` in the angle -/

section Continuity

/-- The obtuse angles as a subtype. -/
abbrev Obt : Type := Ioo (π / 2) π

lemma sin_pos_obt (x : Obt) : 0 < sin (x : ℝ) := sin_pos' x.2.1 x.2.2

lemma continuous_kappa3Sq_obt : Continuous fun x : Obt => kappa3Sq (x : ℝ) := by
  unfold kappa3Sq
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := sin_pos_obt x
  positivity

lemma continuous_C₀_obt : Continuous fun p : Obt × ℝ => C₀ (p.1 : ℝ) p.2 := by
  have hK : Continuous fun p : Obt × ℝ => kappa3Sq (p.1 : ℝ) :=
    continuous_kappa3Sq_obt.comp continuous_fst
  show Continuous fun p : Obt × ℝ => if 0 ≤ kappa3Sq (p.1 : ℝ) then
    cosh (sqrt (kappa3Sq (p.1 : ℝ)) * p.2) else cos (sqrt (-kappa3Sq (p.1 : ℝ)) * p.2)
  refine Continuous.if_le ?_ ?_ continuous_const hK ?_
  · exact (continuous_cosh.comp ((continuous_sqrt.comp hK).mul continuous_snd))
  · exact (continuous_cos.comp ((continuous_sqrt.comp hK.neg).mul continuous_snd))
  · intro p hp
    rw [← hp]; simp

lemma continuous_S₁_obt {ξ : Obt → ℝ} (hξ : Continuous ξ) :
    Continuous fun x : Obt => S₁ (x : ℝ) (ξ x) := by
  unfold S₁
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (x : Obt) (t : ℝ) => C₀ (x : ℝ) t) continuous_C₀_obt hξ

lemma continuous_tTwo_obt : Continuous fun x : Obt => tTwo (x : ℝ) := by
  unfold tTwo
  refine continuous_const.mul (continuous_arctan.comp ?_)
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := sin_pos_obt x
  have := sqrt_nonneg (4 * sin (x : ℝ) ^ 2 - cos (x : ℝ) * (1 - cos (x : ℝ)))
  positivity

lemma continuousOn_Γ₂ : ContinuousOn Γ₂ (Ioo (π / 2) π) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hξ : Continuous fun x : Obt => (x : ℝ) / 2 - tTwo (x : ℝ) :=
    (continuous_subtype_val.div_const 2).sub continuous_tTwo_obt
  have hC := continuous_C₀_obt.comp (continuous_id.prodMk hξ)
  have hS := continuous_S₁_obt hξ
  have h1 : Continuous fun x : Obt => sin (x : ℝ) := continuous_sin.comp continuous_subtype_val
  have h2 : Continuous fun x : Obt => 1 - dd (x : ℝ) := by unfold dd; fun_prop
  exact (h1.mul hC).sub (h2.mul hS)

end Continuity


/-! ## The span `h₂` decreases with the angle -/

lemma hasDerivAt_F₂_shift (h θ : ℝ) :
    HasDerivAt (fun x => F₂ x (x / 2 - h))
      (-sin (θ / 2 - h) * (1 / 4 + 3 / 2 * cos θ)) θ := by
  have hl : HasDerivAt (fun x : ℝ => x / 2 - h) (1 / 2) θ :=
    ((hasDerivAt_id θ).div_const 2).sub_const h
  have h1 : HasDerivAt (fun x => bb x) (sin θ) θ := by
    unfold bb; exact ((hasDerivAt_cos θ).const_sub (1 / 2)).congr_deriv (by ring)
  have h2 := h1.mul (((hasDerivAt_cos (θ / 2 - h)).comp θ hl))
  have h3 := ((hasDerivAt_sin θ).const_mul 2).mul ((hasDerivAt_sin (θ / 2 - h)).comp θ hl)
  have := (h2.sub h3).sub_const (1 / 2)
  unfold F₂
  refine this.congr_deriv ?_
  unfold bb
  simp only [Function.comp]
  ring

lemma F₂_shift_strictMonoOn (h : ℝ) {θa θb : ℝ}
    (hr : ∀ θ ∈ Icc θa θb, cos θ < -(1 / 6) ∧ 0 < θ / 2 - h ∧ θ / 2 - h < π) :
    StrictMonoOn (fun x => F₂ x (x / 2 - h)) (Icc θa θb) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc θa θb)
  · exact fun x _ => (hasDerivAt_F₂_shift h x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hc, h0, hπ⟩ := hr x (Ioo_subset_Icc_self hx)
    rw [(hasDerivAt_F₂_shift h x).deriv]
    have := sin_pos_of_pos_of_lt_pi h0 hπ
    nlinarith

lemma hTwo_pos {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) : 0 < hTwo θ := by
  unfold hTwo; linarith [tTwo_lt_half hθ1 hθ2]

lemma hTwo_lt_half {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) : hTwo θ < θ / 2 := by
  unfold hTwo; linarith [tTwo_pos hθ1 hθ2]

/-- `h₂ = θ/2 - t₂` strictly decreases where `cos θ < -1/6`. -/
lemma hTwo_strictAnti {θ θ' : ℝ} (hθ1 : π / 2 < θ) (hθθ' : θ < θ') (hθ'2 : θ' < π)
    (hc : cos θ < -(1 / 6)) : hTwo θ' < hTwo θ := by
  have hθ2 : θ < π := hθθ'.trans hθ'2
  have hθ'1 : π / 2 < θ' := hθ1.trans hθθ'
  set h := hTwo θ with hh
  have h0 : F₂ θ (θ / 2 - h) = 0 := by
    rw [hh]; unfold hTwo; rw [show θ / 2 - (θ / 2 - tTwo θ) = tTwo θ by ring]
    exact F₂_tTwo hθ1 hθ2
  have hmono := F₂_shift_strictMonoOn h (θa := θ) (θb := θ') (fun x hx => by
    refine ⟨?_, ?_, ?_⟩
    · have := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [hx.2]) hx.1
      linarith
    · have := tTwo_pos hθ1 hθ2
      rw [hh]; unfold hTwo; linarith [hx.1]
    · have := hTwo_pos hθ1 hθ2
      linarith [hx.2])
  have hpos : 0 < F₂ θ' (θ' / 2 - h) := by
    have := hmono ⟨le_rfl, hθθ'.le⟩ ⟨hθθ'.le, le_rfl⟩ hθθ'
    simp only at this
    linarith
  have hs := sin_pos' hθ'1 hθ'2
  have hb : 0 < bb θ' := by unfold bb; linarith [cos_neg' hθ'1 hθ'2]
  have ht' : θ' / 2 - h < tTwo θ' := by
    by_contra hle
    push Not at hle
    have := (F₂_strictAntiOn hs hb).antitoneOn
      ⟨(tTwo_pos hθ'1 hθ'2).le, (tTwo_lt_pi_div_two hθ'1 hθ'2).le⟩
      ⟨by linarith [tTwo_pos hθ'1 hθ'2], by linarith [hTwo_pos hθ1 hθ2]⟩ hle
    rw [F₂_tTwo hθ'1 hθ'2] at this
    linarith
  unfold hTwo
  linarith


/-! ## `Γ₂ > 0` for `120° ≤ θ ≤ arccos (-4/5)` -/

lemma cos_two_pi_div_three' : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

lemma sin_two_pi_div_three' : sin (2 * π / 3) = sqrt 3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

lemma two_pi_div_three_mem : π / 2 < 2 * π / 3 ∧ 2 * π / 3 < π :=
  ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma hTwo_two_pi_div_three_lt : hTwo (2 * π / 3) < π / 4 := by
  obtain ⟨h1, h2⟩ := two_pi_div_three_mem
  have hs := sin_pos' h1 h2
  have hb : 0 < bb (2 * π / 3) := by unfold bb; linarith [cos_neg' h1 h2]
  have hF : 0 < F₂ (2 * π / 3) (π / 12) := by
    unfold F₂ bb
    rw [cos_two_pi_div_three', sin_two_pi_div_three', show π / 12 = π / 4 - π / 6 by ring,
      cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four, cos_pi_div_six, sin_pi_div_six]
    have h3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have h2' : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have h30 : 0 < sqrt 3 := by positivity
    have h20 : 0 < sqrt 2 := by positivity
    -- the value is `√2 (√3 - 1) / 2 - 1/2`
    have hval : (1 / 2 - -(1 / 2)) * (sqrt 2 / 2 * (sqrt 3 / 2) + sqrt 2 / 2 * (1 / 2)) -
        2 * (sqrt 3 / 2) * (sqrt 2 / 2 * (sqrt 3 / 2) - sqrt 2 / 2 * (1 / 2)) - 1 / 2 =
        sqrt 2 * (sqrt 3 - 1) / 2 - 1 / 2 := by
      linear_combination (-(sqrt 2) / 4) * h3
    rw [hval]
    have : 1 < sqrt 2 * (sqrt 3 - 1) := by
      have h4 : 7 < 4 * sqrt 3 + 0 ∨ True := Or.inr trivial
      nlinarith [sq_nonneg (sqrt 3 - 7 / 4)]
    linarith
  have ht : π / 12 < tTwo (2 * π / 3) := by
    by_contra hle
    push Not at hle
    have := (F₂_strictAntiOn hs hb).antitoneOn
      ⟨(tTwo_pos h1 h2).le, (tTwo_lt_pi_div_two h1 h2).le⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hle
    rw [F₂_tTwo h1 h2] at this
    linarith
  unfold hTwo
  linarith

/-- For `κ₃² ≥ 0`, `S₁(h) ≤ h C₀(h)` (that is `tanh y ≤ y`). -/
lemma S₁_le_mul_C₀ {θ h : ℝ} (hK : 0 ≤ kappa3Sq θ) (hh : 0 ≤ h) : S₁ θ h ≤ h * C₀ θ h := by
  unfold S₁
  have hC := continuous_C₀ θ
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (g := fun _ => C₀ θ h) hh
    (hC.intervalIntegrable 0 h) (continuous_const.intervalIntegrable 0 h)
    (fun x hx => by
      simp only [C₀_of_nonneg hK]
      apply cosh_le_cosh.2
      rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hx.1),
        abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hh)]
      exact mul_le_mul_of_nonneg_left hx.2 (sqrt_nonneg _))
  simpa using this

lemma C₀_pos_of_nonneg {θ h : ℝ} (hK : 0 ≤ kappa3Sq θ) : 0 < C₀ θ h := by
  rw [C₀_of_nonneg hK]; exact lt_of_lt_of_le one_pos (one_le_cosh _)

lemma Γ₂_pos_right {θ : ℝ} (hθa : 2 * π / 3 ≤ θ) (hθb : -(4 / 5) ≤ cos θ) (hθ2 : θ < π) :
    0 < Γ₂ θ := by
  have hθ1 : π / 2 < θ := by linarith [pi_pos]
  have hs := sin_pos' hθ1 hθ2
  have hc : cos θ ≤ -(1 / 2) := by
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hθ2.le hθa
    rwa [cos_two_pi_div_three'] at this
  have hK : 0 ≤ kappa3Sq θ := by
    unfold kappa3Sq; apply div_nonneg _ (by positivity); nlinarith
  -- `h₂ < π/4`
  have hh : hTwo θ < π / 4 := by
    rcases hθa.eq_or_lt with h | h
    · rw [← h]; exact hTwo_two_pi_div_three_lt
    · have := hTwo_strictAnti two_pi_div_three_mem.1 h hθ2 (by rw [cos_two_pi_div_three']; norm_num)
      linarith [hTwo_two_pi_div_three_lt]
  -- `π/4 < s/(1 - d)`
  have hx : π / 4 * (1 - dd θ) < sin θ := by
    unfold dd
    have hpi := pi_lt_d4
    have hsc := sin_sq_add_cos_sq θ
    have h1 : 0 < 3 / 2 + cos θ := by linarith
    have h2 : (π / 4 * (1 - (-cos θ - 1 / 2))) ^ 2 < sin θ ^ 2 := by
      have : π / 4 * (1 - (-cos θ - 1 / 2)) < 0.7854 * (3 / 2 + cos θ) := by
        nlinarith [pi_pos]
      have h3 : 0 ≤ π / 4 * (1 - (-cos θ - 1 / 2)) := by nlinarith [pi_pos]
      have h4 : (π / 4 * (1 - (-cos θ - 1 / 2))) ^ 2 < (0.7854 * (3 / 2 + cos θ)) ^ 2 := by
        nlinarith
      nlinarith [mul_nonneg (show 0 ≤ cos θ + 4 / 5 by linarith) (show 0 ≤ -(1 / 2) - cos θ by linarith)]
    exact lt_of_pow_lt_pow_left₀ 2 hs.le h2
  have hS := S₁_le_mul_C₀ hK (hTwo_pos hθ1 hθ2).le
  have hC := C₀_pos_of_nonneg (h := hTwo θ) hK
  have hd : 0 < 1 - dd θ := by unfold dd; linarith
  unfold Γ₂
  rw [← hTwo]
  have h5 : (1 - dd θ) * hTwo θ < sin θ := by
    have := mul_lt_mul_of_pos_left hh hd
    nlinarith
  have h6 : (1 - dd θ) * S₁ θ (hTwo θ) ≤ (1 - dd θ) * (hTwo θ * C₀ θ (hTwo θ)) :=
    mul_le_mul_of_nonneg_left hS hd.le
  nlinarith


/-! ## The meeting time at speed `2` for `θ < 120°`

For `κ₃² < 0` put `k = √(-κ₃²)` and `x = s/(1 - d)`.  The middle arms started with normalized
speed `2` meet after the time `T = arctan (k x) / k = ∫₀ˣ dy / (1 - κ₃² y²)`; this is `s J₃(2)`
of Lemma 15.2.1.  The integral form shows that `T` increases with the angle. -/

/-- `T(θ) = ∫₀^{s/(1-d)} dy / (1 - κ₃² y²)`. -/
def Tm (θ : ℝ) : ℝ := ∫ y in (0 : ℝ)..(sin θ / (1 - dd θ)), 1 / (1 - kappa3Sq θ * y ^ 2)

lemma Tm_eq {θ : ℝ} (hK : kappa3Sq θ < 0) :
    Tm θ = arctan (sqrt (-kappa3Sq θ) * (sin θ / (1 - dd θ))) / sqrt (-kappa3Sq θ) := by
  have hk : 0 < sqrt (-kappa3Sq θ) := sqrt_pos.2 (by linarith)
  have hk2 : sqrt (-kappa3Sq θ) ^ 2 = -kappa3Sq θ := sq_sqrt (by linarith)
  have hd : ∀ y ∈ uIcc (0 : ℝ) (sin θ / (1 - dd θ)), HasDerivAt
      (fun y => arctan (sqrt (-kappa3Sq θ) * y) / sqrt (-kappa3Sq θ))
      (1 / (1 - kappa3Sq θ * y ^ 2)) y := by
    intro y _
    have := (((hasDerivAt_id' y).const_mul (sqrt (-kappa3Sq θ))).arctan).div_const
      (sqrt (-kappa3Sq θ))
    refine this.congr_deriv ?_
    have h1 : 0 < 1 + (sqrt (-kappa3Sq θ) * y) ^ 2 := by positivity
    have h2 : 1 - kappa3Sq θ * y ^ 2 = 1 + (sqrt (-kappa3Sq θ) * y) ^ 2 := by
      rw [mul_pow, hk2]; ring
    rw [h2]
    field_simp
  rw [Tm, intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · apply Continuous.intervalIntegrable
    refine Continuous.div continuous_const (by fun_prop) fun y => ?_
    have : 0 ≤ -kappa3Sq θ * y ^ 2 := by have := sq_nonneg y; nlinarith
    linarith

section Left

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hc : -(1 / 2) < cos θ)
include hθ1 hθ2 hc

lemma kappa3Sq_neg_left : kappa3Sq θ < 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hc' := cos_neg' hθ1 hθ2
  unfold kappa3Sq
  apply div_neg_of_neg_of_pos _ (by positivity)
  nlinarith

omit hc in
lemma sqrt_neg_kappa3Sq_lt : sqrt (-kappa3Sq θ) < 1 / 2 := by
  have hs := sin_pos' hθ1 hθ2
  have hK := kappa3Sq_mul θ hs.ne'
  have hsc := sin_sq_add_cos_sq θ
  have hc' := cos_neg' hθ1 hθ2
  rw [sqrt_lt' (by norm_num)]
  have h3 : 0 < sin θ ^ 2 := by positivity
  nlinarith

/-- The sign of `s C₀(h) - (1 - d) S₁(h)` is that of `T - h` (one direction each way). -/
lemma le_Tm_of_nonneg {h : ℝ} (h0 : 0 ≤ h) (hπ : h < π / 2)
    (hE : 0 ≤ sin θ * C₀ θ h - (1 - dd θ) * S₁ θ h) : h ≤ Tm θ := by
  have hK := kappa3Sq_neg_left hθ1 hθ2 hc
  have hs := sin_pos' hθ1 hθ2
  have hk : 0 < sqrt (-kappa3Sq θ) := sqrt_pos.2 (by linarith)
  have hk1 := sqrt_neg_kappa3Sq_lt hθ1 hθ2
  have hd : 0 < 1 - dd θ := by unfold dd; linarith [cos_neg' hθ1 hθ2]
  set k := sqrt (-kappa3Sq θ) with hkdef
  have hy0 : 0 ≤ k * h := by positivity
  have hy1 : k * h < π / 2 := by nlinarith [pi_pos]
  have hcos : 0 < cos (k * h) := cos_pos_of_mem_Ioo ⟨by linarith, hy1⟩
  rw [C₀_of_neg hK, S₁_of_neg hK] at hE
  simp only at hE
  rw [← hkdef] at hE
  have htan : tan (k * h) ≤ k * (sin θ / (1 - dd θ)) := by
    rw [tan_eq_sin_div_cos, div_le_iff₀ hcos]
    have : (1 - dd θ) * (sin (k * h) / k) ≤ sin θ * cos (k * h) := by linarith
    rw [mul_div_assoc', div_le_iff₀ hk] at this
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith
  have := arctan_le_arctan_iff.2 htan
  rw [arctan_tan (by linarith) hy1] at this
  rw [Tm_eq hK, ← hkdef, le_div_iff₀ hk]
  linarith

lemma pos_of_lt_Tm {h : ℝ} (h0 : 0 ≤ h) (hπ : h < π / 2) (hT : h < Tm θ) :
    0 < sin θ * C₀ θ h - (1 - dd θ) * S₁ θ h := by
  have hK := kappa3Sq_neg_left hθ1 hθ2 hc
  have hs := sin_pos' hθ1 hθ2
  have hk : 0 < sqrt (-kappa3Sq θ) := sqrt_pos.2 (by linarith)
  have hk1 := sqrt_neg_kappa3Sq_lt hθ1 hθ2
  have hd : 0 < 1 - dd θ := by unfold dd; linarith [cos_neg' hθ1 hθ2]
  set k := sqrt (-kappa3Sq θ) with hkdef
  have hy0 : 0 ≤ k * h := by positivity
  have hy1 : k * h < π / 2 := by nlinarith [pi_pos]
  have hcos : 0 < cos (k * h) := cos_pos_of_mem_Ioo ⟨by linarith, hy1⟩
  rw [Tm_eq hK, ← hkdef, lt_div_iff₀ hk] at hT
  have htan : tan (k * h) < k * (sin θ / (1 - dd θ)) := by
    have := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (arctan_lt_pi_div_two _)
      (show k * h < arctan (k * (sin θ / (1 - dd θ))) by linarith)
    rwa [tan_arctan] at this
  rw [C₀_of_neg hK, S₁_of_neg hK]
  simp only
  rw [← hkdef]
  rw [tan_eq_sin_div_cos, div_lt_iff₀ hcos] at htan
  rw [mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hd] at htan
  have : (1 - dd θ) * (sin (k * h) / k) < sin θ * cos (k * h) := by
    rw [mul_div_assoc', div_lt_iff₀ hk]; nlinarith
  linarith

end Left


lemma Tm_mono {θ θ' : ℝ} (hθ1 : π / 2 < θ) (hθθ' : θ ≤ θ') (hθ'2 : θ' < π)
    (hc' : -(1 / 2) < cos θ') : Tm θ ≤ Tm θ' := by
  have hθ2 : θ < π := lt_of_le_of_lt hθθ' hθ'2
  have hθ'1 : π / 2 < θ' := lt_of_lt_of_le hθ1 hθθ'
  have hs := sin_pos' hθ1 hθ2
  have hs' := sin_pos' hθ'1 hθ'2
  have hcc : cos θ' ≤ cos θ :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hθ'2.le hθθ'
  have hc0 := cos_neg' hθ1 hθ2
  have hK' := kappa3Sq_neg_left hθ'1 hθ'2 hc'
  have hsc := sin_sq_add_cos_sq θ
  have hsc' := sin_sq_add_cos_sq θ'
  -- the upper limits increase
  set x := sin θ / (1 - dd θ) with hx
  set x' := sin θ' / (1 - dd θ') with hx'
  have hd : 0 < 1 - dd θ := by unfold dd; linarith
  have hd' : 0 < 1 - dd θ' := by unfold dd; linarith
  have hx0 : 0 ≤ x := by positivity
  have hxx : x ≤ x' := by
    rw [hx, hx', div_le_div_iff₀ hd hd']
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    have hfac : (sin θ' * (1 - dd θ)) ^ 2 - (sin θ * (1 - dd θ')) ^ 2 =
        (cos θ - cos θ') * (3 + 13 / 4 * (cos θ + cos θ') + 3 * cos θ * cos θ') := by
      unfold dd
      linear_combination (3 / 2 - -cos θ) ^ 2 * hsc' - (3 / 2 - -cos θ') ^ 2 * hsc
    have hpos : 0 ≤ (cos θ - cos θ') * (3 + 13 / 4 * (cos θ + cos θ') + 3 * cos θ * cos θ') := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_pos (show 0 < cos θ + 1 / 2 by linarith) (show 0 < cos θ' + 1 / 2 by linarith)]
    linarith
  -- the integrands increase
  have hKK : kappa3Sq θ ≤ kappa3Sq θ' := by
    have h1 := kappa3Sq_mul θ hs.ne'
    have h2 := kappa3Sq_mul θ' hs'.ne'
    have hcc2 : cos θ ^ 2 ≤ cos θ' ^ 2 := by nlinarith
    have h3 : 0 < sin θ' ^ 2 := by positivity
    have h4 : 0 < sin θ ^ 2 := by positivity
    have e1 : kappa3Sq θ = (cos θ ^ 2 - 1 / 4) / sin θ ^ 2 := by field_simp; linarith
    have e2 : kappa3Sq θ' = (cos θ' ^ 2 - 1 / 4) / sin θ' ^ 2 := by field_simp; linarith
    rw [e1, e2, div_le_div_iff₀ h4 h3]
    have : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith
    have : sin θ' ^ 2 = 1 - cos θ' ^ 2 := by linarith
    nlinarith
  have hpos' : ∀ y : ℝ, 0 < 1 - kappa3Sq θ' * y ^ 2 := fun y => by
    have : 0 ≤ -kappa3Sq θ' * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
    linarith
  have hcont' : Continuous fun y : ℝ => 1 / (1 - kappa3Sq θ' * y ^ 2) :=
    Continuous.div continuous_const (by fun_prop) fun y => (hpos' y).ne'
  have hcont : Continuous fun y : ℝ => 1 / (1 - kappa3Sq θ * y ^ 2) := by
    refine Continuous.div continuous_const (by fun_prop) fun y => ?_
    have : kappa3Sq θ * y ^ 2 ≤ kappa3Sq θ' * y ^ 2 := mul_le_mul_of_nonneg_right hKK (sq_nonneg y)
    linarith [hpos' y]
  have step1 : Tm θ ≤ ∫ y in (0 : ℝ)..x, 1 / (1 - kappa3Sq θ' * y ^ 2) := by
    unfold Tm
    rw [← hx]
    apply intervalIntegral.integral_mono_on hx0 (hcont.intervalIntegrable _ _)
      (hcont'.intervalIntegrable _ _)
    intro y _
    apply one_div_le_one_div_of_le (hpos' y)
    have : kappa3Sq θ * y ^ 2 ≤ kappa3Sq θ' * y ^ 2 := mul_le_mul_of_nonneg_right hKK (sq_nonneg y)
    linarith
  have step2 : (∫ y in (0 : ℝ)..x, 1 / (1 - kappa3Sq θ' * y ^ 2)) ≤ Tm θ' := by
    unfold Tm
    rw [← hx', ← intervalIntegral.integral_add_adjacent_intervals (b := x) (c := x')
      (hcont'.intervalIntegrable _ _) (hcont'.intervalIntegrable _ _)]
    have : 0 ≤ ∫ y in x..x', 1 / (1 - kappa3Sq θ' * y ^ 2) :=
      intervalIntegral.integral_nonneg hxx fun y _ => (one_div_pos.2 (hpos' y)).le
    linarith
  linarith

/-- On `(π/2, 120°)` the sign of `Γ₂` can only change from negative to positive. -/
lemma Γ₂_pos_of_nonneg {θ θ' : ℝ} (hθ1 : π / 2 < θ) (hθθ' : θ < θ') (hθ'2 : θ' < π)
    (hc' : -(1 / 2) < cos θ') (hc : cos θ < -(1 / 6)) (h : 0 ≤ Γ₂ θ) : 0 < Γ₂ θ' := by
  have hθ2 : θ < π := hθθ'.trans hθ'2
  have hθ'1 : π / 2 < θ' := hθ1.trans hθθ'
  have hcc : cos θ' ≤ cos θ :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hθ'2.le hθθ'.le
  have hcθ : -(1 / 2) < cos θ := by linarith
  have h1 : hTwo θ ≤ Tm θ :=
    le_Tm_of_nonneg hθ1 hθ2 hcθ (hTwo_pos hθ1 hθ2).le (by linarith [hTwo_lt_half hθ1 hθ2]) h
  have h2 := hTwo_strictAnti hθ1 hθθ' hθ'2 hc
  have h3 := Tm_mono hθ1 hθθ'.le hθ'2 hc'
  exact pos_of_lt_Tm hθ'1 hθ'2 hc' (h := hTwo θ') (hTwo_pos hθ'1 hθ'2).le
    (by linarith [hTwo_lt_half hθ'1 hθ'2]) (by linarith)


/-! ## The left endpoint `θ = arccos (-1/3)`: `Γ₂ < 0`

This is the comparison `H₃(Θ(1/3), 2) < 0` of Lemma 15.2.3 (15.14): at the left end of `I₃`
the arms started with speed `2` meet before the midpoint.  We use `h₂ > π/4 - 0.0014` and
`T < π/4 - 0.0014`. -/

section LeftEnd

lemma arccos_third_bounds : π / 2 < arccos (-(1 / 3)) ∧ arccos (-(1 / 3)) < π := by
  constructor
  · by_contra h
    have := arccos_le_pi_div_two.1 (not_lt.1 h)
    linarith
  · exact arccos_lt_pi.2 (by norm_num)

lemma cos_arccos_third : cos (arccos (-(1 / 3))) = -(1 / 3) := cos_arccos (by norm_num) (by norm_num)

lemma sin_arccos_third_sq : sin (arccos (-(1 / 3))) ^ 2 = 8 / 9 := by
  rw [sin_arccos, sq_sqrt (by norm_num)]; norm_num

lemma hTwo_arccos_third_gt : π / 4 - 0.0014 < hTwo (arccos (-(1 / 3))) := by
  set θ := arccos (-(1 / 3)) with hθ
  obtain ⟨h1, h2⟩ := arccos_third_bounds
  rw [← hθ] at h1 h2
  have hs := sin_pos' h1 h2
  have hb : 0 < bb θ := by unfold bb; linarith [cos_neg' h1 h2]
  have hc : cos θ = -(1 / 3) := cos_arccos_third
  -- the half-angle values
  set p := cos (θ / 2) with hp
  set q := sin (θ / 2) with hq
  have hp0 : 0 < p := cos_half_pos h1 h2
  have hq0 : 0 < q := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hcθ : cos θ = 2 * p ^ 2 - 1 := by rw [hp, ← cos_two_mul]; ring_nf
  have hsθ : sin θ = 2 * q * p := by rw [hp, hq, ← sin_two_mul]; ring_nf
  have hpq : q ^ 2 + p ^ 2 = 1 := sin_sq_add_cos_sq _
  have hp2 : p ^ 2 = 1 / 3 := by linarith
  have hq2 : q ^ 2 = 2 / 3 := by linarith
  have hpb : p ≤ 0.577351 := by nlinarith
  have hpb' : 0.57735 ≤ p := by nlinarith
  have hqb : q ≤ 0.816497 := by nlinarith
  have hqb' : 0.816496 ≤ q := by nlinarith
  -- the trial point
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 0.0014 := ⟨_, rfl⟩
  rw [← hη]
  have hη0 : 0 < η := by rw [hη]; norm_num
  have hsη : η - η ^ 3 / 6 ≤ sin η := sin_ge_sub_cube hη0.le
  have hcη : cos η ≤ 1 := cos_le_one η
  have hcη0 : 0 < cos η := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  have hsη1 : sin η ≤ η := sin_le hη0.le
  have h22 : sqrt 2 / 2 ≤ 0.7071068 := by
    rw [div_le_iff₀ (by norm_num)]
    rw [sqrt_le_left (by norm_num)]; norm_num
  have h20 : 0 < sqrt 2 / 2 := by positivity
  have hcη' : 1 - η ^ 2 / 2 ≤ cos η := one_sub_sq_div_two_le_cos
  have hF : F₂ θ (θ / 2 - (π / 4 - η)) < 0 := by
    unfold F₂ bb
    simp only [cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four]
    rw [hc, hsθ, ← hp, ← hq]
    have hA : 13 * q - 11 * p ≤ 4.2637 := by linarith
    have hA' : 4.26 ≤ 13 * q - 11 * p := by linarith
    have hB : 16.9652 ≤ 13 * q + 11 * p := by linarith
    have hB' : 13 * q + 11 * p ≤ 17 := by linarith
    have hsη' : 0.0013999 ≤ sin η := by
      norm_num [hη] at hsη ⊢; linarith
    have hcη'' : 0.99 ≤ cos η := by norm_num [hη] at hcη' ⊢; linarith
    set X := (13 * q - 11 * p) * cos η - (13 * q + 11 * p) * sin η with hX
    have e1 : (13 * q - 11 * p) * cos η ≤ 13 * q - 11 * p :=
      mul_le_of_le_one_right (by linarith) hcη
    have e2 : 16.9652 * 0.0013999 ≤ (13 * q + 11 * p) * sin η :=
      mul_le_mul hB hsη' (by norm_num) (by linarith)
    have e3 : 4.26 * 0.99 ≤ (13 * q - 11 * p) * cos η :=
      mul_le_mul hA' hcη'' (by norm_num) (by linarith)
    have e4 : (13 * q + 11 * p) * sin η ≤ 17 * 0.0014 :=
      mul_le_mul hB' (by linarith [hsη1, hη]) (le_trans (by norm_num) hsη') (by norm_num)
    have key : X ≤ 4.2400 := by rw [hX]; linarith only [e1, e2, hA]
    have hX0 : 0 ≤ X := by rw [hX]; linarith only [e3, e4]
    have expand : (1 / 2 - -(1 / 3)) * (p * (sqrt 2 / 2 * cos η + sqrt 2 / 2 * sin η) +
          q * (sqrt 2 / 2 * cos η - sqrt 2 / 2 * sin η)) -
        2 * (2 * q * p) * (q * (sqrt 2 / 2 * cos η + sqrt 2 / 2 * sin η) -
          p * (sqrt 2 / 2 * cos η - sqrt 2 / 2 * sin η)) - 1 / 2 =
        sqrt 2 / 2 * (X / 6) - 1 / 2 := by
      rw [hX]
      linear_combination (sqrt 2 / 2) * (-(4 * p * (cos η + sin η))) * hq2 +
        (sqrt 2 / 2) * (4 * q * (cos η - sin η)) * hp2
    rw [expand]
    have : sqrt 2 / 2 * (X / 6) ≤ 0.7071068 * (4.2400 / 6) :=
      mul_le_mul h22 (by linarith) (by positivity) (by norm_num)
    norm_num at this ⊢
    linarith
  -- conclude with the monotonicity of `F₂`
  have ht0 : 0 ≤ θ / 2 - (π / 4 - η) := by linarith
  have ht1 : θ / 2 - (π / 4 - η) ≤ π / 2 := by linarith [pi_gt_three]
  have : tTwo θ < θ / 2 - (π / 4 - η) := by
    by_contra hle
    push Not at hle
    have := (F₂_strictAntiOn hs hb).antitoneOn ⟨ht0, ht1⟩
      ⟨(tTwo_pos h1 h2).le, (tTwo_lt_pi_div_two h1 h2).le⟩ hle
    rw [F₂_tTwo h1 h2] at this
    linarith
  unfold hTwo
  linarith

lemma tan_lower : 0.31944 < tan 0.3098 := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 0.3098 := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 < y := by rw [hy]; norm_num
  have hs := sin_ge_sub_cube hy0.le
  have hc := cos_bound (x := y) (by rw [abs_of_pos hy0, hy]; norm_num)
  have hc' := (abs_le.1 hc).2
  rw [abs_of_pos hy0] at hc'
  have hcpos : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by
    rw [hy]; linarith [pi_gt_three]⟩
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hcpos]
  have : cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 * (5 / 96) := by linarith
  have h1 : 0.31944 * cos y ≤ 0.31944 * (1 - y ^ 2 / 2 + y ^ 4 * (5 / 96)) := by
    linarith
  have h2 : 0.31944 * (1 - y ^ 2 / 2 + y ^ 4 * (5 / 96)) < y - y ^ 3 / 6 := by
    rw [hy]; norm_num
  linarith

lemma Tm_arccos_third_lt : Tm (arccos (-(1 / 3))) < π / 4 - 0.0014 := by
  set θ := arccos (-(1 / 3)) with hθ
  obtain ⟨h1, h2⟩ := arccos_third_bounds
  rw [← hθ] at h1 h2
  have hs := sin_pos' h1 h2
  have hc : cos θ = -(1 / 3) := cos_arccos_third
  have hs2 : sin θ ^ 2 = 8 / 9 := sin_arccos_third_sq
  have hK : kappa3Sq θ = -(5 / 32) := by
    unfold kappa3Sq; rw [hc, hs2]; norm_num
  have hd : dd θ = -(1 / 6) := by unfold dd; rw [hc]; norm_num
  rw [Tm_eq (by rw [hK]; norm_num), hK, hd, neg_neg]
  set k := sqrt (5 / 32) with hk
  have hk0 : 0 < k := by positivity
  have hk2 : k ^ 2 = 5 / 32 := sq_sqrt (by norm_num)
  have hkb : 0.39528 ≤ k := by nlinarith
  have hkb' : k ≤ 0.4 := by nlinarith
  set x := sin θ / (1 - -(1 / 6)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : (k * x) ^ 2 = 5 / 49 := by
    rw [hx, mul_pow, div_pow, hk2, hs2]; norm_num
  have hkx : k * x < 0.31944 := by nlinarith [mul_nonneg hk0.le hx0]
  have hpi := pi_gt_d6
  have hy : 0.3098 < k * (π / 4 - 0.0014) := by nlinarith
  have hy' : k * (π / 4 - 0.0014) < π / 2 := by nlinarith [pi_pos]
  have htan : k * x < tan (k * (π / 4 - 0.0014)) := by
    have := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) hy' hy
    linarith [tan_lower]
  have := arctan_lt_arctan_iff.2 htan
  rw [arctan_tan (by linarith [pi_pos]) hy'] at this
  rw [div_lt_iff₀ hk0]
  linarith

lemma Γ₂_arccos_third_neg : Γ₂ (arccos (-(1 / 3))) < 0 := by
  obtain ⟨h1, h2⟩ := arccos_third_bounds
  have hc : -(1 / 2) < cos (arccos (-(1 / 3))) := by rw [cos_arccos_third]; norm_num
  by_contra hle
  push Not at hle
  have := le_Tm_of_nonneg h1 h2 hc (h := hTwo (arccos (-(1 / 3)))) (hTwo_pos h1 h2).le
    (by linarith [hTwo_lt_half h1 h2]) hle
  linarith [Tm_arccos_third_lt, hTwo_arccos_third_gt]

end LeftEnd


/-! ## Assembly: Theorem 13.6.1(b) -/

section Assembly

lemma mem_range_bounds {θ : ℝ} (h : θ ∈ threePhaseRange) :
    π / 2 < θ ∧ θ < π ∧ -(4 / 5) ≤ cos θ ∧ cos θ ≤ -(1 / 3) := by
  obtain ⟨h1, h2⟩ := arccos_third_bounds
  have h3 : arccos (-(4 / 5)) < π := arccos_lt_pi.2 (by norm_num)
  refine ⟨h1.trans_le h.1, h.2.trans_lt h3, ?_, ?_⟩
  · have := cos_le_cos_of_nonneg_of_le_pi (by linarith [h.1]) (arccos_le_pi _) h.2
    rwa [cos_arccos (by norm_num) (by norm_num)] at this
  · have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [h.2]) h.1
    rwa [cos_arccos_third] at this

lemma two_pi_div_three_eq : 2 * π / 3 = arccos (-(1 / 2)) := by
  rw [← cos_two_pi_div_three', arccos_cos (by positivity) (by linarith [pi_pos])]

lemma arccos_third_lt : arccos (-(1 / 3)) < 2 * π / 3 := by
  rw [two_pi_div_three_eq]
  exact strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

lemma two_pi_div_three_lt : 2 * π / 3 < arccos (-(4 / 5)) := by
  rw [two_pi_div_three_eq]
  exact strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

lemma cos_gt_of_lt_two_pi_div_three {θ : ℝ} (h0 : 0 ≤ θ) (h : θ < 2 * π / 3) :
    -(1 / 2) < cos θ := by
  have := cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) h
  rwa [cos_two_pi_div_three'] at this

lemma Γ₂_zero_lt {θ : ℝ} (h : θ ∈ threePhaseRange) (hz : Γ₂ θ = 0) : θ < 2 * π / 3 := by
  obtain ⟨_, h2, h3, _⟩ := mem_range_bounds h
  by_contra hle
  push Not at hle
  linarith [Γ₂_pos_right hle h3 h2]

lemma Γ₂_exists_zero : ∃ θ ∈ Ioo (arccos (-(1 / 3))) (2 * π / 3), Γ₂ θ = 0 := by
  obtain ⟨h1, _⟩ := arccos_third_bounds
  have hpos : 0 < Γ₂ (2 * π / 3) :=
    Γ₂_pos_right le_rfl (by rw [cos_two_pi_div_three']; norm_num) two_pi_div_three_mem.2
  have hneg := Γ₂_arccos_third_neg
  have hcont : ContinuousOn Γ₂ (Icc (arccos (-(1 / 3))) (2 * π / 3)) :=
    continuousOn_Γ₂.mono fun x hx => ⟨h1.trans_le hx.1, hx.2.trans_lt two_pi_div_three_mem.2⟩
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc arccos_third_lt.le hcont ⟨hneg.le, hpos.le⟩
  refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, hθ0⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

lemma theta2Spec_iff {x : ℝ} : Theta2Spec x ↔ x ∈ threePhaseRange ∧ Γ₂ x = 0 := by
  constructor
  · rintro ⟨hx, hc⟩
    obtain ⟨h1, h2, -⟩ := mem_range_bounds hx
    exact ⟨hx, (theta2_cond_iff h1 h2).1 hc⟩
  · rintro ⟨hx, hc⟩
    obtain ⟨h1, h2, -⟩ := mem_range_bounds hx
    exact ⟨hx, (theta2_cond_iff h1 h2).2 hc⟩

/-- On `I₃` a nonnegative value of `Γ₂` forces positive values to its right. -/
lemma Γ₂_pos_of_nonneg_range {θ θ' : ℝ} (h : θ ∈ threePhaseRange) (h' : θ' ∈ threePhaseRange)
    (hθθ' : θ < θ') (hΓ : 0 ≤ Γ₂ θ) : 0 < Γ₂ θ' := by
  obtain ⟨h1, h2, _, h4⟩ := mem_range_bounds h
  obtain ⟨h1', h2', h3', _⟩ := mem_range_bounds h'
  by_cases hr : 2 * π / 3 ≤ θ'
  · exact Γ₂_pos_right hr h3' h2'
  · push Not at hr
    exact Γ₂_pos_of_nonneg h1 hθθ' h2' (cos_gt_of_lt_two_pi_div_three (by linarith) hr)
      (by linarith) hΓ

lemma Γ₂_zero_unique {θ θ' : ℝ} (h : θ ∈ threePhaseRange) (h' : θ' ∈ threePhaseRange)
    (hz : Γ₂ θ = 0) (hz' : Γ₂ θ' = 0) : θ = θ' := by
  rcases lt_trichotomy θ θ' with hlt | heq | hgt
  · linarith [Γ₂_pos_of_nonneg_range h h' hlt hz.ge]
  · exact heq
  · linarith [Γ₂_pos_of_nonneg_range h' h hgt hz'.ge]

end Assembly

end ThreePhaseMatch

open ThreePhaseMatch

/-- `ObtuseParameters.secondUnique`: the angle `θ₂` of Theorem 13.6.1(b) is unique. -/
theorem theta2_existsUnique : ∃! x, Theta2Spec x := by
  obtain ⟨θ, hθ, hθ0⟩ := Γ₂_exists_zero
  have hmem : θ ∈ threePhaseRange :=
    ⟨hθ.1.le, (hθ.2.trans two_pi_div_three_lt).le⟩
  refine ⟨θ, theta2Spec_iff.2 ⟨hmem, hθ0⟩, fun y hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := theta2Spec_iff.1 hy
  exact Γ₂_zero_unique hy1 hmem hy2 hθ0

lemma theta2Spec_θ₂' : Theta2Spec θ₂ :=
  Classical.epsilon_spec theta2_existsUnique.exists

lemma θ₂_mem : θ₂ ∈ threePhaseRange := theta2Spec_θ₂'.1

lemma Γ₂_θ₂ : Γ₂ θ₂ = 0 := (theta2Spec_iff.1 theta2Spec_θ₂').2

/-- `arccos (-1/3) < θ₂ < 120°`. -/
lemma θ₂_bounds : arccos (-(1 / 3)) < θ₂ ∧ θ₂ < 2 * π / 3 := by
  refine ⟨lt_of_le_of_ne θ₂_mem.1 ?_, Γ₂_zero_lt θ₂_mem Γ₂_θ₂⟩
  intro h
  have := Γ₂_arccos_third_neg
  rw [h, Γ₂_θ₂] at this
  exact lt_irrefl _ this

/-- **Theorem 13.6.1(b)**: `m₂ = 1 - G₁` vanishes at `θ₂`. -/
theorem m₂_θ₂ : m₂ θ₂ = 0 := by
  obtain ⟨h1, h2, -⟩ := mem_range_bounds θ₂_mem
  exact (m₂_eq_zero_iff h1 h2).2 Γ₂_θ₂

/-- **Theorem 13.6.1(b)**: `m₂ < 0` on `I₃` to the left of `θ₂`. -/
theorem m₂_neg_of_lt {θ : ℝ} (hθ : θ ∈ threePhaseRange) (hlt : θ < θ₂) : m₂ θ < 0 := by
  obtain ⟨h1, h2, -⟩ := mem_range_bounds hθ
  apply m₂_neg_of_Γ₂_neg h1 h2
  by_contra hle
  push Not at hle
  linarith [Γ₂_pos_of_nonneg_range hθ θ₂_mem hlt hle, Γ₂_θ₂]

/-- **Theorem 13.6.1(b)**: `m₂ > 0` on `I₃` to the right of `θ₂`. -/
theorem m₂_pos_of_gt {θ : ℝ} (hθ : θ ∈ threePhaseRange) (hgt : θ₂ < θ) : 0 < m₂ θ := by
  obtain ⟨h1, h2, -⟩ := mem_range_bounds hθ
  exact m₂_pos_of_Γ₂_pos h1 h2 (Γ₂_pos_of_nonneg_range θ₂_mem hθ hgt Γ₂_θ₂.ge)

/-- **Theorem 13.6.1(b)**: on `I₃`, `m₂` has exactly one zero, namely `θ₂`. -/
theorem m₂_eq_zero_iff_eq {θ : ℝ} (hθ : θ ∈ threePhaseRange) : m₂ θ = 0 ↔ θ = θ₂ := by
  constructor
  · intro h
    rcases lt_trichotomy θ θ₂ with hlt | heq | hgt
    · linarith [m₂_neg_of_lt hθ hlt]
    · exact heq
    · linarith [m₂_pos_of_gt hθ hgt]
  · rintro rfl; exact m₂_θ₂

end AngledSofa
