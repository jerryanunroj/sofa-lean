import SofaProof.FiveSofa.Connected
import SofaProof.PhiStar

/-!
# The height of the five-phase core (Proposition A.5.1)

For `0 < θ < π / 2`, constants with `FivePhaseSpec θ φ ψ lam` and the mild bound
`2 φ + π ≤ 3 θ` on the first cut, the inner corner stays below the ceiling on the core
`[φ, θ - φ]` (`fiveHeight`).  This is the hypothesis `FiveHeight` of
`fivePhaseSofa_isMovingSofa`.

The argument differs from the paper's proof of Proposition A.5.1, which compares with the
one-phase sofa and uses the bounds of Theorem 10.5.1 through Lemma A.4.4.  Here we use only the
sign conditions of `FivePhaseSpec`, the reduced matching equation (I) of Proposition 10.2.4 and
the monotonicity of the arm (Lemma 10.6.1).  With `b = θ / 2`, `F = (f - τ) / s`, `U = F - 1`:

* `q₂` increases on `[0, b]` (`q₂' = G sin (θ - t) - F sin t ≥ 0`) and is symmetric about `b`
  (`Q2_le_mid`);
* `q₂ = E_{D,2} + s G sin t` and `E_{D,2}' = (1 - ρ_β) sin t` with `ρ_β ≥ 1/2` on `[0, ψ]` and
  `ρ_β = F` on `[ψ, b]`; on `[ψ, b]` also `s F' = 1 + c F`.  Integrating,
  `q₂(b) ≤ (1 - cos ψ)/2 + s (F(ψ) - 1) sin ψ + (1 + c) cos ψ + s sin b - (1 + c) cos b
  + ∫_ψ^b U v`, with `v(t) = sin (θ + t) - sin t ≥ 0` (`Q2_mid_le`);
* equation (I) reads `∫_ψ^{θ-φ} U(y) sin (θ - φ - y) dy = 0` (`moment_y`), with `U` increasing.
  The ratio `v(y) / sin (θ - φ - y)` decreases exactly when `cos (3θ/2 - φ) ≤ 0`, and then a
  one-crossing argument gives `∫_ψ^b U v ≤ 0` (`integral_Uv_nonpos`);
* finally `F(ψ) < 1` and `s sin b + (1 + c)(1 - cos b) ≤ 1` for `θ ≤ π / 2`, because
  `1 - s sin b - (1 + c)(1 - cos b) = c (2 cos b - 1)`.

The bound `2 φ + π ≤ 3 θ` follows from the bound `s φ < (1 - c) / 16` of Theorem 10.5.1 when
`θ ≥ π / 3 + 1 / 24` (`two_mul_add_pi_le_of_bound`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set MeasureTheory intervalIntegral

/-- A variant of `le_of_deriv_off` in which the sign of the derivative is only needed off the
exceptional set. -/
theorem le_of_deriv_off' {h h' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) (hc : Continuous h)
    (hd : ∀ x ∉ S, HasDerivAt h (h' x) x) {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable h' volume a b) (hpos : ∀ x ∈ Icc a b, x ∉ S → 0 ≤ h' x) :
    h a ≤ h b := by
  have := integral_eq_sub_of_deriv_off hS hc hd hi
  have hN : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ S := by
    rw [ae_iff]; simpa using hS.measure_zero volume
  have h0 : 0 ≤ ∫ x in a..b, h' x := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hN] with x hx hxI using hpos x hxI hx
  linarith

/-- The cross term of the one-crossing argument. -/
theorem cross_identity (A B y z : ℝ) :
    cos (A + y) * sin (B - z) - cos (A + z) * sin (B - y) = -(cos (A + B) * sin (z - y)) := by
  simp only [cos_add, sin_sub]; ring

/-- `c sin t + s cos t - sin t = 2 sin (θ / 2) cos (θ / 2 + t)`. -/
theorem vfun_eq (θ t : ℝ) :
    cos θ * sin t + sin θ * cos t - sin t = 2 * sin (θ / 2) * cos (θ / 2 + t) := by
  have := sin_sub_sin (θ + t) t
  rw [show (θ + t - t) / 2 = θ / 2 by ring, show (θ + t + t) / 2 = θ / 2 + t by ring,
    sin_add] at this
  linarith

/-- The elementary bound at the midpoint: `c + s sin b ≤ (1 + c) cos b` for `b = θ / 2`,
`0 < θ < π / 2`, since the difference is `c (2 cos b - 1)`. -/
theorem mid_trig {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    cos θ + sin θ * sin (θ / 2) ≤ (1 + cos θ) * cos (θ / 2) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hh : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have e1' : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    have := cos_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have e2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    have := sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have hp := sin_sq_add_cos_sq (θ / 2)
  have h2 : 0 < 2 * cos (θ / 2) - 1 := by nlinarith
  rw [e2]
  nlinarith [mul_pos hc h2]

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

-- The `Setup` argument is kept on every lemma so that dot notation `S.foo` works.
set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-! ### The inner corner is highest at the midpoint -/

theorem Q2_eq_ED2 (t : ℝ) : Q2 θ 𝔣 t = ED2 θ 𝔣 t + sin θ * Ga θ 𝔣 t * sin t := by
  have hs := S.hs.ne'
  simp only [Q2, ED2, Cb2, Ga]
  field_simp
  ring

/-- `q₂` increases on `[0, θ / 2]`. -/
theorem Q2_monotoneOn : MonotoneOn (Q2 θ 𝔣) (Icc 0 (θ / 2)) := by
  refine monotoneOn_Icc_of_deriv (continuous_Q2 S.hf).continuousOn
    (fun x _ => hasDerivAt_Q2 S.hs.ne' S.hf x) fun x hx => ?_
  have hx0 : x ∈ Icc 0 θ := ⟨hx.1.le, by linarith [hx.2, S.h0]⟩
  have hx1 : θ - x ∈ Icc 0 θ := ⟨by linarith [hx.2, S.h0], by linarith [hx.1]⟩
  have hF := S.Fa_pos hx0
  have hFG : Fa θ 𝔣 x ≤ Ga θ 𝔣 x := by
    rw [Ga_eq]; exact S.Fa_le hx0 hx1 (by linarith [hx.2])
  have hsin : sin x ≤ sin (θ - x) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, pi_pos]) (by linarith [S.h1, hx.1])
      (by linarith [hx.2])
  have hs0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, S.h1, pi_pos])
  nlinarith [mul_le_mul_of_nonneg_right hFG (hs0.trans hsin)]

/-- The height on the core is at most the height at the midpoint. -/
theorem Q2_le_mid {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) : Q2 θ 𝔣 t ≤ Q2 θ 𝔣 (θ / 2) := by
  have hb : θ / 2 ∈ Icc 0 (θ / 2) := ⟨by linarith [S.h0], le_rfl⟩
  rcases le_total t (θ / 2) with h | h
  · exact S.Q2_monotoneOn ⟨by linarith [ht.1, S.φpos], h⟩ hb h
  · rw [← Q2_sub S.hs.ne' S.hf t]
    exact S.Q2_monotoneOn ⟨by linarith [ht.2, S.φpos], by linarith⟩ hb (by linarith)

/-! ### The height at the midpoint -/

theorem hasDerivAt_ED2 {u : ℝ} (hu : u ∉ (fun b => θ - b) '' breaks θ φ ψ) :
    HasDerivAt (ED2 θ 𝔣) ((1 - rhoA θ φ ψ lam (θ - u)) * sin u) u := by
  have hb : θ - u ∉ breaks θ φ ψ := fun h => hu ⟨θ - u, h, sub_sub_cancel θ u⟩
  have e : ED2 θ 𝔣 = fun u => EB2 θ 𝔣 (θ - u) := funext (ED2_eq S.hf)
  rw [e]
  refine ((S.hasDerivAt_EB2 hb).comp_const_sub θ u).congr_deriv ?_
  rw [sub_sub_cancel]; ring

theorem intervalIntegrable_rhoA_sub (a b : ℝ) :
    IntervalIntegrable (fun u => rhoA θ φ ψ lam (θ - u)) volume a b := by
  have := (S.intervalIntegrable_rhoA (θ - a) (θ - b)).comp_sub_left θ
  rwa [sub_sub_cancel, sub_sub_cancel] at this

/-- On `[0, ψ]`, `ρ_β ≥ 1/2`, so `E_{D,2}(ψ) ≤ (1 - cos ψ) / 2`. -/
theorem ED2_psi_le : ED2 θ 𝔣 ψ ≤ (1 - cos ψ) / 2 := by
  have hψ : (0 : ℝ) ≤ ψ := by linarith [S.φpos, S.φψ]
  have hS := (breaks_countable θ φ ψ).image (fun b => θ - b)
  have key := le_of_deriv_off' (h := fun t => (1 - cos t) / 2 - ED2 θ 𝔣 t)
    (h' := fun t => sin t / 2 - (1 - rhoA θ φ ψ lam (θ - t)) * sin t) hS
    (by have := continuous_ED2 (θ := θ) S.hf; fun_prop)
    (fun x hx => (((hasDerivAt_cos x).const_sub 1).div_const 2).sub (S.hasDerivAt_ED2 hx)
      |>.congr_deriv (by ring)) hψ
    (((continuous_sin.div_const 2).intervalIntegrable _ _).sub
      ((intervalIntegrable_const.sub (S.intervalIntegrable_rhoA_sub 0 ψ)).mul_continuousOn
        continuous_sin.continuousOn))
    (fun x hx hxS => by
      have hx' : θ - x ∉ breaks θ φ ψ := fun h => hxS ⟨θ - x, h, sub_sub_cancel θ x⟩
      have hne : x ≠ ψ := by
        rintro rfl; exact hx' (by simp [breaks])
      have hlt : x < ψ := lt_of_le_of_ne hx.2 hne
      have hρ : 1 / 2 ≤ rhoA θ φ ψ lam (θ - x) := by
        rcases le_or_gt (θ - x) (θ - φ) with h | h
        · rw [S.rhoA_of_IV (by linarith) h]
          have := S.Ga_pos (t := θ - x) ⟨by linarith [S.ψθ], by linarith [hx.1]⟩
          linarith
        · rw [S.rhoA_of_V h]
      have hs0 : 0 ≤ sin x :=
        sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, S.ψθ, S.h1, pi_pos])
      show 0 ≤ sin x / 2 - (1 - rhoA θ φ ψ lam (θ - x)) * sin x
      nlinarith)
  simp only [cos_zero, sub_self, zero_div, S.ED2_zero] at key
  linarith

/-- `Ψ = E_{D,2} + s F sin t - s sin t + (1 + c) cos t` has derivative `U v` on `(ψ, θ / 2)`. -/
theorem hasDerivAt_Psi {t : ℝ} (ht : t ∈ Ioo ψ (θ / 2)) :
    HasDerivAt (fun t => ED2 θ 𝔣 t + sin θ * Fa θ 𝔣 t * sin t - sin θ * sin t +
        (1 + cos θ) * cos t)
      ((Fa θ 𝔣 t - 1) * (cos θ * sin t + sin θ * cos t - sin t)) t := by
  have hs := S.hs
  have hφ := S.φpos
  have hφψ := S.φψ
  have hψθ := S.ψθ
  have hm : θ - t ∉ breaks θ φ ψ := by
    simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith [ht.1, ht.2]
  have hu : t ∉ (fun b => θ - b) '' breaks θ φ ψ := by
    rintro ⟨b, hb, e⟩
    exact hm (by rw [← e, sub_sub_cancel]; exact hb)
  have hb : t ∉ breaks θ φ ψ := by
    simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith [ht.1, ht.2]
  have hρ1 : rhoA θ φ ψ lam (θ - t) = Fa θ 𝔣 t := by
    rw [S.rhoA_of_mid (by linarith [ht.2]) (by linarith [ht.1]), Ga_eq, sub_sub_cancel]
  have hρ2 : rhoA θ φ ψ lam t = Ga θ 𝔣 t :=
    S.rhoA_of_mid (by linarith [ht.1]) (by linarith [ht.2])
  have hf := S.hasDerivAt_arm hb
  rw [hρ2] at hf
  have hF : HasDerivAt (Fa θ 𝔣) (((𝔣 (θ - t) + cos θ * 𝔣 t) / sin θ - Ga θ 𝔣 t) / sin θ) t :=
    (hf.sub_const (tan (θ / 2))).div_const (sin θ)
  have hED := S.hasDerivAt_ED2 hu
  rw [hρ1] at hED
  have h := (((hED.add ((hF.const_mul (sin θ)).mul (hasDerivAt_sin t))).sub
    ((hasDerivAt_sin t).const_mul (sin θ))).add ((hasDerivAt_cos t).const_mul (1 + cos θ)))
  refine h.congr_deriv ?_
  have hτ := tau_one_add (θ := θ) hs.ne'
  simp only [Fa, Ga]
  field_simp
  linear_combination (sin t) * hτ

/-- The integral of `Ψ'` over `[ψ, θ / 2]`. -/
theorem Psi_eq :
    (ED2 θ 𝔣 (θ / 2) + sin θ * Fa θ 𝔣 (θ / 2) * sin (θ / 2) - sin θ * sin (θ / 2) +
        (1 + cos θ) * cos (θ / 2)) -
      (ED2 θ 𝔣 ψ + sin θ * Fa θ 𝔣 ψ * sin ψ - sin θ * sin ψ + (1 + cos θ) * cos ψ) =
    ∫ t in ψ..θ / 2, (Fa θ 𝔣 t - 1) * (cos θ * sin t + sin θ * cos t - sin t) := by
  have hc : Continuous (fun t => ED2 θ 𝔣 t + sin θ * Fa θ 𝔣 t * sin t - sin θ * sin t +
      (1 + cos θ) * cos t) := by
    have := continuous_ED2 (θ := θ) S.hf
    have := continuous_Fa (θ := θ) S.hf
    fun_prop
  have hF := continuous_Fa (θ := θ) S.hf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le S.ψθ.le hc.continuousOn
    (fun t ht => S.hasDerivAt_Psi ht) (Continuous.intervalIntegrable (by fun_prop) _ _)]

/-! ### Equation (I) in the variable `y = θ - r` and the one-crossing argument -/

/-- Equation (I) of Proposition 10.2.4, `∫_ψ^{θ-φ} (F(y) - 1) sin (θ - φ - y) dy = 0`. -/
theorem moment_y : ∫ y in ψ..θ - φ, (Fa θ 𝔣 y - 1) * sin (θ - φ - y) = 0 := by
  have e := intervalIntegral.integral_comp_sub_left
    (fun r => (1 - Ga θ 𝔣 r) * sin (r - φ)) θ (a := ψ) (b := θ - φ)
  rw [sub_sub_cancel, S.momentI_eq] at e
  have e2 : ∫ y in ψ..θ - φ, (Fa θ 𝔣 y - 1) * sin (θ - φ - y) =
      ∫ y in ψ..θ - φ, -((1 - Ga θ 𝔣 (θ - y)) * sin (θ - y - φ)) :=
    intervalIntegral.integral_congr fun y _ => by
      simp only [Ga_eq, sub_sub_cancel]; ring_nf
  rw [e2, intervalIntegral.integral_neg, e, neg_zero]

/-- The one-crossing argument: `∫_ψ^{θ/2} U v ≤ 0` when `cos (3θ/2 - φ) ≤ 0`. -/
theorem integral_Uv_nonpos (hφ : cos (θ / 2 + (θ - φ)) ≤ 0) :
    ∫ t in ψ..θ / 2, (Fa θ 𝔣 t - 1) * (cos θ * sin t + sin θ * cos t - sin t) ≤ 0 := by
  have hφ0 := S.φpos
  have hφψ := S.φψ
  have hψθ := S.ψθ
  have h1 := S.h1
  have hpi := pi_pos
  have hF := continuous_Fa (θ := θ) S.hf
  have hsb : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- `v ≥ 0` on `[0, θ / 2]`
  have hv : ∀ y ∈ Icc 0 (θ / 2), 0 ≤ cos θ * sin y + sin θ * cos y - sin y := by
    intro y hy
    rw [vfun_eq]
    exact mul_nonneg (by linarith) (cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  -- `w ≥ 0` on `[ψ, θ - φ]`
  have hw : ∀ y ∈ Icc ψ (θ - φ), 0 ≤ sin (θ - φ - y) := fun y hy =>
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith [hy.1])
  have hmem : ∀ y ∈ Icc ψ (θ - φ), y ∈ Icc 0 θ := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rcases le_or_gt (Fa θ 𝔣 (θ / 2)) 1 with hb | hb
  · -- `U ≤ 0` on `[ψ, θ / 2]`
    have : 0 ≤ ∫ t in ψ..θ / 2, -((Fa θ 𝔣 t - 1) * (cos θ * sin t + sin θ * cos t - sin t)) := by
      refine intervalIntegral.integral_nonneg hψθ.le fun y hy => ?_
      have hU : Fa θ 𝔣 y ≤ 1 :=
        (S.Fa_le ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨by linarith, by linarith⟩ hy.2).trans hb
      nlinarith [hv y ⟨by linarith [hy.1], hy.2⟩]
    rw [intervalIntegral.integral_neg] at this
    linarith
  · -- a crossing point `z` with `F(z) = 1`
    obtain ⟨z, hz, hFz⟩ : ∃ z ∈ Ioo ψ (θ / 2), Fa θ 𝔣 z = 1 :=
      intermediate_value_Ioo hψθ.le hF.continuousOn ⟨S.Fa_psi_lt_one, hb⟩
    have hwz : 0 < sin (θ - φ - z) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hz.2]) (by linarith [hz.1])
    have hvz := hv z ⟨by linarith [hz.1], hz.2.le⟩
    set K := -(2 * sin (θ / 2) * cos (θ / 2 + (θ - φ))) with hK
    have hK0 : 0 ≤ K := by
      rw [hK]; nlinarith
    -- the pointwise comparison
    have hpt : ∀ y ∈ Icc ψ (θ / 2),
        sin (θ - φ - z) * ((Fa θ 𝔣 y - 1) * (cos θ * sin y + sin θ * cos y - sin y)) ≤
          (cos θ * sin z + sin θ * cos z - sin z) * ((Fa θ 𝔣 y - 1) * sin (θ - φ - y)) := by
      intro y hy
      have hcross : (cos θ * sin y + sin θ * cos y - sin y) * sin (θ - φ - z) -
          (cos θ * sin z + sin θ * cos z - sin z) * sin (θ - φ - y) = K * sin (z - y) := by
        rw [vfun_eq, vfun_eq, hK]
        have := cross_identity (θ / 2) (θ - φ) y z
        linear_combination (2 * sin (θ / 2)) * this
      have hy0 : y ∈ Icc 0 θ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hz0 : z ∈ Icc 0 θ := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hprod : (Fa θ 𝔣 y - 1) * sin (z - y) ≤ 0 := by
        rcases le_total y z with h | h
        · have hU : Fa θ 𝔣 y ≤ 1 := hFz ▸ S.Fa_le hy0 hz0 h
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hz.2, hy.1]))
        · have hU : 1 ≤ Fa θ 𝔣 y := hFz ▸ S.Fa_le hz0 hy0 h
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hz.1, hy.2]))
      have e : sin (θ - φ - z) * ((Fa θ 𝔣 y - 1) * (cos θ * sin y + sin θ * cos y - sin y)) -
          (cos θ * sin z + sin θ * cos z - sin z) * ((Fa θ 𝔣 y - 1) * sin (θ - φ - y)) =
          K * ((Fa θ 𝔣 y - 1) * sin (z - y)) := by
        linear_combination (Fa θ 𝔣 y - 1) * hcross
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hK0 hprod]
    have hint1 : IntervalIntegrable
        (fun y => (Fa θ 𝔣 y - 1) * (cos θ * sin y + sin θ * cos y - sin y)) volume ψ (θ / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint2 : ∀ a b, IntervalIntegrable
        (fun y => (Fa θ 𝔣 y - 1) * sin (θ - φ - y)) volume a b :=
      fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _
    have hmono := intervalIntegral.integral_mono_on hψθ.le (hint1.const_mul _)
      ((hint2 ψ (θ / 2)).const_mul _) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    -- the tail beyond `θ / 2` has nonnegative moment
    have htail : 0 ≤ ∫ y in θ / 2..θ - φ, (Fa θ 𝔣 y - 1) * sin (θ - φ - y) := by
      refine intervalIntegral.integral_nonneg (by linarith) fun y hy => ?_
      have hU : 1 ≤ Fa θ 𝔣 y :=
        hb.le.trans (S.Fa_le ⟨by linarith, by linarith⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
          hy.1)
      exact mul_nonneg (by linarith) (hw y ⟨by linarith [hy.1], hy.2⟩)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint2 ψ (θ / 2))
      (hint2 (θ / 2) (θ - φ))
    rw [S.moment_y] at hsplit
    have hhead : ∫ y in ψ..θ / 2, (Fa θ 𝔣 y - 1) * sin (θ - φ - y) ≤ 0 := by linarith
    have : sin (θ - φ - z) *
        ∫ t in ψ..θ / 2, (Fa θ 𝔣 t - 1) * (cos θ * sin t + sin θ * cos t - sin t) ≤ 0 :=
      hmono.trans (mul_nonpos_of_nonneg_of_nonpos hvz hhead)
    by_contra hcon
    push Not at hcon
    linarith [mul_pos hwz hcon]

/-- **Proposition A.5.1** (height of the five-phase path), under `cos (3θ/2 - φ) ≤ 0`: the
height at the midpoint is at most `1`. -/
theorem Q2_mid_le (hφ : cos (θ / 2 + (θ - φ)) ≤ 0) : Q2 θ 𝔣 (θ / 2) ≤ 1 := by
  have hs := S.hs
  have hc := S.hc
  have hψ0 : 0 ≤ ψ := by linarith [S.φpos, S.φψ]
  have hsψ : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [S.ψθ, S.h1, pi_pos])
  have hcosψ := cos_le_one ψ
  have hFψ := S.Fa_psi_lt_one
  have hQ := S.Q2_eq_ED2 (θ / 2)
  rw [Ga_eq, show θ - θ / 2 = θ / 2 by ring] at hQ
  have hP := S.Psi_eq
  have hI := S.integral_Uv_nonpos hφ
  have hED := S.ED2_psi_le
  have hT := mid_trig S.h0 S.h1
  have h1 : sin θ * Fa θ 𝔣 ψ * sin ψ ≤ sin θ * sin ψ := by
    have := mul_le_mul_of_nonneg_left hFψ.le hs.le
    nlinarith
  nlinarith

/-- **Proposition A.5.1**: under `cos (3θ/2 - φ) ≤ 0` the inner corner stays below the ceiling
on the core. -/
theorem fiveHeight_of_cos (hφ : cos (θ / 2 + (θ - φ)) ≤ 0) : FiveHeight θ φ ψ lam := by
  intro t ht
  rw [FivePhase.innerCorner_snd]
  exact (S.Q2_le_mid ht).trans (S.Q2_mid_le hφ)

end Setup

/-- **Proposition A.5.1** for `0 < θ < π / 2` and `2 φ + π ≤ 3 θ`. -/
theorem fiveHeight {θ φ ψ lam : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2)
    (hspec : FivePhaseSpec θ φ ψ lam) (hφ : 2 * φ + π ≤ 3 * θ) : FiveHeight θ φ ψ lam := by
  have S : Setup θ φ ψ lam := ⟨h0, h1, hspec⟩
  refine S.fiveHeight_of_cos (cos_nonpos_of_pi_div_two_le_of_le (by linarith) ?_)
  linarith [S.φpos, pi_pos]

/-- `s φ < (1 - c) / 16` (Theorem 10.5.1) gives `2 φ + π ≤ 3 θ` once `θ ≥ π / 3 + 1 / 24`. -/
theorem two_mul_add_pi_le_of_bound {θ φ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2)
    (hθ : π / 3 + 1 / 24 ≤ θ) (hb : sin θ * φ < (1 - cos θ) / 16) : 2 * φ + π ≤ 3 * θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hp := sin_sq_add_cos_sq θ
  have h1c : 1 - cos θ ≤ sin θ := by nlinarith [sin_le_one θ, cos_le_one θ]
  have : φ < 1 / 16 := by
    by_contra h
    push Not at h
    nlinarith
  linarith

/-- `π / 3 + 1 / 24 < φ*` (numerically `φ* ≈ 1.2027`): `ζ(π / 3 + 1 / 24) > 0`. -/
theorem lt_φStar : π / 3 + 1 / 24 < φStar := by
  have hpi := pi_gt_d4
  have hpi' := pi_lt_d2
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3l : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3u : √3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hce : 1 - (1 / 24 : ℝ) ^ 2 / 2 ≤ cos (1 / 24) := one_sub_sq_div_two_le_cos
  have hce' : cos (1 / 24 : ℝ) ≤ 1 := cos_le_one _
  have hse : (1 / 24 : ℝ) - (1 / 24) ^ 3 / 6 < sin (1 / 24) := sin_gt_sub_cube (by norm_num)
  have hse' : sin (1 / 24 : ℝ) < 1 / 24 := sin_lt (by norm_num)
  have hc0 : cos (π / 3 + 1 / 24) = cos (1 / 24) / 2 - √3 / 2 * sin (1 / 24) := by
    rw [cos_add, cos_pi_div_three, sin_pi_div_three]; ring
  have hs0 : sin (π / 3 + 1 / 24) = √3 / 2 * cos (1 / 24) + sin (1 / 24) / 2 := by
    rw [sin_add, cos_pi_div_three, sin_pi_div_three]; ring
  set x₀ : ℝ := π / 3 + 1 / 24 with hx₀
  have cl : 0.4634 ≤ cos x₀ := by rw [hc0]; nlinarith
  have cu : cos x₀ ≤ 0.464 := by rw [hc0]; nlinarith
  have su : sin x₀ ≤ 0.8869 := by rw [hs0]; nlinarith
  have sl : 0 < sin x₀ := by rw [hs0]; nlinarith
  have xl : 1.0888 ≤ x₀ := by rw [hx₀]; linarith
  have hw : 0.568 ≤ x₀ * (cos x₀ / sin x₀) := by
    rw [← mul_div_assoc, le_div_iff₀ sl]
    nlinarith [mul_le_mul xl cl (by norm_num) (by linarith)]
  have hR : 1 + 2 * cos x₀ - cos x₀ ^ 2 < exp (x₀ * (cos x₀ / sin x₀)) := by
    have := quadratic_le_exp_of_nonneg (x := x₀ * (cos x₀ / sin x₀)) (by linarith)
    nlinarith
  have hpos : 0 < 1 + 2 * cos x₀ - cos x₀ ^ 2 := by nlinarith
  have hz : 0 < x₀ * (cos x₀ / sin x₀) - log (1 + 2 * cos x₀ - cos x₀ ^ 2) := by
    have := (log_lt_iff_lt_exp hpos).mpr hR
    linarith
  have hx1 : x₀ < π / 2 := by rw [hx₀]; linarith
  by_contra h
  push Not at h
  rcases h.lt_or_eq with h | h
  · linarith [zeta_neg_of_gt x₀ h hx1]
  · have := phiStarSpec_φStar_unconditional.2.2
    rw [h] at this
    linarith

/-- **Proposition A.5.1** for `φ* < θ < π / 2`, from the bound `s φ < (1 - c) / 16` of
Theorem 10.5.1. -/
theorem fiveHeight_of_bound {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ < π / 2)
    (hspec : FivePhaseSpec θ φ ψ lam) (hb : sin θ * φ < (1 - cos θ) / 16) :
    FiveHeight θ φ ψ lam := by
  have h0 : 0 < θ := φStar_pos'.trans hθ
  exact fiveHeight h0 h1 hspec
    (two_mul_add_pi_le_of_bound h0 h1 (lt_φStar.trans hθ).le hb)

end FiveSofa

end AngledSofa
