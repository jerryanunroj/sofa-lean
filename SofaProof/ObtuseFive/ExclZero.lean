import SofaProof.ObtuseFive.RootsClosedRed
import SofaProof.ThreePhase.Theta2

/-!
# The regularized endpoint of the obtuse junction (Section 16.4.1)

Section 16.4.1, "The regularized endpoint": "At zero length the middle arms start at `(0, 1)`,
so their normalized speed is `2`. Phase I gives `Φ₀ = ϕ(θ, 2)` and therefore
`S(a, 0) = Φ₀ + sJ₃(2) - H∗ = H₃(θ, 2)`. ... Thus the residual increases and has the same unique
zero `θ₂` as in Theorem 13.6.1."

We prove `ZeroLengthExcl`. Let `f(φ) = τ` and `g(φ) = τ + s`, i.e. `(u, v) = (0, 1)`.

* Eliminating `λ` from the two phase-I equations gives `F₂(θ, φ) = 0`
  (`F₂_eq_zero_of_uv`), where `F₂(θ, t) = (1/2 - c) cos t - 2 s sin t - 1/2` is the trial switch
  at speed `2` of `ThreePhase/Theta2.lean`. Its unique zero on `[0, π/2]` is `t₂ = tTwo θ`.
  At `θ = π/2` this zero is `0`.
* At zero length the obtuse junction (J_O) at `ψ = θ - φ` equals `-s Γ` with
  `Γ = s C₀(h) - (3/2 + c) S₁(h)`, `h = θ/2 - φ` (`junctionO_zero_eq`). For `φ = t₂` this `Γ` is
  `Γ₂(θ)`, the sign carrier of `H₃(θ, 2)`.
* `Γ₂ < 0` on `(π/2, θ₂)`:
  - if `cos θ < -1/6`, a zero of `Γ₂` would force `Γ₂(θ₂) > 0` (`Γ₂_pos_of_nonneg`, the
    monotone comparison (15.14)), but `Γ₂(θ₂) = 0`;
  - if `cos θ ≥ -1/6`, the meeting time satisfies `T ≤ s/(3/2 + c) ≤ 3/4`, while
    `h₂ = θ/2 - t₂ > π/4 - a/10 > 3/4`, using `t₂ < 0.6 a` and `θ - π/2 ≥ a`, `a = -cos θ`.
* At `θ = π/2` we have `φ = 0`, `h = π/4`, and `Γ = cos (π/8) - 3 sin (π/8) < 0`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology intervalIntegral
open AngledSofa.FivePhase AngledSofa.ThreePhaseMatch

/-- Eliminating `λ` from `f(φ) = τ`, `g(φ) = τ + s` gives `F₂(θ, φ) = 0`. -/
theorem F₂_eq_zero_of_uv {θ φ lam : ℝ} (hs : sin θ ≠ 0) (hch : cos (θ / 2) ≠ 0)
    (hf : fI θ lam φ = tan (θ / 2)) (hg : gI θ lam φ = tan (θ / 2) + sin θ) :
    F₂ θ φ = 0 := by
  have hτs : tan (θ / 2) * sin θ = 1 - cos θ := by
    rw [tan_half_eq hs]; field_simp
  have hτ2 : tan (θ / 2) * (1 + cos θ) = sin θ := tan_half_mul hch
  have hA : sin θ * ((1 + cos φ) / (2 * sin θ)) = (1 + cos φ) / 2 := by
    field_simp
  unfold fI at hf
  unfold gI at hg
  rw [sin_sub] at hg
  unfold F₂ bb
  have hSC := sin_sq_add_cos_sq φ
  have e : cos θ * (1 + cos φ) / (2 * sin θ) = cos θ * ((1 + cos φ) / (2 * sin θ)) := by ring
  rw [e] at hg
  linear_combination (-(sin θ * cos φ - cos θ * sin φ)) * hf + sin φ * hg + cos φ * hA -
    cos φ * hτs + sin φ * hτ2 + (1 / 2) * hSC

/-- At zero length the obtuse junction is `-s Γ`, `Γ = s C₀(h) - (1 - d) S₁(h)`,
`h = θ/2 - φ`. -/
theorem junctionO_zero_eq {θ φ lam : ℝ} (hch : cos (θ / 2) ≠ 0)
    (hf : fI θ lam φ = tan (θ / 2)) (hg : gI θ lam φ = tan (θ / 2) + sin θ) :
    junctionO θ φ (θ - φ) lam ↔
      sin θ * (sin θ * C₀ θ (θ / 2 - φ) - (1 - dd θ) * S₁ θ (θ / 2 - φ)) = 0 := by
  have hτ2 : tan (θ / 2) * (1 + cos θ) = sin θ := tan_half_mul hch
  unfold junctionO
  rw [show θ - (θ - φ) = φ by ring, show θ - φ - θ / 2 = θ / 2 - φ by ring, fMid_self,
    gII_self, hf, hg]
  unfold dd
  constructor <;> intro h <;> linear_combination (-1 : ℝ) * h +
    (2 * S₁ θ (θ / 2 - φ)) * hτ2

/-- On `(π/2, π)` the zero of `F₂ θ` on `[0, θ/2]` is `tTwo θ`. -/
theorem eq_tTwo {θ φ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (h0 : 0 ≤ φ) (h1 : φ ≤ θ / 2)
    (hF : F₂ θ φ = 0) : φ = tTwo θ := by
  have hs := sin_pos' hθ1 hθ2
  have hb : 0 < bb θ := by unfold bb; linarith [cos_neg' hθ1 hθ2]
  exact (F₂_strictAntiOn hs hb).injOn ⟨h0, by linarith⟩
    ⟨(tTwo_pos hθ1 hθ2).le, (tTwo_lt_pi_div_two hθ1 hθ2).le⟩ (by rw [hF, F₂_tTwo hθ1 hθ2])

/-- The meeting time at speed `2` is at most `s / (1 - d)`. -/
theorem Tm_le {θ : ℝ} (hK : kappa3Sq θ < 0) (hX : 0 ≤ sin θ / (1 - dd θ)) :
    Tm θ ≤ sin θ / (1 - dd θ) := by
  have hpos : ∀ y : ℝ, 0 < 1 - kappa3Sq θ * y ^ 2 := fun y => by
    have : 0 ≤ -kappa3Sq θ * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
    linarith
  have hc : Continuous fun y : ℝ => 1 / (1 - kappa3Sq θ * y ^ 2) :=
    Continuous.div continuous_const (by fun_prop) fun y => (hpos y).ne'
  have := intervalIntegral.integral_mono_on hX (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (fun y _ => by
      rw [div_le_one (hpos y)]
      have : 0 ≤ -kappa3Sq θ * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
      linarith : ∀ y ∈ Icc (0 : ℝ) (sin θ / (1 - dd θ)), 1 / (1 - kappa3Sq θ * y ^ 2) ≤ 1)
  rw [Tm]
  simpa using this

/-- Near the right angle (`-1/6 ≤ cos θ`), `T < h₂`, so `Γ₂ < 0`. -/
theorem Γ₂_neg_near {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hc : -(1 / 6) ≤ cos θ) :
    Γ₂ θ < 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hcn := cos_neg' hθ1 hθ2
  have hb : 0 < bb θ := by unfold bb; linarith
  have hsc := sin_sq_add_cos_sq θ
  set a := -cos θ with ha
  have hs98 : 0.98 ≤ sin θ := by nlinarith
  -- `t₂ < 0.6 a`
  have hF : F₂ θ (0.6 * a) < 0 := by
    have hx : 0 < 0.6 * a := by linarith
    have hsin := sin_gt_sub_cube hx
    have hcos := cos_le_one (0.6 * a)
    unfold F₂ bb
    have h1 : (1 / 2 - cos θ) * cos (0.6 * a) ≤ 1 / 2 - cos θ := by
      have := mul_le_mul_of_nonneg_left hcos hb.le
      unfold bb at this; linarith
    have h2 : a < 2 * sin θ * (0.6 * a - (0.6 * a) ^ 3 / 6) := by
      have ha6 : a ≤ 1 / 6 := by linarith
      have ha0 : 0 < a := by linarith
      have hs1 := sin_le_one θ
      have ha2 : a ^ 2 ≤ 1 / 36 := by nlinarith
      have hq : 0 < 1.2 * sin θ - 0.072 * sin θ * a ^ 2 - 1 := by nlinarith
      have := mul_pos ha0 hq
      nlinarith
    have h3 : 2 * sin θ * (0.6 * a - (0.6 * a) ^ 3 / 6) < 2 * sin θ * sin (0.6 * a) := by
      have := mul_lt_mul_of_pos_left hsin (by linarith : (0 : ℝ) < 2 * sin θ)
      linarith
    linarith
  have ht : tTwo θ < 0.6 * a := by
    by_contra hle
    push Not at hle
    have := (F₂_strictAntiOn hs hb).antitoneOn ⟨by linarith, by linarith [pi_gt_three]⟩
      ⟨(tTwo_pos hθ1 hθ2).le, (tTwo_lt_pi_div_two hθ1 hθ2).le⟩ hle
    rw [F₂_tTwo hθ1 hθ2] at this
    linarith
  -- `θ - π/2 ≥ a`
  have hη : a ≤ θ - π / 2 := by
    have := sin_le (show 0 ≤ θ - π / 2 by linarith)
    rw [sin_sub_pi_div_two] at this
    linarith
  have hh : 3 / 4 < hTwo θ := by
    unfold hTwo
    linarith [pi_gt_d2]
  -- `T ≤ s / (1 - d) ≤ 3/4`
  have hd : 4 / 3 ≤ 1 - dd θ := by unfold dd; linarith
  have hX : sin θ / (1 - dd θ) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sin_le_one θ]
  have hT := Tm_le (kappa3Sq_neg_left hθ1 hθ2 (by linarith))
    (div_nonneg hs.le (by linarith))
  by_contra hΓ
  push Not at hΓ
  have := le_Tm_of_nonneg hθ1 hθ2 (by linarith) (h := hTwo θ) (hTwo_pos hθ1 hθ2).le
    (by linarith [hTwo_lt_half hθ1 hθ2]) hΓ
  linarith

/-- `Γ₂ < 0` on `(π/2, θ₂)`. -/
theorem Γ₂_neg_of_lt {θ : ℝ} (hθ1 : π / 2 < θ) (hθ : θ < θ₂) : Γ₂ θ < 0 := by
  have hθ2 : θ < π := hθ.trans θ₂_lt_pi'
  rcases lt_or_ge (cos θ) (-(1 / 6)) with hc | hc
  · by_contra hΓ
    push Not at hΓ
    have := Γ₂_pos_of_nonneg hθ1 hθ θ₂_lt_pi'
      (cos_gt_of_lt_two_pi_div_three (by linarith [pi_pos]) θ₂_lt_two_pi_div_three) hc hΓ
    rw [Γ₂_θ₂] at this
    exact lt_irrefl _ this
  · exact Γ₂_neg_near hθ1 hθ2 hc

/-- **"The regularized endpoint"** (Section 16.4.1): below `θ₂` the obtuse junction fails at
zero length when the middle arms start at `(U, V) = (0, 1)`. -/
theorem zeroLengthExcl : ZeroLengthExcl := by
  intro θ hθ φ lam h0 h1 hf hg hJ
  have hS : θ ∈ AngStrip := ⟨hθ.1, hθ.2.trans θ₂_lt_two_pi_div_three⟩
  have hs := sin_pos_strip hS
  have hch := cos_half_pos_strip hS
  have hF := F₂_eq_zero_of_uv hs.ne' hch.ne' hf hg
  have hJ' := (junctionO_zero_eq hch.ne' hf hg).mp hJ
  have hG : sin θ * C₀ θ (θ / 2 - φ) - (1 - dd θ) * S₁ θ (θ / 2 - φ) = 0 :=
    (mul_eq_zero.mp hJ').resolve_left hs.ne'
  rcases hθ.1.lt_or_eq with hθ1 | hθ1
  · have hθ2 : θ < π := hθ.2.trans θ₂_lt_pi'
    have := eq_tTwo hθ1 hθ2 h0 h1 hF
    subst this
    have := Γ₂_neg_of_lt hθ1 hθ.2
    unfold Γ₂ at this
    linarith
  · subst hθ1
    have hφ0 : φ = 0 := by
      unfold F₂ bb at hF
      rw [cos_pi_div_two, sin_pi_div_two] at hF
      rcases h0.lt_or_eq with hp | hp
      · have := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
        have := cos_le_one φ
        linarith
      · exact hp.symm
    subst hφ0
    have hk : kappa3Sq (π / 2) = -(1 / 4) := by
      unfold kappa3Sq; rw [cos_pi_div_two, sin_pi_div_two]; norm_num
    have hsq : sqrt (-kappa3Sq (π / 2)) = 1 / 2 := by
      rw [hk, neg_neg, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
      exact sqrt_sq (by norm_num)
    rw [C₀_strip hS, S₁_strip hS, hsq, sin_pi_div_two] at hG
    unfold dd at hG
    rw [cos_pi_div_two] at hG
    have e : 1 / 2 * (π / 2 / 2 - 0) = π / 8 := by ring
    rw [e] at hG
    have hx : 0 < π / 8 := by linarith [pi_pos]
    have hsin := sin_gt_sub_cube hx
    have hc := cos_le_one (π / 8)
    have hp1 := pi_gt_d2
    have hp2 := pi_lt_d2
    have h3 : (π / 8) ^ 3 < (0.4 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) hx.le (by norm_num)
    have : 1 / 3 < π / 8 - (π / 8) ^ 3 / 6 := by norm_num at h3 ⊢; linarith
    have : cos (π / 8) = 3 * sin (π / 8) := by
      field_simp at hG
      linarith
    linarith

end AngledSofa.ObtuseFive
