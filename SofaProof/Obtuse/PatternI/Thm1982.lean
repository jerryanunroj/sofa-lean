import SofaProof.Obtuse.PatternI.AngleComparison
import SofaProof.Teardrop.Main
import SofaProof.Monotonicity.Teardrop
import SofaProof.ThreePhase.ThetaC

/-!
# Theorem 19.8.2 (`µ*_I < T` above `θc`)

Theorem 19.8.2: if `µ*_I(θc) = G(θc)`, then `µ*_I(θ) ≤ L(θc, θ)² T(θc) < T(θ)` for every
`θ ∈ (θc, π)`. The printed proof combines Lemma 19.8.1 (proved in
`PatternI/AngleComparison.lean`), the crossing `G(θc) = T(θc)` (Theorem 13.6.5), Lemma 14.3.3
(`(sin θ · T(θ))′ > 0`) and the decrease of `sin θ · L(θc, θ)²`, which needs `θc > 2π/3`.

## Named input

* `Lem1433`: **Lemma 14.3.3** (growth of `sT`): `(sin θ · T(θ))′ > 0` on `(π/2, π)`.

## Main statements

* `sinT_strictMonoOn`: `sin θ · T(θ)` is strictly increasing on `(π/2, π)`, from `Lem1433`.
* `sinL_strictAntiOn`: for `2π/3 < c < π`, `sin θ · L(c, θ)²` is strictly decreasing on
  `[c, π)` (the derivative computation in the proof of Theorem 19.8.2).
* `muI_le_L_sq`: the first inequality of Theorem 19.8.2, `µ*_I(θ) ≤ L(θc, θ)² T(θc)`.
* `L_sq_mul_lt`: the second inequality, `L(θc, θ)² T(θc) < T(θ)`.
* `thm1982_of`: **Theorem 19.8.2** (`Thm1982`) from `Lem1433`, `2π/3 < θc < π` and the
  crossing `|G_θc| = |T_θc|`; `thm1982_of'` takes these from `ObtuseParameters`,
  `ObtuseLower` and `G3StrictAnti` (Theorem 13.6.1(e)).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-- **Lemma 14.3.3** (growth of `sT`): for every `π/2 < θ < π`, `(sin θ · T(θ))′ > 0`. -/
def Lem1433 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → 0 < deriv (fun x => sin x * Tarea x) θ

theorem hasDerivAt_sinT {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) :
    HasDerivAt (fun x => sin x * Tarea x) (cos θ * Tarea θ + sin θ *
      Monotonicity.tderivForm (cos θ) (sin θ) (Teardrop.sigmaHat θ) (π - θ)
        (cos (Teardrop.X θ)) (sin (Teardrop.X θ))) θ :=
  (hasDerivAt_sin θ).mul (Monotonicity.hasDerivAt_Tarea ⟨h0.le, h1⟩)

/-- `sin θ · T(θ)` is strictly increasing on `(π/2, π)` (Lemma 14.3.3). -/
theorem sinT_strictMonoOn (h : Lem1433) :
    StrictMonoOn (fun x => sin x * Tarea x) (Ioo (π / 2) π) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · exact fun x hx => (hasDerivAt_sinT hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact h x hx.1 hx.2

/-! ## The factor `sin θ · L(c, θ)²` -/

/-- The derivative of `sin θ · L(c, θ)²`, written as
`P R (2 cos θ P R + sin θ (p R + P q)) / (2 R⁴)` with `P = cos((2c − θ)/4)`,
`p = sin((2c − θ)/4)`, `R = cos(θ/4)`, `q = sin(θ/4)`. -/
def sinLDeriv (c θ : ℝ) : ℝ :=
  cos ((2 * c - θ) / 4) * cos (θ / 4) *
      (2 * cos θ * cos ((2 * c - θ) / 4) * cos (θ / 4) +
        sin θ * (sin ((2 * c - θ) / 4) * cos (θ / 4) + cos ((2 * c - θ) / 4) * sin (θ / 4))) /
    (2 * cos (θ / 4) ^ 4)

theorem hasDerivAt_sinL (c : ℝ) {θ : ℝ} (hR : cos (θ / 4) ≠ 0) :
    HasDerivAt (fun x => sin x * Lfac c x ^ 2) (sinLDeriv c θ) θ := by
  have hP : HasDerivAt (fun x => cos ((2 * c - x) / 4)) (sin ((2 * c - θ) / 4) / 4) θ := by
    have := ((((hasDerivAt_id' θ).const_sub (2 * c)).div_const 4)).cos
    convert this using 1
    ring
  have hRd : HasDerivAt (fun x => cos (x / 4)) (-(sin (θ / 4) / 4)) θ := by
    have := ((hasDerivAt_id' θ).div_const 4).cos
    convert this using 1
    ring
  have hL := hP.fun_div hRd hR
  have h := (hasDerivAt_sin θ).fun_mul (hL.fun_pow 2)
  unfold Lfac
  refine h.congr_deriv ?_
  unfold sinLDeriv
  generalize cos ((2 * c - θ) / 4) = P
  generalize sin ((2 * c - θ) / 4) = p
  generalize sin (θ / 4) = q
  generalize cos θ = C
  generalize sin θ = S
  generalize cos (θ / 4) = R at hR ⊢
  norm_num
  field_simp
  ring

theorem sinLDeriv_neg {c θ : ℝ} (hc0 : 2 * π / 3 < c) (hcθ : c < θ) (hθ : θ < π) :
    sinLDeriv c θ < 0 := by
  have hpi := pi_pos
  have hP : 0 < cos ((2 * c - θ) / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hR : 0 < cos (θ / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ
  -- `P q − p R = sin((θ − c)/2) ≥ 0`
  have hdiff : sin ((2 * c - θ) / 4) * cos (θ / 4) ≤ cos ((2 * c - θ) / 4) * sin (θ / 4) := by
    have : cos ((2 * c - θ) / 4) * sin (θ / 4) - sin ((2 * c - θ) / 4) * cos (θ / 4) =
        sin ((θ - c) / 2) := by
      rw [show (θ - c) / 2 = θ / 4 - (2 * c - θ) / 4 by ring, sin_sub]; ring
    have h2 : 0 ≤ sin ((θ - c) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  -- `R cos θ + q sin θ = cos(3θ/4) < 0`
  have h3 : cos θ * cos (θ / 4) + sin θ * sin (θ / 4) < 0 := by
    have : cos θ * cos (θ / 4) + sin θ * sin (θ / 4) = cos (3 * θ / 4) := by
      rw [show 3 * θ / 4 = θ - θ / 4 by ring, cos_sub]
    rw [this]
    exact cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  unfold sinLDeriv
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply mul_neg_of_pos_of_neg (by positivity)
  have := mul_le_mul_of_nonneg_left hdiff hs.le
  nlinarith [mul_pos hP hR]

theorem Lfac_self {c : ℝ} (hc : cos (c / 4) ≠ 0) : Lfac c c = 1 := by
  unfold Lfac
  rw [show (2 * c - c) / 4 = c / 4 by ring, div_self hc]

/-- For `2π/3 < c < π`, `sin θ · L(c, θ)²` is strictly decreasing on `[c, π)`. -/
theorem sinL_strictAntiOn {c : ℝ} (hc0 : 2 * π / 3 < c) (hc1 : c < π) :
    StrictAntiOn (fun x => sin x * Lfac c x ^ 2) (Ico c π) := by
  have hpi := pi_pos
  have hR : ∀ x ∈ Ico c π, cos (x / 4) ≠ 0 := fun x hx =>
    (cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ ?_
  · exact fun x hx => (hasDerivAt_sinL c (hR x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_sinL c (hR x ⟨hx.1.le, hx.2⟩)).deriv]
    exact sinLDeriv_neg hc0 hx.1 hx.2

/-! ## Theorem 19.8.2 -/

/-- The first inequality of **Theorem 19.8.2**: if `µ*_I(θc) = T(θc)`, then
`µ*_I(θ) ≤ L(θc, θ)² T(θc)` for `θc < θ < π`. -/
theorem muI_le_L_sq {c θ : ℝ} (hc0 : 0 < c) (hcθ : c < θ) (hθ : θ < π)
    (hmu : muI c = ENNReal.ofReal (Tarea c)) :
    muI θ ≤ ENNReal.ofReal (Lfac c θ ^ 2 * Tarea c) := by
  have hpos : 0 ≤ Lfac c θ ^ 2 := sq_nonneg _
  rw [ENNReal.ofReal_mul hpos, ← hmu]
  exact lem1981 hc0 hcθ hθ

/-- The second inequality of **Theorem 19.8.2**: `L(θc, θ)² T(θc) < T(θ)` for `θc < θ < π`,
from Lemma 14.3.3 and `θc > 2π/3`. -/
theorem L_sq_mul_lt (h1433 : Lem1433) {c θ : ℝ} (hc0 : 2 * π / 3 < c) (hcθ : c < θ)
    (hθ : θ < π) : Lfac c θ ^ 2 * Tarea c < Tarea θ := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ
  have hT : 0 < Tarea c := Monotonicity.Tarea_pos (by linarith) (hcθ.trans hθ)
  have hc1 : c < π := hcθ.trans hθ
  have h1 : sin θ * Lfac c θ ^ 2 < sin c * Lfac c c ^ 2 :=
    sinL_strictAntiOn hc0 hc1 ⟨le_rfl, hc1⟩ ⟨hcθ.le, hθ⟩ hcθ
  rw [Lfac_self (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne', one_pow, mul_one] at h1
  have h2 : sin c * Tarea c < sin θ * Tarea θ :=
    sinT_strictMonoOn h1433 ⟨by linarith, hc1⟩ ⟨by linarith, hθ⟩ hcθ
  have h3 : sin θ * (Lfac c θ ^ 2 * Tarea c) < sin θ * Tarea θ := by
    calc sin θ * (Lfac c θ ^ 2 * Tarea c) = (sin θ * Lfac c θ ^ 2) * Tarea c := by ring
      _ < sin c * Tarea c := mul_lt_mul_of_pos_right h1 hT
      _ < sin θ * Tarea θ := h2
  exact lt_of_mul_lt_mul_left h3 hs.le

/-- **Theorem 19.8.2** (`µ*_I < T` above `θc`), from Lemma 14.3.3, `2π/3 < θc < π` and the
crossing `|G_θc| = |T_θc|` (Theorem 13.6.5(b)). -/
theorem thm1982_of (h1433 : Lem1433) (hc0 : 2 * π / 3 < θc) (hc1 : θc < π)
    (hcross : volume (Gobtuse θc) = volume (teardrop θc)) : Thm1982 := by
  intro hmu θ hcθ hθ
  have hpi := pi_pos
  have hmu' : muI θc = ENNReal.ofReal (Tarea θc) := by
    rw [hmu, hcross, Teardrop.obtuseBounds_tearArea' θc (by linarith) hc1]
  refine (muI_le_L_sq (by linarith) hcθ hθ hmu').trans_lt ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (Monotonicity.Tarea_pos (by linarith) hθ)]
  exact L_sq_mul_lt h1433 hc0 hcθ hθ

/-- **Theorem 19.8.2** from Lemma 14.3.3 and the inputs used elsewhere: `ObtuseParameters`
(`θc < π`), `ObtuseLower` (the crossing) and `G3StrictAnti` (Theorem 13.6.1(e), which gives
`θc > 2π/3`). -/
theorem thm1982_of' (h1433 : Lem1433) (po : ObtuseParameters) (hl : ObtuseLower)
    (hG : ThreePhaseMatch.G3StrictAnti) : Thm1982 :=
  thm1982_of h1433 (two_pi_div_three_lt_θc hG) (θc_lt_pi po) hl.crossing

end AngledSofa.Obtuse.PatternI
