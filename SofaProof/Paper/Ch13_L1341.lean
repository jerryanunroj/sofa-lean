import SofaProof.ThreeSofa.Contact
import SofaProof.ThreeSofa.Geom

/-!
# Lemma 13.4.1 (The outer phase)

For `π/2 ≤ θ < π` and any `λ`, with the phase-I arms (13.7)
`f_I(t) = (1 + cos t)/(2s) + λ sin t` and `g_I(t) = -sin t/2 - c(1 + cos t)/(2s) + λ sin(θ - t)`
(`AngledSofa.fI`, `AngledSofa.gI`): if `0 < φ < θ/2` and `f_I'(φ) > 0`, then `f_I` increases
strictly and `g_I` is strictly concave on `[0, φ]`.

The paper's proof: `f_I'(φ) > 0` says `λ s cos φ > sin φ/2`, which persists at earlier times.
Then `g_I'' ≤ sin t/2 - λ s cos t < 0`, since `sin(θ - t) ≥ s cos t`.  For the matched root
`φ = t₁` the repository has the instances `ThreeSofa.Hyp.fI_deriv_pos` and
`ThreeSofa.Hyp.gI_concave` (non-strict).
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set

/-- **Lemma 13.4.1 (The outer phase)**. -/
theorem lemma_13_4_1 {θ lam φ : ℝ} (hθ1 : π / 2 ≤ θ) (hθ2 : θ < π) (hφ0 : 0 < φ)
    (hφ : φ < θ / 2) (hd : 0 < -sin φ / (2 * sin θ) + lam * cos φ) :
    StrictMonoOn (fI θ lam) (Icc 0 φ) ∧ StrictConcaveOn ℝ (Icc 0 φ) (gI θ lam) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ2
  have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ1 (by linarith [pi_pos])
  have hφπ : φ < π / 2 := by linarith
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hφπ⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_pos])
  -- `λ > 0`
  have hl : 0 < lam := by
    have : 0 < sin φ / (2 * sin θ) := by positivity
    have e : -sin φ / (2 * sin θ) = -(sin φ / (2 * sin θ)) := neg_div _ _
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hcφ.le]
  -- the derivative of `f_I` is positive on `[0, φ]`
  have hpos : ∀ t ∈ Icc 0 φ, 0 < -sin t / (2 * sin θ) + lam * cos t := by
    intro t ht
    have h1 : cos φ ≤ cos t := cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [pi_pos]) ht.2
    have h2 : sin t ≤ sin φ :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos, ht.1]) hφπ.le ht.2
    have h3 : -sin φ / (2 * sin θ) ≤ -sin t / (2 * sin θ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hl.le]
  refine ⟨strictMonoOn_of_hasDerivAt (hasDerivAt_fI θ lam) fun t ht => hpos t
    ⟨ht.1.le, ht.2.le⟩, ?_⟩
  -- `g_I'` strictly decreases on `[0, φ]`
  set d1 : ℝ → ℝ := fun t => -cos t / 2 + cos θ * sin t / (2 * sin θ) - lam * cos (θ - t)
  have hd1 : ∀ t, HasDerivAt d1 (sin t / 2 + cos θ * cos t / (2 * sin θ) - lam * sin (θ - t)) t := by
    intro t
    have h := (((hasDerivAt_cos t).neg.div_const 2).add
      (((hasDerivAt_sin t).const_mul (cos θ)).div_const (2 * sin θ))).sub
      (((hasDerivAt_id' t).const_sub θ).cos.const_mul lam)
    refine h.congr_deriv ?_
    simp only [neg_neg]; ring
  have hanti : StrictAntiOn d1 (Icc 0 φ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 φ)
      (fun t _ => (hd1 t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd1 t).deriv]
    have hp := hpos t ⟨ht.1.le, ht.2.le⟩
    have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
    have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, pi_pos])
    have e : sin (θ - t) = sin θ * cos t - cos θ * sin t := sin_sub θ t
    have h3 : cos θ * cos t / (2 * sin θ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hct) (by positivity)
    have h4 : lam * (sin θ * cos t) ≤ lam * sin (θ - t) := by
      rw [e]; nlinarith [mul_nonneg hl.le (mul_nonneg (neg_nonneg.2 hc) hst)]
    have h5 : sin θ * (-sin t / (2 * sin θ) + lam * cos t) = -(sin t / 2) + lam * (sin θ * cos t) := by
      field_simp
    nlinarith [mul_pos hs hp]
  have hderiv : ∀ t, deriv (gI θ lam) t = d1 t := fun t => (hasDerivAt_gI θ lam t).deriv
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 φ)
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_gI θ lam t).continuousAt).continuousOn ?_
  rw [interior_Icc]
  intro a ha b hb hab
  rw [hderiv, hderiv]
  exact hanti (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab

end AngledSofa.ThreeSofa
