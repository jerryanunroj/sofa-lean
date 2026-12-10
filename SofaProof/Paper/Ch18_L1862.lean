import SofaProof.Obtuse.PartialII.EndRadius

/-!
# Lemma 18.6.2 (The end radius), as printed

**Lemma 18.6.2 (The end radius).** Let `θ ∈ (π/2, π)`. Then `s ϱ_A(0) > tan(ε/2)` for
`0 ≤ ε < γ`. Consequently `Q*_II(θ, ·)` is strictly decreasing on `[0, γ)`, and
`Q*_II(θ, ε) → 1/s` as `ε → γ`.

Here `s = sin θ`, `γ = π − θ`, `ϱ_A(0)` is `Obtuse.rhoA0II θ ε` and `Q*_II` is the explicit
maximum (18.3), `Obtuse.QstarII` (both in `Obtuse/PartialII/Result.lean`).

* The inequality is `Obtuse.endRadius_gt` (`Obtuse.lem1862`).
* The strict decrease on `[0, γ)` follows from the derivative of Lemma 18.6.1
  (`Obtuse.lem1861`), which is negative there by the inequality, as in the printed proof.
* The limit: as `ε → γ`, `X_ϰ → 0` and `γ̄ → γ/2`, so `χ N₂ → 3 sin(γ/2)`, `m` stays bounded and
  `s ϱ_A(0) → cot(γ/2)`; hence `ℓ_ε → (tan(γ/2) + cot(γ/2))/2 = 1/s`. In Lean every term of
  (18.3) is continuous at `ε = γ` (`continuousAt_QstarII_gamma`) and its value there is `1/s`
  (`QstarII_gamma`). We state the limit for `ε → γ` from the left (the printed range `ε < γ`),
  and also the two-sided limit.
-/

noncomputable section

namespace AngledSofa.Obtuse.L1862

open Real Set Filter Topology

variable {θ : ℝ}

/-- At `ε = γ`: `χ N₂ = 3 sin(γ/2)`. -/
theorem chiN2II_gamma (θ : ℝ) : chiN2II θ (π - θ) = 3 * sin ((π - θ) / 2) := by
  have hX : XkII θ (π - θ) = 0 := by simp [XkII]
  have hg : gbarII θ (π - θ) = (π - θ) / 2 := by simp only [gbarII]; ring
  simp only [chiN2II, PhiPlusII, PhiMinusII, hX, hg, cos_zero, sin_zero, mul_zero, add_zero,
    sub_zero]
  ring

/-- **The value at the end of the range**: `Q*_II(θ, γ) = 1/s`. -/
theorem QstarII_gamma (h0 : π / 2 < θ) (h1 : θ < π) : QstarII θ (π - θ) = 1 / sin θ := by
  have hpi := pi_pos
  set h := (π - θ) / 2 with hh
  have hθ : θ = π - 2 * h := by rw [hh]; ring
  have hs : sin θ = 2 * sin h * cos h := by rw [hθ, sin_pi_sub, sin_two_mul]
  have hc : cos θ = 2 * sin h ^ 2 - 1 := by
    rw [hθ, cos_pi_sub, cos_two_mul]; nlinarith [sin_sq_add_cos_sq h]
  have hsh : 0 < sin h := sin_pos_of_pos_of_lt_pi (by rw [hh]; linarith) (by rw [hh]; linarith)
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by rw [hh]; linarith, by rw [hh]; linarith⟩
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) h1
  have h2c : 0 < 2 + cos θ := Teardrop.two_add_cos_pos θ
  have hX : XkII θ (π - θ) = 0 := by simp [XkII]
  have hg : gbarII θ (π - θ) = h := by simp only [gbarII, hh]; ring
  have hN : chiN2II θ (π - θ) = 3 * sin h := chiN2II_gamma θ
  have hm : mII θ (π - θ) = (1 / (2 + cos θ)) * cos h / (sin θ * sin h) := by
    rw [mII, hg, hN]
    field_simp
  have hr : rhoA0II θ (π - θ) = 1 / (2 + cos θ) + mII θ (π - θ) := by
    rw [rhoA0II, PhiMinusII, hX]; simp
  have hpy := sin_sq_add_cos_sq h
  rw [QstarII, ellII, hX, sin_zero, mul_zero, add_zero, sub_self, zero_div, zero_add,
    show (π - θ) / 2 = h from hh.symm, hr, hm, tan_eq_sin_div_cos]
  rw [hs] at hsθ ⊢
  rw [hc] at h2c ⊢
  field_simp
  have hd : sin h ^ 2 * 2 + 1 ≠ 0 := by positivity
  rw [show 2 + (sin h ^ 2 * 2 - 1) = sin h ^ 2 * 2 + 1 by ring]
  rw [mul_div_assoc, div_self hd, mul_one]
  linarith

theorem continuous_chiN2II (θ : ℝ) : Continuous (chiN2II θ) := by
  unfold chiN2II PhiPlusII PhiMinusII XkII gbarII; fun_prop

/-- Every term of (18.3) is continuous at `ε = γ`. -/
theorem continuousAt_QstarII_gamma (h0 : π / 2 < θ) (h1 : θ < π) :
    ContinuousAt (QstarII θ) (π - θ) := by
  have hpi := pi_pos
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) h1).ne'
  have hN : chiN2II θ (π - θ) ≠ 0 := by
    rw [chiN2II_gamma]
    exact mul_ne_zero (by norm_num)
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcN : Continuous (chiN2II θ) := continuous_chiN2II θ
  have hm : ContinuousAt (mII θ) (π - θ) := by
    have : mII θ = fun ε => 3 * (1 / (2 + cos θ)) * cos (gbarII θ ε) / (sin θ * chiN2II θ ε) :=
      rfl
    rw [this]
    refine ContinuousAt.div (by unfold gbarII; fun_prop) ?_ (mul_ne_zero hsθ hN)
    exact (continuous_const.mul hcN).continuousAt
  have htan : ContinuousAt (fun ε : ℝ => tan (ε / 2)) (π - θ) := by
    have ht : ContinuousAt tan ((π - θ) / 2) := Real.continuousAt_tan.2
      (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    exact ht.comp (f := fun ε : ℝ => ε / 2) (continuous_id.div_const 2).continuousAt
  have hX : Continuous (XkII θ) := by unfold XkII; fun_prop
  have hPm : Continuous (PhiMinusII θ) := by unfold PhiMinusII; fun_prop
  have hr : ContinuousAt (rhoA0II θ) (π - θ) := by
    have : rhoA0II θ = fun ε => 1 / (2 + cos θ) + mII θ ε * PhiMinusII θ ε := rfl
    rw [this]
    exact continuousAt_const.add (hm.mul hPm.continuousAt)
  have : QstarII θ = fun ε => (π - θ - ε) / (2 + cos θ) +
      2 * mII θ ε / Teardrop.ν θ * sin (XkII θ ε) + (tan (ε / 2) + sin θ * rhoA0II θ ε) / 2 := by
    funext ε; rfl
  rw [this]
  refine ((by fun_prop : ContinuousAt (fun ε : ℝ => (π - θ - ε) / (2 + cos θ)) (π - θ)).add
    (((continuousAt_const.mul hm).div_const _).mul ((Real.continuous_sin.comp hX).continuousAt))).add ?_
  exact (htan.add (continuousAt_const.mul hr)).div_const _

/-- **Lemma 18.6.2 (The end radius)**, as printed. For `π/2 < θ < π`, with `γ = π − θ`:

* `s ϱ_A(0) > tan(ε/2)` for `0 ≤ ε < γ`;
* consequently `Q*_II(θ, ·)` is strictly decreasing on `[0, γ)`;
* `Q*_II(θ, ε) → 1/s` as `ε → γ` (from below, within the range `ε < γ`). -/
theorem lemma1862 (h0 : π / 2 < θ) (h1 : θ < π) :
    (∀ ε ∈ Ico 0 (π - θ), tan (ε / 2) < sin θ * rhoA0II θ ε) ∧
      StrictAntiOn (QstarII θ) (Ico 0 (π - θ)) ∧
      Tendsto (QstarII θ) (𝓝[<] (π - θ)) (𝓝 (1 / sin θ)) := by
  have hr : ∀ ε ∈ Ico 0 (π - θ), tan (ε / 2) < sin θ * rhoA0II θ ε :=
    fun ε hε => endRadius_gt h0 h1 hε.1 hε.2
  refine ⟨hr, ?_, ?_⟩
  · have hD := lem1861 θ h0 h1
    have hcont : ContinuousOn (QstarII θ) (Ico 0 (π - θ)) := fun x hx =>
      (hD x hx).continuousAt.continuousWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 (π - θ)) hcont fun x hx => ?_
    rw [interior_Ico] at hx
    have hxI : x ∈ Ico 0 (π - θ) := ⟨hx.1.le, hx.2⟩
    rw [(hD x hxI).deriv]
    have ht : 0 < tan (x / 2) :=
      tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
    have := hr x hxI
    nlinarith
  · have := continuousAt_QstarII_gamma h0 h1
    rw [ContinuousAt, QstarII_gamma h0 h1] at this
    exact this.mono_left nhdsWithin_le_nhds

/-- The two-sided form of the limit: `Q*_II(θ, ·)`, as given by (18.3), is continuous at
`ε = γ` with value `1/s`. -/
theorem tendsto_QstarII_gamma (h0 : π / 2 < θ) (h1 : θ < π) :
    Tendsto (QstarII θ) (𝓝 (π - θ)) (𝓝 (1 / sin θ)) := by
  have := continuousAt_QstarII_gamma h0 h1
  rwa [ContinuousAt, QstarII_gamma h0 h1] at this

end AngledSofa.Obtuse.L1862
