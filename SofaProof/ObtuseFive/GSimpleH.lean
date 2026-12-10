import SofaProof.ObtuseFive.GSimpleTest

/-!
# `h > 0` at the Gerver roots (Lemma A.2.1, Lemma 16.4.2)

Lemma A.2.1 assumes `h = 1 - F(ψ) > 0` at the root. On the obtuse side we prove it with the
weighted reflected arm `w = e^{k (t - φ)} (G - 1)` of Lemma 16.1.1 (`SignsGerver.lean`): `w` is
strictly decreasing on `[φ, θ - ψ]` (since `u > 0` and `c > -1/2`), and its value at `θ - ψ` is
`-e^{k (θ - ψ - φ)} h`. If `h ≤ 0`, then `G - 1 > 0` on `[φ, θ - ψ)`, which contradicts the sine
moment (I).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase

theorem wM_strictAnti {θ φ lam : ℝ} (hs : 0 < sin θ) (hc : -1 < cos θ) :
    StrictAnti (fun t => exp (cos θ / sin θ * (t - φ)) *
      ((fMid θ φ lam (θ - t) - tan (θ / 2)) / sin θ - 1)) := by
  refine strictAnti_of_deriv_neg fun t => ?_
  rw [(hasDerivAt_wM (φ := φ) (lam := lam) hs.ne' t).deriv]
  have h1 : 0 < 1 + cos θ := by linarith
  have h2 := exp_pos (cos θ / sin θ * (t - φ))
  have h3 : 0 < 1 / sin θ := by positivity
  have := mul_pos (mul_pos h3 h2) h1
  linarith

theorem wII_strictAntiOn {θ φ lam : ℝ} (hs : 0 < sin θ) (hc : -(1 / 2) < cos θ)
    (hu : 0 < fI θ lam φ - tan (θ / 2)) :
    StrictAntiOn (fun t => exp (cos θ / sin θ * (t - φ)) *
      ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1)) (Ici φ) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici φ) ?_ fun t ht => ?_
  · exact fun t _ => (hasDerivAt_wO (φ := φ) (lam := lam) hs.ne' t).continuousAt.continuousWithinAt
  · rw [interior_Ici] at ht
    rw [(hasDerivAt_wO (φ := φ) (lam := lam) hs.ne' t).deriv]
    have hF := F0_nonneg (θ := θ) (le_of_lt (show φ < t from ht))
    have h1 : 0 < (1 + F0 θ φ t / sin θ) / 2 + cos θ := by
      have : 0 ≤ F0 θ φ t / sin θ := div_nonneg hF hs.le
      linarith
    have h2 := exp_pos (cos θ / sin θ * (t - φ))
    have h3 : 0 < 1 / sin θ := by positivity
    have h4 : 0 < 1 / (2 * sin θ) := by positivity
    have a := mul_pos (mul_pos h3 h2) h1
    have b := mul_pos (div_pos hu hs) (mul_pos h4 (mul_pos h2 h2))
    nlinarith

/-- **`h > 0` at every Gerver root over `[π/2, θ₂)`** (the hypothesis `h > 0` of Lemma A.2.1). -/
theorem gerver_h_pos {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) : 0 < hf θ φ ψ := by
  obtain ⟨hd0, -, -, -, -⟩ := gerver_root_facts hθ hroot
  have hθ₁ := hθ.2.trans θ₂_lt_two_pi_div_three
  obtain ⟨hu, -⟩ := gerver_signs hθ.1 hθ₁ hroot
  obtain ⟨hφ, hφψ, hψ, hM⟩ := hroot
  obtain ⟨hs86, -, hc1, hc0, -, -, -⟩ := obtuse_trig hθ.1 hθ₁
  have hs : 0 < sin θ := by linarith
  have hπ : θ < π := by linarith [pi_pos]
  have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := hM.1
  obtain ⟨-, hI, -⟩ := (gerverTypeMatch_iff' hθ0 hπ hφ hφψ hψ).mp hM
  have hψb : ψ < θ - ψ := by linarith
  have hu' : 0 < fI θ lam φ - tan (θ / 2) := by linarith
  have hh : hf θ φ ψ = 1 - (fMid θ φ lam ψ - tan (θ / 2)) / sin θ := by
    rw [hf, ← hd0, fMid_sub_tan_half hs.ne', midArm]
  by_contra hneg
  rw [not_lt, hh] at hneg
  have hMa := wM_strictAnti (φ := φ) (lam := lam) hs (by linarith)
  have hIIa := wII_strictAntiOn (φ := φ) (lam := lam) hs hc1 hu'
  -- the value at the end `θ - ψ` is nonnegative
  have hend : 0 ≤ exp (cos θ / sin θ * ((θ - ψ) - φ)) *
      ((fMid θ φ lam (θ - (θ - ψ)) - tan (θ / 2)) / sin θ - 1) := by
    rw [sub_sub_cancel]
    exact mul_nonneg (exp_pos _).le (by linarith)
  have hgψ : fMid θ φ lam (θ - ψ) = gII θ φ lam ψ := by
    have := fIV_reflect_sub_gII θ φ ψ lam ψ
    rw [hJ, sub_self, mul_zero, sub_eq_zero, fIV_self] at this
    exact this
  -- `G - 1 > 0` on `[φ, θ - ψ)`
  have hpos : ∀ t ∈ Ico φ (θ - ψ), 0 < armG θ φ ψ lam t - 1 := by
    intro t ht
    rcases lt_or_ge t ψ with htψ | htψ
    · have harm : armG θ φ ψ lam t = (gII θ φ lam t - tan (θ / 2)) / sin θ := by
        rw [armG, fivePhaseArm_of_IV (by linarith [ht.1]) (by linarith) (by linarith [ht.1])]
        have := fIV_reflect_sub_gII θ φ ψ lam t
        rw [hJ, sub_self, mul_zero, sub_eq_zero] at this
        rw [this]
      have h1' := hIIa (show t ∈ Ici φ from ht.1) (show ψ ∈ Ici φ from hφψ.le) htψ
      have h2 := hMa hψb
      simp only at h1' h2
      rw [sub_sub_cancel] at h2
      rw [hgψ] at h2
      have hw : 0 < exp (cos θ / sin θ * (t - φ)) *
          ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) := by
        rw [sub_sub_cancel] at hend
        linarith
      rw [harm]
      exact pos_of_mul_pos_right hw (exp_pos _).le
    · have harm : armG θ φ ψ lam t = (fMid θ φ lam (θ - t) - tan (θ / 2)) / sin θ := by
        rw [armG, fivePhaseArm_of_mid (by linarith [ht.2]) (by linarith)]
      have h2 := hMa ht.2
      simp only at h2
      have hw : 0 < exp (cos θ / sin θ * (t - φ)) *
          ((fMid θ φ lam (θ - t) - tan (θ / 2)) / sin θ - 1) := by linarith
      rw [harm]
      exact pos_of_mul_pos_right hw (exp_pos _).le
  -- the sine moment would be positive
  have hcont : Continuous fun t => armG θ φ ψ lam t := by
    have := continuous_fivePhaseArm hφψ.le (by linarith) hJ
    unfold armG; fun_prop
  have : 0 < momentI θ φ ψ lam := by
    rw [momentI]
    refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun t ht => mul_pos (hpos t ⟨ht.1.le, ht.2⟩)
        (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))) (by linarith)
  linarith

/-- **The remaining test inequalities of Lemma A.2.1 at the Gerver roots** (the proof of
Lemma 16.4.2, first statement): the projection inequality `d sin σ < b sin L` (Lemma A.2.2),
the test `s v P_κ > m 𝒱_T` in the form `-b + T_d M / m < 0`, and `𝒱_D + (u/v) 𝒱_T < 0`.
The hypothesis `h > 0` is proved in `gerver_h_pos`. -/
def GerverCrossingTest' : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ φ ψ lam : ℝ, GerverTypeRoot θ φ ψ lam →
    dOf θ φ ψ * sin (φ + ψ) < bOf θ φ ψ * sin (θ - (φ + ψ)) ∧
    -bOf θ φ ψ + TdOf θ φ ψ * Mf θ φ ψ / slopeP θ φ ψ < 0 ∧
    (cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) + dOf θ φ ψ / bOf θ φ ψ * TdOf θ φ ψ < 0

theorem gerverCrossingTest_of (h : GerverCrossingTest') : GerverCrossingTest :=
  fun θ hθ φ ψ lam hroot => ⟨gerver_h_pos hθ hroot, h θ hθ φ ψ lam hroot⟩

/-- Lemma 16.4.2, first statement, from the three remaining test inequalities. -/
theorem gerverSimple_of_test' (h : GerverCrossingTest') : GerverSimple :=
  gerverSimple_of_test (gerverCrossingTest_of h)

end AngledSofa.ObtuseFive
