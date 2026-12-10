import SofaProof.Obtuse.PatternI.S1955Three
import SofaProof.Obtuse.PatternI.S1955Cheb
import SofaProof.Obtuse.PatternI.S1955Half
import SofaProof.FiveSofa.OValidity
import SofaProof.ObtuseFive.SignsMain

/-!
# Lemma 19.5.5 (length of the reference core) at `φ = φ_G`

We prove `PhiGFacts1959 θ (phiG θ)` for `π/2 < θ ≤ θ_c` (`phiGFacts1959_of`).

* Three-phase range `θ₂ ≤ θ ≤ θ_c`: `phiGFacts1959_three` (`S1955Three.lean`), from (15.20).
  No hypothesis is needed.
* Five-phase range `π/2 < θ < θ₂`: `phiGFacts1959_root`, at any five-phase root
  `(φ, ψ, λ)` satisfying the bounds of Lemma 16.1.2 (`FiveSofa.FiveBounds`). Following the
  paper's proof:
  - `H − H₀ = (δ − 2φ)⁺ ≤ λ²/4` is the half-angle comparison (16.19) (`halfAngle1619`), with
    the moment bound (16.18) (`MomentSetup1955.p_ge1618`);
  - `λ² = 𝖺²/s² < 𝖺 ≤ δ` and `λ < 3/8` (from `𝖺 < 7/20`, the form of (16.1) proved in
    `SharpTheta2.lean`), so `λ H ≤ λ (H₀ + λ²/4) < 2/3 < P`;
  - the remaining angle is `δ − φ < δ < θ₂ − π/2 < π/6`;
  - if `φ > δ`, then `φ < 1/4`. This is (16.7), from `s λ sin φ = s² u + (1 − cos φ)/2 + 𝖺`,
    `λ ≥ 2`, `u < 1/6` and `𝖺 = sin δ < sin φ`.

The five-phase range uses two inputs of Chapter 16, as named hypotheses: the existence of the root
at `θ`, which is part of Theorem 13.6.3(b) (`ObtuseFive.FiveUnique`, so that `phiG θ` is the
first cut of a root), and Lemma 16.1.2 at that root (`FiveSofa.FiveBoundsAll`). Both follow
from `ObtuseFiveInputs` in `SofaProof/Assembly.lean`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments AngledSofa.ObtuseFive

/-- The phase-I relation `A = s λ sin φ + ½ cos φ` of (16.4), with `A = ½ + 𝖺 + s 𝗽`. -/
theorem phaseA1955 {θ φ lam : ℝ} (hs : sin θ ≠ 0)
    (hτ : tan (θ / 2) * sin θ = 1 - cos θ) :
    1 / 2 + -cos θ + sin θ * (sin θ * ((fI θ lam φ - tan (θ / 2)) / sin θ)) =
      sin θ * lam * sin φ + cos φ / 2 := by
  have e : sin θ * (sin θ * ((fI θ lam φ - tan (θ / 2)) / sin θ)) =
      sin θ * fI θ lam φ - tan (θ / 2) * sin θ := by
    field_simp
  rw [e, hτ]
  unfold fI
  field_simp
  ring

/-- The phase-I relation `B = s λ cos φ − ½ sin φ` of (16.4), with `B = s (1 + v) − 𝖺 𝗽`. -/
theorem phaseB1955 {θ φ lam : ℝ} (hs : sin θ ≠ 0)
    (hτ : tan (θ / 2) * sin θ = 1 - cos θ) :
    sin θ * (1 + (gI θ lam φ - tan (θ / 2)) / sin θ) -
        -cos θ * (sin θ * ((fI θ lam φ - tan (θ / 2)) / sin θ)) =
      sin θ * lam * cos φ - sin φ / 2 := by
  have hτ' : tan (θ / 2) * (1 + cos θ) = sin θ := by
    have h1 : tan (θ / 2) * sin θ * (1 + cos θ) = sin θ ^ 2 := by
      rw [hτ]; have := sin_sq_add_cos_sq θ; linear_combination -this
    have : sin θ * (tan (θ / 2) * (1 + cos θ) - sin θ) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs
    · linarith
  have e : sin θ * (1 + (gI θ lam φ - tan (θ / 2)) / sin θ) -
        -cos θ * (sin θ * ((fI θ lam φ - tan (θ / 2)) / sin θ)) =
      sin θ + gI θ lam φ + cos θ * fI θ lam φ - tan (θ / 2) * (1 + cos θ) := by
    field_simp
    ring
  rw [e, hτ']
  unfold fI gI
  rw [sin_sub]
  field_simp
  ring

/-- **Lemma 19.5.5 at a five-phase root**: for `π/2 < θ < θ₂` and a root `(φ, ψ, λ)` of either
order satisfying the bounds of Lemma 16.1.2, the cut `φ` satisfies `PhiGFacts1959`. -/
theorem phiGFacts1959_root {θ φ ψ lam : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂)
    (hc : obtuseTriple θ (φ, ψ, lam)) (hB : FiveBounds θ φ ψ lam) : PhiGFacts1959 θ φ := by
  have hθ' : θ ∈ Ico (π / 2) θ₂ := ⟨hθ.1.le, hθ.2⟩
  obtain ⟨hs, hsa, ha0, ha1, hπ, hθ₁⟩ := trig_facts hθ'
  have hpi := pi_gt_three
  have hpi' := pi_lt_d2
  have hθ1 := hθ.1
  have hθ0 : 0 < θ := by linarith
  have hφ0 : 0 < φ := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  have hφ2 : φ < θ / 2 := by
    rcases hc with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩
    · simp only at h1 h2; linarith
    · simp only at h1 h2; linarith
  -- the moment setup, with the upward jump at a proper cut
  obtain ⟨d, Y₂, S, hXd⟩ : ∃ d Y₂, MomentSetup (-cos θ) (sin θ) (θ - ψ - φ) d
      ((fI θ lam φ - tan (θ / 2)) / sin θ) (Xa θ φ lam) (Y₁a θ φ lam) Y₂ ∧
      (d < θ - ψ - φ → Xa θ φ lam d ≤ 1) := by
    rcases hc with hG | hO
    · have hψ : ψ < θ / 2 := hG.2.2.1
      have S := (momentSetup_gerver hθ' hG (hB.L_le hψ)).1
      refine ⟨_, _, S, fun _ => ?_⟩
      have hlt : ¬ (θ - ψ - φ ≤ ψ - φ) := not_le.mpr (by linarith)
      have e : Xa θ φ lam (ψ - φ) = pw (ψ - φ) (Y₁a θ φ lam) (Za θ φ lam) (θ - ψ - φ) := by
        simp only [pw, if_neg hlt, Xa, Za]
        rw [show φ + (ψ - φ) = ψ by ring, show θ - (φ + (θ - ψ - φ)) = ψ by ring]
      rw [e]
      exact S.V_lt_one.le
    · exact ⟨_, _, (momentSetup_obtuse hθ' hO).1, fun h => absurd h (lt_irrefl _)⟩
  set u := (fI θ lam φ - tan (θ / 2)) / sin θ with hu
  set v := Y₁a θ φ lam 0 with hv
  have hv' : v = (gI θ lam φ - tan (θ / 2)) / sin θ := Y₁a_zero
  have hτ := tan_half_mul_sin_eq hθ0 hπ
  have hcp : 0 < 1 + cos θ := by linarith
  have E1 := phaseA1955 (lam := lam) (φ := φ) hs.ne' hτ
  have E2 := phaseB1955 (lam := lam) (φ := φ) hs.ne' hτ
  rw [← hu] at E1 E2
  rw [← hv'] at E2
  have hp : 1 ≤ v → 3 / 8 * (v - 1) ^ 2 ≤ sin θ * u := MomentSetup1955.p_ge1618 S hXd
  have hlam := hB.lam_ge
  have hu0 : 0 < u := S.u_pos
  have hu6 : u < 1 / 6 := S.u_lt
  have hs93 : 0.93 ≤ sin θ := S.s_ge
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  -- (16.19)
  have h1619 := halfAngle1619 hθ.1 hθ₁ hφ0 hlam hu0 hp E1 E2
  -- `λ = |c|/s`
  set k := |cos θ| / sin θ with hk
  have hka : k = -cos θ / sin θ := by rw [hk, abs_of_nonpos (by linarith)]
  have hk0 : 0 ≤ k := by positivity
  clear_value k u v
  have hδa : -cos θ ≤ θ - π / 2 := by
    rw [← sin_sub_pi_div_two]; exact sin_le (by linarith)
  have hk2a : k ^ 2 ≤ -cos θ := by
    rw [hka, div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  have hk38 : k < 3 / 8 := by
    rw [hka, div_lt_iff₀ hs]
    nlinarith
  have hmin : min (k ^ 2) (θ - π / 2) = k ^ 2 := min_eq_left (hk2a.trans hδa)
  -- `H ≤ π/2 + λ²/4` and `λ H < 2/3`
  have hH : max (π / 2) (θ - 2 * φ) ≤ π / 2 + k ^ 2 / 4 :=
    max_le (by linarith [sq_nonneg k]) (by linarith)
  have hkH : k * max (π / 2) (θ - 2 * φ) < 2 / 3 := by
    have h1 : k * max (π / 2) (θ - 2 * φ) ≤ k * (π / 2 + k ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hH hk0
    have h2 : k * (π / 2 + k ^ 2 / 4) < 2 / 3 := by
      have e1 : k * π ≤ 3 / 8 * 3.15 := mul_le_mul hk38.le hpi'.le (by linarith) (by norm_num)
      have e2 : k ^ 3 ≤ (3 / 8) ^ 3 := pow_le_pow_left₀ hk0 hk38.le 3
      have e3 : k * (π / 2 + k ^ 2 / 4) = k * π / 2 + k ^ 3 / 4 := by ring
      rw [e3]; norm_num at e1 e2 ⊢; linarith
    exact lt_of_le_of_lt h1 h2
  have hδ6 : θ - π / 2 < π / 6 := by linarith [ObtuseFive.θ₂_lt_two_pi_div_three, hθ.2]
  unfold PhiGFacts1959 HFacts1955
  rw [← hk]
  refine ⟨hφ0, hφ2, ⟨le_max_left _ _, ?_, ?_, fun _ => hkH⟩, by linarith, fun hδφ => ?_⟩
  · rw [hmin]
    rcases le_total (π / 2) (θ - 2 * φ) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, sub_self]; positivity
  · exact hkH.le.trans two_thirds_lt_capPI.le
  · -- (16.7): `φ > δ` forces `φ < 1/4`
    have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
    have hcφ : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hcφ1 : cos φ ≤ 1 := cos_le_one φ
    have hsin : -cos θ < sin φ := by
      rw [← sin_sub_pi_div_two]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hδφ
    have hpy := sin_sq_add_cos_sq φ
    have h1c : 1 - cos φ ≤ sin φ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcφ1 hcφ
      nlinarith
    have hlamφ : 2 * sin θ * sin φ ≤ sin θ * lam * sin φ := by
      have := mul_le_mul_of_nonneg_right hlam (mul_pos hs hsφ).le
      linarith
    have hsu : sin θ * (sin θ * u) < 1 / 6 := by
      have : sin θ * (sin θ * u) ≤ u := by
        have h1 : sin θ * u ≤ u := mul_le_of_le_one_left hu0.le hs1
        have h2 : sin θ * (sin θ * u) ≤ sin θ * u :=
          mul_le_of_le_one_left (mul_pos hs hu0).le hs1
        linarith
      linarith
    have hY : sin φ < 0.23 := by
      have hs1φ : sin φ ≤ 1 := sin_le_one φ
      by_contra hn; push Not at hn
      have hF := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hs1φ)
      have hG := mul_nonneg (show (0 : ℝ) ≤ sin θ - 0.93 by linarith) hsφ.le
      linarith
    by_contra hn; push Not at hn
    have h14 : sin (1 / 4) ≤ sin φ :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hn
    have := sin_gt_sub_cube (x := 1 / 4) (by norm_num)
    norm_num at this
    linarith

/-- **Lemma 19.5.5 at the reference cut `φ_G`**, for `π/2 < θ ≤ θ_c`, given the root of
Theorem 13.6.3(b) and the bounds of Lemma 16.1.2 on the five-phase range. -/
theorem phiGFacts1959_of (hU : FiveUnique) (hB : FiveBoundsAll) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → PhiGFacts1959 θ (phiG θ) := by
  intro θ h1 h2
  unfold phiG
  split_ifs with h
  · have hθ : θ ∈ Ico (π / 2) θ₂ := ⟨h1.le, h⟩
    have hc := root_constants hU hθ
    exact phiGFacts1959_root (ψ := (obtuseFivePhaseConstants θ).2.1)
      (lam := (obtuseFivePhaseConstants θ).2.2) ⟨h1, h⟩ hc (hB θ hθ _ hc)
  · exact phiGFacts1959_three (not_lt.mp h) h2

end AngledSofa.Obtuse.PatternI
