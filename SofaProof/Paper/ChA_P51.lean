import SofaProof.AcuteMono.RA.Height
import SofaProof.FiveSofa.PhiBound

/-!
# Proposition A.5.1: the height of the five-phase path, strictly and on the whole path

Proposition A.5.1 states: at the solution of Theorem 10.5.1 (`φ* < θ ≤ π / 2`), `max q₂ < 1`,
where `q` is the inner corner of the moving hallway over the whole motion `t ∈ [0, θ]`.

The existing `FiveSofa.fiveHeight_of_spec` proves the weak bound `q₂ ≤ 1` on the core
`[φ, θ - φ]` for `θ < π / 2`. `FiveSofa.RA.fiveHeight` proves the same weak bound on the core for
`θ ≤ π / 2`, under `2 φ + π ≤ 3 θ`. Here we prove the printed statement:

* the maximum of `q₂` over `[0, θ]` (tails included) is attained at the midpoint `θ / 2`
  (`q₂` increases on `[0, θ / 2]` and is symmetric about it);
* the value there is strictly below `1`: in the chain of `FiveSofa.RA.Setup.Q2_mid_le`, the term
  `s (F(ψ) - 1) sin ψ` is strictly negative, since `F(ψ) < 1` (Step 5 of Section A.2.1) and
  `0 < ψ < π`;
* this holds for `φ* < θ ≤ π / 2`, including the right angle, because the bound
  `2 φ + π ≤ 3 θ` (`FiveSofa.two_mul_add_pi_le_of_root`) holds on the closed range.

The argument is the repository's (the one-crossing argument of `FiveSofa.Height`), not the
paper's comparison with the one-phase height through Lemma A.4.4. The solution of
Theorem 10.5.1 is described by `FivePhaseSpec θ φ ψ lam`.
-/

noncomputable section

namespace AngledSofa.Paper.PA51

open Real Set FiveSofa FiveSofa.RA

/-- The strict midpoint bound: under `cos (3θ/2 - φ) ≤ 0`, `q₂(θ / 2) < 1`. -/
theorem Q2_mid_lt {θ φ ψ lam : ℝ} (S : RA.Setup θ φ ψ lam) (hφ : cos (θ / 2 + (θ - φ)) ≤ 0) :
    Q2 θ (fivePhaseArm θ φ ψ lam) (θ / 2) < 1 := by
  have hs := S.hs
  have hc := S.hc
  have hψ0 : 0 < ψ := by linarith [S.φpos, S.φψ]
  have hsψ : 0 < sin ψ := sin_pos_of_pos_of_lt_pi hψ0 (by linarith [S.ψθ, S.h1, pi_pos])
  have hcosψ := cos_le_one ψ
  have hFψ := S.Fa_psi_lt_one
  have hQ := S.Q2_eq_ED2 (θ / 2)
  rw [Ga_eq, show θ - θ / 2 = θ / 2 by ring] at hQ
  have hP := S.Psi_eq
  have hI := S.integral_Uv_nonpos hφ
  have hED := S.ED2_psi_le
  have hT := RA.mid_trig S.h0 S.h1
  have h1 : sin θ * Fa θ (fivePhaseArm θ φ ψ lam) ψ * sin ψ < sin θ * sin ψ := by
    have := mul_lt_mul_of_pos_left hFψ hs
    nlinarith
  nlinarith

/-- `q₂` is largest at the midpoint over the whole motion `[0, θ]`. -/
theorem Q2_le_mid_all {θ φ ψ lam : ℝ} (S : RA.Setup θ φ ψ lam) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    Q2 θ (fivePhaseArm θ φ ψ lam) t ≤ Q2 θ (fivePhaseArm θ φ ψ lam) (θ / 2) := by
  have hb : θ / 2 ∈ Icc 0 (θ / 2) := ⟨by linarith [S.h0], le_rfl⟩
  rcases le_total t (θ / 2) with h | h
  · exact S.Q2_monotoneOn ⟨ht.1, h⟩ hb h
  · rw [← Q2_sub S.hs.ne' S.hf t]
    exact S.Q2_monotoneOn ⟨by linarith [ht.2], by linarith⟩ hb (by linarith)

/-- **Proposition A.5.1** (Height of the five-phase path), as printed: for `φ* < θ ≤ π / 2` and
the five-phase solution, the height `q₂` of the inner corner over the whole motion `[0, θ]`
(tails included) attains its maximum at `θ / 2`, and `max q₂ < 1`. -/
theorem propA51 {θ φ ψ lam : ℝ} (h0 : φStar < θ) (h1 : θ ≤ π / 2)
    (hspec : FivePhaseSpec θ φ ψ lam) :
    (∀ t ∈ Icc 0 θ, innerCorner θ (fivePhaseArm θ φ ψ lam) t 1 ≤
      innerCorner θ (fivePhaseArm θ φ ψ lam) (θ / 2) 1) ∧
    innerCorner θ (fivePhaseArm θ φ ψ lam) (θ / 2) 1 < 1 := by
  have S : RA.Setup θ φ ψ lam := ⟨φStar_pos'.trans h0, h1, hspec⟩
  have hφ := two_mul_add_pi_le_of_root h0 h1 hspec.root
  have hcos : cos (θ / 2 + (θ - φ)) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [S.φpos, pi_pos])
  simp only [FivePhase.innerCorner_snd]
  exact ⟨fun t ht => Q2_le_mid_all S ht, Q2_mid_lt S hcos⟩

/-- **Proposition A.5.1**, pointwise form: the inner corner stays strictly below the ceiling over
the whole motion `[0, θ]`. -/
theorem propA51_lt {θ φ ψ lam : ℝ} (h0 : φStar < θ) (h1 : θ ≤ π / 2)
    (hspec : FivePhaseSpec θ φ ψ lam) :
    ∀ t ∈ Icc 0 θ, innerCorner θ (fivePhaseArm θ φ ψ lam) t 1 < 1 := fun t ht =>
  ((propA51 h0 h1 hspec).1 t ht).trans_lt (propA51 h0 h1 hspec).2

end AngledSofa.Paper.PA51
