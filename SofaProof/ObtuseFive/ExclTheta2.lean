import SofaProof.ObtuseFive.ExclDiag
import SofaProof.ObtuseFive.LateObtuseRed

/-!
# Reducing `GerverNoneAtθ₂` to the strict Gerver order (Section 16.4.3)

`GerverNoneAtθ₂` asks for no Gerver match at `θ₂` with `0 < φ ≤ ψ ≤ θ₂/2`. The diagonal
`φ = ψ` is excluded at `θ₂` as well, by the argument of Lemma 16.4.2 (second statement). That
argument (`ExclDiag.lean`) works on the closed range `π/2 ≤ θ ≤ θ₂`. The corner
`φ = ψ = θ/2` has zero length. There the moment (R) forces `f(θ/2) = τ`, and the junction forces
`g(θ/2) = f(θ/2)`. This is impossible because `g(θ/2) - f(θ/2) < 0` identically, as in
`corner_contra`.

What remains is the strict order `φ < ψ` (`GerverNoneAtθ₂Strict`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology intervalIntegral
open AngledSofa.FivePhase

/-- **The diagonal exclusion on the closed range** `π/2 ≤ θ ≤ θ₂` (Lemma 16.4.2, second
statement): no Gerver match with `0 < φ = ψ < θ / 2`. -/
theorem gerver_diag_none {θ φ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₂ : θ ≤ θ₂) (hφ : 0 < φ)
    (hφθ : φ < θ / 2) : ¬ gerverTypeMatch θ φ φ lam := by
  intro hM
  have hθ₁ : θ < 2 * π / 3 := lt_of_le_of_lt hθ₂ θ₂_lt_two_pi_div_three
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hJ : fIV θ φ φ lam (θ - φ) = gI θ lam φ := hM.1
  obtain ⟨hI, hR⟩ :=
    (matching_iff hs.ne' (by linarith) (continuous_fivePhaseArm le_rfl (by linarith) hJ)).mp hM.2
  obtain ⟨hu, -⟩ := gerver_relaxed hθ₀ hθ₁ hφ.le le_rfl hφθ hJ hI hR
  have hp0 : 0 ≤ fI θ lam φ - tan (θ / 2) := ((div_pos_iff_of_pos_right hs).mp hu).le
  have hps := diag_p_lt hθ₁ hφ hφθ hI
  have hT := diag_T_identity (lam := lam) hs.ne' hφ.le hφθ.le
  rw [hI, hR, mul_zero, mul_zero, sub_zero] at hT
  have hb := diag_bracket_pos hθ₀ hθ₂ hφ hφθ hp0 hps
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos])
  have : 0 < 2 * sin φ * (sin (θ - φ) - sin φ + (fI θ lam φ - tan (θ / 2)) * cos (θ - φ)) := by
    positivity
  linarith

/-- **The corner** `φ = ψ = θ / 2`: no Gerver match on the strip. -/
theorem gerver_corner_none {θ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) :
    ¬ gerverTypeMatch θ (θ / 2) (θ / 2) lam := by
  intro hM
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hJ : fIV θ (θ / 2) (θ / 2) lam (θ - θ / 2) = gI θ lam (θ / 2) := hM.1
  obtain ⟨-, hR⟩ :=
    (matching_iff hs.ne' (by linarith) (continuous_fivePhaseArm le_rfl (by linarith) hJ)).mp hM.2
  rw [momentR, show θ - θ / 2 = θ / 2 by ring, integral_same] at hR
  rw [show θ - θ / 2 = θ - θ / 2 from rfl, fIV_self, show θ - θ / 2 = θ / 2 by ring,
    fMid_self] at hJ
  have key : gI θ lam (θ / 2) - fI θ lam (θ / 2) =
      -sin (θ / 2) / 2 - (1 + cos θ) * (1 + cos (θ / 2)) / (2 * sin θ) := by
    unfold gI fI
    rw [show θ - θ / 2 = θ / 2 by ring]
    ring
  have hsh : 0 < sin (θ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hch : 0 < 1 + cos (θ / 2) := by
    linarith [cos_pos_of_mem_Ioo (x := θ / 2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
  have hc1 : -(1 / 2) < cos θ :=
    ThreePhaseMatch.cos_gt_of_lt_two_pi_div_three (by linarith [pi_pos]) hθ₁
  have hpos : 0 < (1 + cos θ) * (1 + cos (θ / 2)) / (2 * sin θ) := by
    have : 0 < 1 + cos θ := by linarith
    positivity
  linarith

/-- The part of `GerverNoneAtθ₂` that remains open: no Gerver match at `θ₂` in the strict
order `0 < φ < ψ ≤ θ₂ / 2` (Section 16.4.3: "Compactness now excludes Gerver solutions
immediately to the right, hence all the way to `θ₂`"). -/
def GerverNoneAtθ₂Strict : Prop :=
  ∀ φ ψ lam, 0 < φ → φ < ψ → ψ ≤ θ₂ / 2 → ¬ gerverTypeMatch θ₂ φ ψ lam

/-- **`GerverNoneAtθ₂` from its strict-order part**: the diagonal and the corner are excluded
unconditionally. -/
theorem gerverNoneAtθ₂_of_strict (h : GerverNoneAtθ₂Strict) : GerverNoneAtθ₂ := by
  intro φ ψ lam hφ hφψ hψ hM
  rcases hφψ.lt_or_eq with hlt | heq
  · exact h φ ψ lam hφ hlt hψ hM
  · subst heq
    rcases hψ.lt_or_eq with hlt | heq
    · exact gerver_diag_none pi_div_two_lt_θ₂'.le le_rfl hφ hlt hM
    · subst heq
      exact gerver_corner_none pi_div_two_lt_θ₂'.le θ₂_lt_two_pi_div_three hM

end AngledSofa.ObtuseFive
