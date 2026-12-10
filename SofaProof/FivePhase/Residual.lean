import SofaProof.FivePhase.Reduce
import SofaProof.FivePhase.Skeleton

/-!
# The rotated residuals `N` and `T` (Section 10.5)

We parametrize the five-phase arm by the offset `d = f(φ) - τ` instead of the phase-I
constant `lam`, so that the residuals make sense on the closed triangle `0 ≤ φ ≤ ψ ≤ θ / 2`
(at `φ = 0` the constant `lam` is not determined, while `d = cot θ`).  With
`F(x) = (f(x) - τ) / sin θ` (`Fx`) and `d = dOf θ φ ψ` the solution of (P),

  `N(φ, ψ) = ∫_ψ^{θ-φ} (F(x) - 1) cos (x + φ) dx - d cos θ`,
  `T(φ, ψ) = ∫_ψ^{θ-φ} (F(x) - 1) sin (x + φ) dx - d sin θ`,

as in Section 10.5 (there `s F(φ) = d`).  We prove that on the open triangle the cut equations
of `Reduce.lean` are `N = T = 0` (`cutSystem_iff`), and deduce the `fiveUnique` clause at `θ`
from the hypotheses of the skeleton argument of Appendix A (`existsUnique_acuteTriple_of_hyp`).
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral

/-- The solution `d = f(φ) - τ` of the continuity equation (P). -/
def dOf (θ φ ψ : ℝ) : ℝ :=
  (Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2) /
    (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ)

/-- `F(x) = (f(x) - τ) / sin θ` on phases II–IV, for the offset `d = f(φ) - τ`
(Proposition 10.2.2). -/
def Fx (θ φ ψ d x : ℝ) : ℝ :=
  if x ≤ θ - ψ then (exp (cos θ / sin θ * (x - φ)) * d + F0 θ φ x) / sin θ
  else (d * Bcoef θ φ ψ x + Ccoef θ φ ψ x) / sin θ

/-- The rotated residual `N` of Section 10.5. -/
def Nres (θ φ ψ : ℝ) : ℝ :=
  (∫ x in ψ..θ - φ, (Fx θ φ ψ (dOf θ φ ψ) x - 1) * cos (x + φ)) - dOf θ φ ψ * cos θ

/-- The rotated residual `T` of Section 10.5. -/
def Tres (θ φ ψ : ℝ) : ℝ :=
  (∫ x in ψ..θ - φ, (Fx θ φ ψ (dOf θ φ ψ) x - 1) * sin (x + φ)) - dOf θ φ ψ * sin θ

theorem continuous_Bcoef (θ φ ψ : ℝ) : Continuous (Bcoef θ φ ψ) :=
  continuous_linODE _ (by fun_prop) _ _

theorem continuous_Ccoef (θ φ ψ : ℝ) : Continuous (Ccoef θ φ ψ) :=
  continuous_linODE _ (by have := continuous_F0 θ φ; fun_prop) _ _

theorem continuous_Fx (θ φ ψ d : ℝ) : Continuous (Fx θ φ ψ d) := by
  have hF0 := continuous_F0 θ φ
  have hB := continuous_Bcoef θ φ ψ
  have hC := continuous_Ccoef θ φ ψ
  unfold Fx
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  have hx' : x = θ - ψ := hx
  rw [hx', Bcoef, Ccoef, linODE_self, linODE_self]
  ring

/-- `fI(φ) - τ = dOf` at `lam = lamOf`. -/
theorem fI_lamOf_sub {θ φ ψ : ℝ} (hsφ : sin φ ≠ 0) :
    fI θ (lamOf θ φ ψ) φ - tan (θ / 2) = dOf θ φ ψ := by
  rw [fI, lamOf, dOf]
  field_simp
  ring

/-- On phases II–IV the five-phase arm is `τ + sin θ F`. -/
theorem fivePhaseArm_eq_Fx {θ φ ψ lam x : ℝ} (hs : sin θ ≠ 0) (h₁ : φ < x) (h₂ : x ≤ θ - φ) :
    (fivePhaseArm θ φ ψ lam x - tan (θ / 2)) / sin θ =
      Fx θ φ ψ (fI θ lam φ - tan (θ / 2)) x := by
  unfold Fx
  split_ifs with h
  · rw [fivePhaseArm_of_mid h₁ h, fMid_sub_tan_half hs]
  · push Not at h
    rw [fivePhaseArm_of_IV h₁ h h₂, fIV_sub_tan_half hs]

/-- The rotation of Section 10.5: (I) and (R) in terms of the reflected variable `x = θ - t`. -/
theorem moments_reflect {θ φ ψ lam : ℝ} (hs : sin θ ≠ 0) (hφψ : φ < ψ) (hψ : ψ ≤ θ - ψ) :
    momentI θ φ ψ lam =
        ∫ x in ψ..θ - φ, (Fx θ φ ψ (fI θ lam φ - tan (θ / 2)) x - 1) * sin (θ - x - φ) ∧
      momentR θ φ ψ lam =
        (∫ x in ψ..θ - φ, (Fx θ φ ψ (fI θ lam φ - tan (θ / 2)) x - 1) * cos (θ - x - φ)) -
          (fI θ lam φ - tan (θ / 2)) := by
  set d := fI θ lam φ - tan (θ / 2)
  have key : ∀ t ∈ Set.uIcc φ (θ - ψ), armG θ φ ψ lam t = Fx θ φ ψ d (θ - t) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact fivePhaseArm_eq_Fx hs (by linarith [ht.2]) (by linarith [ht.1])
  constructor
  · rw [momentI, intervalIntegral.integral_congr fun t ht => by rw [key t ht]]
    have := intervalIntegral.integral_comp_sub_left
      (fun x => (Fx θ φ ψ d x - 1) * sin (θ - x - φ)) θ (a := φ) (b := θ - ψ)
    simp only [sub_sub_cancel] at this
    rw [← this]
  · rw [momentR, intervalIntegral.integral_congr fun t ht => by rw [key t ht]]
    have := intervalIntegral.integral_comp_sub_left
      (fun x => (Fx θ φ ψ d x - 1) * cos (θ - x - φ)) θ (a := φ) (b := θ - ψ)
    simp only [sub_sub_cancel] at this
    rw [← this]

/-- `N = c R + s I` and `T = s R - c I` (Section 10.5). -/
theorem Nres_Tres_eq {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hφψ : φ < ψ)
    (hψ : ψ ≤ θ - ψ) (hsφ : sin φ ≠ 0) :
    Nres θ φ ψ = cos θ * momentR θ φ ψ (lamOf θ φ ψ) + sin θ * momentI θ φ ψ (lamOf θ φ ψ) ∧
      Tres θ φ ψ =
        sin θ * momentR θ φ ψ (lamOf θ φ ψ) - cos θ * momentI θ φ ψ (lamOf θ φ ψ) := by
  obtain ⟨hI, hR⟩ := moments_reflect (lam := lamOf θ φ ψ) hs hφψ hψ
  rw [fI_lamOf_sub hsφ] at hI hR
  rw [hI, hR, Nres, Tres]
  set d := dOf θ φ ψ
  have hF := continuous_Fx θ φ ψ d
  constructor
  · have e : ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (x + φ) =
        cos θ * (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (θ - x - φ)) +
          sin θ * ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (θ - x - φ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      · refine intervalIntegral.integral_congr fun x _ => ?_
        have : cos (x + φ) = cos θ * cos (θ - x - φ) + sin θ * sin (θ - x - φ) := by
          rw [← cos_sub]; ring_nf
        simp only [this]; ring
    rw [e]; ring
  · have e : ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x + φ) =
        sin θ * (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (θ - x - φ)) -
          cos θ * ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (θ - x - φ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      · refine intervalIntegral.integral_congr fun x _ => ?_
        have : sin (x + φ) = sin θ * cos (θ - x - φ) - cos θ * sin (θ - x - φ) := by
          rw [← sin_sub]; ring_nf
        simp only [this]; ring
    rw [e]; ring

/-- **The cut equations are `N = T = 0`** (Section 10.5). -/
theorem cutSystem_iff {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (φ ψ : ℝ) :
    CutSystem θ φ ψ ↔ 0 < φ ∧ φ < ψ ∧ ψ < θ / 2 ∧ Nres θ φ ψ = 0 ∧ Tres θ φ ψ = 0 := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])).ne'
  have hsc := sin_sq_add_cos_sq θ
  constructor
  · rintro ⟨hφ, hφψ, hψ, hI, hR⟩
    have hsφ : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi hφ (by linarith)).ne'
    obtain ⟨hN, hT⟩ := Nres_Tres_eq hs hφψ (by linarith) hsφ
    refine ⟨hφ, hφψ, hψ, ?_, ?_⟩
    · rw [hN, hI, hR]; ring
    · rw [hT, hI, hR]; ring
  · rintro ⟨hφ, hφψ, hψ, hN0, hT0⟩
    have hsφ : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi hφ (by linarith)).ne'
    obtain ⟨hN, hT⟩ := Nres_Tres_eq hs hφψ (by linarith) hsφ
    refine ⟨hφ, hφψ, hψ, ?_, ?_⟩
    · linear_combination (-sin θ) * hN + cos θ * hT + sin θ * hN0 - cos θ * hT0 -
        momentI θ φ ψ (lamOf θ φ ψ) * hsc
    · linear_combination (-cos θ) * hN - sin θ * hT + cos θ * hN0 + sin θ * hT0 -
        momentR θ φ ψ (lamOf θ φ ψ) * hsc

/-- **Theorem 10.5.1 and Proposition 10.5.2 at a fixed angle, from the analytic hypotheses
of Appendix A** (collected in `Skeleton.Hyp`). -/
theorem existsUnique_acuteTriple_of_hyp {θ : ℝ} (hθ : θ ≤ π / 2)
    (hyp : Skeleton.Hyp (θ / 2) (Nres θ) (Tres θ)) : ∃! c, acuteTriple θ c := by
  have hθ₀ : 0 < θ := by linarith [hyp.pos]
  rw [existsUnique_acuteTriple_iff hθ]
  obtain ⟨p, hp, hu⟩ := Skeleton.existsUnique hyp
  refine ⟨p, (cutSystem_iff hθ₀ hθ _ _).mpr hp, fun q hq => hu q ?_⟩
  exact (cutSystem_iff hθ₀ hθ _ _).mp hq

/-- **`AcuteParameters` from the uniqueness of `φ*` and the hypotheses of Appendix A.**
The `admissible` clause is proved unconditionally (`admissible`). -/
theorem acuteParameters_of_hyp (hφ : ∃! x : ℝ, PhiStarSpec x)
    (hyp : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → Skeleton.Hyp (θ / 2) (Nres θ) (Tres θ)) :
    AcuteParameters where
  phiUnique := hφ
  fiveUnique θ h₀ h₁ := existsUnique_acuteTriple_of_hyp h₁ (hyp θ h₀ h₁)
  admissible := admissible

end AngledSofa.FivePhase
