import SofaProof.ThreeSofa.Distinct

/-!
# The three-phase sofa (Theorem 13.4.5, Theorem 13.6.1(d)): what is proved and what remains

Proved here, for `π / 2 < θ < π` and a solution `t₁` of (13.11), under (T1) and (T2):

* the arm is continuous and the rotation path is continuous (`continuousOn_pathOfArm`);
* `ρ_β = 1/2` on phase I, `(1 + F)/2 ∈ [1/2, 1]` on the middle phase, `0` on the last phase
  (Lemma 13.4.4, (13.12), (13.13); `Hyp.rho_mem`, `Hyp.hasDerivAt_Cb`, `Hyp.Cb_const`);
* the clearances of the base `E_D(0)` and the half-width `ℓ ≥ 0` (Lemmas 13.2.5, 13.3.2,
  13.3.3), so `E_D(0) ∈ G_θ` (`Hyp.ED_mem`) and the sofa is nonempty;
* the area formula (13.4) is the specification's `threePhaseArea` (`threePhaseArea_eq`);
* the non-convexity of `G_θ` (`Hyp.not_convex`) and `EqualityCases.distinct` (`distinct`).

Outstanding, as the named statement `AssemblyConclusion θ t₁`: the topology and the area in
Proposition 13.3.5 (Assembly), i.e. that `G_θ` is connected and has area
`∫₀^θ ρ_β (1 + cos t) dt`.  Their proof in the paper uses (N1) (Lemma 13.3.6 with (T3)),
(N2), the Jordan-curve description of `S = K \ (N ∪ b°)`, and the swept-niche identity of
Section 16.5.1.  From it, `three_of_assembly` gives the first two conjuncts of
`ObtuseBoundsRest.three`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

/-- The rotation path of a continuous arm length is continuous. -/
theorem continuous_pathOfArm (θ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (pathOfArm θ f) := by
  have h0 := continuous_Y0 θ hf
  have h1 := continuous_Y1 θ hf
  have e : pathOfArm θ f = fun t =>
      !₂[Y0 θ f t * cos (-t) - Y1 θ f t * sin (-t), Y0 θ f t * sin (-t) + Y1 θ f t * cos (-t)] -
        !₂[tan (θ / 2), 1] := by
    funext t
    have hy : outerCorner θ f t = !₂[Y0 θ f t, Y1 θ f t] := by
      ext i; fin_cases i <;> rfl
    rw [pathOfArm, hy, rotation_apply_coord, Real.Angle.cos_coe, Real.Angle.sin_coe]
  rw [e]
  fun_prop

/-- **The conclusions of Proposition 13.3.5 (Assembly)** for the three-phase datum: the set
`S = G_θ` is connected, and its area is `∫₀^θ ρ_β (1 + cos t) dt` ((13.4)), where `ρ_β`
vanishes after `θ - t₁`.  Outstanding. -/
def AssemblyConclusion (θ t₁ : ℝ) : Prop :=
  IsPreconnected (threePhaseSofa θ t₁) ∧
    volume (threePhaseSofa θ t₁) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..(θ - t₁), rho θ t₁ t * (1 + cos t))

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

/-- **The area (13.4) is the specification's `threePhaseArea`.** -/
theorem threePhaseArea_eq :
    threePhaseArea θ t₁ = ∫ t in (0 : ℝ)..(θ - t₁), rho θ t₁ t * (1 + cos t) := by
  have hc : Continuous fun t => rho θ t₁ t * (1 + cos t) := H.continuous_rho.mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t₁) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), threePhaseArea]
  congr 1
  · refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le H.t1_pos.le] at hr
    simp only [rho, if_pos hr.2]
  · refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by linarith [H.t1_lt])] at hr
    rcases hr.1.lt_or_eq with h | h
    · simp only [rho, if_neg (not_le.2 h), FF]
    · subst h
      simp only [rho, if_pos le_rfl]
      rw [H.arm_le le_rfl, H.fI_t1, sub_self, zero_div, add_zero]

/-- **Theorem 13.4.5 for the three-phase datum**, from (T1), (T2), `θ ≤ 5π/6` and the
conclusions of Proposition 13.3.5. -/
theorem three_of_assembly (h1 : T1 θ t₁) (h2 : T2 θ t₁) (hθ : θ ≤ 5 * π / 6)
    (hA : AssemblyConclusion θ t₁) :
    (∃ m, IsMovingSofa θ (threePhaseSofa θ t₁) m) ∧
      volume (threePhaseSofa θ t₁) = ENNReal.ofReal (threePhaseArea θ t₁) := by
  refine ⟨isMovingSofa_sofaOfArm H.θ_pos.le
    (continuous_pathOfArm θ H.continuous_arm).continuousOn
    ⟨⟨_, H.ED_mem h1.1 h1.2 h2 hθ⟩, hA.1⟩, ?_⟩
  rw [H.threePhaseArea_eq]
  exact hA.2

end Hyp

/-- **The first two conjuncts of `ObtuseBoundsRest.three`** (Theorem 13.6.1(d)): for
`θ ∈ I₃` and `t₁` solving (13.11), from (T1), (T2) and the conclusions of
Proposition 13.3.5. -/
theorem three_of_assembly {θ t₁ : ℝ} (hθ : θ ∈ threePhaseRange) (hs : ThreePhaseSpec θ t₁)
    (h1 : T1 θ t₁) (h2 : T2 θ t₁) (hA : AssemblyConclusion θ t₁) :
    (∃ m, IsMovingSofa θ (threePhaseSofa θ t₁) m) ∧
      volume (threePhaseSofa θ t₁) = ENNReal.ofReal (threePhaseArea θ t₁) := by
  obtain ⟨hgt, hlt, h56⟩ := mem_threePhaseRange_bounds hθ
  exact (Hyp.mk hgt hlt hs).three_of_assembly h1 h2 h56 hA

end AngledSofa.ThreeSofa
