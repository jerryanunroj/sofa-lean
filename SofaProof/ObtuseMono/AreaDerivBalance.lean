import SofaProof.ObtuseMono.SliceArea
import SofaProof.AcuteMono.GreenReduce

/-!
# The balance step of the variation formula on the obtuse branch (Lemma 9.6.7, (9.6))

Lemma 9.6.7 ("Area variation at balanced contacts") writes the derivative of the area of a
sofa bounded by the contact curves along a family as an integral, over the times `t`, of the
normal velocities of the boundary curves.  For the five-phase sofa with arm `f`, the boundary is
the cap (the contact curve `c_α` on `[φ, θ]` and its mirror image `c_β` on `[0, θ - φ]`), the
`D`-tail `E_D` on `[0, ψ]`, the core curve `q` on `I = [φ, θ - φ]` and the `B`-tail `E_B` on
`[θ - ψ, θ]` (Proposition 13.3.5).  In terms of the variation `Ẏ = (Ẏ₁, Ẏ₂)` of the outer corner
`y(t)` at fixed time, and the variation `M'` of `M = y₁(0) + y₁(θ)`, the derivative is
(`greenRHSO`)

`2 ∫_φ^θ ρ_α (Ẏ·u_α - f) - M' - ∫_0^ψ (1 - ρ_β) Ẏ·u_β`
`  - ∫_I ((G u_α + F u_β)·Ẏ - τ G) - ∫_{θ-ψ}^θ (1 - ρ_α) (Ẏ·u_α - f)`,

with `u_α = (sin (θ - t), cos (θ - t))`, `u_β = (-sin t, cos t)` (`AcuteMono.dotA`,
`AcuteMono.dotB`) and the density `ρ_α(t) = ρ_β(θ - t)` (`rhoAo`), where `ρ_β = rhoB` is the
table (13.3).  This is the same expression as for the acute five-phase family
(`AcuteMono.greenRHS`), with the arm `f = armO θ` of the obtuse branch.

This file proves the balance half of the argument (proof of Theorem 13.6.5(a),
Section 16.5.2: "The balance law (13.3) gives the same signed wall coefficients as in
Lemma 15.3.1, with core `I = [φ, θ - φ]`. Thus Proposition 13.3.5 and (9.6) give
`G'(θ) = -s ∫ F G`"): for any continuous `Ẏ` that satisfies the reflection relations of the
outer corner (`y₁(θ - t) = M - y₁(t)`, `y₂(θ - t) = y₂(t)`, differentiated in `θ`), the
expression equals `-s ∫_I F G` (`SliceHyp.greenRHSO_eq`).  The balance law used is
`SliceHyp.balance` (`ρ_β = F 1_I + (1 - ρ_β) 1_{[0, ψ]}` on `[0, θ - φ]`), and the height of the
cap is `∫_0^{θ-φ} ρ_β sin = c_{β,2}(0) - c_{β,2}(θ - φ) = 1` (Lemma 13.2.4(a), Lemma 13.3.2).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FiveSofa
open AcuteMono (dotA dotB Y1t Y2t)

/-- The density `ρ_α(t) = ρ_β(θ - t)` of the `α`-side. -/
def rhoAo (θ φ ψ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := rhoB θ φ ψ f (θ - t)

/-- The variation of the area given by Lemma 9.6.7 for the five-phase sofa with arm `f`, in
terms of the variation `(Y₁, Y₂)` of the outer corner at fixed time and the variation `M` of
`y₁(0) + y₁(θ)`. -/
def greenRHSO (θ φ ψ : ℝ) (f Y₁ Y₂ : ℝ → ℝ) (M : ℝ) : ℝ :=
  2 * (∫ t in φ..θ, rhoAo θ φ ψ f t * (dotA θ Y₁ Y₂ t - f t)) - M -
    (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * dotB Y₁ Y₂ t) -
    (∫ t in φ..θ - φ, (Ga θ f t * dotA θ Y₁ Y₂ t + Fa θ f t * dotB Y₁ Y₂ t -
      tan (θ / 2) * Ga θ f t)) -
    ∫ t in θ - ψ..θ, (1 - rhoAo θ φ ψ f t) * (dotA θ Y₁ Y₂ t - f t)

/-- The reflection relations turn `Ẏ·u_α - f` at `θ - u` into `Ẏ·u_β + M sin` at `u`. -/
theorem dotA_reflect {θ : ℝ} {f Y₁ Y₂ : ℝ → ℝ} {M u : ℝ} (hs : sin θ ≠ 0)
    (e1 : Y₁ (θ - u) + Y1t θ f (θ - u) = M - Y₁ u)
    (e2 : Y₂ (θ - u) + Y2t θ f (θ - u) = Y₂ u) :
    dotA θ Y₁ Y₂ (θ - u) - f (θ - u) = dotB Y₁ Y₂ u + M * sin u := by
  simp only [Y1t, Y2t, sub_sub_cancel] at e1 e2
  have hsθ : sin θ = sin (θ - u) * cos u + cos (θ - u) * sin u := by
    rw [← sin_add, sub_add_cancel]
  have key : (f u * cos u + f (θ - u) * cos (θ - u)) / sin θ * sin u -
      (f u * sin u - f (θ - u) * sin (θ - u)) / sin θ * cos u = f (θ - u) := by
    field_simp
    rw [hsθ]
    ring
  have hY1 : Y₁ (θ - u) = M - Y₁ u + (f u * cos u + f (θ - u) * cos (θ - u)) / sin θ := by
    rw [neg_div] at e1; linarith
  have hY2 : Y₂ (θ - u) = Y₂ u - (f u * sin u - f (θ - u) * sin (θ - u)) / sin θ := by
    linarith
  simp only [dotA, dotB, sub_sub_cancel, hY1, hY2]
  linear_combination key

/-- The reflection `t ↦ θ - t` of an interval integral. -/
theorem integral_reflect_sub {θ : ℝ} (k : ℝ → ℝ) (c d : ℝ) :
    ∫ t in θ - d..θ - c, k t = ∫ u in c..d, k (θ - u) :=
  (intervalIntegral.integral_comp_sub_left (fun t => k t) θ).symm

namespace SliceHyp

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ} (S : SliceHyp θ f φ ψ a b B)
include S

set_option linter.unusedSectionVars false

/-- The height of the cap: `∫_0^{θ-φ} ρ_β sin = c_{β,2}(0) - c_{β,2}(θ - φ) = 1`. -/
theorem integral_rho_sin : ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * sin t = 1 := by
  have h := S.Cb2_sub (r := 0) (t := θ - φ) le_rfl S.χ_pos.le S.χ_lt.le
  rw [S.Cb2_χ, S.Cb2_zero] at h
  linarith

/-- The cap term of `greenRHSO`, reflected by `t ↦ θ - t` onto `[0, θ - φ]`. -/
theorem integral_cap_reflect {Y₁ Y₂ : ℝ → ℝ} {M : ℝ} (hQ : Continuous (dotB Y₁ Y₂))
    (hR : ∀ u ∈ Icc 0 θ, dotA θ Y₁ Y₂ (θ - u) - f (θ - u) = dotB Y₁ Y₂ u + M * sin u) :
    ∫ t in φ..θ, rhoAo θ φ ψ f t * (dotA θ Y₁ Y₂ t - f t) =
      (∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * dotB Y₁ Y₂ t) +
        M * ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * sin t := by
  have refl := integral_reflect_sub (θ := θ)
  have e := refl (fun t => rhoAo θ φ ψ f t * (dotA θ Y₁ Y₂ t - f t)) 0 (θ - φ)
  simp only [sub_sub_cancel, sub_zero, rhoAo] at e
  rw [show (fun t => rhoB θ φ ψ f (θ - t) * (dotA θ Y₁ Y₂ t - f t)) =
    fun t => rhoAo θ φ ψ f t * (dotA θ Y₁ Y₂ t - f t) from rfl] at e
  rw [e]
  have hc : ∫ u in (0 : ℝ)..θ - φ, rhoB θ φ ψ f u * (dotA θ Y₁ Y₂ (θ - u) - f (θ - u)) =
      ∫ u in (0 : ℝ)..θ - φ, (rhoB θ φ ψ f u * dotB Y₁ Y₂ u + M * (rhoB θ φ ψ f u * sin u)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le S.χ_pos.le] at hu
    rw [hR u ⟨hu.1, hu.2.trans S.χ_lt.le⟩]
    ring
  rw [hc, intervalIntegral.integral_add (S.ii_rho_mul' hQ S.mem0 S.memχ)
    ((S.ii_rho_mul' continuous_sin S.mem0 S.memχ).const_mul M),
    intervalIntegral.integral_const_mul]

/-- The `B`-tail term of `greenRHSO`, reflected by `t ↦ θ - t` onto `[0, ψ]`. -/
theorem integral_tailB_reflect {Y₁ Y₂ : ℝ → ℝ} {M : ℝ} (hQ : Continuous (dotB Y₁ Y₂))
    (hR : ∀ u ∈ Icc 0 θ, dotA θ Y₁ Y₂ (θ - u) - f (θ - u) = dotB Y₁ Y₂ u + M * sin u) :
    ∫ t in θ - ψ..θ, (1 - rhoAo θ φ ψ f t) * (dotA θ Y₁ Y₂ t - f t) =
      (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * dotB Y₁ Y₂ t) +
        M * ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t := by
  have refl := integral_reflect_sub (θ := θ)
  have e := refl (fun t => (1 - rhoAo θ φ ψ f t) * (dotA θ Y₁ Y₂ t - f t)) 0 ψ
  simp only [sub_zero] at e
  rw [e]
  have hc : ∫ u in (0 : ℝ)..ψ, (1 - rhoAo θ φ ψ f (θ - u)) *
        (dotA θ Y₁ Y₂ (θ - u) - f (θ - u)) =
      ∫ u in (0 : ℝ)..ψ, ((1 - rhoB θ φ ψ f u) * dotB Y₁ Y₂ u +
        M * ((1 - rhoB θ φ ψ f u) * sin u)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le S.D.hψ.le] at hu
    simp only [rhoAo, sub_sub_cancel]
    rw [hR u ⟨hu.1, hu.2.trans S.D.hψθ.le⟩]
    ring
  rw [hc, intervalIntegral.integral_add (S.ii_one_sub_rho_mul hQ S.mem0 S.memψ)
    ((S.ii_one_sub_rho_mul continuous_sin S.mem0 S.memψ).const_mul M),
    intervalIntegral.integral_const_mul]

/-- **The variation formula from the balance** ((9.6) with the balance law (13.3)): for any
continuous variation `(Y₁, Y₂)` of the outer corner that respects the reflection symmetry of the
sofa, the variation of Lemma 9.6.7 equals `-s ∫_I F G`. -/
theorem greenRHSO_eq {Y₁ Y₂ : ℝ → ℝ} {M : ℝ} (h₁ : Continuous Y₁) (h₂ : Continuous Y₂)
    (hsym₁ : ∀ t ∈ Icc 0 θ, Y₁ (θ - t) + Y1t θ f (θ - t) = M - Y₁ t)
    (hsym₂ : ∀ t ∈ Icc 0 θ, Y₂ (θ - t) + Y2t θ f (θ - t) = Y₂ t) :
    greenRHSO θ φ ψ f Y₁ Y₂ M = -sin θ * ∫ t in φ..θ - φ, Fa θ f t * Ga θ f t := by
  have hs := S.hs.ne'
  have hf := S.hf
  have hP : Continuous (dotA θ Y₁ Y₂) := by unfold dotA; fun_prop
  have hQ : Continuous (dotB Y₁ Y₂) := by unfold dotB; fun_prop
  have hG := continuous_Ga (θ := θ) hf
  have hF := continuous_Fa (θ := θ) hf
  have hR : ∀ u ∈ Icc 0 θ, dotA θ Y₁ Y₂ (θ - u) - f (θ - u) = dotB Y₁ Y₂ u + M * sin u :=
    fun u hu => dotA_reflect hs (hsym₁ u hu) (hsym₂ u hu)
  have refl := integral_reflect_sub (θ := θ)
  have hφθ : φ ≤ θ - φ := by linarith [S.hφm]
  -- the pieces
  set PB := ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * dotB Y₁ Y₂ t
  set PS := ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * sin t
  set D := ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * dotB Y₁ Y₂ t
  set S1 := ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t
  set IFQ := ∫ t in φ..θ - φ, Fa θ f t * dotB Y₁ Y₂ t
  set IFS := ∫ t in φ..θ - φ, Fa θ f t * sin t
  set IFg := ∫ t in φ..θ - φ, Fa θ f t * f (θ - t)
  set IGP := ∫ t in φ..θ - φ, Ga θ f t * dotA θ Y₁ Y₂ t
  set IG := ∫ t in φ..θ - φ, Ga θ f t
  set IF := ∫ t in φ..θ - φ, Fa θ f t
  -- the cap, reflected
  have T1 : ∫ t in φ..θ, rhoAo θ φ ψ f t * (dotA θ Y₁ Y₂ t - f t) = PB + M * PS :=
    S.integral_cap_reflect hQ hR
  have T5 : ∫ t in θ - ψ..θ, (1 - rhoAo θ φ ψ f t) * (dotA θ Y₁ Y₂ t - f t) = D + M * S1 :=
    S.integral_tailB_reflect hQ hR
  -- the core
  have T3 : ∫ t in φ..θ - φ, (Ga θ f t * dotA θ Y₁ Y₂ t + Fa θ f t * dotB Y₁ Y₂ t -
      tan (θ / 2) * Ga θ f t) = IGP + IFQ - tan (θ / 2) * IG := by
    have i1 : IntervalIntegrable (fun t => Ga θ f t * dotA θ Y₁ Y₂ t) volume φ (θ - φ) :=
      (hG.mul hP).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => Fa θ f t * dotB Y₁ Y₂ t) volume φ (θ - φ) :=
      (hF.mul hQ).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => tan (θ / 2) * Ga θ f t) volume φ (θ - φ) :=
      (continuous_const.mul hG).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul]
  -- the core, reflected
  have hIGP : IGP = IFQ + M * IFS + IFg := by
    have e := refl (fun t => Ga θ f t * dotA θ Y₁ Y₂ t) φ (θ - φ)
    simp only [sub_sub_cancel] at e
    simp only [IGP]
    rw [e]
    have hc : ∫ u in φ..θ - φ, Ga θ f (θ - u) * dotA θ Y₁ Y₂ (θ - u) =
        ∫ u in φ..θ - φ, (Fa θ f u * dotB Y₁ Y₂ u + M * (Fa θ f u * sin u) +
          Fa θ f u * f (θ - u)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hφθ] at hu
      have h := hR u ⟨by linarith [hu.1, S.hφ], by linarith [hu.2, S.hφ]⟩
      simp only [Ga_eq, sub_sub_cancel]
      rw [show dotA θ Y₁ Y₂ (θ - u) = dotB Y₁ Y₂ u + M * sin u + f (θ - u) by linarith]
      ring
    have j1 : IntervalIntegrable (fun u => Fa θ f u * dotB Y₁ Y₂ u) volume φ (θ - φ) :=
      (hF.mul hQ).intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun u => M * (Fa θ f u * sin u)) volume φ (θ - φ) :=
      (continuous_const.mul (hF.mul continuous_sin)).intervalIntegrable _ _
    have j3 : IntervalIntegrable (fun u => Fa θ f u * f (θ - u)) volume φ (θ - φ) :=
      (hF.mul (hf.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    rw [hc, intervalIntegral.integral_add (j1.add j2) j3, intervalIntegral.integral_add j1 j2,
      intervalIntegral.integral_const_mul]
  have hIG : IG = IF := by
    have e := refl (fun t => Ga θ f t) φ (θ - φ)
    simp only [sub_sub_cancel] at e
    simp only [IG, IF]
    rw [e]
    exact intervalIntegral.integral_congr fun u _ => by simp only [Ga_eq, sub_sub_cancel]
  -- the balance
  have bQ : PB = D + IFQ := S.balance hQ
  have bS : PS = S1 + IFS := S.balance continuous_sin
  have hPS : PS = 1 := S.integral_rho_sin
  have hM : M * S1 + M * IFS = M := by rw [← mul_add, ← bS, hPS, mul_one]
  -- the target
  have htarget : -sin θ * ∫ t in φ..θ - φ, Fa θ f t * Ga θ f t = -IFg + tan (θ / 2) * IF := by
    have : ∀ t, sin θ * (Fa θ f t * Ga θ f t) = Fa θ f t * f (θ - t) - tan (θ / 2) * Fa θ f t := by
      intro t; simp only [Ga]; field_simp
    rw [neg_mul, ← intervalIntegral.integral_const_mul]
    simp_rw [this]
    have i1 : IntervalIntegrable (fun t => Fa θ f t * f (θ - t)) volume φ (θ - φ) :=
      (hF.mul (hf.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => tan (θ / 2) * Fa θ f t) volume φ (θ - φ) :=
      (continuous_const.mul hF).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i3, intervalIntegral.integral_const_mul]
    ring
  rw [greenRHSO, T1, T5, T3, htarget, hIGP, hIG]
  linear_combination (2 : ℝ) * bQ + (2 * M) * hPS - hM

end SliceHyp

end AngledSofa.ObtuseMono
