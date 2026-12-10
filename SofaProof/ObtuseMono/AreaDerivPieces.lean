import SofaProof.ObtuseMono.AreaDerivReduce

/-!
# Splitting `ObtuseGreenArea` into the Green formulas of the three slice integrals

The slice computation of the area (`SliceHyp.area_identity`, `SliceArea.lean`) writes the area
(13.4) of the five-phase sofa as `2 A - 2 (B + C)` with the three integrals

* the cap `A = ∫_0^{θ-φ} ρ_β sin t (m - c_{β,1}) = ∫ (m - c_{β,1}) d(-c_{β,2})` (`capO`),
* the `D`-tail `B = ∫_0^ψ (1 - ρ_β) sin t (m - E_{D,1}) = ∫ (m - E_{D,1}) dE_{D,2}` (`tailO`),
* the half core `C = ∫_{θ/2}^{θ-φ} -(q₂)' (m - q₁) = ∫ (m - q₁) d(-q₂)` (`coreO`),

where `m = M / 2` is the axis of symmetry (Lemma 13.2.4(a), (b), (c): `c_β' = ρ_β v_β`,
`q' = G v_α + F v_β`, `E_D' = (1 - ρ_β) u_t`).  Lemma 9.6.7 differentiates each by Green's
formula along its own curve: `d/dθ ∫_a^b X ∂_t E = ∫ (∂_θ X ∂_t E - ∂_t X ∂_θ E) +
[X d/dθ E(θ, ·)]_a^b` (`AcuteMono.hasDerivAt_greenPrim`).  With `∂_θ c_β · u_β = Ẏ · u_β`
(the arm term is along `v_β`), `∂_θ q · (G u_α + F u_β) = (G u_α + F u_β) · Ẏ - τ G`
(`∂_θ w = τ' (cos t, sin t)`, `τ' s = τ`), the three derivatives are

* `A' = ∫_0^{θ-φ} ρ_β (m' sin t + Ẏ·u_β)` (the heights `c_{β,2}(0) = 1`,
  `c_{β,2}(θ - φ) = 0` are fixed, Lemma 13.2.4(d) and Lemma 13.3.2) (`ObtuseCapGreen`);
* `B' = ∫_0^ψ (1 - ρ_β) (m' sin t + Ẏ·u_β) + (m - E_{D,1}(ψ)) d/dθ E_{D,2}(ψ)`
  (`E_{D,2}(0) = 0` is fixed, Lemma 13.2.4(d)) (`ObtuseTailGreen`);
* `C' = ∫_{θ/2}^{θ-φ} (-m' q₂' + (G u_α + F u_β)·Ẏ - τ G) - (m - q₁(θ - φ)) d/dθ q₂(θ - φ)
  + (m - q₁(θ/2)) d/dθ q₂(θ/2)` (`ObtuseCoreGreen`).

These three Green formulas are the remaining analytic obligations of Lemma 9.6.7 along the
branch.  This file proves the bookkeeping: the end terms at `E_D(ψ) = q(θ - φ)` cancel by the
junction of Theorem 13.5.4 along the branch (`SigmaData.junction1`, `SigmaData.junction2`), the
end term at `θ/2` vanishes since `q₁(θ/2) = m` by the reflection symmetry (Lemma 13.2.4(e),
`Q1_half`), and the half-core
integral doubles to the full-core integral of `greenRHSO` by the reflection `t ↦ θ - t`
(`integral_half_core`).  The result is `ObtuseGreenArea` (`obtuseGreenArea_of_pieces`), hence
`ObtuseFiveAreaDeriv` (`obtuseFiveAreaDeriv_of_pieces`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa
open AcuteMono (dotA dotB Y1t Y2t)

/-! ## The half core -/

/-- **The half core doubles to the full core** under the reflection `t ↦ θ - t`. -/
theorem integral_half_core {θ φ : ℝ} {f Y₁ Y₂ : ℝ → ℝ} {M : ℝ} (hs : sin θ ≠ 0)
    (hf : Continuous f) (h₁ : Continuous Y₁) (h₂ : Continuous Y₂) (hφ : 0 ≤ φ)
    (hφm : φ ≤ θ / 2)
    (hsym₁ : ∀ t ∈ Icc 0 θ, Y₁ (θ - t) + Y1t θ f (θ - t) = M - Y₁ t)
    (hsym₂ : ∀ t ∈ Icc 0 θ, Y₂ (θ - t) + Y2t θ f (θ - t) = Y₂ t) :
    2 * (∫ t in θ / 2..θ - φ, (-(M / 2) * (Ga θ f t * sin (θ - t) - Fa θ f t * sin t) +
        Ga θ f t * dotA θ Y₁ Y₂ t + Fa θ f t * dotB Y₁ Y₂ t - tan (θ / 2) * Ga θ f t)) =
      ∫ t in φ..θ - φ, (Ga θ f t * dotA θ Y₁ Y₂ t + Fa θ f t * dotB Y₁ Y₂ t -
        tan (θ / 2) * Ga θ f t) := by
  have hP : Continuous (dotA θ Y₁ Y₂) := by unfold dotA; fun_prop
  have hQ : Continuous (dotB Y₁ Y₂) := by unfold dotB; fun_prop
  have hG := continuous_Ga (θ := θ) hf
  have hF := continuous_Fa (θ := θ) hf
  set P : ℝ → ℝ := fun t => Ga θ f t * dotA θ Y₁ Y₂ t + Fa θ f t * dotB Y₁ Y₂ t -
    tan (θ / 2) * Ga θ f t with hPdef
  have hPc : Continuous P := by simp only [hPdef]; fun_prop
  have hPr : Continuous fun t => P (θ - t) := hPc.comp (continuous_const.sub continuous_id)
  have hsplit : ∫ t in φ..θ - φ, P t = (∫ t in φ..θ / 2, P t) + ∫ t in θ / 2..θ - φ, P t :=
    (intervalIntegral.integral_add_adjacent_intervals (hPc.intervalIntegrable _ _)
      (hPc.intervalIntegrable _ _)).symm
  have hleft : ∫ t in φ..θ / 2, P t = ∫ t in θ / 2..θ - φ, P (θ - t) := by
    have e := integral_reflect_sub (θ := θ) P (θ / 2) (θ - φ)
    rwa [sub_sub_cancel, show θ - θ / 2 = θ / 2 by ring] at e
  have hpt : ∀ v ∈ uIcc (θ / 2) (θ - φ), P (θ - v) + P v =
      2 * (-(M / 2) * (Ga θ f v * sin (θ - v) - Fa θ f v * sin v) +
        Ga θ f v * dotA θ Y₁ Y₂ v + Fa θ f v * dotB Y₁ Y₂ v - tan (θ / 2) * Ga θ f v) := by
    intro v hv
    rw [uIcc_of_le (by linarith)] at hv
    have hv0 : v ∈ Icc 0 θ := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hv1 : θ - v ∈ Icc 0 θ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have rA := dotA_reflect hs (hsym₁ v hv0) (hsym₂ v hv0)
    have rB := dotA_reflect (u := θ - v) hs (hsym₁ (θ - v) hv1) (hsym₂ (θ - v) hv1)
    rw [sub_sub_cancel] at rB
    have key : Fa θ f v * f (θ - v) - Ga θ f v * f v - tan (θ / 2) * Fa θ f v +
        tan (θ / 2) * Ga θ f v = 0 := by
      simp only [Fa, Ga]; field_simp; ring
    have eG : Ga θ f (θ - v) = Fa θ f v := by rw [Ga_eq, sub_sub_cancel]
    have eF : Fa θ f (θ - v) = Ga θ f v := rfl
    simp only [hPdef, eG, eF]
    rw [show dotA θ Y₁ Y₂ (θ - v) = dotB Y₁ Y₂ v + M * sin v + f (θ - v) by linarith,
      show dotB Y₁ Y₂ (θ - v) = dotA θ Y₁ Y₂ v - f v - M * sin (θ - v) by linarith]
    linear_combination key
  rw [hsplit, hleft, ← intervalIntegral.integral_add (hPr.intervalIntegrable _ _)
    (hPc.intervalIntegrable _ _), intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_const_mul]

namespace SliceHyp

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ} (S : SliceHyp θ f φ ψ a b B)
include S

/-- **The three Green derivatives add up to `greenRHSO`** (after the end terms are removed):
`2 A' - 2 (B' + C') = greenRHSO`, for a variation satisfying the reflection relations. -/
theorem pieces_eq {Y₁ Y₂ : ℝ → ℝ} {M : ℝ} (h₁ : Continuous Y₁) (h₂ : Continuous Y₂)
    (hsym₁ : ∀ t ∈ Icc 0 θ, Y₁ (θ - t) + Y1t θ f (θ - t) = M - Y₁ t)
    (hsym₂ : ∀ t ∈ Icc 0 θ, Y₂ (θ - t) + Y2t θ f (θ - t) = Y₂ t) :
    2 * (∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * (M / 2 * sin t + dotB Y₁ Y₂ t)) -
      2 * ((∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * (M / 2 * sin t + dotB Y₁ Y₂ t)) +
        ∫ t in θ / 2..θ - φ, (-(M / 2) * (Ga θ f t * sin (θ - t) - Fa θ f t * sin t) +
          Ga θ f t * dotA θ Y₁ Y₂ t + Fa θ f t * dotB Y₁ Y₂ t - tan (θ / 2) * Ga θ f t)) =
      greenRHSO θ φ ψ f Y₁ Y₂ M := by
  have hs := S.hs.ne'
  have hQ : Continuous (dotB Y₁ Y₂) := by unfold dotB; fun_prop
  have hR : ∀ u ∈ Icc 0 θ, dotA θ Y₁ Y₂ (θ - u) - f (θ - u) = dotB Y₁ Y₂ u + M * sin u :=
    fun u hu => dotA_reflect hs (hsym₁ u hu) (hsym₂ u hu)
  have hcore := integral_half_core hs S.hf h₁ h₂ S.hφ.le S.hφm.le hsym₁ hsym₂
  have lA : ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * (M / 2 * sin t + dotB Y₁ Y₂ t) =
      M / 2 * (∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * sin t) +
        ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * dotB Y₁ Y₂ t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((S.ii_rho_mul' continuous_sin S.mem0 S.memχ).const_mul _) (S.ii_rho_mul' hQ S.mem0 S.memχ)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have lB : ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * (M / 2 * sin t + dotB Y₁ Y₂ t) =
      M / 2 * (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t) +
        ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * dotB Y₁ Y₂ t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((S.ii_one_sub_rho_mul continuous_sin S.mem0 S.memψ).const_mul _)
      (S.ii_one_sub_rho_mul hQ S.mem0 S.memψ)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hPS := S.integral_rho_sin
  rw [lA, lB, greenRHSO, S.integral_cap_reflect hQ hR, S.integral_tailB_reflect hQ hR, hPS,
    ← hcore]
  ring

end SliceHyp

/-! ## The three slice integrals along the branch -/

/-- The cap integral `A(θ) = ∫_0^{θ-φ} ρ_β sin t (m - c_{β,1})`. -/
def capO (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..θ - (obtuseFivePhaseConstants θ).1,
    rhoB θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1 (armO θ) t * sin t *
      (Mid θ (armO θ) / 2 - Cb1 θ (armO θ) t)

/-- The `D`-tail integral `B(θ) = ∫_0^ψ (1 - ρ_β) sin t (m - E_{D,1})`. -/
def tailO (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(obtuseFivePhaseConstants θ).2.1,
    (1 - rhoB θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1 (armO θ) t) *
      sin t * (Mid θ (armO θ) / 2 - ED1 θ (armO θ) t)

/-- The half-core integral `C(θ) = ∫_{θ/2}^{θ-φ} -(q₂)' (m - q₁)`. -/
def coreO (θ : ℝ) : ℝ :=
  ∫ t in θ / 2..θ - (obtuseFivePhaseConstants θ).1,
    -(Ga θ (armO θ) t * sin (θ - t) - Fa θ (armO θ) t * sin t) *
      (Mid θ (armO θ) / 2 - Q1 θ (armO θ) t)

/-- **Green's formula for the cap integral** (Lemma 9.6.7 along the curve `c_β`; open
obligation). -/
def ObtuseCapGreen : Prop :=
  ∀ θ₀ ∈ Ioo (π / 2) θ₂, θ₀ ≠ θ₁ → DifferentiableAt ℝ obtuseFivePhaseConstants θ₀ →
    ∀ Y₁ Y₂ : ℝ → ℝ, IsObtuseCornerVariation θ₀ Y₁ Y₂ →
      HasDerivAt capO
        (∫ t in (0 : ℝ)..θ₀ - (obtuseFivePhaseConstants θ₀).1,
          rhoB θ₀ (obtuseFivePhaseConstants θ₀).1 (obtuseFivePhaseConstants θ₀).2.1 (armO θ₀) t *
            (midDotO θ₀ Y₁ / 2 * sin t + dotB Y₁ Y₂ t)) θ₀

/-- **Green's formula for the `D`-tail integral** (Lemma 9.6.7 along the curve `E_D`; open
obligation). -/
def ObtuseTailGreen : Prop :=
  ∀ θ₀ ∈ Ioo (π / 2) θ₂, θ₀ ≠ θ₁ → DifferentiableAt ℝ obtuseFivePhaseConstants θ₀ →
    ∀ Y₁ Y₂ : ℝ → ℝ, IsObtuseCornerVariation θ₀ Y₁ Y₂ →
      HasDerivAt tailO
        ((∫ t in (0 : ℝ)..(obtuseFivePhaseConstants θ₀).2.1,
          (1 - rhoB θ₀ (obtuseFivePhaseConstants θ₀).1 (obtuseFivePhaseConstants θ₀).2.1
            (armO θ₀) t) * (midDotO θ₀ Y₁ / 2 * sin t + dotB Y₁ Y₂ t)) +
          (Mid θ₀ (armO θ₀) / 2 - ED1 θ₀ (armO θ₀) (obtuseFivePhaseConstants θ₀).2.1) *
            deriv (fun θ => ED2 θ (armO θ) (obtuseFivePhaseConstants θ).2.1) θ₀) θ₀

/-- **Green's formula for the half-core integral** (Lemma 9.6.7 along the curve `q`; open
obligation). -/
def ObtuseCoreGreen : Prop :=
  ∀ θ₀ ∈ Ioo (π / 2) θ₂, θ₀ ≠ θ₁ → DifferentiableAt ℝ obtuseFivePhaseConstants θ₀ →
    ∀ Y₁ Y₂ : ℝ → ℝ, IsObtuseCornerVariation θ₀ Y₁ Y₂ →
      HasDerivAt coreO
        ((∫ t in θ₀ / 2..θ₀ - (obtuseFivePhaseConstants θ₀).1,
          (-(midDotO θ₀ Y₁ / 2) *
              (Ga θ₀ (armO θ₀) t * sin (θ₀ - t) - Fa θ₀ (armO θ₀) t * sin t) +
            Ga θ₀ (armO θ₀) t * dotA θ₀ Y₁ Y₂ t + Fa θ₀ (armO θ₀) t * dotB Y₁ Y₂ t -
            tan (θ₀ / 2) * Ga θ₀ (armO θ₀) t)) -
          (Mid θ₀ (armO θ₀) / 2 - Q1 θ₀ (armO θ₀) (θ₀ - (obtuseFivePhaseConstants θ₀).1)) *
            deriv (fun θ => Q2 θ (armO θ) (θ - (obtuseFivePhaseConstants θ).1)) θ₀ +
          (Mid θ₀ (armO θ₀) / 2 - Q1 θ₀ (armO θ₀) (θ₀ / 2)) *
            deriv (fun θ => Q2 θ (armO θ) (θ / 2)) θ₀) θ₀

/-- The inner corner at the middle time lies on the axis of symmetry: `x₀ = q₁(θ/2) = M / 2`
(Lemma 13.2.4(e)). -/
theorem Q1_half {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hc : cos (θ / 2) ≠ 0) :
    Q1 θ f (θ / 2) = Mid θ f / 2 := by
  have h := Y1_sub (θ := θ) hf (θ / 2)
  rw [show θ - θ / 2 = θ / 2 by ring] at h
  have ht : tan (θ / 2) * cos (θ / 2) = sin (θ / 2) := by
    rw [tan_eq_sin_div_cos]; field_simp
  rw [Q1, ht]
  linarith

section Branch

variable (po : ObtuseParameters) (hfv : FiveValidity)
include po hfv

/-- **`ObtuseGreenArea` from the Green formulas of the three slice integrals**: the area is
`2 A - 2 (B + C)` near `θ₀` (`SliceHyp.area_identity`), the end terms cancel by the junction
`E_D(ψ) = q(θ - φ)` along the branch and `q₁(θ/2) = m`, and the rest is `greenRHSO`
(`SliceHyp.pieces_eq`). -/
theorem obtuseGreenArea_of_pieces (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ)
    (hK : ObtuseCapGreen) (hT : ObtuseTailGreen) (hQ : ObtuseCoreGreen) : ObtuseGreenArea := by
  intro θ₀ hθ h1 hd Y₁ Y₂ hY
  obtain ⟨a, b, D⟩ := hσ θ₀ hθ.1 hθ.2
  have S := sliceHyp_branch po hfv hθ D
  obtain ⟨hsym₁, hsym₂⟩ := corner_symO po hfv hθ hY
  -- the area is `2 A - 2 (B + C)` near `θ₀`
  have heq : obtuseFiveArea =ᶠ[𝓝 θ₀] fun θ => 2 * capO θ - 2 * (tailO θ + coreO θ) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with θ hθ'
    obtain ⟨a', b', D'⟩ := hσ θ hθ'.1 hθ'.2
    exact ((sliceHyp_branch po hfv hθ' D').area_identity).symm
  -- the junction along the branch
  have hjE : (fun θ => ED2 θ (armO θ) (obtuseFivePhaseConstants θ).2.1) =ᶠ[𝓝 θ₀]
      fun θ => Q2 θ (armO θ) (θ - (obtuseFivePhaseConstants θ).1) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with θ hθ'
    obtain ⟨a', b', D'⟩ := hσ θ hθ'.1 hθ'.2
    exact D'.junction2
  have hdj := hjE.deriv_eq
  have hj1 := D.junction1
  have hcos : cos (θ₀ / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, S.h0],
    by linarith [pi_pos, S.hπ]⟩).ne'
  have hq := Q1_half (θ := θ₀) S.hf hcos
  have hder := ((hK θ₀ hθ h1 hd Y₁ Y₂ hY).const_mul 2).sub
    (((hT θ₀ hθ h1 hd Y₁ Y₂ hY).add (hQ θ₀ hθ h1 hd Y₁ Y₂ hY)).const_mul 2)
  refine (hder.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← S.pieces_eq hY.1 hY.2.1 hsym₁ hsym₂]
  simp only [armO] at hdj hj1 hq ⊢
  rw [hdj, hj1, hq]
  ring

/-- **`ObtuseFiveAreaDeriv` from the corner variation and the three Green formulas**
(proof of Theorem 13.6.5(a), Section 16.5.2, with Lemma 9.6.7 and (9.6)). -/
theorem obtuseFiveAreaDeriv_of_pieces (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ)
    (hC : ObtuseCornerVariation) (hK : ObtuseCapGreen) (hT : ObtuseTailGreen)
    (hQ : ObtuseCoreGreen) : ObtuseFiveAreaDeriv :=
  obtuseFiveAreaDeriv_of_green po hfv hσ hC (obtuseGreenArea_of_pieces po hfv hσ hK hT hQ)

end Branch

end AngledSofa.ObtuseMono
