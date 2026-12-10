import SofaProof.ObtuseMono.SliceArea
import SofaProof.ObtuseMono.Theta1Cont

/-!
# The area formula of the five-phase sofa (Theorem 13.6.3(e), Proposition 13.3.5, (13.4))

On the five-phase branch `π/2 < θ < θ₂`, the sofa `G_θ = sofaOfArm θ f`, `f = armO θ`, has area

  `|G_θ| = ∫_0^θ ρ_β (1 + cos t) dt`

with the density table (13.3) `ρ_β = rhoB θ φ ψ f` of Definition 13.3.1 (Theorem 13.6.3(e):
"`G_θ` is a pattern-I moving sofa with `G(θ) = |G_θ|` given by (13.4)").  This is the named
statement `ObtuseFiveAreaFormula` of `AreaSplit.lean`.

We instantiate the slice-area theorem `SliceHyp.volume_eq` (`SliceArea.lean`):

* `SigmaData` at the branch constants is the existing input `ObtuseSigma θ` (Theorem 13.5.4,
  field `obtuseSigma` of `ObtuseRest`);
* the tail velocity `E_D' = (1 - ρ_β) u_t` off the three breaks is `OSetup.hasDerivAt_ED1`,
  `OSetup.hasDerivAt_ED2` (Lemma 13.2.4(c)), where `OSetup` at the branch constants is
  `oSetup_branch` (from the validity conditions (P0), (P1) of Theorem 13.5.4); the density of
  `OSetup` is the reflected table `ρ_α(θ - t)` (`rhoT`), which equals `rhoB` off the breaks;
* `F > 0` on the core is `OSetup.Fa_pos`;
* `f(0) = f_I(0) = 1/s`, since the arm is `f_I` on phase I (`phaseI_of_root`); this is the
  initial value of an arm-length function (Definition 13.2.3).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa

/-- The reflected density table `ρ_α(θ - t)` of `OSetup` is `ρ_β(t)` off the breaks. -/
theorem rhoT_sub_eq_rhoB {θ φ ψ : ℝ} {f : ℝ → ℝ} (hφψ : φ ≤ ψ) (hψχ : ψ ≤ θ - φ) {t : ℝ}
    (h1 : t ≠ θ - φ) (h2 : t ≠ ψ) (h3 : t ≠ φ) :
    rhoT θ φ ψ f (θ - t) = rhoB θ φ ψ f t := by
  simp only [rhoT, rhoB, Ga_eq, sub_sub_cancel]
  rcases lt_or_gt_of_ne h3 with h | h
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos h]
  rcases lt_or_gt_of_ne h2 with h' | h'
  · rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith), if_neg (by linarith),
      if_pos h'.le]
  rcases lt_or_gt_of_ne h1 with h'' | h''
  · rw [if_neg (by linarith), if_pos (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_pos h''.le]
  · rw [if_pos (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]

section Branch

variable (po : ObtuseParameters)
include po

/-- **The slice hypotheses at the five-phase branch constants.** -/
theorem sliceHyp_branch (hfv : FiveValidity) {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) {a b : ℝ}
    (D : SigmaData θ (armO θ) (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1
      a b) :
    SliceHyp θ (armO θ) (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1 a b
      (OSetup.breaksD θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1) := by
  have OS := oSetup_branch po hfv hθ
  set φ := (obtuseFivePhaseConstants θ).1
  set ψ := (obtuseFivePhaseConstants θ).2.1
  have hb : ∀ t, t ∉ OSetup.breaksD θ φ ψ → t ≠ θ - φ ∧ t ≠ ψ ∧ t ≠ φ := fun t ht => by
    simp only [OSetup.breaksD, breaks, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or] at ht
    exact ⟨fun h => ht.1 (by rw [h]; ring), fun h => ht.2.1 (by rw [h]),
      fun h => ht.2.2 (by rw [h])⟩
  have hρ : ∀ t, t ∉ OSetup.breaksD θ φ ψ → rhoT θ φ ψ (armO θ) (θ - t) = rhoB θ φ ψ (armO θ) t :=
    fun t ht => rhoT_sub_eq_rhoB OS.hφψ.le OS.hψχ.le (hb t ht).1 (hb t ht).2.1 (hb t ht).2.2
  refine ⟨D, OS.breaksD_countable, OS.hφψ.le, OS.hψχ.le, fun t _ ht => ?_, fun t _ ht => ?_,
    fun t ht => OS.Fa_pos ht, ?_⟩
  · rw [← hρ t ht]; exact OS.hasDerivAt_ED1 ht
  · rw [← hρ t ht]; exact OS.hasDerivAt_ED2 ht
  · have hI := (phaseI_of_root (obtuseTriple_branch po hθ)).1 0 ⟨le_rfl, OS.hφ.le⟩
    have hs : sin θ ≠ 0 := OS.hs.ne'
    simp only [armO]
    rw [hI, fI, cos_zero, sin_zero]
    field_simp
    norm_num

/-- **Theorem 13.6.3(e), the area (13.4)**: on `(π/2, θ₂)` the area of the five-phase sofa is
`∫_0^θ ρ_β (1 + cos t)` (Proposition 13.3.5), from the niche-boundary data of
Theorem 13.5.4 (`ObtuseSigma`, the input `obtuseSigma`) and the validity conditions
(`FiveValidity`). -/
theorem obtuseFiveAreaFormula (hfv : FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ) : ObtuseFiveAreaFormula := by
  intro θ hθ
  obtain ⟨a, b, D⟩ := hσ θ hθ.1 hθ.2
  have S := sliceHyp_branch po hfv hθ D
  have hv := S.volume_eq
  have hnn : 0 ≤ obtuseFiveArea θ := by
    refine intervalIntegral.integral_nonneg S.h0.le fun t _ => mul_nonneg (S.rho_nonneg t) ?_
    linarith [neg_one_le_cos t]
  rw [volG, Gobtuse_eq_armO hθ.2, hv]
  exact ENNReal.toReal_ofReal hnn

end Branch

end AngledSofa.ObtuseMono
