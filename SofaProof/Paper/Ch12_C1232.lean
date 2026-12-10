import SofaProof.Assembly

/-!
# Corollary 12.3.2: admissibility at a full turn

**Corollary 12.3.2 (Admissibility at a full turn).** Every maximizing θ-cap `K*` satisfies
(WI) and the injectivity conditions (I1), (I2) of Definition 9.4.1. For `φ* < θ ≤ π/2` it also
satisfies (W) at the matched cut, so `K* ∈ K^i_θ`.

Conventions: `0 < θ ≤ π/2` (Chapter 12). A maximizing θ-cap is `Acute.IsMaxCapθ θ θ K` (a
θ-cap whose area functional `A(K) = |K| − |N(K)|` is maximal among θ-caps). (WI) is
`Acute.WIθ θ θ K`; (I1), (I2) are `Acute.InjCond θ K`; (W) is `Acute.WidthCond θ φ K`; and
`K^i_θ` is `Acute.IsInjCapθ θ φ K`. The matched cut is the cut `φ` of the solution of
Theorem 10.5.1, `(fivePhaseConstants θ).1`.

The argument was previously inlined in the proof of Proposition 12.4.1 (`Acute.prop1241_of`).
Here it is stated separately and proved unconditionally, from the proved inputs
`acuteParameters`, `acuteBoundsBelow`, `Acute.thm1231Defect` (Theorem 12.3.1),
`Acute.prop732_of Acute.prop732Sigma` (Proposition 7.3.2) and
`Acute.propA43_of acuteParameters.fiveUnique Acute.phaseCubicBound` (Proposition A.4.3).

## Proof (as printed)

The curvature bounds in Theorem 12.3.1 exclude atoms on `α([0, θ)) ∪ β((0, θ])`, giving (I1).
The arm bounds give (I2) and (WI). Finally `|K*| ≥ A(K*) = µ(θ) ≥ H(θ)` by Lemmas 5.6.1 and
12.2.2. Apply Proposition 10.3.1(b) with (W-bal) from Proposition A.4.3.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-- **Corollary 12.3.2**, first sentence: every maximizing θ-cap satisfies (WI), (I1) and (I2). -/
theorem cor1232_wi_inj {θ : ℝ} {K : Set ℝ²} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (hK : IsMaxCapθ θ θ K) : WIθ θ θ K ∧ InjCond θ K := by
  have hcb := hK.curvBounds Acute.thm1231Defect (Acute.prop732_of Acute.prop732Sigma) hθ0 hθ1
  exact ⟨hcb.wi hθ0 hθ1, hcb.injCond hθ0 hθ1⟩

/-- **Corollary 12.3.2**, second sentence: for `φ* < θ ≤ π/2` every maximizing θ-cap satisfies
(W) at the matched cut, so it lies in `K^i_θ`. -/
theorem cor1232_width {θ : ℝ} {K : Set ℝ²} (hφ : φStar < θ) (hθ1 : θ ≤ π / 2)
    (hK : IsMaxCapθ θ θ K) :
    WidthCond θ (fivePhaseConstants θ).1 K ∧ IsInjCapθ θ (fivePhaseConstants θ).1 K := by
  have pa := acuteParameters
  have ab := acuteBounds_of acuteParameters acuteBoundsBelow
  have hθ0 : 0 < θ := lt_trans (φStar_pos pa) hφ
  have hcb := hK.curvBounds Acute.thm1231Defect (Acute.prop732_of Acute.prop732Sigma) hθ0 hθ1
  obtain ⟨m, hm⟩ := isMovingSofa_G pa ab hθ0 hθ1
  have hvG := sofaConstant_eq_volume_G pa ab hθ0 hθ1
  have hfin : sofaConstant θ ≠ ⊤ := by
    rw [hvG]; exact (hm.isCompact hθ0 (by linarith [pi_pos])).measure_lt_top.ne
  have hA := areaθ_eq_toReal_of_isMaxCapθ hθ0 hθ1 hfin hK
  set φ := (fivePhaseConstants θ).1
  set ψ := (fivePhaseConstants θ).2.1
  set lam := (fivePhaseConstants θ).2.2
  have hsp : FivePhaseSpec θ φ ψ lam := fivePhaseSpec_fivePhaseConstants pa hφ hθ1
  have hφ0 : 0 < φ := hsp.1
  have hφ1 : φ < θ / 2 := hsp.2.1.trans hsp.2.2.1
  have hwidth : WidthCond θ φ K := by
    -- `|K| ≥ A(K) = µ(θ) ≥ H(θ)` and (W-bal), then Proposition 10.3.1(b)
    have e1 := hammersleyH_le_toReal hθ0 hθ1 hfin
    have e2 : areaθ θ θ K ≤ (volume K).toReal := sub_le_self _ ENNReal.toReal_nonneg
    have e3 := Acute.propA43_of acuteParameters.fiveUnique Acute.phaseCubicBound θ hφ hθ1 φ ψ
      lam hsp
    by_contra hnot
    have hvol := prop1031a θ φ K hθ0 hθ1 hφ0 hφ1 hcb.isCap hnot
    linarith
  exact ⟨hwidth, ⟨hcb.isCap, hcb.injCond hθ0 hθ1, hwidth⟩⟩

/-- **Corollary 12.3.2** (Admissibility at a full turn), both sentences. -/
theorem cor1232 {θ : ℝ} {K : Set ℝ²} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsMaxCapθ θ θ K) :
    WIθ θ θ K ∧ InjCond θ K ∧
      (φStar < θ → WidthCond θ (fivePhaseConstants θ).1 K ∧
        IsInjCapθ θ (fivePhaseConstants θ).1 K) :=
  ⟨(cor1232_wi_inj hθ0 hθ1 hK).1, (cor1232_wi_inj hθ0 hθ1 hK).2,
    fun hφ => cor1232_width hφ hθ1 hK⟩

end AngledSofa.Paper
