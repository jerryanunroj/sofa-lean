import SofaProof.PhiStar
import SofaProof.RightAngle.Bridge
import SofaProof.ThreePhase.Match
import SofaProof.ThreePhase.G3Mono
import SofaProof.FivePhase.Crossing
import SofaProof.FivePhase.HalfMoment
import SofaProof.FivePhase.Boundary
import SofaProof.Teardrop.Main
import SofaProof.OnePhase.Main
import SofaProof.Monotonicity.Main
import SofaProof.ThreeSofa.Main
import SofaProof.ThreeSofa.Distinct
import SofaProof.ThreeSofa.Params
import SofaProof.ThreeSofa.Assembly3
import SofaProof.ThreeSofa.Niche
import SofaProof.Acute.RotationBounds
import SofaProof.Theta3.Gap
import SofaProof.Obtuse.Main
import SofaProof.Obtuse.PatternII.Main
import SofaProof.Obtuse.PatternII.Visits
import SofaProof.Obtuse.PatternII.TearCap
import SofaProof.Obtuse.PatternII.Crossings
import SofaProof.Obtuse.PatternII.Thm1781
import SofaProof.Acute.Assembly
import SofaProof.Acute.Defect
import SofaProof.Acute.DensityConsequences
import SofaProof.Acute.Triples
import SofaProof.AcuteMono.RightValue
import SofaProof.AcuteMono.CutsZero
import SofaProof.FiveSofa.Area
import SofaProof.FiveSofa.Height
import SofaProof.FiveSofa.PhiBound
import SofaProof.FiveSofa.ObtuseMoves
import SofaProof.FiveSofa.SigmaFields
import SofaProof.FiveSofa.OInstance
import SofaProof.Acute.Interfaces
import SofaProof.AcuteMono.Reduce
import SofaProof.AcuteMono.Variation
import SofaProof.AcuteMono.GreenReduce
import SofaProof.AcuteMono.GreenSplit
import SofaProof.AcuteMono.Degenerate
import SofaProof.AcuteMono.Limits
import SofaProof.ObtuseFive.Assembly
import SofaProof.ObtuseFive.SignsGerver
import SofaProof.ObtuseFive.LamBound
import SofaProof.ObtuseFive.RootsClosedRed
import SofaProof.Monotonicity.RightLimit
import SofaProof.ObtuseMono.RightLimit
import SofaProof.FiveSofa.OValidity
import SofaProof.AcuteMono.TailGreen
import SofaProof.AcuteMono.CornerVar
import SofaProof.FiveSofa.BoundsLam
import SofaProof.FiveSofa.BoundsMain
import SofaProof.FiveSofa.MomentsBridge
import SofaProof.FiveSofa.MomentsLength
import SofaProof.ObtuseFive.FiveUniqueRed
import SofaProof.ObtuseFive.NoObtuseRight
import SofaProof.ObtuseFive.LocalBranchRed
import SofaProof.ObtuseFive.InterfaceRed2
import SofaProof.ObtuseFive.JacobianO
import SofaProof.ObtuseFive.PivotMoment
import SofaProof.ObtuseFive.PivotPhase
import SofaProof.ObtuseFive.ExclDiag
import SofaProof.ObtuseFive.ExclZero
import SofaProof.ObtuseFive.ExclTheta2
import SofaProof.ObtuseFive.GSimpleH
import SofaProof.ObtuseFive.GSimpleFinal
import SofaProof.ObtuseFive.PivotCrossing
import SofaProof.ObtuseFive.Theta2None1
import SofaProof.ObtuseFive.PivotIface5
import SofaProof.ObtuseFive.PivotIfaceO
import SofaProof.ObtuseFive.PivotSlope2
import SofaProof.ObtuseFive.RegEnd5
import SofaProof.FiveSofa.GapMain
import SofaProof.Obtuse.PatternI.Thm1982
import SofaProof.Obtuse.PatternI.Cor1976
import SofaProof.Obtuse.PatternI.Thm1974Proof
import SofaProof.Obtuse.PatternI.Lem1971
import SofaProof.Obtuse.PatternI.Thm2094
import SofaProof.Obtuse.PatternI.TareaThetaC
import SofaProof.Obtuse.PatternI.Lem1433
import SofaProof.Obtuse.PatternI.Ch20Lem2012a
import SofaProof.Obtuse.PatternI.Ch20Lem2011b
import SofaProof.Obtuse.PatternI.Ch20Lem2012b
import SofaProof.Obtuse.PatternI.Ch20Floor
import SofaProof.Obtuse.PatternI.Ch20Ext
import SofaProof.Obtuse.PatternI.W2092Lim
import SofaProof.Obtuse.PatternI.W2092Struct
import SofaProof.Obtuse.PatternI.W2092Rev
import SofaProof.Obtuse.PatternI.R2093Main
import SofaProof.Obtuse.PatternI.Ch20Lem2065
import SofaProof.Obtuse.PatternI.Ch20Overlap
import SofaProof.Obtuse.PatternI.S2088
import SofaProof.Obtuse.PatternI.C2071
import SofaProof.Obtuse.PatternI.C2076Props
import SofaProof.Obtuse.PatternI.S1961PhiG
import SofaProof.Obtuse.PatternI.S1931Fam
import SofaProof.Obtuse.PatternI.S1931Main
import SofaProof.Obtuse.PatternI.S1959Main
import SofaProof.Obtuse.PatternI.S1957Two
import SofaProof.Obtuse.PatternI.C2077Refl
import SofaProof.FiveSofa.L1621LemMain
import SofaProof.Obtuse.PatternI.S1931TailsFam
import SofaProof.FiveSofa.L1621Ph2
import SofaProof.Obtuse.PatternI.C2077Prop2072
import SofaProof.Obtuse.PatternI.C2031Sel
import SofaProof.Obtuse.PatternI.C2087V2
import SofaProof.Obtuse.PatternI.C2077SurvFloor
import SofaProof.Obtuse.PatternI.S1931ValueFam
import SofaProof.Obtuse.PatternI.S1957Kern
import SofaProof.Obtuse.PatternI.C2077Contact
import SofaProof.Obtuse.PatternI.C2063Side
import SofaProof.Obtuse.PatternI.S1948Main
import SofaProof.Obtuse.PatternI.S1959StepChord
import SofaProof.Obtuse.PatternI.C2076Exp2023Main
import SofaProof.Obtuse.PatternI.C2076Lem2022
import SofaProof.Obtuse.PatternI.C2076Lem2021
import SofaProof.Obtuse.PatternI.S1959StepHeight
import SofaProof.Obtuse.PatternI.C2078DispGeo
import SofaProof.Obtuse.PatternI.C2073
import SofaProof.Obtuse.PatternI.C2062Main
import SofaProof.Obtuse.PatternI.C2063LayOut
import SofaProof.Obtuse.PatternI.C2063LayIn
import SofaProof.Obtuse.PatternI.S1959Lem1954c
import SofaProof.Obtuse.PatternI.S1959Lem1952
import SofaProof.Obtuse.PatternI.S1911Eq1913
import SofaProof.Obtuse.PatternI.S1911Lem1911
import SofaProof.Obtuse.PatternI.S1911Contact
import SofaProof.Obtuse.PatternI.S1959Fix
import SofaProof.Obtuse.PatternI.S1959O
import SofaProof.Obtuse.PatternI.S1955Main
import SofaProof.Obtuse.PatternI.S1959Cor1953
import SofaProof.FiveSofa.L1623Loss
import SofaProof.FiveSofa.L1621Asm
import SofaProof.FiveSofa.L1621Kernel
import SofaProof.FiveSofa.L1621Cheb
import SofaProof.FiveSofa.L1621Bridge
import SofaProof.Obtuse.PatternI.C2087
import SofaProof.Obtuse.PatternI.C2076Thm2075
import SofaProof.Obtuse.PatternI.C2076Prop2067
import SofaProof.Obtuse.PatternI.C2076Area2052
import SofaProof.Obtuse.PatternI.C2076Lem2066
import SofaProof.Obtuse.PatternI.C2076Thm2063
import SofaProof.Obtuse.PatternI.C2076Prop2031
import SofaProof.Obtuse.PatternI.C2076Thm2023
import SofaProof.Obtuse.PatternI.C2076Cap2023
import SofaProof.Obtuse.PatternI.C2076Usc2023
import SofaProof.Obtuse.PatternI.C2076Thm2042Main
import SofaProof.Obtuse.PatternI.Ch20ThetaPlusBounds
import SofaProof.Obtuse.PatternI.P2086Main
import SofaProof.Obtuse.PatternI.P2086Est4
import SofaProof.Obtuse.PatternI.P2086Core1
import SofaProof.Obtuse.PatternI.P2086End3
import SofaProof.Obtuse.PatternI.C2076ArmsMain
import SofaProof.Obtuse.PatternI.W2092GMain
import SofaProof.Obtuse.PatternI.W2092GStrictFive
import SofaProof.Obtuse.PatternI.W2092GRegMain
import SofaProof.Obtuse.PatternI.Ch20SinThetaC
import SofaProof.Obtuse.PatternI.R2093CMain
import SofaProof.Obtuse.PatternI.R2093CFive
import SofaProof.Obtuse.PatternI.Ch20Thm2094
import SofaProof.Obtuse.PatternI.Ch20Lem2064
import SofaProof.Obtuse.PartialII.Thm1852
import SofaProof.Obtuse.PartialII.PsiK
import SofaProof.Obtuse.PatternII.LossRescaleMain
import SofaProof.ObtuseFive.SwitchRed
import SofaProof.ObtuseFive.LateObtuseRed
import SofaProof.Obtuse.GobtuseMem
import SofaProof.Obtuse.PartialII.EndRadius
import SofaProof.Obtuse.PartialII.Translate
import SofaProof.Obtuse.PartialII.Lem1822
import SofaProof.Obtuse.PartialII.Thm1834
import SofaProof.Obtuse.PatternII.Identity
import SofaProof.Obtuse.PatternII.ReducedHeight
import SofaProof.Obtuse.Classify
import SofaProof.Acute.RotationCorner
import SofaProof.Acute.RotationHammersley
import SofaProof.Acute.PropA43
import SofaProof.Acute.PhaseCubic
import SofaProof.Acute.FiveCapIsCap
import SofaProof.Acute.UniqMain
import SofaProof.Acute.Uniq2Reg
import SofaProof.Acute.Uniq2Side
import SofaProof.Acute.Uniq2Rigid
import SofaProof.Acute.SideLimit
import SofaProof.Acute.P723Main
import SofaProof.Acute.FiveTailsProof
import SofaProof.Acute.BalCrit
import SofaProof.Acute.Conc96Main
import SofaProof.Acute.Conc96Quad
import SofaProof.Acute.Conc96Rigid
import SofaProof.Acute.Eq12One
import SofaProof.Acute.Eq12Five
import SofaProof.Acute.Eq12Defect
import SofaProof.Acute.Eq12PenDefect
import SofaProof.Acute.AleQ
import SofaProof.Acute.Lem953
import SofaProof.Acute.Lem952
import SofaProof.Acute.Thm931
import SofaProof.Acute.PolyMirror
import SofaProof.Acute.Thm1041Max
import SofaProof.ObtuseMono.FiveAnti
import SofaProof.ObtuseMono.Theta1Cont
import SofaProof.ObtuseMono.Theta2Limit
import SofaProof.ObtuseMono.VarSplit
import SofaProof.ObtuseMono.ConstDiff
import SofaProof.ObtuseMono.AreaSplit
import SofaProof.ObtuseMono.AreaFormula
import SofaProof.ObtuseMono.AreaDerivPieces
import SofaProof.ObtuseMono.AreaDeriv2Green
import SofaProof.ObtuseMono.ClusterTheta2

/-!
# Assembly with the proved components plugged in

`SofaStatement.Assembly.fullStatement_of_components` proves `FullStatement` from seven inputs.
This file discharges the components proved in the library and states the others as explicit
hypotheses; `SofaProof/Final.lean` discharges those.

Proved and used here:
* `GerverParameters` (`gerverParameters`);
* `AcuteParameters.phiUnique` (`phiStar_existsUnique`, Lemma 8.6.1);
* the right-angle instance of `AcuteBounds.five` (Baek's theorem via sofa-formal);
* `ObtuseParameters.threeUnique` (`threePhase_existsUnique`, Theorem 13.6.1(a));
* `ObtuseParameters.secondUnique` (`theta2_existsUnique`, Theorem 13.6.1(b));
* `AcuteParameters.admissible`; `ObtuseBounds.tearMoves` (`Teardrop.tearMoves`);
* `ObtuseBounds.tearArea` (`Teardrop.obtuseBounds_tearArea'`, Theorem 14.1.3);
* the one-phase sofa moves and has area `A₁ θ` (`OnePhase.onePhaseSofa_spec`);
* the acute five-phase sofa moves, given Proposition A.5.1 (`FiveSofa.fivePhaseSofa_isMovingSofa`);
* Corollary 22.2.1 on (0, φ*] and [θc, π) (`Monotonicity.monotonicity_of_branches`; A₁ decreasing,
  Lemma 14.3.2) and on [θ₂, θc] (`hG3_of`, from Theorem 13.6.1(e)).
-/

noncomputable section
namespace AngledSofa
open Real MeasureTheory

/-- The five-phase parameter claims of `AcuteParameters`. -/
def AcuteFiveParameters : Prop :=
  (∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → ∃! c, acuteTriple θ c) ∧
  (∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam,
    GerverTypeRoot θ φ ψ lam → FivePhaseSpec θ φ ψ lam)

/-- **`AcuteFiveParameters`**, from Appendix A: Lemma A.2.1 (`FivePhase.upwardCrossing`) with its
Step 3 (`FivePhase.stepThree`) and Step 4 (`FivePhase.halfMoment_of_phiStar`), Section A.3
(`FivePhase.boundarySign_of_phiStar`), and the clause `admissible`. -/
theorem acuteFiveParameters : AcuteFiveParameters :=
  have p := FivePhase.acuteParameters_of_appendixA' phiStar_existsUnique
    (fun θ h₀ h₁ => zeta_neg_of_gt θ h₀ h₁)
    (fun _ h₀ h₁ => FivePhase.stepThree (φStar_pos'.trans h₀) h₁)
    (FivePhase.halfMoment_of_phiStar phiStar_existsUnique (fun θ h₀ h₁ => zeta_neg_of_gt θ h₀ h₁))
    (FivePhase.boundarySign_of_phiStar phiStar_existsUnique)
    (fun _ h₀ h₁ => FivePhase.upwardCrossing (φStar_pos'.trans h₀) h₁)
  ⟨p.fiveUnique, p.admissible⟩

theorem acuteParameters_of (h : AcuteFiveParameters) : AcuteParameters :=
  ⟨phiStar_existsUnique, h.1, h.2⟩

/-- **`AcuteParameters`**, unconditionally (Lemma 8.6.1, Proposition 10.5.2, Appendix A). -/
theorem acuteParameters : AcuteParameters := acuteParameters_of acuteFiveParameters

/-- `AcuteBounds` without its right-angle instance and without the proved one-phase
construction (open obligation). `oneUpper` is the upper bound μ(θ) ≤ A₁(θ) of Part II (Theorem 8.1.2
made unconditional in Chapters 9–12); the one-phase sofa moves and has area `A₁ θ` by
`OnePhase.onePhaseSofa_spec` (Theorem 8.1.3). -/
structure AcuteBoundsBelow : Prop where
  /-- Theorem 9.6.2 (the second variation is nonpositive: Q_θ(P) + Q_θ(P*) ≤ Q_mix(P, P*) on
  L_θ). With the proved Proposition 9.6.5 and quadraticity along segments
  (`Acute.Conc96.Qmix_sub_two_mul_Qθ`, `Qθ_mix_expand`) it gives Theorem 9.6.4 with Proposition
  9.6.5 (`Acute.Conc96.thm964Prop965_of_thm962Nonneg`); with the proved Corollary 9.6.6 that gives the
  balance criterion of Chapter 9 (`Acute.ch9BalanceCriterion_of`), and with the proved (S1)–(S4) of Section 10.6 (injectivity `Acute.fiveInjCap`, from
  (I1), (I2) `Acute.fiveInjCond` and the width condition `Acute.fiveWidth`; contact lengths and
  balance `Acute.fiveContactBalance`, from the tails `Acute.fiveTails`) it gives Theorem 10.4.1,
  maximality (`Acute.thm1041Max_of`). The value of Theorem 10.4.1 is proved
  (`Acute.thm1041Value_of Acute.fiveQValue`). -/
  thm962Nonneg : Acute.Conc96.Thm962Nonneg

/-- `AcuteBoundsBelow` holds: Theorem 9.6.2 is proved (`Acute.Conc96.thm962Nonneg`, from the
polarized sum-of-squares identity of Proposition 9.6.1, `Acute.Conc96.two_mul_Qmix_sub`). -/
theorem acuteBoundsBelow : AcuteBoundsBelow := ⟨Acute.Conc96.thm962Nonneg⟩

/-- μ(θ) = A₁(θ) for θ ≤ φ* (Section 12.1(a)), from the Part II assembly (`Acute.oneUpper_of`). -/
theorem AcuteBoundsBelow.oneUpper (b : AcuteBoundsBelow) :
    ∀ θ : ℝ, 0 < θ → θ ≤ φStar → sofaConstant θ = ENNReal.ofReal (A₁ θ) :=
  Acute.oneUpper_of Acute.thm654 (Acute.prop732_of Acute.prop732Sigma)
    (Acute.sofaConstantLeArea_of' Obtuse.lem321 Acute.lemma561Cap Acute.cornerStep)

/-- μ(θ) = |G_θ| for φ* < θ < π/2 (Section 12.1), from the Part II assembly
(`Acute.fiveUpper_of`). -/
theorem AcuteBoundsBelow.fiveUpper (b : AcuteBoundsBelow) :
    ∀ θ : ℝ, φStar < θ → θ < π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
      sofaConstant θ = volume (fivePhaseSofa θ φ ψ lam) :=
  Acute.fiveUpper_of Acute.thm654 (Acute.prop732_of Acute.prop732Sigma)
    (Acute.sofaConstantLeArea_of' Obtuse.lem321 Acute.lemma561Cap Acute.cornerStep) Acute.lemma561Cap
    (Acute.propA43_of acuteParameters.fiveUnique Acute.phaseCubicBound) Acute.thm947 (Acute.thm954_of Acute.Tails.lemma952R Acute.Tails.lemma952L Acute.Core.lemma953)
    (Acute.thm1041Max_of (Acute.ch9BalanceCriterion_of (Acute.Conc96.thm964Prop965_of_thm962Nonneg b.thm962Nonneg)) Acute.thm947 Acute.fiveInjCap Acute.fiveContactBalance)
    (Acute.thm1041Value_of Acute.fiveQValue)

/-- **Proposition A.5.1** (weakened to `≤ 1` on the core) for every five-phase tuple, from the
bound `sin θ · φ < (1 − cos θ)/16` of Theorem 10.5.1 (`FiveSofa.fiveHeight_of_bound`), carried to
every root by uniqueness (Proposition 10.5.2). -/
theorem fiveHeight_of_thm1051 (pa : AcuteParameters) (h : Acute.Thm1051Bounds) :
    ∀ θ : ℝ, φStar < θ → θ < π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
      FiveSofa.FiveHeight θ φ ψ lam := by
  intro θ h₀ h₁ φ ψ lam hs
  obtain ⟨φ', ψ', lam', hr, -, -, hb, -⟩ := h θ h₀ h₁.le
  obtain ⟨c, -, hu⟩ := pa.fiveUnique θ h₀ h₁.le
  have e₁ : (φ, ψ, lam) = c := hu (φ, ψ, lam) hs.root
  have e₂ : (φ', ψ', lam') = c := hu (φ', ψ', lam') hr
  have e : φ = φ' := congrArg Prod.fst (e₁.trans e₂.symm)
  subst e
  exact FiveSofa.fiveHeight_of_bound h₀ h₁ hs hb

/-- The right-angle instance of `AcuteBounds.five`, from Baek's theorem. -/
theorem acuteBounds_five_pi_div_two (pa : AcuteParameters) :
    ∃ φ ψ lam, FivePhaseSpec (π / 2) φ ψ lam ∧
      (∃ m, IsMovingSofa (π / 2) (fivePhaseSofa (π / 2) φ ψ lam) m) ∧
      sofaConstant (π / 2) = volume (fivePhaseSofa (π / 2) φ ψ lam) := by
  have hlt := φStar_lt_pi_div_two pa
  have hG : fivePhaseSofa (π / 2) (fivePhaseConstants (π / 2)).1 (fivePhaseConstants (π / 2)).2.1
      (fivePhaseConstants (π / 2)).2.2 = GerverFormula.sofa := by
    rw [← G_of_lt hlt]; exact Bridge.G_eq_gerverFormula pa gerverParameters
  refine ⟨_, _, _, fivePhaseSpec_fivePhaseConstants pa hlt le_rfl, ?_, ?_⟩
  · rw [hG]; exact RightAngle.isMovingSofa_gerverFormula_sofa
  · rw [hG]; exact RightAngle.sofaConstant_pi_div_two_eq_volume_gerverFormula_sofa

theorem acuteBounds_of (pa : AcuteParameters) (b : AcuteBoundsBelow) : AcuteBounds where
  one θ h₀ h₁ :=
    ⟨(OnePhase.onePhaseSofa_spec θ h₀ h₁).1, (OnePhase.onePhaseSofa_spec θ h₀ h₁).2,
      b.oneUpper θ h₀ h₁⟩
  five θ h₀ h₁ := by
    rcases h₁.lt_or_eq with h | rfl
    · obtain ⟨c, hc, -⟩ := pa.fiveUnique θ h₀ h₁
      have hs := pa.admissible θ h₀ h₁ c.1 c.2.1 c.2.2 hc
      exact ⟨c.1, c.2.1, c.2.2, hs,
        (FiveSofa.fivePhaseSofa_isMovingSofa ((φStar_pos'.trans h₀)) h hs
          (FiveSofa.fiveHeight_of_spec θ h₀ h _ _ _ hs)),
        b.fiveUpper θ h₀ h _ _ _ hs⟩
    · exact acuteBounds_five_pi_div_two pa

/-- `ObtuseParameters` without the proved parts (open obligation). Proved: `threeUnique`
(Theorem 13.6.1(a)), `secondUnique` (Theorem 13.6.1(b)), `crossingUnique`, θ₂ < θc and θc < π
(Theorem 13.6.5(b), from the strict decrease of G₃, Theorem 13.6.1(e): `g3StrictAnti`). -/
structure ObtuseParametersRest : Prop where
  fiveUnique : ∀ θ ∈ Set.Ico (π / 2) θ₂, ∃! c, obtuseTriple θ c
  branch : IsGerverBranch obtuseFivePhaseConstants
  firstUnique : ∃! x, Theta1Spec x
  before : ∀ θ ∈ Set.Ico (π / 2) θ₁, (obtuseFivePhaseConstants θ).2.1 < θ / 2
  after : ∀ θ ∈ Set.Ioo θ₁ θ₂, θ / 2 < (obtuseFivePhaseConstants θ).2.1
  order₁ : π / 2 < θ₁ ∧ θ₁ < θ₂

theorem obtuseParameters_of (h : ObtuseParametersRest) : ObtuseParameters :=
  ⟨threePhase_existsUnique, theta2_existsUnique, h.fiveUnique, h.branch, h.firstUnique, h.before,
    h.after, thetaC_existsUnique ThreePhaseMatch.g3StrictAnti,
    ⟨h.order₁.1, h.order₁.2, θ₂_lt_θc' ThreePhaseMatch.g3StrictAnti, θc_lt_pi' ThreePhaseMatch.g3StrictAnti⟩⟩

/-- The inputs of Theorem 13.6.3 (Chapter 16), as named in `SofaProof/ObtuseFive/Assembly.lean`;
all are now proved (`obtuseFiveInputs`).
Proved and used: no Gerver-type root with L = H_max = θ₂/2 (Section 16.4.3, `FiveSofa.gerverLengthGap`,
by a direct numerical exclusion, `GapPoly.lean`, `GapMain.lean`), which with the implicit function
theorem at every root and compactness gives L ≤ H_max by continuation from the right angle
(`FiveSofa.gerverLengthBound_of`) and with Lemma 13.4.2 the moment bounds of Lemma 16.1.2
(`FiveSofa.fiveBoundsMainAll_of_gap`), then `v < 5/3`, `2 ≤ λ < 11/4` and (P0)–(P4) of Theorem
13.5.4 (`FiveSofa.fiveValidity_of`); and the regularized endpoint at θ₂ (Section 16.4.1 with the
one-sided implicit function theorem of Section 16.4.3; `ObtuseFive.regularizedEndθ₂`,
`RegEnd*.lean`), which with uniqueness gives Theorem 13.6.3(c),(d) (`lateObtuse_of_regEnd`) and
the limit of the obtuse branch at θ₂⁻ (`obtuseBranchEndθ₂_of_regEnd`). -/
structure ObtuseFiveInputs : Prop

/-- All inputs of Chapter 16 are proved: the gain inequality (16.21) at the interface follows from
Lemma 16.2.1, (16.22), (16.23), the X endpoint formula, (16.13) and (16.8)
(`FiveSofa.L1621.gainAtInterface_of`, with `lem1621`, `chord1622`, `phase1623`,
`L1621LemMain.lean`, `L1621Ph2.lean`). -/
theorem obtuseFiveInputs : ObtuseFiveInputs := ⟨⟩

/-- Lemma 16.4.2: the Jacobian of the Gerver-type system is nonsingular at every root (proved,
`ObtuseFive.gerverSimple`, from the test of Lemma A.2.1 at every Gerver root,
`ObtuseFive.gerverCrossingTest'`, `GSimple*.lean`). -/
theorem ObtuseFiveInputs.gerverSimple (_h : ObtuseFiveInputs) : ObtuseFive.GerverSimple :=
  ObtuseFive.gerverSimple

/-- The Jacobian condition for the obtuse-type system (Section 16.4.1): the phase and moment pivots
and Lemma 16.4.1 (S_L > 0, `ObtuseFive.crossingO`), all proved. -/
theorem ObtuseFiveInputs.obtuseSimple (_h : ObtuseFiveInputs) : ObtuseFive.ObtuseSimple :=
  ObtuseFive.obtuseSimple

/-- Section 16.4.3's compactness, from Lemma 16.4.2 (second statement) and the regularized
endpoint of Section 16.4.1 (both proved). -/
theorem ObtuseFiveInputs.closed (_h : ObtuseFiveInputs) : ObtuseFive.RootsClosed :=
  ObtuseFive.rootsClosed_of_excl ObtuseFive.gerverDiagExcl ObtuseFive.zeroLengthExcl

/-- The implicit function theorem at every root (`ObtuseFive.localBranch_of`). -/
theorem ObtuseFiveInputs.branch (h : ObtuseFiveInputs) : ObtuseFive.LocalBranch :=
  ObtuseFive.localBranch_of h.gerverSimple h.obtuseSimple
    (ObtuseFive.interfaceBranch_of (ObtuseFive.interfaceTransversal_of
      (ObtuseFive.interfaceTransversal'_of_gap
        (FiveSofa.L1623.interfaceGapCrossingO_of_gain (FiveSofa.L1621.gainAtInterface_of FiveSofa.L1621.lem1621 FiveSofa.L1621.endpointFormula1621 FiveSofa.L1621.cheb1613 FiveSofa.L1621.chord1622
          FiveSofa.L1621.phase1623 FiveSofa.L1621.kLmL1608)))))

/-- Lemma 16.1.2 at every root (`FiveSofa.fiveBoundsMainAll_of_gap`, `fiveBoundsCoreAll_of_main`,
`fiveBoundsAll_of_core`). -/
theorem ObtuseFiveInputs.fiveBoundsAll (h : ObtuseFiveInputs) : FiveSofa.FiveBoundsAll :=
  FiveSofa.fiveBoundsAll_of_core (FiveSofa.fiveBoundsCoreAll_of_main
    (FiveSofa.fiveBoundsMainAll_of_gap h.branch h.closed FiveSofa.gerverLengthGap))

/-- Theorem 13.6.3(b) from the inputs. -/
theorem ObtuseFiveInputs.unique (h : ObtuseFiveInputs) : ObtuseFive.FiveUnique :=
  ObtuseFive.fiveUnique_of acuteParameters ObtuseFive.noObtuseAtRightAngle h.branch h.closed

theorem ObtuseFiveInputs.switch (h : ObtuseFiveInputs) : ObtuseFive.SwitchCrossing :=
  ObtuseFive.switchCrossing_of h.unique
    (ObtuseFive.switchTransversal_of h.unique
      (ObtuseFive.interfaceTransversal_of
      (ObtuseFive.interfaceTransversal'_of_gap
        (FiveSofa.L1623.interfaceGapCrossingO_of_gain (FiveSofa.L1621.gainAtInterface_of FiveSofa.L1621.lem1621 FiveSofa.L1621.endpointFormula1621 FiveSofa.L1621.cheb1613 FiveSofa.L1621.chord1622
          FiveSofa.L1621.phase1623 FiveSofa.L1621.kLmL1608)))))

theorem ObtuseFiveInputs.late (h : ObtuseFiveInputs) : ObtuseFive.LateObtuse :=
  ObtuseFive.lateObtuse_of_regEnd h.unique ObtuseFive.regularizedEndθ₂

/-- Theorem 13.6.3 from its open inputs (`ObtuseFive.obtuseFiveClauses`). -/
theorem obtuseParametersRest_of (h : ObtuseFiveInputs) : ObtuseParametersRest :=
  have c := ObtuseFive.obtuseFiveClauses acuteParameters h.unique
    ObtuseFive.fiveSigns ObtuseFive.lamBoundsWeak
    h.closed h.switch
    h.late
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩

theorem θc_le_β (po' : ObtuseParametersRest) : θc ≤ Theta3.β :=
  (Theta3.θc_lt_β' ThreePhaseMatch.g3StrictAnti).le

/-- The steps of Proposition 19.5.9 (Section 19.5), now all proved (`sec1959Inputs`),, for `π/2 < θ ≤ θ_c`, at the reference
cut `φ_G` where a cut appears. `prop1959_of` (`S1959Main.lean`) assembles them with the proved
Lemmas 19.1.1 (`lem1911`), 19.5.2 (`lem1952_of`, `eq1913`), 19.5.4(a) and Corollary 19.5.3
(`cor1953`), and Lemma 19.5.5 at `φ_G` (`phiGFacts1959_of`, from Theorem 13.6.3(b) and Lemma
16.1.2, supplied by `ObtuseRest.phiGFacts`). -/
structure Sec1959Inputs : Prop

/-- All steps of Proposition 19.5.9 are proved: the chord points of the fixed-cut step
(`Obtuse.PatternI.chordE1959`, `S1959StepChord.lean`) and the corner height of the upper-overlap
step (`Obtuse.PatternI.height1959`, `S1959StepHeight.lean`). -/
theorem sec1959Inputs : Sec1959Inputs := ⟨⟩

theorem θ_lt_pi_of_le_θc {θ : ℝ} (h2 : θ ≤ θc) : θ < π :=
  h2.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)

/-- Lemma 19.5.4(b) from Lemma 19.1.1 and the floor-vertex contacts. -/
theorem Sec1959Inputs.lem1954b (h : Sec1959Inputs) : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc →
    Obtuse.PatternI.Lem1954b θ := fun θ h1 h2 =>
  Obtuse.PatternI.lem1954b_of h1 (θ_lt_pi_of_le_θc h2)
    (Obtuse.PatternI.lem1911 θ h1 h2) (Obtuse.PatternI.contactV1954 θ h1 h2)

/-- Lemma 19.5.4(c) from Lemma 19.1.1, Lemma 19.5.4(b) and Corollary 19.5.3. -/
theorem Sec1959Inputs.lem1954c (h : Sec1959Inputs) : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc →
    Obtuse.PatternI.Lem1954c θ := fun θ h1 h2 =>
  Obtuse.PatternI.lem1954c_of h1 (θ_lt_pi_of_le_θc h2)
    (Obtuse.PatternI.lem1911 θ h1 h2) (h.lem1954b θ h1 h2) (Obtuse.PatternI.cor1953 h1 h2)

/-- Proposition 19.5.9 at `φ_G` from its named steps (`Obtuse.PatternI.prop1959_of`), given
Lemma 19.5.5 at `φ_G`. -/
theorem Sec1959Inputs.prop1959 (h : Sec1959Inputs)
    (hφ : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → Obtuse.PatternI.PhiGFacts1959 θ (Obtuse.PatternI.phiG θ)) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc →
    Obtuse.PatternI.Prop1959 θ (Obtuse.PatternI.phiG θ) := fun θ h1 h2 =>
  have h52 := Obtuse.PatternI.lem1952_of h1 (θ_lt_pi_of_le_θc h2) (Obtuse.PatternI.eq1913 θ h1 h2)
  Obtuse.PatternI.prop1959_of h1 (θ_lt_pi_of_le_θc h2)
    (hφ θ h1 h2) (Obtuse.PatternI.thm1948O_of h1 (θ_lt_pi_of_le_θc h2) (Obtuse.PatternI.lem1911 θ h1 h2)) h52 (Obtuse.PatternI.cor1953 h1 h2)
    (h.lem1954b θ h1 h2) (h.lem1954c θ h1 h2) (Obtuse.PatternI.S1957.prop1957_of h1 (θ_lt_pi_of_le_θc h2) (Obtuse.PatternI.S1957.kernel1958 θ h1 h2))
    (Obtuse.PatternI.step1959O_of h1 (θ_lt_pi_of_le_θc h2) h52 (Obtuse.PatternI.height1959 θ h1 h2))
    (Obtuse.PatternI.step1959Fix_of h1 (θ_lt_pi_of_le_θc h2) (Obtuse.PatternI.lem1911 θ h1 h2)
      (Obtuse.PatternI.contactV1954 θ h1 h2) (h.lem1954b θ h1 h2) (Obtuse.PatternI.cor1953 h1 h2)
      (Obtuse.PatternI.chordE1959 θ h1 h2))

/-- The inputs of Theorem 20.9.4 (`Obtuse.PatternI.thm2094_of_ch20`): none remain open. Theorem 20.6.3
is proved from Lemma 20.6.2 (`C2076.lem2062`) and the two layer bounds of its proof
(`C2076.L2063.layerOut2063`, `C2076.L2063.layerIn2063`), and the reference cut of Chapter 19 is proved
(`Obtuse.PatternI.exists_refCut_of` with `sec1959Inputs.prop1959`).
Proved: Proposition 20.9.1 (`Obtuse.PatternI.reg2091_of`), hence the facts on `G_θ`
(`gobtuseFacts_of`); the strict apex inequalities (`Obtuse.PatternI.apexStrict2092_of`), hence the location of
the apices and the last sentence of Lemma 20.9.2; the bound 2/3 < sin θc of (15.27) (`Obtuse.PatternI.two_thirds_lt_sin_θc`), hence the
overlap bound of Lemma 20.6.4 (`Obtuse.PatternI.lem2064overlap_of`), Lemma 20.9.3 from the contacts of `G_θ` (`Obtuse.PatternI.lem2093_of_five`, contacts proved for
both families, `R2093.gContacts_three`, `R2093.gContacts_five`), the strict reverse
inequality for `G_θ` from the apices (`gReverse2092_of`), Lemma 20.6.5 (the raised set S_ε ∈ S_I,
`Obtuse.PatternI.lem2065feas_of`), the witness step of the compactness argument in
the proof of Theorem 20.9.4 (a Hausdorff limit of other maximizers is not a translate of `G_θ`,
`Obtuse.PatternI.extLimit2094_of`, `W2092Lim.lean`), the rest of Lemma 20.6.4 (`Obtuse.PatternI.lem2065_of`), Lemma 20.1.1
(`Obtuse.PatternI.lem2011b`, `hcontr_mem_relaxed`), Lemma 20.1.2 (`lem2012a`, `lem2012b`), the
floor point of `G_θ` (Proposition 13.3.5, `gobtuse_floor`), the rest of the compactness step
(`ext2094_of`), the improvement step with renormalization (`step2065_of`), the gap-closing map,
the normalization and the extremal contradiction (`SofaProof/Obtuse/PatternI/`). -/
structure Thm2094Inputs : Prop where

/-- The remaining obtuse inputs (all proved, `ObtuseRestInputs.toRest` with `obtuseRestInputs`): the conclusions of Proposition 13.3.5 for the
three-phase sofa, the motion of the obtuse five-phase sofa, `G_θ ∈ S_I`, the strict decrease of the five-phase
area (Theorem 13.6.5(a)), and the
named results of Chapters 3 and 17–20 from which `Obtuse.thm2121` (Theorem 21.2.1) is proved.
Proved and used: `tearMoves`, `tearArea` (Theorem 14.1.3), (T1), (T2) (Theorem 13.6.1(d)),
`ThreeSofa.three_of_assembly` (Theorem 13.4.5), `ThreeSofa.distinct`, and Theorem 21.2.1 from
its inputs together with all its consequences for `ObtuseBounds` and `EqualityCases`. -/
structure ObtuseRest : Prop where
  /-- The curve facts of Theorem 13.5.4 for the obtuse five-phase sofa (`FiveSofa.SigmaData`); with
  them the sofa moves (`FiveSofa.fiveMoves_of_sigma`). -/
  obtuseSigma : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ
  gobtuseMem : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → Gobtuse θ ∈ Obtuse.classI θ
  fiveAnti : StrictAntiOn (fun θ => volume (Gobtuse θ)) (Set.Ioc (π / 2) θ₂)
  /-- Theorem 17.0.1 (pattern II), reduced to five steps of Chapter 17
  (`Obtuse.thm1700_of_steps`; Lemma 17.3.2(b) is `Obtuse.lem1732b`, Proposition
  17.6.1(d) is `Obtuse.prop1761d`). -/
  thm1781 : Obtuse.Thm1781
  thm1794 : Obtuse.Thm1794
  thm1811c : Obtuse.Thm1811c
  thm2094 : Thm2094Inputs
  /-- (P0)–(P4) of Theorem 13.5.4 along the obtuse five-phase branch (from Lemma 16.1.2). -/
  fiveValidity : FiveSofa.FiveValidity
  /-- Lemma 19.5.5 at the reference cut `φ_G` (from Theorem 13.6.3(b) and Lemma 16.1.2,
  `Obtuse.PatternI.phiGFacts1959_of`). -/
  phiGFacts : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc →
    Obtuse.PatternI.PhiGFacts1959 θ (Obtuse.PatternI.phiG θ)

/-- The inputs of `ObtuseRest`, with the curve facts of the obtuse five-phase sofa replaced by the
bounds of Lemma 16.1.2 at every root (`FiveSofa.FiveBoundsAll`). All are proved
(`obtuseRestInputs`). -/
structure ObtuseRestInputs : Prop where
  thm2094 : Thm2094Inputs

/-- Theorem 20.9.4 has no open inputs. -/
theorem thm2094Inputs : Thm2094Inputs := ⟨⟩

/-- `ObtuseRest` has no open inputs. -/
theorem obtuseRestInputs : ObtuseRestInputs := ⟨thm2094Inputs⟩

/-- `ObtuseRest` from its open inputs, with Theorem 13.5.4's curve facts from
`FiveSofa.obtuseSigma_of`. -/
theorem ObtuseRestInputs.toRest (pf : ObtuseFiveInputs) (h : ObtuseRestInputs) : ObtuseRest :=
  ⟨FiveSofa.obtuseSigma_of_bounds pf.unique pf.fiveBoundsAll, Obtuse.gobtuseMem,
    ObtuseMono.fiveAnti_of (obtuseParameters_of (obtuseParametersRest_of pf))
      (FiveSofa.fiveValidity_of pf.fiveBoundsAll) (ObtuseMono.obtuseFiveAreaVariation_of_split
        (ObtuseMono.obtuseConstDiff (obtuseParameters_of (obtuseParametersRest_of pf)) pf.gerverSimple
          pf.obtuseSimple)
          (ObtuseMono.obtuseFiveAreaFormula (obtuseParameters_of (obtuseParametersRest_of pf))
            (FiveSofa.fiveValidity_of pf.fiveBoundsAll)
            (FiveSofa.obtuseSigma_of_bounds pf.unique pf.fiveBoundsAll))
          (ObtuseMono.obtuseFiveAreaDeriv_proved (obtuseParameters_of (obtuseParametersRest_of pf))
            (FiveSofa.fiveValidity_of pf.fiveBoundsAll) pf.gerverSimple pf.obtuseSimple
            (FiveSofa.obtuseSigma_of_bounds pf.unique pf.fiveBoundsAll)))
      (ObtuseMono.obtuseFiveAreaContinuousθ₁ (obtuseParameters_of (obtuseParametersRest_of pf)) (FiveSofa.fiveValidity_of pf.fiveBoundsAll))
      (ObtuseMono.obtuseFiveAreaLeftLimitθ₂ (obtuseParameters_of (obtuseParametersRest_of pf))
        (FiveSofa.fiveValidity_of pf.fiveBoundsAll)
        (ObtuseFive.obtuseBranchEndθ₂_of_regEnd pf.unique ObtuseFive.regularizedEndθ₂)),
    Obtuse.Identity.thm1781, Obtuse.thm1794, Obtuse.thm1811c_of' (Obtuse.thm1811a_of' Obtuse.thm1834 (Obtuse.PartialQ.thm1852_of Obtuse.PartialQ.psiKNonpos))
      (Obtuse.lem1822c_of (Obtuse.thm1700_of_steps Obtuse.thm1742 Obtuse.lem1732b
        Obtuse.Identity.thm1781 Obtuse.prop1761d Obtuse.thm1794)),
    h.thm2094, FiveSofa.fiveValidity_of pf.fiveBoundsAll,
    Obtuse.PatternI.phiGFacts1959_of pf.unique pf.fiveBoundsAll⟩

theorem threeMoves_of (po' : ObtuseParametersRest) (h : ObtuseRest) :
    ∀ θ t₁ : ℝ, θ₂ ≤ θ → θ ≤ θc → ThreePhaseSpec θ t₁ →
      (∃ m, IsMovingSofa θ (threePhaseSofa θ t₁) m) ∧
      volume (threePhaseSofa θ t₁) = ENNReal.ofReal (threePhaseArea θ t₁) :=
  fun θ t₁ h₀ h₁ hs =>
    ThreeSofa.three_of_assembly (mem_threePhaseRange_of_mem_Icc (obtuseParameters_of po') h₀ h₁)
      hs (ThreeSofa.T1_on (θc_le_β po') θ t₁ h₀ h₁ hs)
      (ThreeSofa.T2_on (θc_le_β po') θ t₁ h₀ h₁ hs) (ThreeSofa.assemblyConclusion_on (θc_le_β po') θ t₁ h₀ h₁ hs
        (ThreeSofa.sweptNiche_on' θ t₁ h₀ h₁ hs))

/-- On `[θ₂, θc]` the area of `G_θ` is the three-phase area `G₃(θ)`. -/
theorem volume_Gobtuse_eq (po' : ObtuseParametersRest) (h : ObtuseRest) {θ : ℝ}
    (h₀ : θ₂ ≤ θ) (h₁ : θ ≤ θc) :
    volume (Gobtuse θ) = ENNReal.ofReal (ThreePhaseMatch.G3 θ) := by
  have po := obtuseParameters_of po'
  rw [Gobtuse_of_le h₀]
  exact (threeMoves_of po' h θ _ h₀ h₁
    (threePhaseSpec_threePhaseAngle po (mem_threePhaseRange_of_mem_Icc po h₀ h₁))).2

/-- `ObtuseLower` from its proved parts: the crossing `|G_θc| = |T_θc|` comes from
`G₃(θc) = T(θc)` (Theorem 13.6.5(b)) and the two area formulas, and the strict decrease on
`[θ₂, θc]` from Theorem 13.6.1(e). -/
theorem obtuseLower_of (po' : ObtuseParametersRest) (h : ObtuseRest) : Obtuse.ObtuseLower := by
  have po := obtuseParameters_of po'
  have h₂ : θ₂ ≤ θc := (θ₂_lt_θc po).le
  have hc0 : π / 2 ≤ θc := (pi_div_two_lt_θc po).le
  have hc1 : θc < π := θc_lt_pi po
  refine ⟨h.gobtuseMem, ?_, ?_⟩
  · refine Monotonicity.strictAntiOn_Ioc_of_Ioc_Icc h.fiveAnti ?_
    intro x hx y hy hxy
    have hxr := mem_threePhaseRange_of_mem_Icc po hx.1 hx.2
    have hyr := mem_threePhaseRange_of_mem_Icc po hy.1 hy.2
    have hlt := ThreePhaseMatch.g3StrictAnti hxr hyr hxy
    have hpos : 0 < ThreePhaseMatch.G3 x := by
      have := ThreePhaseMatch.g3StrictAnti hxr (mem_threePhaseRange_of_mem_Icc po h₂ le_rfl) (hxy.trans_le hy.2)
      rw [G3_θc ThreePhaseMatch.g3StrictAnti] at this
      exact (Monotonicity.Tarea_pos hc0 hc1).trans this
    simp only
    rw [volume_Gobtuse_eq po' h hx.1 hx.2, volume_Gobtuse_eq po' h hy.1 hy.2]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt
  · rw [volume_Gobtuse_eq po' h h₂ le_rfl, G3_θc ThreePhaseMatch.g3StrictAnti,
      Teardrop.obtuseBounds_tearArea' θc hc0 hc1]

/-- `|G_θ| > 0` on `(π/2, θc]`: the area decreases to `|G_θc| = T(θc) > 0`. -/
theorem gobtuse_pos (po : ObtuseParameters) (hl : Obtuse.ObtuseLower) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → 0 < volume (Gobtuse θ) := by
  intro θ h0 h1
  have hc0 : π / 2 ≤ θc := (pi_div_two_lt_θc po).le
  have hc1 : θc < π := θc_lt_pi po
  have hc : 0 < volume (Gobtuse θc) := by
    rw [hl.crossing, Teardrop.obtuseBounds_tearArea' θc hc0 hc1]
    exact ENNReal.ofReal_pos.2 (Monotonicity.Tarea_pos hc0 hc1)
  rcases h1.lt_or_eq with h | h
  · exact hc.trans (hl.strictAnti ⟨h0, h1⟩ ⟨h0.trans h, le_rfl⟩ h)
  · exact h ▸ hc

/-- The facts on `G_θ` (Propositions 19.3.2, 20.9.1, 13.3.5) from Proposition 20.9.1. -/
theorem ObtuseRest.gobtuseFacts (po' : ObtuseParametersRest) (h : ObtuseRest) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → Obtuse.GobtuseFacts θ :=
  Obtuse.PatternI.gobtuseFacts_of (obtuseParameters_of po') h.fiveValidity h.obtuseSigma
    (Obtuse.PatternI.reg2091_of (obtuseParameters_of po') h.fiveValidity h.obtuseSigma)

/-- Theorem 20.2.3 from its open steps (`Obtuse.PatternI.C2076.thm2023_of`). -/
theorem ObtuseRest.thm2023 (po' : ObtuseParametersRest) (h : ObtuseRest) :
    Obtuse.PatternI.C2076.Thm2023 :=
  Obtuse.PatternI.C2076.thm2023_of (obtuseParameters_of po') (obtuseLower_of po' h)
    Obtuse.PatternI.bounds1527 (Obtuse.PatternI.C2076.cap2023 (obtuseParameters_of po') (obtuseLower_of po' h)) Obtuse.PatternI.C2076.usc2023 (Obtuse.PatternI.C2076.exp2023_of Obtuse.PatternI.C2076.lem2021 Obtuse.PatternI.C2076.lem2022)

/-- The reference triple of Section 19.3.1: Proposition 19.3.2 with `ψ = ψ_G` (proved,
`Obtuse.PatternI.prop1932_holds`) and Lemmas 19.3.3(a),(c), 19.3.4 (`refTriple_holds_of` from the proved tails `refTails_holds` and value `refValue_holds`). -/
theorem ObtuseRest.refTriple (po' : ObtuseParametersRest) (h : ObtuseRest) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ ψ, Obtuse.PatternI.Prop1932 θ ψ ∧
      ∃ B D, Obtuse.PatternI.Lem1933 θ ψ B D ∧ Obtuse.PatternI.Lem1934 θ B D :=
  fun θ h1 h2 => ⟨Obtuse.PatternI.psiG θ,
    Obtuse.PatternI.prop1932_holds (obtuseParameters_of po') h.fiveValidity h.obtuseSigma θ h1 h2,
    Obtuse.PatternI.refTriple_holds_of
      (Obtuse.PatternI.refTails_holds (obtuseParameters_of po') h.fiveValidity h.obtuseSigma)
      (Obtuse.PatternI.refValue_holds (obtuseParameters_of po') h.fiveValidity h.obtuseSigma)
      (obtuseParameters_of po') h.fiveValidity h.obtuseSigma θ h1 h2⟩

/-- Proposition 20.5.2 (proved, `C2076.prop2052_of` with the area estimate `C2076.area2052`). -/
theorem ObtuseRest.prop2052 (po' : ObtuseParametersRest) (h : ObtuseRest) :
    Obtuse.PatternI.C2076.Prop2052 :=
  Obtuse.PatternI.C2076.prop2052_of (obtuseParameters_of po') (obtuseLower_of po' h)
    Obtuse.PatternI.bounds1527 Obtuse.PatternI.C2076.area2052

/-- Proposition 20.6.7 (`C2076.prop2067_of`), from Theorems 20.2.3, 20.4.2(a), 20.6.3,
Proposition 20.5.2, Lemma 20.6.6 and (15.27). -/
theorem ObtuseRest.prop2067 (po' : ObtuseParametersRest) (h : ObtuseRest) :
    Obtuse.PatternI.C2076.Prop2067 :=
  Obtuse.PatternI.C2076.prop2067_of Obtuse.PatternI.bounds1527 (h.thm2023 po') (h.prop2052 po')
    Obtuse.PatternI.C2076.lem2066
    (Obtuse.PatternI.C2076.thm2063_of
      (Obtuse.PatternI.C2076.outer2063_of (Obtuse.PatternI.C2076.side2063_of Obtuse.PatternI.C2076.lem2062)
        Obtuse.PatternI.C2076.L2063.layerOut2063)
      (Obtuse.PatternI.C2076.inner2063_of (Obtuse.PatternI.C2076.side2063_of Obtuse.PatternI.C2076.lem2062)
        Obtuse.PatternI.C2076.L2063.layerIn2063))
    Obtuse.PatternI.C2076.thm2042a

/-- Lemma 20.9.2 from its open inputs. -/
theorem ObtuseRest.lem2092 (po' : ObtuseParametersRest) (h : ObtuseRest) :
    Obtuse.PatternI.Lem2092 :=
  Obtuse.PatternI.lem2092_of
    (Obtuse.PatternI.struct2092_of_steps (Obtuse.PatternI.C2076.cor2076_of (Obtuse.PatternI.C2076.prop2031_of Obtuse.PatternI.C2076.lem1223O)
      (h.thm2023 po') (h.prop2067 po') (Obtuse.PatternI.C2076.thm2075_of Obtuse.PatternI.bounds1527 (h.thm2023 po')
        (Obtuse.PatternI.C2076.prop2072_of' (h.thm2023 po')
          (h.prop2052 po')) Obtuse.PatternI.C2076.lem2073 (Obtuse.PatternI.C2076.floor2075_of' (h.thm2023 po') (h.prop2067 po')) (Obtuse.PatternI.C2076.survFloor2075_of (h.thm2023 po')
          (h.prop2052 po'))
        (Obtuse.PatternI.C2076.disp2075_of (h.thm2023 po') (h.prop2052 po') (h.prop2067 po')) Obtuse.PatternI.C2076.refl2075) Obtuse.PatternI.C2076.thm2042b) Obtuse.PatternI.C2071.lem2071
      (Obtuse.PatternI.P2086.prop2086_of Obtuse.PatternI.C2087V.lem2082V Obtuse.PatternI.P2086.lem2084A Obtuse.PatternI.P2086.prop2085A
        Obtuse.PatternI.P2086.prop2086A)
      (Obtuse.PatternI.C2087.cor2087_of Obtuse.PatternI.C2076.kin195) (Obtuse.PatternI.exists_refCut_of (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
      (h.refTriple po')
      (sec1959Inputs.prop1959 h.phiGFacts)) (h.gobtuseFacts po')) (h.gobtuseFacts po')

/-- Lemma 20.9.3 from its open inputs. -/
theorem ObtuseRest.lem2093 (po' : ObtuseParametersRest) (h : ObtuseRest) :
    Obtuse.PatternI.Lem2093 :=
  Obtuse.PatternI.lem2093_of_five (h.gobtuseFacts po')
    (Obtuse.PatternI.R2093.gContacts_five (obtuseParameters_of po') h.fiveValidity h.obtuseSigma)

theorem thm2121_of (h321 : Obtuse.Lem321) (po' : ObtuseParametersRest) (h : ObtuseRest) : Obtuse.Thm2121 :=
  Obtuse.thm2121 (obtuseParameters_of po') h321 (obtuseLower_of po' h)
    (Obtuse.thm1700_of_steps Obtuse.thm1742 Obtuse.lem1732b h.thm1781
      Obtuse.prop1761d h.thm1794) h.thm1811c
    (Obtuse.PatternI.cor1976_of Obtuse.PatternI.lem1971 Obtuse.PatternI.thm1974 (obtuseParameters_of po') (obtuseLower_of po' h)
      Obtuse.PatternI.five_thirds_lt_Tarea_θc)
    (Obtuse.PatternI.thm1982_of' Obtuse.PatternI.lem1433 (obtuseParameters_of po') (obtuseLower_of po' h)
      ThreePhaseMatch.g3StrictAnti)
    (Obtuse.PatternI.thm2094_of_ch20 (h.lem2093 po') (h.lem2092 po')
      (Obtuse.PatternI.extLimit2094_of (h.lem2092 po')
        (Obtuse.PatternI.gReverse2092_of (Obtuse.PatternI.apexRect2092_of (obtuseParameters_of po')
          h.fiveValidity h.obtuseSigma
          (Obtuse.PatternI.apexStrict2092_of (obtuseParameters_of po') h.fiveValidity h.obtuseSigma))))
      (Obtuse.PatternI.lem2065_of (Obtuse.PatternI.lem2065feas_of
        (Obtuse.PatternI.lem2064overlap_of Obtuse.PatternI.two_thirds_lt_sin_θc))) h.obtuseSigma)

theorem obtuseBounds_of (h321 : Obtuse.Lem321) (po' : ObtuseParametersRest) (h : ObtuseRest) : ObtuseBounds :=
  have po := obtuseParameters_of po'
  ⟨Teardrop.tearMoves, Teardrop.obtuseBounds_tearArea',
    Obtuse.five_of po (thm2121_of h321 po' h) (FiveSofa.fiveMoves_of_sigma h.obtuseSigma),
    fun θ t₁ h₀ h₁ hs =>
      have H := threeMoves_of po' h θ t₁ h₀ h₁ hs
      ⟨H.1, H.2, Obtuse.three_of po (thm2121_of h321 po' h) θ t₁ h₀ h₁ hs H.1⟩,
    Obtuse.tearOptimal_of po (thm2121_of h321 po' h) (obtuseLower_of po' h)⟩

/-- The acute equality case, `EqualityCases.acute` (open obligation; Theorem 12.5.1). -/
def EqualityCasesAcute : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ π / 2 → ∀ s : Set ℝ², (∃ m, IsMovingSofa θ s m) →
    (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' G θ)

/-- Proposition 7.3.2 from the Part II inputs. -/
theorem AcuteBoundsBelow.prop732 (b : AcuteBoundsBelow) : Acute.Prop732 :=
  Acute.prop732_of Acute.prop732Sigma

/-- Theorem 9.5.4 from the Part II inputs. -/
theorem AcuteBoundsBelow.thm954 (b : AcuteBoundsBelow) : Acute.Thm954 :=
  Acute.thm954_of Acute.Tails.lemma952R Acute.Tails.lemma952L Acute.Core.lemma953

/-- Theorem 10.4.1, maximality, from the Part II inputs. -/
theorem AcuteBoundsBelow.thm1041Max (b : AcuteBoundsBelow) : Acute.Thm1041Max :=
  Acute.thm1041Max_of (Acute.ch9BalanceCriterion_of (Acute.Conc96.thm964Prop965_of_thm962Nonneg b.thm962Nonneg)) Acute.thm947 Acute.fiveInjCap
    Acute.fiveContactBalance

/-- The open input of Theorem 12.5.1 beyond Part II: the vanishing of the squares of (9.4) at
equality (Theorem 9.6.2 with Theorem 9.6.4, `Acute.Thm962Rigid`; with the proved Lemma 8.4.4 it
gives the rigidity of the five-phase maximizer, Corollary 9.6.3, `Acute.fivePhaseRigid_of`).
Lemma 12.2.3 and Proposition 12.2.4 are proved (`Acute.lemma1223`, `Acute.prop1224`; every
maximizer is a limit of penalized polygon maximizers whose defect is O(Hausdorff distance)),
hence the vanishing defect (`Acute.thm1231Defect`) and Theorem 12.3.1 (`Acute.thm1231Side_of`).
The equality case of Theorem 8.4.5(b) for
the one-phase cap is proved (`Acute.onePhaseRigid`); with them Proposition 12.4.1 follows
(`Acute.prop1241_of`). Corollary 12.4.3 is proved (`Acute.cor1243Reg_of`). -/
structure EqualityAcuteInputs : Prop where
  thm962Rigid : Acute.Thm962Rigid

/-- `EqualityAcuteInputs` holds: Theorem 9.6.2 at equality is proved (`Acute.Conc96.thm962Rigid`:
with Proposition 9.6.5 and Corollary 9.6.6 the sum of squares (9.4) vanishes, so every square
vanishes almost everywhere). -/
theorem equalityAcuteInputs : EqualityAcuteInputs := ⟨Acute.Conc96.thm962Rigid⟩

/-- **Theorem 12.5.1** from its open inputs (`Acute.thm1251_of`). -/
theorem equalityCasesAcute_of (b : AcuteBoundsBelow) (h : EqualityAcuteInputs) :
    EqualityCasesAcute :=
  Acute.thm1251_of acuteParameters (acuteBounds_of acuteParameters b)
    (Acute.thm1231Side_of (Acute.thm1231Defect))
    (Acute.prop1241_of acuteParameters (acuteBounds_of acuteParameters b) (Acute.thm1231Defect) b.prop732
      (Acute.propA43_of acuteParameters.fiveUnique Acute.phaseCubicBound) b.thm954 b.thm1041Max
      (Acute.thm1041Value_of Acute.fiveQValue) Acute.onePhaseRigid (Acute.fivePhaseRigid_of h.thm962Rigid))
    (Acute.cor1243Reg_of acuteParameters)

theorem equalityCases_of (h321 : Obtuse.Lem321) (po' : ObtuseParametersRest) (h : ObtuseRest)
    (ua : EqualityCasesAcute) : EqualityCases :=
  have po := obtuseParameters_of po'
  have h₂ : θ₂ ≤ θc := (θ₂_lt_θc po).le
  have hr := mem_threePhaseRange_of_mem_Icc po h₂ le_rfl
  have hs := threePhaseSpec_threePhaseAngle po hr
  have hmv := Obtuse.gobtuseMoves_of po (FiveSofa.fiveMoves_of_sigma h.obtuseSigma)
    (fun θ t₁ h₀ h₁ hs => (threeMoves_of po' h θ t₁ h₀ h₁ hs).1)
  ⟨ua, Obtuse.equalityCases_obtuse po (thm2121_of h321 po' h) hmv,
    Obtuse.equalityCases_crossing po (thm2121_of h321 po' h) (obtuseLower_of po' h),
    Obtuse.equalityCases_teardropOnly po (thm2121_of h321 po' h) (obtuseLower_of po' h),
    ThreeSofa.distinct po (ThreeSofa.T1_on (θc_le_β po') _ _ h₂ le_rfl hs)
      (ThreeSofa.T2_on (θc_le_β po') _ _ h₂ le_rfl hs)⟩

/-- **Monotonicity on [π/2, θ₂]** (Corollary 22.2.1, obtuse five-phase branch): μ = |G_θ| on
(π/2, θ₂] (Theorem 21.2.1 with the motion of G_θ), |G_θ| strictly decreasing there (Theorem
13.6.5(a)), and the right limit of |G_θ| at π/2 is μ(π/2). -/
theorem hG5_of (h321 : Obtuse.Lem321) (pf : ObtuseFiveInputs) (ob : ObtuseRest)
    (hlim : Filter.Tendsto (fun θ => volume (Gobtuse θ)) (nhdsWithin (π / 2) (Set.Ioi (π / 2)))
      (nhds (sofaConstant (π / 2)))) :
    StrictAntiOn sofaConstant (Set.Icc (π / 2) θ₂) :=
  have po' := obtuseParametersRest_of pf
  have po := obtuseParameters_of po'
  have h₂ : θ₂ ≤ θc := (θ₂_lt_θc po).le
  have hmv := Obtuse.gobtuseMoves_of po (FiveSofa.fiveMoves_of_sigma ob.obtuseSigma)
    (fun θ t₁ h₀ h₁ hs => (threeMoves_of po' ob θ t₁ h₀ h₁ hs).1)
  Monotonicity.strictAntiOn_Icc_of_right_limit ob.fiveAnti
    (fun x hx => Obtuse.sofaConstant_eq_Gobtuse po (thm2121_of h321 po' ob) hx.1 (hx.2.trans h₂)
      (hmv x hx.1 (hx.2.trans h₂))) hlim

/-- **`FullStatement` from the remaining open inputs.** -/
theorem fullStatement_of_remaining (pf : ObtuseFiveInputs)
    (ob' : ObtuseRestInputs) : FullStatement :=
  have pa := acuteParameters
  have ba := acuteBoundsBelow
  have ue := equalityAcuteInputs
  have ob := ob'.toRest pf
  have po' := obtuseParametersRest_of pf
  have po := obtuseParameters_of po'
  have ba' := acuteBounds_of pa ba
  have bo' := obtuseBounds_of Obtuse.lem321 po' ob
  fullStatement_of_components pa po gerverParameters ba' bo' (equalityCases_of Obtuse.lem321 po' ob (equalityCasesAcute_of ba ue))
    (Monotonicity.monotonicity_of_branches pa ba' po bo'
      (AcuteMono.h5_of pa ba' FiveSofa.fiveHeight_of_spec
        (AcuteMono.fiveAreaVariation_of_envelope pa (AcuteMono.fiveAreaEnvelope_of_green pa
          (AcuteMono.fiveGreenVariation_of_split (AcuteMono.fiveCornerVariation pa)
            (AcuteMono.fiveGreenArea pa))))
        (AcuteMono.fiveAreaLimitLeft_of_cuts AcuteMono.cutsTendToZero) AcuteMono.fiveAreaLimitRight)
      (hG5_of Obtuse.lem321 pf ob (ObtuseMono.tendsto_volume_Gobtuse po)) (hG3_of ThreePhaseMatch.g3StrictAnti bo'))

/-- **`FullStatement` from the remaining open inputs**, all of Chapter 16 being proved
(`obtuseFiveInputs`). -/
theorem fullStatement_of_rest (ob' : ObtuseRestInputs) : FullStatement :=
  fullStatement_of_remaining obtuseFiveInputs ob'

end AngledSofa
