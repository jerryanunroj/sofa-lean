import SofaProof.FivePhase.Continuity

/-!
# The five-phase clauses of `AcuteParameters`: what is proved and what remains

* `admissible` is proved unconditionally (`AngledSofa.FivePhase.admissible`, from
  Proposition 10.5.2's sign conditions).
* `fiveUnique` is reduced (`fiveUnique_of_appendixA`) to four named statements of Appendix A
  about the rotated residuals `N = Nres θ`, `T = Tres θ`, together with the sign of `ζ` from
  Lemma 8.6.1.  The continuity of `N` and `T`, the diagonal sign (A.6) and the sign of `N` at
  the origin (Lemma A.1.2) are proved here.

The four outstanding statements:

* `StepThree θ`: Step 3 of Section A.2.1, `T` decreases strictly in `φ` at fixed `ψ`.
* `EdgeZero θ`: Step 4 of Section A.2.1, the edge `φ = 0`, `T(0, ψ) > 0`.
* `BoundarySign θ`: Section A.3, "The sign at the boundary", `N > 0` on `T = 0` where
  `φ + ψ = θ / 2`.
* `UpwardCrossing θ`: Step 5 of Section A.2.1 (Lemma A.2.1), every common zero of `N` and
  `T` is an upward crossing of `N` along `T = 0`.
-/

noncomputable section

namespace AngledSofa.FivePhase

open Real Set

/-- Step 3 of Section A.2.1: at fixed `ψ`, `T` decreases strictly in `φ` on `[0, ψ]`. -/
def StepThree (θ : ℝ) : Prop :=
  ∀ ψ, 0 < ψ → ψ < θ / 2 → StrictAntiOn (fun φ => Tres θ φ ψ) (Icc 0 ψ)

/-- Step 4 of Section A.2.1, the edge `φ = 0`: `T(0, ψ) > 0` for `0 < ψ ≤ θ / 2`. -/
def EdgeZero (θ : ℝ) : Prop :=
  ∀ ψ, 0 < ψ → ψ ≤ θ / 2 → 0 < Tres θ 0 ψ

/-- Section A.3, "The sign at the boundary": `N > 0` where `T = 0` meets `φ + ψ = θ / 2`. -/
def BoundarySign (θ : ℝ) : Prop :=
  ∀ φ ψ, 0 < φ → φ < ψ → φ + ψ = θ / 2 → Tres θ φ ψ = 0 → 0 < Nres θ φ ψ

/-- Step 5 of Section A.2.1 (Lemma A.2.1): along `T = 0`, `N` crosses each of its zeros
upward. -/
def UpwardCrossing (θ : ℝ) : Prop :=
  ∀ φ₀ ψ₀, 0 < φ₀ → φ₀ < ψ₀ → ψ₀ < θ / 2 → Tres θ φ₀ ψ₀ = 0 → Nres θ φ₀ ψ₀ = 0 →
    ∃ ε > 0, ∀ φ ψ, 0 < φ → φ < ψ → ψ < θ / 2 → |φ - φ₀| < ε → |ψ - ψ₀| < ε →
      Tres θ φ ψ = 0 → (ψ < ψ₀ → Nres θ φ ψ < 0) ∧ (ψ₀ < ψ → 0 < Nres θ φ ψ)

/-- The hypotheses of the skeleton argument from the four outstanding statements. -/
theorem skeletonHyp {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2)
    (hζ : θ < π / 2 → θ * (cos θ / sin θ) - log (1 + 2 * cos θ - cos θ ^ 2) < 0)
    (h3 : StepThree θ) (h4 : EdgeZero θ) (hB : BoundarySign θ) (hX : UpwardCrossing θ) :
    Skeleton.Hyp (θ / 2) (Nres θ) (Tres θ) where
  pos := by linarith
  contN := continuousOn_Nres hθ₀ (by linarith [pi_pos])
  contT := continuousOn_Tres hθ₀ (by linarith [pi_pos])
  anti := h3
  diag ψ h₀ h₁ := Tres_diag_neg hθ₀ hθ h₀ h₁
  edge := h4
  origin := Nres_origin_neg hθ₀ hθ hζ
  boundary := hB
  crossing := hX

/-- **Theorem 10.5.1 and Proposition 10.5.2 at a fixed angle**, from the four outstanding
statements of Appendix A. -/
theorem existsUnique_acuteTriple_of_appendixA {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2)
    (hζ : θ < π / 2 → θ * (cos θ / sin θ) - log (1 + 2 * cos θ - cos θ ^ 2) < 0)
    (h3 : StepThree θ) (h4 : EdgeZero θ) (hB : BoundarySign θ) (hX : UpwardCrossing θ) :
    ∃! c, acuteTriple θ c :=
  existsUnique_acuteTriple_of_hyp hθ (skeletonHyp hθ₀ hθ hζ h3 h4 hB hX)

/-- **The `fiveUnique` clause of `AcuteParameters`** from Lemma 8.6.1 (the uniqueness of
`φ*` and the sign of `ζ` above it) and the four outstanding statements of Appendix A. -/
theorem fiveUnique_of_appendixA (hφ : ∃! x : ℝ, PhiStarSpec x)
    (hζ : ∀ θ : ℝ, φStar < θ → θ < π / 2 →
      θ * (cos θ / sin θ) - log (1 + 2 * cos θ - cos θ ^ 2) < 0)
    (h3 : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → StepThree θ)
    (h4 : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → EdgeZero θ)
    (hB : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → BoundarySign θ)
    (hX : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → UpwardCrossing θ) :
    ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → ∃! c, acuteTriple θ c := by
  intro θ h₀ h₁
  have hpos : 0 < φStar := (Classical.epsilon_spec hφ.exists : PhiStarSpec φStar).1
  exact existsUnique_acuteTriple_of_appendixA (by linarith) h₁ (hζ θ h₀) (h3 θ h₀ h₁)
    (h4 θ h₀ h₁) (hB θ h₀ h₁) (hX θ h₀ h₁)

/-- **`AcuteParameters`** from Lemma 8.6.1 and the four outstanding statements of
Appendix A. -/
theorem acuteParameters_of_appendixA (hφ : ∃! x : ℝ, PhiStarSpec x)
    (hζ : ∀ θ : ℝ, φStar < θ → θ < π / 2 →
      θ * (cos θ / sin θ) - log (1 + 2 * cos θ - cos θ ^ 2) < 0)
    (h3 : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → StepThree θ)
    (h4 : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → EdgeZero θ)
    (hB : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → BoundarySign θ)
    (hX : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → UpwardCrossing θ) :
    AcuteParameters where
  phiUnique := hφ
  fiveUnique := fiveUnique_of_appendixA hφ hζ h3 h4 hB hX
  admissible := admissible

end AngledSofa.FivePhase
