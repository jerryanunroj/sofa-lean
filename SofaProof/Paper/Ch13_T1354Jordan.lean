import SofaProof.Paper.Ch13_T1354Sofa
import SofaProof.Paper.Ch13_P1335J

/-!
# Theorem 13.5.4 (Five-phase validity): the last sentence, with `N` and `S` as printed

`Ch13_T1354Sofa` proves the last sentence of Theorem 13.5.4 for the height-by-height set
`P1335.sofa`.  Here the set is `P1335.sofaJ = K \ (N ∪ b°)` with `N` the interior of the Jordan
curve `Σ ∪ b` (the union of the bounded components of its complement), as in
Definition 13.3.4, and the conclusion includes the Jordan-domain clause of Proposition 13.3.5
(`P1335.proposition_13_3_5_jordan`).  For the five-phase datum the hypothesis `HeightGraph`
is proved (`T1354.Hyp.p1335Hyp`), so nothing beyond the printed hypotheses of Theorem 13.5.4 is
assumed.
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono Bornology

/-- The conclusion of `proposition_13_3_5_jordan`, verbatim: `N` is the interior of the Jordan
curve `Σ ∪ b`; `S = sofaJ` is the closed Jordan domain bounded by `(∂K \ b°) ∪ Σ`; and `S` is a
pattern-I moving sofa of area `∫_0^θ ρ_β (1 + cos t) dt`. -/
def JordanAssembly (θ φ ψ : ℝ) (f f' : ℝ → ℝ) : Prop :=
  -- `N` is the interior of the Jordan curve `Σ ∪ b`
  insideOf (sigma θ φ ψ f ∪ base θ f) = nicheO θ φ ψ f ∧
    (insideOf (sigma θ φ ψ f ∪ base θ f)).Nonempty ∧
    (∀ p ∈ insideOf (sigma θ φ ψ f ∪ base θ f),
      connectedComponentIn (sigma θ φ ψ f ∪ base θ f)ᶜ p =
        insideOf (sigma θ φ ψ f ∪ base θ f)) ∧
    insideOf (sigma θ φ ψ f ∪ base θ f) ⊆ interior (cap θ f) ∧
    -- `S` is the closed Jordan domain bounded by `(∂K \ b°) ∪ Σ`
    sofaJ θ φ ψ f = sofa θ φ ψ f ∧
    frontier (sofaJ θ φ ψ f) = (frontier (cap θ f) \ baseO θ f) ∪ sigma θ φ ψ f ∧
    closure (interior (sofaJ θ φ ψ f)) = sofaJ θ φ ψ f ∧
    IsConnected (interior (sofaJ θ φ ψ f)) ∧ IsBounded (interior (sofaJ θ φ ψ f)) ∧
    (∀ p ∈ interior (sofaJ θ φ ψ f),
      connectedComponentIn ((frontier (cap θ f) \ baseO θ f) ∪ sigma θ φ ψ f)ᶜ p =
        interior (sofaJ θ φ ψ f)) ∧
    insideOf ((frontier (cap θ f) \ baseO θ f) ∪ sigma θ φ ψ f) = interior (sofaJ θ φ ψ f) ∧
    IsConnected (sofaJ θ φ ψ f)ᶜ ∧ ¬ IsBounded (sofaJ θ φ ψ f)ᶜ ∧
    -- `S` is a pattern-I moving sofa, with the area (13.4)
    (sofaJ θ φ ψ f).Nonempty ∧ IsCompact (sofaJ θ φ ψ f) ∧ IsConnected (sofaJ θ φ ψ f) ∧
    sofaJ θ φ ψ f ⊆ cap θ f ∧ sofaJ θ φ ψ f ⊆ Sofa.Hstrip ∧
    ContinuousOn (outerCorner θ f) (Icc 0 θ) ∧
    outerCorner θ f 0 1 = 1 ∧ outerCorner θ f θ 1 = 1 ∧
    (∀ t ∈ Icc 0 θ, sofaJ θ φ ψ f ⊆ Acute.hallAt θ t (outerCorner θ f t)) ∧
    IsMovingSofa θ (sofaJ θ φ ψ f) (fun t =>
      (rotateTranslate ↑((t : ℝ) * θ : ℝ) (pathOfArm θ f ((t : ℝ) * θ))).symm) ∧
    volume (sofaJ θ φ ψ f) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * (1 + cos t))

theorem jordanAssembly_of {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ}
    (D : BalancedDatum θ f f' φ ψ Sb) (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 < ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) (n1 : N1 θ φ ψ f f')
    (n2 : N2 θ φ ψ f) (hg : HeightGraph θ φ ψ f) : JordanAssembly θ φ ψ f f' :=
  proposition_13_3_5_jordan D hρ hℓ n1 n2 hg

end AngledSofa.Ch13.P1335

namespace AngledSofa.Ch13.T1354

open Real Set MeasureTheory Filter Topology FiveSofa ObtuseMono

variable {θ φ ψ lam : ℝ} {f : ℝ → ℝ}

/-- **The last sentence of Theorem 13.5.4, as printed**, for the hypotheses `T1354.Hyp`. -/
theorem Hyp.jordanAssembly (H : Hyp θ φ ψ lam f) :
    P1335.JordanAssembly θ φ ψ f (armRHS θ φ ψ f) := by
  have P := H.p1335Hyp
  exact P1335.jordanAssembly_of P.D P.hρ P.hℓ P.n1 P.n2 P.hg

/-- **Theorem 13.5.4 (Five-phase validity), obtuse type, complete.**  Under the hypotheses of
`theorem_13_5_4_obtuse`: the balanced datum, `Concl`, (N1) simplicity, and the last sentence
with `S` and `N` as printed (`P1335.JordanAssembly`). -/
theorem theorem_13_5_4_obtuse_jordan (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hφ : 0 < φ)
    (h1 : θ / 2 ≤ ψ) (h2 : ψ < θ - φ) (hJ : ObtuseFive.junctionO θ φ ψ lam)
    (hR : ∫ t in φ..(θ - ψ), (Ga θ (obtuseTypeArm θ φ ψ lam) t - 1) * cos (t - φ) =
      sin θ * Fa θ (obtuseTypeArm θ φ ψ lam) φ)
    (hI : ∫ t in φ..(θ - ψ), (Ga θ (obtuseTypeArm θ φ ψ lam) t - 1) * sin (t - φ) = 0)
    (P0 : φ + 2 * (θ - ψ - φ) ≤ π)
    (P1a : ∀ t ∈ Icc φ (θ - ψ), 0 < cos θ * Fa θ (obtuseTypeArm θ φ ψ lam) t + 1)
    (P1b : ∀ t ∈ Icc (θ - ψ) (θ - φ), 0 < 1 + Ga θ (obtuseTypeArm θ φ ψ lam) t +
      2 * cos θ * Fa θ (obtuseTypeArm θ φ ψ lam) t)
    (P3 : Ga θ (obtuseTypeArm θ φ ψ lam) φ - 1 < sin θ *
      min (Ga θ (obtuseTypeArm θ φ ψ lam) 0) (Ga θ (obtuseTypeArm θ φ ψ lam) φ))
    (P4 : Ga θ (obtuseTypeArm θ φ ψ lam) φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ) :
    let f := obtuseTypeArm θ φ ψ lam
    BalancedDatum θ f (armRHS θ φ ψ f) φ ψ (breaks θ φ ψ) ∧
      Concl θ φ ψ f ∧ SimpleArc θ φ ψ f ∧
      P1335.JordanAssembly θ φ ψ f (armRHS θ φ ψ f) := by
  intro f
  have hT : φ < θ - ψ := by linarith
  obtain ⟨D, hM, dF2, dF4⟩ := lemma_13_5_2_obtuse hθ0 hθ1 hφ h1 hT hJ hR hI
  have H : Hyp θ φ ψ lam (obtuseTypeArm θ φ ψ lam) :=
    { hθ0 := hθ0, hθ1 := hθ1, hφ := hφ, hφψ := by linarith, hψχ := h2, D := D
      ode := fun t ht => hasDerivAt_obtuseTypeArm_ode hθ0.le hθ1 hφ h1 hT hJ ht
      matching := hM, dF2 := dF2, dF4 := dF4
      phI := fun x hx => obtuseTypeArm_I hx.2
      phV := fun x hx => by
        rcases eq_or_lt_of_le hx.2 with e | e
        · rw [e, obtuseTypeArm_III hT (by linarith) (by linarith) le_rfl, sub_sub_cancel,
            gII_self]
        · rw [obtuseTypeArm_V hT (by linarith) (by linarith), sub_sub_cancel]
      hR := hR, hI := hI, P0 := P0, P1a := P1a, P1b := P1b
      P2 := fun h => absurd h (not_lt.mpr h1), P3 := P3, P4 := P4 }
  exact ⟨D, H.core, H.simpleArc, H.jordanAssembly⟩

/-- **Theorem 13.5.4 (Five-phase validity), Gerver type, complete.**  Under the hypotheses of
`theorem_13_5_4_gerver`: the balanced datum, `Concl`, (N1) simplicity, and the last sentence
with `S` and `N` as printed (`P1335.JordanAssembly`). -/
theorem theorem_13_5_4_gerver_jordan (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hφ : 0 < φ) (hφψ : φ < ψ)
    (hψ : ψ ≤ θ / 2) (hJ : gII θ φ lam ψ = fMid θ φ lam (θ - ψ))
    (hR : ∫ t in φ..(θ - ψ), (Ga θ (gerverArmO θ φ ψ lam) t - 1) * cos (t - φ) =
      sin θ * Fa θ (gerverArmO θ φ ψ lam) φ)
    (hI : ∫ t in φ..(θ - ψ), (Ga θ (gerverArmO θ φ ψ lam) t - 1) * sin (t - φ) = 0)
    (P0 : φ + 2 * (θ - ψ - φ) ≤ π)
    (P1a : ∀ t ∈ Icc φ (θ - ψ), 0 < cos θ * Fa θ (gerverArmO θ φ ψ lam) t + 1)
    (P1b : ∀ t ∈ Icc (θ - ψ) (θ - φ), 0 < 1 + Ga θ (gerverArmO θ φ ψ lam) t +
      2 * cos θ * Fa θ (gerverArmO θ φ ψ lam) t)
    (P2 : ψ < θ / 2 → 1 / 2 ≤ Fa θ (gerverArmO θ φ ψ lam) ψ ∧
      Fa θ (gerverArmO θ φ ψ lam) (θ / 2) < 1)
    (P3 : Ga θ (gerverArmO θ φ ψ lam) φ - 1 < sin θ *
      min (Ga θ (gerverArmO θ φ ψ lam) 0) (Ga θ (gerverArmO θ φ ψ lam) φ))
    (P4 : Ga θ (gerverArmO θ φ ψ lam) φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ) :
    let f := gerverArmO θ φ ψ lam
    BalancedDatum θ f (armRHS θ φ ψ f) φ ψ (breaks θ φ ψ) ∧
      Concl θ φ ψ f ∧ SimpleArc θ φ ψ f ∧
      P1335.JordanAssembly θ φ ψ f (armRHS θ φ ψ f) := by
  intro f
  have hθ : 0 < θ := by linarith [pi_pos]
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ hθ1).ne'
  have hT : φ < θ - ψ := by linarith
  have hT' : θ - ψ < θ - φ := by linarith
  obtain ⟨D, hM, dF2, dF4⟩ := lemma_13_5_2_gerver hθ hθ1 hφ hφψ hψ hJ hR hI
  have H : Hyp θ φ ψ lam (gerverArmO θ φ ψ lam) :=
    { hθ0 := hθ0, hθ1 := hθ1, hφ := hφ, hφψ := hφψ, hψχ := by linarith, D := D
      ode := fun t ht => hasDerivAt_gerverArmO hs hφψ hψ ht
      matching := hM, dF2 := dF2, dF4 := dF4
      phI := fun x hx => gerverArmO_I hx.2
      phV := fun x hx => by
        rcases eq_or_lt_of_le hx.2 with e | e
        · rw [e, gerverArmO_IV hT.le hT' le_rfl, sub_sub_cancel, gII_self]
        · rw [gerverArmO_V hT.le hT'.le (by linarith), sub_sub_cancel]
      hR := hR, hI := hI, P0 := P0, P1a := P1a, P1b := P1b, P2 := P2, P3 := P3, P4 := P4 }
  exact ⟨D, H.core, H.simpleArc, H.jordanAssembly⟩

end AngledSofa.Ch13.T1354
