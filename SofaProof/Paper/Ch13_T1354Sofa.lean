import SofaProof.Paper.Ch13_T1354
import SofaProof.Paper.Ch13_P1335Main

/-!
# Theorem 13.5.4 (Five-phase validity): the last sentence

The last sentence of Theorem 13.5.4: "So the set `S` of Definition 13.3.4 is a pattern-I moving
sofa, of area `∫₀^θ ρ_β (1 + cos t) dt`."  It is Proposition 13.3.5 (`P1335.proposition_13_3_5`)
applied to the conclusions of `Ch13_T1354` (`theorem_13_5_4_obtuse`, `theorem_13_5_4_gerver`):

* the balanced datum is Lemma 13.5.2;
* `ρ_β ≥ 0` is (13.18), and `ℓ > 0` is part of `Concl`;
* (N1): `Σ` is a simple arc (`SimpleArc`, the same as `P1335.SimpleSigma`), and
  `Σ \ {E_D(0), E_B(θ)}` lies in the rectangle `(x₀ - ℓ, x₀ + ℓ) × (0, 1)`: the core and the
  `D`-tail by the rectangle clauses of `Concl` (Lemma 13.3.6), the `B`-tail by symmetry;
* (N2) is part of `Concl`;
* the hypothesis `HeightGraph` of `P1335.Hyp` (not in the printed Proposition 13.3.5) holds:
  `E_D₂` is strictly increasing on `[0, ψ]` (a clause of `Concl`, from Lemma 13.3.6), and `q₂`
  strictly decreasing on `[θ/2, θ - φ]` (`T1354.Hyp.Q2_strictMonoOn_core` and the symmetry
  `q₂(θ - t) = q₂(t)`).

The main results are `theorem_13_5_4_obtuse_sofa` and `theorem_13_5_4_gerver_sofa`, with the
hypotheses of `theorem_13_5_4_obtuse` and `theorem_13_5_4_gerver`.
-/

noncomputable section

namespace AngledSofa.Ch13.T1354

open Real Set MeasureTheory Filter Topology FiveSofa ObtuseMono

variable {θ φ ψ lam : ℝ} {f : ℝ → ℝ}

namespace Hyp

variable (H : Hyp θ φ ψ lam f)
include H

/-- The hypotheses of Proposition 13.3.5 (`P1335.Hyp`) for the five-phase datum. -/
theorem p1335Hyp : P1335.Hyp θ f (armRHS θ φ ψ f) φ ψ (breaks θ φ ψ) := by
  obtain ⟨-, ⟨-, -, hρ⟩, -, ⟨hℓ, hQr, hED2, hEDr, hEB⟩, hN2, -⟩ := H.core
  have hθ : 0 < θ := H.D.hθ
  have hψθ : ψ < θ := by linarith [H.hψχ, H.hφ]
  refine ⟨H.D, fun t ht => hρ t ⟨ht.1.le, ht.2.le⟩, hℓ, ⟨H.simpleArc, ?_⟩, ?_, hED2, ?_⟩
  · rintro p ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) h0 hθp
    · simp only [pt_zero, pt_one, P1335.ell]
      have hx0 : x ≠ 0 := fun e => h0 (by rw [e])
      obtain ⟨⟨a, b⟩, c⟩ := hEDr x ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
      exact ⟨⟨a, by linarith⟩, c⟩
    · simp only [pt_zero, pt_one]
      exact hQr x hx
    · simp only [pt_zero, pt_one, P1335.ell]
      have hxθ : x ≠ θ := fun e => hθp (by rw [e])
      have hy : θ - x ∈ Ioc 0 ψ :=
        ⟨by linarith [lt_of_le_of_ne hx.2 hxθ], by linarith [hx.1]⟩
      obtain ⟨⟨a, b⟩, c⟩ := hEDr (θ - x) hy
      have e := hEB (θ - x)
      rw [sub_sub_cancel] at e
      rw [e.1, e.2]
      exact ⟨⟨by linarith, by linarith⟩, c⟩
  · rintro t ht p ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) <;>
      simp only [pt_zero, pt_one]
    · exact (hN2 t ⟨ht.1.le, ht.2.le⟩).1 x hx
    · exact (hN2 t ⟨ht.1.le, ht.2.le⟩).2.1 x hx
    · exact (hN2 t ⟨ht.1.le, ht.2.le⟩).2.2 x hx
  · intro a ha b hb hab
    have hm := H.Q2_strictMonoOn_core
    have h := hm (a := θ - b) (b := θ - a) ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    rwa [Q2_sub H.hs.ne' H.hf, Q2_sub H.hs.ne' H.hf] at h

/-- **The last sentence of Theorem 13.5.4**, for the hypotheses `T1354.Hyp`: the set `S` of
Definition 13.3.4 is a pattern-I moving sofa, of area `∫₀^θ ρ_β (1 + cos t) dt`. -/
theorem patternI_sofa :
    (P1335.sofa θ φ ψ f).Nonempty ∧ IsCompact (P1335.sofa θ φ ψ f) ∧
      IsConnected (P1335.sofa θ φ ψ f) ∧
      P1335.sofa θ φ ψ f ⊆ cap θ f ∧ P1335.sofa θ φ ψ f ⊆ Sofa.Hstrip ∧
      ContinuousOn (outerCorner θ f) (Icc 0 θ) ∧
      outerCorner θ f 0 1 = 1 ∧ outerCorner θ f θ 1 = 1 ∧
      (∀ t ∈ Icc 0 θ, P1335.sofa θ φ ψ f ⊆ Acute.hallAt θ t (outerCorner θ f t)) ∧
      IsMovingSofa θ (P1335.sofa θ φ ψ f) (fun t =>
        (rotateTranslate ↑((t : ℝ) * θ : ℝ) (pathOfArm θ f ((t : ℝ) * θ))).symm) ∧
      volume (P1335.sofa θ φ ψ f) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..θ, rhoBeta θ f (armRHS θ φ ψ f) t * (1 + cos t)) := by
  have P := H.p1335Hyp
  exact P1335.proposition_13_3_5 P.D P.hρ P.hℓ P.n1 P.n2 P.hg

end Hyp

/-- **Theorem 13.5.4 (Five-phase validity), obtuse type, with its last sentence.**  Under the
hypotheses of `theorem_13_5_4_obtuse`, `(f; φ, ψ)` is a balanced datum, the conclusions `Concl`
and (N1) simplicity hold, and the set `S = P1335.sofa θ φ ψ f` of Definition 13.3.4 is a
pattern-I moving sofa, of area `∫₀^θ ρ_β (1 + cos t) dt` (Proposition 13.3.5). -/
theorem theorem_13_5_4_obtuse_sofa (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hφ : 0 < φ)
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
      (P1335.sofa θ φ ψ f).Nonempty ∧ IsCompact (P1335.sofa θ φ ψ f) ∧
      IsConnected (P1335.sofa θ φ ψ f) ∧
      P1335.sofa θ φ ψ f ⊆ cap θ f ∧ P1335.sofa θ φ ψ f ⊆ Sofa.Hstrip ∧
      ContinuousOn (outerCorner θ f) (Icc 0 θ) ∧
      outerCorner θ f 0 1 = 1 ∧ outerCorner θ f θ 1 = 1 ∧
      (∀ t ∈ Icc 0 θ, P1335.sofa θ φ ψ f ⊆ Acute.hallAt θ t (outerCorner θ f t)) ∧
      IsMovingSofa θ (P1335.sofa θ φ ψ f) (fun t =>
        (rotateTranslate ↑((t : ℝ) * θ : ℝ) (pathOfArm θ f ((t : ℝ) * θ))).symm) ∧
      volume (P1335.sofa θ φ ψ f) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..θ, rhoBeta θ f (armRHS θ φ ψ f) t * (1 + cos t)) := by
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
  exact ⟨D, H.core, H.simpleArc, H.patternI_sofa⟩

/-- **Theorem 13.5.4 (Five-phase validity), Gerver type, with its last sentence.**  Under the
hypotheses of `theorem_13_5_4_gerver`, `(f; φ, ψ)` is a balanced datum, the conclusions `Concl`
and (N1) simplicity hold, and the set `S = P1335.sofa θ φ ψ f` of Definition 13.3.4 is a
pattern-I moving sofa, of area `∫₀^θ ρ_β (1 + cos t) dt` (Proposition 13.3.5). -/
theorem theorem_13_5_4_gerver_sofa (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hφ : 0 < φ) (hφψ : φ < ψ)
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
      (P1335.sofa θ φ ψ f).Nonempty ∧ IsCompact (P1335.sofa θ φ ψ f) ∧
      IsConnected (P1335.sofa θ φ ψ f) ∧
      P1335.sofa θ φ ψ f ⊆ cap θ f ∧ P1335.sofa θ φ ψ f ⊆ Sofa.Hstrip ∧
      ContinuousOn (outerCorner θ f) (Icc 0 θ) ∧
      outerCorner θ f 0 1 = 1 ∧ outerCorner θ f θ 1 = 1 ∧
      (∀ t ∈ Icc 0 θ, P1335.sofa θ φ ψ f ⊆ Acute.hallAt θ t (outerCorner θ f t)) ∧
      IsMovingSofa θ (P1335.sofa θ φ ψ f) (fun t =>
        (rotateTranslate ↑((t : ℝ) * θ : ℝ) (pathOfArm θ f ((t : ℝ) * θ))).symm) ∧
      volume (P1335.sofa θ φ ψ f) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..θ, rhoBeta θ f (armRHS θ φ ψ f) t * (1 + cos t)) := by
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
  exact ⟨D, H.core, H.simpleArc, H.patternI_sofa⟩

end AngledSofa.Ch13.T1354
