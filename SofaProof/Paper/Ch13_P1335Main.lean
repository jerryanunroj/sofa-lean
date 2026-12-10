import SofaProof.Paper.Ch13_P1335Area

/-!
# Proposition 13.3.5 (Assembly)

**Proposition 13.3.5.** Let `(f; φ, ψ)` be a balanced datum (Definition 13.3.1) with `ρ_β ≥ 0`
and `ℓ > 0`, satisfying (N1) and (N2) of Definition 13.3.4.  Then the set `S` of
Definition 13.3.4 is a pattern-I moving sofa (Definition 13.2.1), of area
`∫_0^θ ρ_β (1 + cos t) dt`.

`proposition_13_3_5` states this for `S = P1335.sofa θ φ ψ f = K \ (N ∪ b°)`, with the
following departures from the printed statement (see `Ch13_P1335.lean` for details):

* `ρ_β ≥ 0` is the hypothesis `∀ t ∈ (0, θ), 0 ≤ rhoB θ φ ψ f t` on the density table (13.3)
  (`ρ_β = rhoBeta θ f f'` agrees with `rhoB θ φ ψ f` off the countable set of breaks, and the
  table is continuous on each phase, so this is the same as `ρ_β ≥ 0` almost everywhere);
* the extra hypothesis `HeightGraph` (the left half of `Σ` is a graph over the height), under
  which `N ∪ b°` is described height by height instead of as the interior of the Jordan curve
  `Σ ∪ b` (Mathlib has no Jordan curve theorem).

"Pattern-I moving sofa" is stated as in `ThreeSofa.Valid3.Hyp.patternI`: `S` is nonempty,
compact and connected, lies in the strip `P`, and lies in the hallway `L_t(y(t))` for every
`t ∈ [0, θ]`, where `y = outerCorner θ f` is continuous with `y₂(0) = y₂(θ) = 1`; and `S` is a
moving sofa in the sense of the specification (`IsMovingSofa`), with the motion along
`pathOfArm θ f`.
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono

/-- **Proposition 13.3.5 (Assembly).**  For a balanced datum with `ρ_β ≥ 0`, `ℓ > 0`, (N1),
(N2) (and `HeightGraph`, see the module docstring), the set `S = K \ (N ∪ b°)` of
Definition 13.3.4 is a pattern-I moving sofa of area `∫_0^θ ρ_β (1 + cos t) dt`. -/
theorem proposition_13_3_5 {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ}
    (D : BalancedDatum θ f f' φ ψ Sb) (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 < ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) (n1 : N1 θ φ ψ f f')
    (n2 : N2 θ φ ψ f) (hg : HeightGraph θ φ ψ f) :
    (sofa θ φ ψ f).Nonempty ∧ IsCompact (sofa θ φ ψ f) ∧ IsConnected (sofa θ φ ψ f) ∧
      sofa θ φ ψ f ⊆ cap θ f ∧ sofa θ φ ψ f ⊆ Sofa.Hstrip ∧
      ContinuousOn (outerCorner θ f) (Icc 0 θ) ∧
      outerCorner θ f 0 1 = 1 ∧ outerCorner θ f θ 1 = 1 ∧
      (∀ t ∈ Icc 0 θ, sofa θ φ ψ f ⊆ Acute.hallAt θ t (outerCorner θ f t)) ∧
      IsMovingSofa θ (sofa θ φ ψ f) (fun t =>
        (rotateTranslate ↑((t : ℝ) * θ : ℝ) (pathOfArm θ f ((t : ℝ) * θ))).symm) ∧
      volume (sofa θ φ ψ f) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * (1 + cos t)) := by
  have H : Hyp θ f f' φ ψ Sb := ⟨D, hρ, hℓ, n1, n2, hg⟩
  have hc := H.isConnected_sofa
  have hsub := H.sofa_subset
  have hoc : outerCorner θ f = fun t => !₂[ThreeSofa.Y0 θ f t, ThreeSofa.Y1 θ f t] := by
    funext t; exact ThreeSofa.eq_vec2 _
  refine ⟨hc.nonempty, H.isCompact_sofa, hc, Set.sdiff_subset, fun p hp => ?_, ?_,
    ThreeSofa.Y1_zero _ _, ThreeSofa.Y1_self H.hf, fun t ht p hp => ?_,
    ThreeSofa.Valid3.isMovingSofa_of_subset H.h0.le
      (ThreeSofa.continuous_pathOfArm θ H.hf).continuousOn (pathOfArm_zero θ _) hsub hc
      H.isClosed_sofa, H.volume_sofa⟩
  · exact ⟨hp.1.1, hp.1.2.1⟩
  · rw [hoc]
    exact (ThreeSofa.continuous_vec2 (ThreeSofa.continuous_Y0 θ H.hf)
      (ThreeSofa.continuous_Y1 θ H.hf)).continuousOn
  · have h := hsub hp
    rw [Acute.sofaOfArm_eq_hallAt H.hs.ne'] at h
    exact mem_iInter₂.1 h.2 t ht

end AngledSofa.Ch13.P1335
