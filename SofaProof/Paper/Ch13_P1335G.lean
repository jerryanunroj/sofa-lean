import SofaProof.Paper.Ch13_P1335G5

/-!
# Proposition 13.3.5, as printed

**Proposition 13.3.5.** Let `(f; φ, ψ)` be a balanced datum (Definition 13.3.1) with `ρ_β ≥ 0`
and `ℓ > 0`, satisfying (N1) and (N2) of Definition 13.3.4.  Then the set `S` of
Definition 13.3.4 is a pattern-I moving sofa (Definition 13.2.1), of area
`∫_0^θ ρ_β (1 + cos t) dt`.

`proposition_13_3_5_printed` states this with the printed hypotheses only: unlike
`proposition_13_3_5` and `proposition_13_3_5_jordan`, it does not assume `HeightGraph`.  Here `S`
is `sofaJ θ φ ψ f = K \ (N ∪ b°)` with `N = insideOf (Σ ∪ b)` the interior of the Jordan curve
`Σ ∪ b`, exactly as in Definition 13.3.4.  The proof (files `Ch13_P1335G0.lean` to
`Ch13_P1335G5.lean`) applies the Jordan curve theorem for curves made of a segment and finitely
many `C¹` arcs (`Jordan.SegHyp.jordan`, `JordanCurve.lean`) to `Σ ∪ b`, and computes `|N|` by
the winding-number area formula.

The conclusions are those of `proposition_13_3_5_jordan`, except the two equalities
`N = nicheO` and `sofaJ = sofa`, which compare with the height-by-height construction that only
makes sense under `HeightGraph`.

The one remaining reading of the statement, shared with `proposition_13_3_5`: `ρ_β ≥ 0` is the
hypothesis `∀ t ∈ (0, θ), 0 ≤ rhoB θ φ ψ f t` on the density table (13.3) (`ρ_β = rhoBeta θ f f'`
agrees with `rhoB θ φ ψ f` off the countable set of breaks, and the table is continuous on each
phase, so this is the same as `ρ_β ≥ 0` almost everywhere).
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono Bornology

/-- **Proposition 13.3.5, as printed** (no `HeightGraph`).  For a balanced datum with
`ρ_β ≥ 0`, `ℓ > 0`, (N1) and (N2):

* `N`, the union of the bounded components of `ℝ² \ (Σ ∪ b)`, is nonempty, is a connected
  component of `ℝ² \ (Σ ∪ b)` (the only bounded one), and lies in `int K`;
* `S = K \ (N ∪ b°)` is the closed Jordan domain bounded by `J_S = (∂K \ b°) ∪ Σ`: its boundary
  is `J_S`, it is the closure of its interior, its interior is connected and bounded and is a
  connected component of `ℝ² \ J_S` (the union of the bounded ones), and its complement is
  connected and unbounded;
* `S` is a pattern-I moving sofa of area `∫_0^θ ρ_β (1 + cos t) dt`. -/
theorem proposition_13_3_5_printed {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ}
    (D : BalancedDatum θ f f' φ ψ Sb) (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 < ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) (n1 : N1 θ φ ψ f f')
    (n2 : N2 θ φ ψ f) :
    -- `N` is the interior of the Jordan curve `Σ ∪ b`
    (insideOf (sigma θ φ ψ f ∪ base θ f)).Nonempty ∧
      (∀ p ∈ insideOf (sigma θ φ ψ f ∪ base θ f),
        connectedComponentIn (sigma θ φ ψ f ∪ base θ f)ᶜ p =
          insideOf (sigma θ φ ψ f ∪ base θ f)) ∧
      insideOf (sigma θ φ ψ f ∪ base θ f) ⊆ interior (cap θ f) ∧
      -- `S` is the closed Jordan domain bounded by `(∂K \ b°) ∪ Σ`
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
        ENNReal.ofReal (∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * (1 + cos t)) := by
  have H : HypP θ f f' φ ψ Sb := ⟨D, hρ, hℓ, n1, n2⟩
  have hc := H.isConnected_sofaJ
  have hsub := H.sofaJ_subset
  have hoc : outerCorner θ f = fun t => !₂[ThreeSofa.Y0 θ f t, ThreeSofa.Y1 θ f t] := by
    funext t; exact ThreeSofa.eq_vec2 _
  refine ⟨H.inside_nonempty, fun p hp => H.split.comp_in p hp, H.inside_subset_interior,
    H.frontier_sofaJ, H.closure_interior_sofaJ, H.isConnected_interior_sofaJ,
    H.isBounded_interior_sofaJ, fun p hp => H.comp_jordanS' hp, H.insideOf_jordanS',
    H.isConnected_compl_sofaJ, H.not_isBounded_compl_sofaJ,
    hc.nonempty, H.isCompact_sofaJ, hc, Set.sdiff_subset, fun p hp => ?_, ?_,
    ThreeSofa.Y1_zero _ _, ThreeSofa.Y1_self H.hf, fun t ht p hp => ?_,
    ThreeSofa.Valid3.isMovingSofa_of_subset H.h0.le
      (ThreeSofa.continuous_pathOfArm θ H.hf).continuousOn (pathOfArm_zero θ _) hsub hc
      H.isClosed_sofaJ, H.volume_sofaJ⟩
  · exact ⟨hp.1.1, hp.1.2.1⟩
  · rw [hoc]
    exact (ThreeSofa.continuous_vec2 (ThreeSofa.continuous_Y0 θ H.hf)
      (ThreeSofa.continuous_Y1 θ H.hf)).continuousOn
  · have h := hsub hp
    rw [Acute.sofaOfArm_eq_hallAt H.hs.ne'] at h
    exact mem_iInter₂.1 h.2 t ht

end AngledSofa.Ch13.P1335
