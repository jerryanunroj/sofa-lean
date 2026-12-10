import SofaProof.Obtuse.PatternI.C2076Exp2023AsmB
import SofaProof.Obtuse.PatternI.C2076Thm2023
import SofaProof.ThreePhase.G3Mono

/-!
# Theorem 20.2.3(b): the refined balancing law of the limit cap

`exp2023_of` proves `Exp2023` (Theorem 20.2.3(b)) from Lemma 20.2.1 (`Lem2021`) and
Lemma 20.2.2 (`Lem2022`).

The densities are `ρ_α = min(M, ρ_raw)` and `ρ_β`, where `ρ_raw` is the pointwise bound of
the theorem: `Λ(G)`, improved to `G⁻` if `F < 0`, to `Λ⁺(G)` if `F > 0`, and to `0` if
`q₂ < 0`. They are bounded, measurable, and satisfy the pointwise inequalities almost
everywhere (everywhere off the countable set of normals of the nondegenerate faces). The
interval bounds `σ_{K,exp}(α([a, b])) ≤ ∫_a^b ρ_α` are `SeqData.alpha_bound` and
`SeqData.beta_bound`.

The proof follows Section 20.2 of the paper:

* the node bounds (20.5): `C2076Exp2023Ray.lean` and `C2076Exp2023Node.lean`, from
  Lemma 20.2.1;
* their expansion in `δ`: `C2076Exp2023Lim.lean` and `C2076Exp2023Pt.lean`;
* the convergence of the arms: `C2076Exp2023Conv.lean`;
* the polygon structure: `C2076Exp2023Poly.lean`;
* the end nodes and the uniform bound: `C2076Exp2023Seq.lean` and `C2076Exp2023Unif.lean`;
* the limit, with Lemma 20.2.2: `C2076Exp2023Abs.lean`, `C2076Exp2023SeqPt.lean` and
  `C2076Exp2023Asm*.lean`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open E2023

/-- **Theorem 20.2.3(b)** from Lemmas 20.2.1 and 20.2.2. -/
theorem exp2023_of (hL : Lem2021) (hL2 : Lem2022) : Exp2023 := by
  intro θ h0 h1 K hApp hcap hg harea
  obtain ⟨k, Ks, εs, hmono, hpoly, hlim, hmu, heps0, hfv, hepslim⟩ := hApp.seq
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hint := interior_nonempty_of_area hcap h0 hπ harea
  have intN : ∀ i, (interior (Ks i)).Nonempty := fun i =>
    interior_nonempty_of_volume (hpoly i).1.convex (hpoly i).1.isCompact
      ((muI_pos (sin_ne_zero' h0 hπ)).trans_le ((hmu i).trans (measure_mono sdiff_subset)))
  have hS : SeqData θ K k Ks εs :=
    ⟨h0, h1, hπ, hmono, hpoly, hlim, heps0, hfv, hepslim, hcap, hg, intN⟩
  obtain ⟨MA, hMA0, hunifA⟩ := hS.unifA hL
  obtain ⟨MB, hMB0, hunifB⟩ := hS.unifB hL
  have hKc := hcap.isCompact
  have hKne := hcap.nonempty
  have hF : ∀ t, edgeLength K (al θ t) = 0 → sFr θ K t / sin θ = armF θ K t := by
    intro t ht
    rw [armF_eq_sFl]
    have := sFr_sub_sFl θ K t
    rw [ht] at this
    congr 1; linarith
  refine ⟨⟨rhoA θ K MA, measurable_rhoA hKc hKne MA,
    ⟨MA, fun t => by rw [abs_of_nonneg (rhoA_nonneg hMA0 t)]; exact rhoA_le MA t⟩,
    fun a b ha hab hb => hS.alpha_bound hL hL2 hint hMA0 hunifA ha hab hb, ?_⟩,
    ⟨rhoB θ K MB, measurable_rhoB hKc hKne MB,
    ⟨MB, fun t => by rw [abs_of_nonneg (rhoB_nonneg hMB0 t)]; exact rhoB_le MB t⟩,
    fun a b ha hab hb => hS.beta_bound hL hL2 hint hMB0 hunifB ha hab hb, ?_⟩⟩
  · filter_upwards [SideLimit.ae_edgeLength_al_eq_zero hKc hKne θ] with t ht _
    rw [rhoA, hF t ht]
    refine ⟨(min_le_right _ _).trans (lawRaw_le_lawAbs _ _ _),
      fun h => (min_le_right _ _).trans (lawRaw_le_neg _ _ _ h),
      fun h => (min_le_right _ _).trans (lawRaw_le_plus _ _ _ h), fun h => ?_⟩
    rw [lawRaw_of_neg _ _ _ h, min_eq_right hMA0]
  · filter_upwards [SideLimit.ae_edgeLength_al_eq_zero hKc hKne θ] with t ht _
    rw [rhoB, hF t ht]
    refine ⟨(min_le_right _ _).trans (lawRaw_le_lawAbs _ _ _),
      fun h => (min_le_right _ _).trans (lawRaw_le_neg _ _ _ h),
      fun h => (min_le_right _ _).trans (lawRaw_le_plus _ _ _ h), fun h => ?_⟩
    rw [lawRaw_of_neg _ _ _ h, min_eq_right hMB0]

end AngledSofa.Obtuse.PatternI.C2076
