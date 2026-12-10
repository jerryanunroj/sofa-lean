import SofaProof.Paper.Ch20_L2066

/-!
# Theorem 20.8.8 (structure of maximizers), with "in particular when `S` is connected"

"Let `π/2 < θ ≤ θc`. Let `K` be a maximizing cap with a compact `S ⊆ K ∖ N(K)` satisfying
`h_S = h_K` on `J` and having interval projection. Assume that neither `S` nor its reflection in
a vertical line admits the separation (20.8). This holds in particular when `S` is connected.
Then `K` is a structured maximizer in the sense of Definition 19.5.1."

`Thm2088` (`S2088Defs.lean`) is the statement under the separation hypothesis; it is proved by
`thm2088_of` from its named steps, all proved (`thm2088_closed` below assembles the same terms
as `Ch20L2092.struct2092_closed`). Here we add the remark:

* `no_separation_of_preconnected`: if `S` is (pre)connected, neither `S` nor its reflection
  admits (20.8). By Lemma 20.6.4 (`pieces_disjoint`) and since `S` avoids the wedges
  (`L2066R.cover_genSet`, `L2066R.cover_reflect`), a separation would split `S` (or its
  reflection) into two disjoint nonempty closed pieces.
* `thm2088_connected`: **Theorem 20.8.8** for a connected generating set.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

open AngledSofa.Obtuse.Ch21T in
/-- **Theorem 20.8.8**, unconditionally (from its proved named steps, as in
`Ch20L2092.struct2092_closed`). -/
theorem thm2088_closed : Thm2088 :=
  thm2088_of (C2076.cor2076_of (C2076.prop2031_of C2076.lem1223O)
      (rest.thm2023 Ch21.po') (rest.prop2067 Ch21.po') (C2076.thm2075_of bounds1527
        (rest.thm2023 Ch21.po')
        (C2076.prop2072_of' (rest.thm2023 Ch21.po') (rest.prop2052 Ch21.po')) C2076.lem2073
        (C2076.floor2075_of' (rest.thm2023 Ch21.po') (rest.prop2067 Ch21.po'))
        (C2076.survFloor2075_of (rest.thm2023 Ch21.po') (rest.prop2052 Ch21.po'))
        (C2076.disp2075_of (rest.thm2023 Ch21.po') (rest.prop2052 Ch21.po')
          (rest.prop2067 Ch21.po')) C2076.refl2075) C2076.thm2042b) C2071.lem2071
    (P2086.prop2086_of C2087V.lem2082V P2086.lem2084A P2086.prop2085A P2086.prop2086A)
    (C2087.cor2087_of C2076.kin195)

/-- A separation (20.8) at `w` of a compact set `S` whose pieces at `w` cover it contradicts
preconnectedness. -/
theorem not_sepAt_of_preconnected {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) {S : Set ℝ²}
    (hSc : IsCompact S) (hS : IsPreconnected S) {w ν : ℝ}
    (hcov : S = pieceR θ S w ∪ pieceL θ S w) : ¬ SepAt θ S w ν := by
  intro hsep
  have hdis := pieces_disjoint h0 hπ hSc hsep
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩, -⟩ := hsep
  obtain ⟨z, hzS, hzR, hzL⟩ := isPreconnected_closed_iff.1 hS (pieceR θ S w) (pieceL θ S w)
    (C2076.L2066R.isClosed_pieceR hSc w) (C2076.L2066R.isClosed_pieceL hSc w) hcov.subset
    ⟨r, hr.1, hr⟩ ⟨l, hl.1, hl⟩
  exact Set.disjoint_left.1 hdis hzR hzL

/-- **Theorem 20.8.8**, "this holds in particular when `S` is connected": under the hypotheses
of Section 20.6.2 (`GenSet`), if `S` is preconnected, neither `S` nor its reflection admits the
separation (20.8). -/
theorem no_separation_of_preconnected {θ : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) {K S : Set ℝ²}
    (hG : C2076.GenSet θ K S) (hS : IsPreconnected S) :
    ¬ Separation θ S ∧ ¬ Separation θ (reflectX S) := by
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hrc : IsCompact (reflectX S) := hG.compact.image (by fun_prop)
  have hrS : IsPreconnected (reflectX S) := hS.image _ (by fun_prop : Continuous
    fun z : ℝ² => (!₂[-z 0, z 1] : ℝ²)).continuousOn
  refine ⟨fun ⟨w, hw, ν, hsep⟩ => ?_, fun ⟨w, hw, ν, hsep⟩ => ?_⟩
  · exact not_sepAt_of_preconnected hθ0 hπ hG.compact hS
      (C2076.L2066R.cover_genSet hπ hθ0 hG hw) hsep
  · have hw' : θ - w ∈ Icc 0 θ := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have hcov := C2076.L2066R.cover_reflect hπ hθ0 hG hw'
    rw [sub_sub_cancel] at hcov
    exact not_sepAt_of_preconnected hθ0 hπ hrc hrS hcov hsep

/-- **Theorem 20.8.8** for a connected generating set: for `π/2 < θ ≤ θc`, a maximizing cap `K`
with a compact connected `S ⊆ K ∖ N(K)` satisfying `h_S = h_K` on `J` and having interval
projection is a structured maximizer (Definition 19.5.1). -/
theorem thm2088_connected {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) {K S : Set ℝ²}
    (hG : C2076.GenSet θ K S) (hS : IsPreconnected S) : IsStructuredMax θ K := by
  have hπ : θ < π := hc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  obtain ⟨h1, h2⟩ := no_separation_of_preconnected h0 hπ hG hS
  exact thm2088_closed θ h0 hc K S
    ⟨hG.cap, hG.area, hG.compact, hG.nonempty, hG.sub, hG.supp, hG.proj, h1, h2⟩

end AngledSofa.Obtuse.PatternI
