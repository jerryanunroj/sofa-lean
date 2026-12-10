import SofaProof.Paper.Ch21_T2121
import SofaProof.Obtuse.PatternI.W2092Lim
import SofaProof.Obtuse.PatternI.W2092GMain

/-!
# Lemma 20.9.2 (Separation of any other maximizer), as printed

Write `M = µ*_I(θ)`, `π/2 < θ ≤ θc`. Suppose `S ∈ S_I`, `|S| = M`, `max_S z₂ = 1` and the
horizontal projection of `S` is an interval. Unless `S` is a horizontal translate of `G_θ`, it
admits the separation (20.8), possibly after reflection in a vertical line. In particular for
some `u ∈ [0, θ]` and `ν ∈ J`, `h_S(ν) < q_S(u) · u_ν` (20.18). For `G_θ` the reverse
inequality is strict for all `u`, `ν` in these ranges.

The repository's statement `Lem2092` is about the family `OtherMax`, which also asks for
`S ⊆ [0, dθ] × [0, 1]`. That hypothesis is not used by its proof (`lem2092_of`), and it is
dropped here: the proof below is `lem2092_of` without it. Since `S ⊆ P`, the hypothesis
`max_S z₂ = 1` is "`S` has a point at height one"; "an interval as projection" is
`OrdConnected (projX S)`.

## Main results

* `Ch20L2092.struct2092_closed : Struct2092`, `Ch20L2092.gReverse2092_closed : GReverse2092`.
* `Ch20L2092.lem2092_sep`: the separation, without the bounding box.
* `Ch20L2092.lem2092_full`: **Lemma 20.9.2**, all of it: the separation, the inequality
  (20.18) in the original frame, and the strict reverse inequality for `G_θ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch20L2092

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

open AngledSofa.Obtuse.Ch21T in
/-- Theorem 20.8.8 with Theorems 19.6.1 and 19.6.2 (`Struct2092`), unconditionally (the term
used by `ObtuseRest.lem2092`). -/
theorem struct2092_closed : Struct2092 :=
  struct2092_of_steps (C2076.cor2076_of (C2076.prop2031_of C2076.lem1223O)
      (rest.thm2023 Ch21.po') (rest.prop2067 Ch21.po') (C2076.thm2075_of bounds1527
        (rest.thm2023 Ch21.po')
        (C2076.prop2072_of' (rest.thm2023 Ch21.po') (rest.prop2052 Ch21.po')) C2076.lem2073
        (C2076.floor2075_of' (rest.thm2023 Ch21.po') (rest.prop2067 Ch21.po'))
        (C2076.survFloor2075_of (rest.thm2023 Ch21.po') (rest.prop2052 Ch21.po'))
        (C2076.disp2075_of (rest.thm2023 Ch21.po') (rest.prop2052 Ch21.po')
          (rest.prop2067 Ch21.po')) C2076.refl2075) C2076.thm2042b) C2071.lem2071
    (P2086.prop2086_of C2087V.lem2082V P2086.lem2084A P2086.prop2085A P2086.prop2086A)
    (C2087.cor2087_of C2076.kin195) (exists_refCut_of (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
      (rest.refTriple Ch21.po') (sec1959Inputs.prop1959 rest.phiGFacts))
    (rest.gobtuseFacts Ch21.po')

open AngledSofa.Obtuse.Ch21T in
/-- The last sentence of Lemma 20.9.2 (`GReverse2092`), unconditionally. -/
theorem gReverse2092_closed : GReverse2092 :=
  gReverse2092_of (apexRect2092_of Ch21.po rest.fiveValidity rest.obtuseSigma
    (apexStrict2092_of Ch21.po rest.fiveValidity rest.obtuseSigma))

/-- A nonempty compact subset of `ℝ` that is order-connected is a closed interval. -/
theorem eq_Icc_of_ordConnected {A : Set ℝ} (hc : IsCompact A) (hne : A.Nonempty)
    (ho : A.OrdConnected) : ∃ a b : ℝ, A = Icc a b := by
  refine ⟨sInf A, sSup A, Subset.antisymm (fun x hx => ⟨csInf_le hc.bddBelow hx,
    le_csSup hc.bddAbove hx⟩) ?_⟩
  exact ho.out (hc.sInf_mem hne) (hc.sSup_mem hne)

/-- **Lemma 20.9.2**, the separation: for `π/2 < θ ≤ θc`, a set `S ∈ S_I` with `|S| = µ*_I(θ)`,
a point at height one and an interval as horizontal projection, which is not a horizontal
translate of `G_θ`, admits the separation (20.8), possibly after reflection. -/
theorem lem2092_sep {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) {S : Set ℝ²} (hSI : S ∈ classI θ)
    (hvol : volume S = muI θ) (htop : ∃ p ∈ S, p 1 = 1) (hproj : (projX S).OrdConnected)
    (hnot : ¬ IsHTranslateG θ S) : Separation θ S ∨ Separation θ (reflectX S) := by
  obtain ⟨p, hp, hp1⟩ := htop
  by_contra hsep
  rw [not_or] at hsep
  obtain ⟨hn1, hn2⟩ := hsep
  have hπ : θ < π := lt_of_le_of_lt hc (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hSc : IsCompact S := hSI.1
  have hne : S.Nonempty := ⟨p, hp⟩
  have hproj' := eq_Icc_of_ordConnected (isCompact_projX hSc) (hne.image _) hproj
  have htop := supportFn_pi_div_two_eq_one hSc hSI.2.1 hp hp1
  have hK := isCapI_capOf hSc hne hSI.2.1 hs hθ0 htop
  have hsub := subset_capOf_sdiff_nicheI hSI hne hs hθ0
  have harea : areaI θ (capOf θ S) = muI θ :=
    le_antisymm (volume_le_muI (sdiff_nicheI_mem_classI hK hs.ne'))
      (hvol ▸ measure_mono hsub)
  have hsupp : ∀ ψ ∈ Jθ θ, supportFn S ψ = supportFn (capOf θ S) ψ := fun ψ hψ =>
    (supportFn_capOf hSc hne hSI.2.1 hs hθ0 hψ).symm
  obtain ⟨x, hKx⟩ := struct2092_closed θ h0 hc _ S hK harea hSc hne hsub hsupp hproj' hn1 hn2
  have F := Ch21T.rest.gobtuseFacts Ch21.po' θ h0 hc
  set v : ℝ² := !₂[x, 0]
  set G := Gobtuse θ
  have hKs : capOf θ S \ nicheI θ (capOf θ S) = (· + v) '' G := by
    rw [hKx, sdiff_nicheI_translate F.isCap.isCompact F.isCap.nonempty v, ← F.eq_sdiff]
  have hGc : IsCompact G := (gobtuseMem θ h0 hc).1
  apply hnot
  refine ⟨x, ?_⟩
  refine eq_of_subset_of_volume_eq (closure_interior_translate F.regular v) hSc.isClosed
    (hKs ▸ hsub) ?_ ?_
  · exact (hGc.image (continuous_add_const v)).measure_lt_top.ne
  · rw [← hKs, hvol]; exact harea.symm

/-- **Lemma 20.9.2 (Separation of any other maximizer).** Let `π/2 < θ ≤ θc` and
`M = µ*_I(θ)`. Suppose `S ∈ S_I`, `|S| = M`, `max_S z₂ = 1` and the horizontal projection of
`S` is an interval. Unless `S` is a horizontal translate of `G_θ`, it admits the
separation (20.8), possibly after reflection in a vertical line; in particular
`h_S(ν) < q_S(u) · u_ν` (20.18) for some `u ∈ [0, θ]` and `ν ∈ J`. For `G_θ` the reverse
inequality is strict for all `u ∈ [0, θ]` and `ν ∈ J`. -/
theorem lem2092_full {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    (∀ S ∈ classI θ, volume S = muI θ → (∃ p ∈ S, p 1 = 1) → (projX S).OrdConnected →
      ¬ IsHTranslateG θ S →
      (Separation θ S ∨ Separation θ (reflectX S)) ∧
        ∃ w ∈ Icc 0 θ, ∃ ν ∈ Jθ θ, supportFn S ν < ⟪innerC θ S w, u ν⟫) ∧
    ∀ w ∈ Icc 0 θ, ∀ ν ∈ Jθ θ, ⟪innerC θ (Gobtuse θ) w, u ν⟫ < supportFn (Gobtuse θ) ν := by
  refine ⟨fun S hSI hvol htop hproj hnot => ?_, gReverse2092_closed θ h0 hc⟩
  have hsep := lem2092_sep h0 hc hSI hvol htop hproj hnot
  refine ⟨hsep, ?_⟩
  obtain ⟨w, hw, ν, hν, hlt⟩ : Witness θ S := by
    rcases hsep with h | h
    · exact witness_of_separation h
    · exact witness_of_separation_reflectX h
  refine ⟨w, hw, ν, ⟨by linarith [hν.1], by linarith [hν.2]⟩, ?_⟩
  rwa [inner_innerC_u]

end AngledSofa.Obtuse.PatternI.Ch20L2092
