import SofaProof.Paper.Ch19_C1976
import SofaProof.Paper.Ch17_T1701

/-!
# Theorem 21.2.1 (Obtuse angles): the clauses on the motions of the optimal sofas

Theorem 21.2.1 ends: "Every motion of an optimal sofa congruent to `G_θ` has `ω ≥ θ`, and every
motion of an optimal sofa congruent to `T_θ` has `ω ≤ θ − π`." Here `ω` is the net rotation of
the motion (`PatternI.HasNetRotation`, Lemma 3.2.1), and an optimal sofa is a moving sofa
whose area is the optimal area `µ(θ) = sofaConstant θ`.

The remaining clauses of Theorem 21.2.1 (the value of `µ(θ)` and the maximizers up to
congruence) are `Obtuse.thm2121` with the specification fields (`five_of`, `three_of`,
`tearOptimal_of`, `equalityCases_*`); `thm2121_closed` below is the unconditional instance.

The optimal sofas congruent to `G_θ` occur for `π/2 < θ ≤ θc`, and those congruent to `T_θ`
for `θc ≤ θ < π` (Theorem 21.2.1); the two clauses are stated on these ranges.

The proof is that of Theorem 21.2.1 itself, run for one motion: a full turn `ω ≥ θ` puts the
sofa in `S_I`, a reverse turn `ω ≤ θ − π` in `S_II`, and a partial turn in `S_ω`
(Lemma 3.2.1). Theorems 17.0.1, 18.1.1(c), 19.8.2, 20.9.4, Corollary 19.7.6, Lemmas 3.4.2 and
21.1.1 and the distinctness of `G_θc` and `T_θc` exclude every other case.

## Main results

* `Ch21T.thm2121_closed : Thm2121`, `Ch21T.thm2094_closed : Thm2094`: closed instances.
* `Ch21T.sofaConstant_eq_Mlb`: `µ(θ) = M_lb(θ)` on `(π/2, π)`.
* `Ch21T.thm2121_motion_G`: every motion of an optimal sofa congruent to `G_θ` has `ω ≥ θ`.
* `Ch21T.thm2121_motion_T`: every motion of an optimal sofa congruent to `T_θ` has
  `ω ≤ θ − π`.
-/

noncomputable section

namespace AngledSofa.Obtuse.Ch21T

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal unitInterval

/-! ## Closed inputs -/

theorem rest : ObtuseRest := obtuseRestInputs.toRest obtuseFiveInputs

/-- **Theorem 21.2.1** (`Thm2121`), unconditionally. -/
theorem thm2121_closed : Thm2121 := thm2121_of lem321 Ch21.po' rest

/-- **Theorem 20.9.4** (`Thm2094`), unconditionally (the term used by `thm2121_of`). -/
theorem thm2094_closed : Thm2094 :=
  PatternI.thm2094_of_ch20 (rest.lem2093 Ch21.po') (rest.lem2092 Ch21.po')
    (PatternI.extLimit2094_of (rest.lem2092 Ch21.po')
      (PatternI.gReverse2092_of (PatternI.apexRect2092_of Ch21.po
        rest.fiveValidity rest.obtuseSigma
        (PatternI.apexStrict2092_of Ch21.po rest.fiveValidity rest.obtuseSigma))))
    (PatternI.lem2065_of (PatternI.lem2065feas_of
      (PatternI.lem2064overlap_of PatternI.two_thirds_lt_sin_θc))) rest.obtuseSigma

/-- **Theorem 19.8.2** (`Thm1982`), unconditionally. -/
theorem thm1982_closed : Thm1982 :=
  PatternI.thm1982_of' lem1433 Ch21.po Ch21.obtuseLower ThreePhaseMatch.g3StrictAnti

/-- **Corollary 19.7.6** (`Cor1976`), unconditionally. -/
theorem cor1976_closed : Cor1976 :=
  PatternI.cor1976_of lem1971 thm1974 Ch21.po Ch21.obtuseLower five_thirds_lt_Tarea_θc

/-- `G_θc` and `T_θc` are not congruent. -/
theorem distinct_closed : ∀ g : E(2), g '' Gobtuse θc ≠ teardrop θc := by
  have h₂ : θ₂ ≤ θc := (θ₂_lt_θc Ch21.po).le
  have hr := mem_threePhaseRange_of_mem_Icc Ch21.po h₂ le_rfl
  have hs := threePhaseSpec_threePhaseAngle Ch21.po hr
  exact ThreeSofa.distinct Ch21.po (ThreeSofa.T1_on (θc_le_β Ch21.po') _ _ h₂ le_rfl hs)
    (ThreeSofa.T2_on (θc_le_β Ch21.po') _ _ h₂ le_rfl hs)

/-- `G_θ` moves on `(π/2, θc]`. -/
theorem gobtuseMoves_closed : GobtuseMoves :=
  Obtuse.gobtuseMoves_of Ch21.po (FiveSofa.fiveMoves_of_sigma rest.obtuseSigma)
    (fun θ t₁ h₀ h₁ hs => (threeMoves_of Ch21.po' rest θ t₁ h₀ h₁ hs).1)

/-- The optimal area is `µ(θ) = M_lb(θ)` on `(π/2, π)` (Theorem 21.2.1). -/
theorem sofaConstant_eq_Mlb {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) : sofaConstant θ = Mlb θ := by
  rcases le_or_gt θ θc with h | h
  · rw [sofaConstant_eq_Gobtuse Ch21.po thm2121_closed h0 h (gobtuseMoves_closed θ h0 h),
      Mlb_of_le h]
  · rw [sofaConstant_eq_teardrop Ch21.po thm2121_closed Ch21.obtuseLower.crossing h.le h1,
      Mlb_of_lt h]

/-- If `s = g '' X` and `s = g' '' Y`, then `X` is congruent to `Y`. -/
theorem congr_of_eq {X Y s : Set ℝ²} {g g' : E(2)} (h : s = g '' X) (h' : s = g' '' Y) :
    (g.trans g'.symm) '' X = Y := by
  rw [AffineIsometryEquiv.coe_trans, image_comp, ← h, h', ← image_comp]
  simp

theorem Mlb_pos {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) : 0 < Mlb θ :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Monotonicity.Tarea_pos h0.le h1))
    (tear_le_Mlb Ch21.po Ch21.obtuseLower h0 h1)

/-- A partial turn on the pattern-II side is never optimal (Theorem 18.1.1(c)). -/
theorem not_partialII {θ ω : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hω0 : θ - π < ω)
    (hω1 : ω ≤ θ - π / 2) {s : Set ℝ²} (hs : s ∈ classOmega θ ω) : volume s ≠ Mlb θ :=
  ((rest.thm1811c θ h0 h1 ω hω0 hω1 s hs).trans_le
    (tear_le_Mlb Ch21.po Ch21.obtuseLower h0 h1)).ne

/-! ## The motion clauses -/

/-- **Theorem 21.2.1**, motions of `G_θ`: for `π/2 < θ ≤ θc`, every motion of an optimal sofa
congruent to `G_θ` has net rotation `ω ≥ θ`. -/
theorem thm2121_motion_G {θ : ℝ} (h0 : π / 2 < θ) (hθ : θ ≤ θc) {s : Set ℝ²} {m : I → E(2)}
    {ω : ℝ} (hm : HasNetRotation θ s m ω) (hopt : volume s = sofaConstant θ)
    (hG : ∃ g : E(2), s = g '' Gobtuse θ) : θ ≤ ω := by
  have hpi := pi_pos
  have h1 : θ < π := hθ.trans_lt (θc_lt_pi Ch21.po)
  rw [sofaConstant_eq_Mlb h0 h1] at hopt
  obtain ⟨g, hg⟩ := hG
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt ω (θ - π) with hII | hII
  · -- reverse turn: pattern II (Theorem 17.0.1)
    have hs := mem_classII_of_hasNetRotation (by linarith) h1 hm hII
    obtain ⟨hb, he⟩ := (thm1700_proved θ h0 h1).2 s hs
    rcases hθ.lt_or_eq with hθ' | hθ'
    · exact absurd hopt (hb.trans_lt (tear_lt_Mlb Ch21.po Ch21.obtuseLower h0 hθ')).ne
    · subst hθ'
      rw [Mlb_eq_tear Ch21.po Ch21.obtuseLower.crossing le_rfl h1] at hopt
      obtain ⟨x, hx⟩ := he hopt
      rw [← image_translateE2] at hx
      exact distinct_closed _ (congr_of_eq hg hx)
  · have hs := mem_classOmega_of_hasNetRotation (by linarith) h1 hm
    rcases le_or_gt ω (θ - π / 2) with hω' | hω'
    · exact not_partialII h0 h1 hII hω' hs hopt
    · -- partial turn next to pattern I: Lemmas 3.4.2 and 21.1.1
      have hs' : s ∈ classOmega θ (θ - (θ - ω)) := by rwa [sub_sub_cancel]
      have hne : s.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        rw [measure_empty] at hopt
        exact (Mlb_pos h0 h1).ne' hopt.symm
      exact not_congr_Gobtuse_of_mem_classOmega lem2111 h0 hθ (by linarith) (by linarith) hs'
        hne ⟨g, hg⟩

/-- **Theorem 21.2.1**, motions of `T_θ`: for `θc ≤ θ < π`, every motion of an optimal sofa
congruent to `T_θ` has net rotation `ω ≤ θ − π`. -/
theorem thm2121_motion_T {θ : ℝ} (hθ : θc ≤ θ) (h1 : θ < π) {s : Set ℝ²} {m : I → E(2)}
    {ω : ℝ} (hm : HasNetRotation θ s m ω) (hopt : volume s = sofaConstant θ)
    (hT : ∃ g : E(2), s = g '' teardrop θ) : ω ≤ θ - π := by
  have hpi := pi_pos
  have h0 : π / 2 < θ := (pi_div_two_lt_θc Ch21.po).trans_le hθ
  rw [sofaConstant_eq_Mlb h0 h1] at hopt
  obtain ⟨g, hg⟩ := hT
  by_contra hlt
  rw [not_le] at hlt
  -- a set of `S_I` of area `M_lb(θ)` is a translate of `G_θc`, which is not congruent to `T_θc`
  have hI : ∀ S ∈ classI θ, (∃ g' : E(2), S = g' '' s) → volume S ≠ Mlb θ := by
    rintro S hS ⟨g', hg'⟩ he
    obtain ⟨-, he'⟩ := classI_bound Ch21.po Ch21.obtuseLower thm1982_closed thm2094_closed h0 h1 hS
    obtain ⟨hθ', g'', hg''⟩ := he' he
    have hc : θ = θc := le_antisymm hθ' hθ
    subst hc
    have hS' : S = (g.trans g') '' teardrop θc := by
      rw [hg', hg, AffineIsometryEquiv.coe_trans, image_comp]
    exact distinct_closed _ (congr_of_eq hg'' hS')
  rcases le_or_gt θ ω with hfull | hfull
  · -- full turn: pattern I
    exact hI s (mem_classI_of_hasNetRotation (by linarith) h1 hm hfull)
      ⟨AffineIsometryEquiv.refl ℝ ℝ², by simp⟩ hopt
  · have hs := mem_classOmega_of_hasNetRotation (by linarith) h1 hm
    rcases le_or_gt ω (θ - π / 2) with hω' | hω'
    · exact not_partialII h0 h1 hlt hω' hs hopt
    · -- partial turn next to pattern I (Corollary 19.7.6)
      have hs' : s ∈ classOmega θ (θ - (θ - ω)) := by rwa [sub_sub_cancel]
      rcases cor1976_closed θ h0 h1 (θ - ω) (by linarith) (by linarith) s hs' with
        hlt' | ⟨hb, he⟩
      · exact hlt'.ne hopt
      · rcases hθ.lt_or_eq with hθ' | hθ'
        · exact (hb.trans_lt (muI_lt_Mlb Ch21.po Ch21.obtuseLower thm1982_closed
            thm2094_closed hθ' h1)).ne hopt
        · subst hθ'
          have hmu : muI θc = Mlb θc := by
            rw [Mlb_of_le le_rfl]
            exact (thm2094_closed θc (pi_div_two_lt_θc Ch21.po) le_rfl).1
          obtain ⟨g', hg'⟩ := he (hopt.trans hmu.symm)
          refine hI _ hg' ⟨g', rfl⟩ ?_
          rw [volume_image_E2]; exact hopt

end AngledSofa.Obtuse.Ch21T
