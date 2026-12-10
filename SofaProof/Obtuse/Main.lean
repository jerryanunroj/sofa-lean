import SofaProof.Obtuse.Interfaces
import SofaProof.Teardrop.Main
import SofaProof.Monotonicity.Teardrop

/-!
# Theorem 21.2.1 (obtuse angles) from the named obligations of Part III

`thm2121` proves Theorem 21.2.1 for moving sofas (`Thm2121`). It takes the named obligations of
`Obtuse/Interfaces.lean` as hypotheses. The rest of the file turns `Thm2121` into the fields of
the specification that need the upper bound:

* `five_of`, `three_of`, `tearOptimal_of`: the `sofaConstant` parts of the fields `five`,
  `three`, `tearOptimal` of `ObtuseBounds`, in the shapes of `ObtuseBoundsRest`
  (`SofaProof/Assembly.lean`);
* `equalityCases_obtuse`, `equalityCases_crossing`, `equalityCases_teardropOnly`: the fields
  `obtuse`, `crossing`, `teardropOnly` of `EqualityCases`.

`gerverBranch_eq` shows that every Gerver branch agrees with `obtuseFivePhaseConstants` on
`[π/2, θ₂)`. It needs only `ObtuseParameters.fiveUnique` (`IsGerverBranch.eqOn`), so it is
proved, not an obligation.

`not_congr_Gobtuse_of_mem_classOmega` is the last step of the printed proof of
Theorem 21.2.1: by Lemma 21.1.1 and Lemma 3.4.2, a set of `S_{θ−ε}`, `0 < ε < π/2`, is never
congruent to `G_θ`. `thm2121` itself does not need it, because the equality case of
Corollary 19.7.6 already gives a congruent copy of `G_θ`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal unitInterval

/-! ## The value `M_lb` -/

theorem Mlb_of_le {θ : ℝ} (h : θ ≤ θc) : Mlb θ = volume (Gobtuse θ) := if_pos h

theorem Mlb_of_lt {θ : ℝ} (h : θc < θ) : Mlb θ = volume (teardrop θ) := if_neg (not_le.mpr h)

/-- `M_lb(θ) = T(θ)` on `[θc, π)`. -/
theorem Mlb_eq_tear (po : ObtuseParameters) (hc : volume (Gobtuse θc) = volume (teardrop θc))
    {θ : ℝ} (h0 : θc ≤ θ) (h1 : θ < π) : Mlb θ = ENNReal.ofReal (Tarea θ) := by
  have hπ2 : π / 2 ≤ θ := (pi_div_two_lt_θc po).le.trans h0
  rw [← Teardrop.obtuseBounds_tearArea' θ hπ2 h1]
  rcases h0.lt_or_eq with h | h
  · exact Mlb_of_lt h
  · subst h
    rw [Mlb_of_le le_rfl, hc]

/-- Corollary 16.6.2 below `θc`: `T(θ) < M_lb(θ)` on `(π/2, θc)` (Lemma 14.3.2 with
`ObtuseLower`). -/
theorem tear_lt_Mlb (po : ObtuseParameters) (hl : ObtuseLower) {θ : ℝ} (h0 : π / 2 < θ)
    (h1 : θ < θc) : ENNReal.ofReal (Tarea θ) < Mlb θ := by
  have hc0 := pi_div_two_lt_θc po
  have hc1 := θc_lt_pi po
  rw [Mlb_of_le h1.le]
  calc ENNReal.ofReal (Tarea θ) < ENNReal.ofReal (Tarea θc) :=
        (ENNReal.ofReal_lt_ofReal_iff (Monotonicity.Tarea_pos hc0.le hc1)).2
          (Monotonicity.Tarea_strictMonoOn ⟨h0.le, by linarith⟩ ⟨hc0.le, hc1⟩ h1)
    _ = volume (teardrop θc) := (Teardrop.obtuseBounds_tearArea' θc hc0.le hc1).symm
    _ = volume (Gobtuse θc) := hl.crossing.symm
    _ < volume (Gobtuse θ) := hl.strictAnti ⟨h0, h1.le⟩ ⟨hc0, le_rfl⟩ h1

/-- Corollary 16.6.2: `T(θ) ≤ M_lb(θ)` on `(π/2, π)`. -/
theorem tear_le_Mlb (po : ObtuseParameters) (hl : ObtuseLower) {θ : ℝ} (h0 : π / 2 < θ)
    (h1 : θ < π) : ENNReal.ofReal (Tarea θ) ≤ Mlb θ := by
  rcases lt_or_ge θ θc with h | h
  · exact (tear_lt_Mlb po hl h0 h).le
  · exact (Mlb_eq_tear po hl.crossing h h1).ge

/-- Above `θc`, `µ*_I(θ) < M_lb(θ)` (Theorem 19.8.2 with Theorem 20.9.4 at `θc`). -/
theorem muI_lt_Mlb (po : ObtuseParameters) (hl : ObtuseLower) (h198 : Thm1982)
    (h20 : Thm2094) {θ : ℝ} (h0 : θc < θ) (h1 : θ < π) : muI θ < Mlb θ := by
  rw [Mlb_eq_tear po hl.crossing h0.le h1]
  exact h198 (h20 θc (pi_div_two_lt_θc po) le_rfl).1 θ h0 h1

/-- The pattern-I part of the proof of Theorem 21.2.1. -/
theorem classI_bound (po : ObtuseParameters) (hl : ObtuseLower) (h198 : Thm1982)
    (h20 : Thm2094) {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {S : Set ℝ²} (hS : S ∈ classI θ) :
    volume S ≤ Mlb θ ∧
      (volume S = Mlb θ → θ ≤ θc ∧ ∃ g : E(2), S = g '' Gobtuse θ) := by
  rcases le_or_gt θ θc with h | h
  · obtain ⟨hmu, huniq⟩ := h20 θ h0 h
    rw [Mlb_of_le h]
    refine ⟨(volume_le_muI hS).trans_eq hmu, fun he => ⟨h, ?_⟩⟩
    obtain ⟨x, hx⟩ := huniq S hS he
    exact ⟨translateE2 !₂[x, 0], by rw [image_translateE2]; exact hx⟩
  · have hlt := (volume_le_muI hS).trans_lt (muI_lt_Mlb po hl h198 h20 h h1)
    exact ⟨hlt.le, fun he => absurd he hlt.ne⟩

/-! ## Theorem 21.2.1 -/

/-- **Theorem 21.2.1** (obtuse angles), from the named obligations of Part III. -/
theorem thm2121 (po : ObtuseParameters) (h321 : Lem321) (hl : ObtuseLower) (h17 : Thm1700)
    (h18 : Thm1811c) (h19 : Cor1976) (h198 : Thm1982) (h20 : Thm2094) : Thm2121 := by
  intro θ h0 h1 s m hm
  rcases h321 θ (by linarith [pi_pos]) h1 s m hm with hs | hs | ⟨ω, hω, hs⟩
  · -- pattern I
    obtain ⟨hb, he⟩ := classI_bound po hl h198 h20 h0 h1 hs
    exact ⟨hb, fun h => Or.inl (he h)⟩
  · -- pattern II (Theorem 17.0.1)
    obtain ⟨hb, he⟩ := (h17 θ h0 h1).2 s hs
    refine ⟨hb.trans (tear_le_Mlb po hl h0 h1), fun h => ?_⟩
    rcases lt_or_ge θ θc with hθ | hθ
    · exact absurd h (hb.trans_lt (tear_lt_Mlb po hl h0 hθ)).ne
    · rw [Mlb_eq_tear po hl.crossing hθ h1] at h
      obtain ⟨x, hx⟩ := he h
      exact Or.inr ⟨hθ, translateE2 !₂[x, 1 / 2], by rw [image_translateE2]; exact hx⟩
  · rcases le_or_gt ω (θ - π / 2) with hω' | hω'
    · -- partial rotation on the pattern-II side (Theorem 18.1.1(c))
      have hlt := (h18 θ h0 h1 ω hω.1 hω' s hs).trans_le (tear_le_Mlb po hl h0 h1)
      exact ⟨hlt.le, fun h => absurd h hlt.ne⟩
    · -- partial rotation next to pattern I (Corollary 19.7.6), with `ε = θ − ω`
      have hs' : s ∈ classOmega θ (θ - (θ - ω)) := by rwa [sub_sub_cancel]
      rcases h19 θ h0 h1 (θ - ω) (by linarith [hω.2]) (by linarith) s hs' with hlt | ⟨hb, he⟩
      · exact ⟨hlt.le, fun h => absurd h hlt.ne⟩
      · rcases le_or_gt θ θc with hθ | hθ
        · obtain ⟨hmu, huniq⟩ := h20 θ h0 hθ
          rw [Mlb_of_le hθ]
          refine ⟨hb.trans_eq hmu, fun h => Or.inl ⟨hθ, ?_⟩⟩
          obtain ⟨g, hg⟩ := he (h.trans hmu.symm)
          have hv : volume (g '' s) = volume (Gobtuse θ) := by rw [volume_image_E2]; exact h
          obtain ⟨x, hx⟩ := huniq _ hg hv
          refine ⟨(translateE2 !₂[x, 0]).trans g.symm, ?_⟩
          rw [AffineIsometryEquiv.coe_trans, image_comp, image_translateE2]
          exact eq_image_symm hx.symm
        · have hlt := hb.trans_lt (muI_lt_Mlb po hl h198 h20 hθ h1)
          exact ⟨hlt.le, fun h => absurd h hlt.ne⟩

/-- The last step of the printed proof of Theorem 21.2.1 (Lemma 21.1.1 with Lemma 3.4.2): for
`π/2 < θ ≤ θc` and `0 < ε < π/2`, no nonempty set of `S_{θ−ε}` is congruent to `G_θ`. -/
theorem not_congr_Gobtuse_of_mem_classOmega (h21 : Lem2111) {θ ε : ℝ} (h0 : π / 2 < θ)
    (h1 : θ ≤ θc) (hε0 : 0 < ε) (hε1 : ε < π / 2) {S : Set ℝ²} (hS : S ∈ classOmega θ (θ - ε))
    (hne : S.Nonempty) : ¬ ∃ g : E(2), S = g '' Gobtuse θ := by
  rintro ⟨g, hg⟩
  obtain ⟨⟨hcpt, hP, -⟩, h, hh⟩ := hS
  have hw₁ : width S (π / 2) ≤ 1 := by
    rw [width_le_one_iff hcpt hne]
    intro p hp q hq
    rw [inner_sub_left, inner_u_pi_div_two, inner_u_pi_div_two]
    have := hP hp
    have := hP hq
    simp only [Hstrip, mem_ofPred_eq] at *
    linarith
  have hw₂ : width S (al θ (θ - ε)) ≤ 1 := by
    rw [width_le_one_iff hcpt hne]
    intro p hp q hq
    rw [inner_sub_left]
    have hp' := hh hp
    have hq' := hh hq
    simp only [exitStrip, mem_ofPred_eq] at hp' hq'
    linarith [hp'.1, hq'.2]
  obtain ⟨n, hn⟩ := lem342_width g.symm hcpt hne (h21 θ h0 h1) hw₁ hw₂ (eq_image_symm hg).symm
  have hn' : (n : ℝ) * π = -ε := by rw [← hn, al]; ring
  have hn1 : n < 0 := by
    by_contra hc
    have : (0 : ℝ) ≤ n := by exact_mod_cast not_lt.mp hc
    nlinarith [pi_pos]
  have hn2 : (n : ℝ) ≤ -1 := by
    have : n ≤ -1 := by omega
    exact_mod_cast this
  nlinarith [pi_pos]

/-! ## The fields of the specification -/

/-- Every Gerver branch equals `obtuseFivePhaseConstants` on `[π/2, θ₂)` (from
`ObtuseParameters.fiveUnique`). -/
theorem gerverBranch_eq (po : ObtuseParameters) {b : ℝ → ℝ × ℝ × ℝ} (hb : IsGerverBranch b) :
    EqOn b obtuseFivePhaseConstants (Ico (π / 2) θ₂) :=
  hb.eqOn po.branch po

/-- The upper bound `sofaConstant θ ≤ M_lb(θ)` (Theorem 21.2.1). -/
theorem sofaConstant_le_Mlb (h : Thm2121) {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) :
    sofaConstant θ ≤ Mlb θ :=
  iSup₂_le fun s ⟨m, hm⟩ => (h θ h0 h1 s m hm).1

/-- `sofaConstant θ = |G_θ|` on `(π/2, θc]`, given that `G_θ` moves. -/
theorem sofaConstant_eq_Gobtuse (po : ObtuseParameters) (h : Thm2121) {θ : ℝ} (h0 : π / 2 < θ)
    (h1 : θ ≤ θc) (hm : ∃ m, IsMovingSofa θ (Gobtuse θ) m) :
    sofaConstant θ = volume (Gobtuse θ) := by
  obtain ⟨m, hm⟩ := hm
  exact le_antisymm ((sofaConstant_le_Mlb h h0 (h1.trans_lt (θc_lt_pi po))).trans_eq
    (Mlb_of_le h1)) hm.volume_le_sofaConstant

/-- `sofaConstant θ = |T_θ|` on `[θc, π)`. -/
theorem sofaConstant_eq_teardrop (po : ObtuseParameters) (h : Thm2121)
    (hc : volume (Gobtuse θc) = volume (teardrop θc)) {θ : ℝ} (h0 : θc ≤ θ) (h1 : θ < π) :
    sofaConstant θ = volume (teardrop θ) := by
  have hπ2 : π / 2 < θ := (pi_div_two_lt_θc po).trans_le h0
  obtain ⟨m, hm⟩ := Teardrop.tearMoves θ hπ2.le h1
  have hv : volume (placedTeardrop θ) = volume (teardrop θ) := by
    unfold placedTeardrop
    exact volume_translate _ _
  refine le_antisymm ((sofaConstant_le_Mlb h hπ2 h1).trans_eq ?_)
    (hv.symm.le.trans hm.volume_le_sofaConstant)
  rw [Mlb_eq_tear po hc h0 h1, Teardrop.obtuseBounds_tearArea' θ hπ2.le h1]

/-- The motion of the five-phase sofa on `(π/2, θ₂)` (Theorem 12.4.1; lower-bound streams). -/
def FiveMoves : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < θ₂ →
    ∃ m, IsMovingSofa θ (obtuseFivePhaseSofa θ (obtuseFivePhaseConstants θ).1
      (obtuseFivePhaseConstants θ).2.1 (obtuseFivePhaseConstants θ).2.2) m

/-- The motion of `G_θ` on `(π/2, θc]` (lower-bound streams). -/
def GobtuseMoves : Prop := ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ m, IsMovingSofa θ (Gobtuse θ) m

theorem gobtuseMoves_of (po : ObtuseParameters) (h5 : FiveMoves)
    (h3 : ∀ θ t₁ : ℝ, θ₂ ≤ θ → θ ≤ θc → ThreePhaseSpec θ t₁ →
      ∃ m, IsMovingSofa θ (threePhaseSofa θ t₁) m) : GobtuseMoves := by
  intro θ h0 h1
  rcases lt_or_ge θ θ₂ with h | h
  · rw [Gobtuse_of_lt h]
    exact h5 θ h0 h
  · rw [Gobtuse_of_le h]
    exact h3 θ _ h h1 (threePhaseSpec_threePhaseAngle po (mem_threePhaseRange_of_mem_Icc po h h1))

/-- The field `ObtuseBoundsRest.five`, from Theorem 21.2.1 and the motion of the five-phase
sofa. -/
theorem five_of (po : ObtuseParameters) (h : Thm2121) (h5 : FiveMoves) :
    ∀ b, IsGerverBranch b → ∀ θ : ℝ, π / 2 < θ → θ < θ₂ →
      (∃ m, IsMovingSofa θ (obtuseFivePhaseSofa θ (b θ).1 (b θ).2.1 (b θ).2.2) m) ∧
      sofaConstant θ = volume (obtuseFivePhaseSofa θ (b θ).1 (b θ).2.1 (b θ).2.2) := by
  intro b hb θ h0 h1
  rw [gerverBranch_eq po hb ⟨h0.le, h1⟩]
  have hm := h5 θ h0 h1
  rw [← Gobtuse_of_lt h1] at hm ⊢
  exact ⟨hm, sofaConstant_eq_Gobtuse po h h0 (h1.trans (θ₂_lt_θc po)).le hm⟩

/-- The `sofaConstant` conjunct of the field `ObtuseBoundsRest.three`, from Theorem 21.2.1 and
the motion of the three-phase sofa (the first conjunct of `ObtuseBounds.three`). -/
theorem three_of (po : ObtuseParameters) (h : Thm2121) :
    ∀ θ t₁ : ℝ, θ₂ ≤ θ → θ ≤ θc → ThreePhaseSpec θ t₁ →
      (∃ m, IsMovingSofa θ (threePhaseSofa θ t₁) m) →
      sofaConstant θ = volume (threePhaseSofa θ t₁) := by
  intro θ t₁ h0 h1 hs hm
  rw [hs.eq_threePhaseAngle po (mem_threePhaseRange_of_mem_Icc po h0 h1), ← Gobtuse_of_le h0]
    at hm ⊢
  exact sofaConstant_eq_Gobtuse po h ((pi_div_two_lt_θ₂ po).trans_le h0) h1 hm

/-- The field `ObtuseBoundsRest.tearOptimal`, from Theorem 21.2.1. -/
theorem tearOptimal_of (po : ObtuseParameters) (h : Thm2121) (hl : ObtuseLower) :
    ∀ θ : ℝ, θc ≤ θ → θ < π → sofaConstant θ = volume (teardrop θ) :=
  fun _ h0 h1 => sofaConstant_eq_teardrop po h hl.crossing h0 h1

/-- The field `EqualityCases.obtuse`, from Theorem 21.2.1. -/
theorem equalityCases_obtuse (po : ObtuseParameters) (h : Thm2121) (hmv : GobtuseMoves) :
    ∀ θ : ℝ, π / 2 < θ → θ < θc → ∀ s : Set ℝ², (∃ m, IsMovingSofa θ s m) →
      (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' Gobtuse θ) := by
  intro θ h0 h1 s ⟨m, hm⟩
  rw [sofaConstant_eq_Gobtuse po h h0 h1.le (hmv θ h0 h1.le)]
  constructor
  · intro he
    rcases (h θ h0 (h1.trans (θc_lt_pi po)) s m hm).2 (he.trans (Mlb_of_le h1.le).symm) with
      ⟨-, hg⟩ | ⟨hθ, -⟩
    · exact hg
    · exact absurd hθ (not_le.mpr h1)
  · rintro ⟨g, rfl⟩
    exact volume_image_E2 g _

/-- The field `EqualityCases.crossing`, from Theorem 21.2.1. -/
theorem equalityCases_crossing (po : ObtuseParameters) (h : Thm2121) (hl : ObtuseLower) :
    ∀ s : Set ℝ², (∃ m, IsMovingSofa θc s m) →
      (volume s = sofaConstant θc ↔
        (∃ g : E(2), s = g '' Gobtuse θc) ∨ (∃ g : E(2), s = g '' teardrop θc)) := by
  intro s ⟨m, hm⟩
  rw [sofaConstant_eq_teardrop po h hl.crossing le_rfl (θc_lt_pi po)]
  constructor
  · intro he
    have he' : volume s = Mlb θc := by rw [he, Mlb_of_le le_rfl, hl.crossing]
    rcases (h θc (pi_div_two_lt_θc po) (θc_lt_pi po) s m hm).2 he' with ⟨-, hg⟩ | ⟨-, hg⟩
    · exact Or.inl hg
    · exact Or.inr hg
  · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · rw [volume_image_E2, hl.crossing]
    · exact volume_image_E2 g _

/-- The field `EqualityCases.teardropOnly`, from Theorem 21.2.1. -/
theorem equalityCases_teardropOnly (po : ObtuseParameters) (h : Thm2121) (hl : ObtuseLower) :
    ∀ θ : ℝ, θc < θ → θ < π → ∀ s : Set ℝ², (∃ m, IsMovingSofa θ s m) →
      (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' teardrop θ) := by
  intro θ h0 h1 s ⟨m, hm⟩
  rw [sofaConstant_eq_teardrop po h hl.crossing h0.le h1]
  constructor
  · intro he
    rcases (h θ ((pi_div_two_lt_θc po).trans h0) h1 s m hm).2 (he.trans (Mlb_of_lt h0).symm)
      with ⟨hθ, -⟩ | ⟨-, hg⟩
    · exact absurd hθ (not_le.mpr h0)
    · exact hg
  · rintro ⟨g, rfl⟩
    exact volume_image_E2 g _

end AngledSofa.Obtuse
