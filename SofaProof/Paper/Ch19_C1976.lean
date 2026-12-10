import SofaProof.Obtuse.PatternI.Lem1971
import SofaProof.Obtuse.PatternI.Thm1974Proof
import SofaProof.Obtuse.PatternI.TareaThetaC
import SofaProof.Obtuse.Classify
import SofaProof.Paper.Ch21Lem2111

/-!
# Corollary 19.7.6 (Partial rotations next to pattern I), as printed

Let `π/2 < θ < π` and `0 < ε < π/2`. Every compact set `S` with a motion of net rotation
`θ − ε` satisfies `|S| ≤ µ*_I(θ)` if `(θ, ε) ∈ Ω`, and `|S| ≤ 1/sin ε < M_lb(θ)` otherwise.
In the first case equality requires a congruent copy of `S` in `S_I`.

The region `Ω = {sin ε ≤ min(3/5, sin θ)}` is that of Lemma 19.7.5 (`PatternI.InOmega`).

## The net rotation of a motion

By `Sofa.exists_rotationAngle` every motion `m` with `m 0 = id` is `m σ p = R_{ϑ(σ)} p + b(σ)`
for a continuous angle `ϑ` with `ϑ(0) = 0`. Freezing the sofa, the hallway turns through
`−ϑ(σ)`, so the net rotation of the motion is `ω = −ϑ(1)` (Definition 3.1.2 and Lemma 3.2.1,
`Obtuse/Classify.lean`). `HasNetRotation θ s m ω` says that `m` is a motion of the moving sofa
`s` with net rotation `ω`.

## Main results

* `HasNetRotation`, `exists_hasNetRotation`: every motion has a net rotation.
* `mem_classOmega_of_hasNetRotation`: Lemma 3.2.1 for the given net rotation: for
  `θ − π < ω < θ`, a moving sofa whose motion has net rotation `ω` lies in `S_ω`; also
  `mem_classI_of_hasNetRotation` (`ω ≥ θ`) and `mem_classII_of_hasNetRotation` (`ω ≤ θ − π`).
* `cor1976_class`: Corollary 19.7.6 for every `S ∈ S_{θ−ε}`.
* `cor1976_full`: **Corollary 19.7.6** as printed, for motions of net rotation `θ − ε`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal unitInterval

/-- The motion `m` of the moving sofa `s` has net rotation `ω`: `m σ p = R_{ϑ(σ)} p + m σ 0`
for a continuous angle `ϑ` with `ϑ(0) = 0` and `−ϑ(1) = ω` (Lemma 3.2.1). -/
def HasNetRotation (θ : ℝ) (s : Set ℝ²) (m : I → E(2)) (ω : ℝ) : Prop :=
  IsMovingSofa θ s m ∧ ∃ ϑ : I → ℝ, Continuous ϑ ∧ ϑ 0 = 0 ∧
    (∀ r p, m r p = rot (ϑ r) p + m r 0) ∧ -ϑ 1 = ω

/-- Every motion of a moving sofa has a net rotation. -/
theorem exists_hasNetRotation {θ : ℝ} {s : Set ℝ²} {m : I → E(2)} (hm : IsMovingSofa θ s m) :
    ∃ ω, HasNetRotation θ s m ω := by
  obtain ⟨ϑ, hϑc, hϑ0, hϑ⟩ := exists_rotationAngle hm.continuous hm.zero
  exact ⟨-ϑ 1, hm, ϑ, hϑc, hϑ0, hϑ, rfl⟩

/-- Lemma 3.2.1 for a given net rotation `ω`: the sofa lies in `S(uIcc 0 ω)` and in an exit
strip with normal `u_α(ω)`. -/
theorem relaxed_of_hasNetRotation {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) {s : Set ℝ²}
    {m : I → E(2)} {ω : ℝ} (h : HasNetRotation θ s m ω) :
    s ∈ relaxed θ (uIcc 0 ω) ∧ ∃ hh, s ⊆ exitStrip θ ω hh := by
  obtain ⟨hm, ϑ, hϑc, hϑ0, hϑ, hω⟩ := h
  have hθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h₀ h₁).ne'
  have hc : IsCompact s := hm.isCompact h₀ h₁
  have hP : s ⊆ Hstrip := fun p hp => by
    have := mem_firstArm.1 (hm.initial hp)
    exact ⟨this.2.1, this.2.2⟩
  have hvisit : ∀ t ∈ uIcc 0 ω, ∃ y, s ⊆ hallAt θ t y := by
    intro t ht
    have hcont : Continuous fun r => -ϑ r := hϑc.neg
    have hrange : uIcc (-ϑ 0) (-ϑ 1) ⊆ range fun r => -ϑ r := by
      rcases le_total (-ϑ 0) (-ϑ 1) with h | h
      · rw [uIcc_of_le h]; exact intermediate_value_univ 0 1 hcont
      · rw [uIcc_of_ge h]; exact intermediate_value_univ 1 0 hcont
    rw [hϑ0, neg_zero, hω] at hrange
    obtain ⟨r, hr⟩ := hrange ht
    have hsub := subset_hallAt_of_image hθ (hϑ r) (hm.subset_hallway r)
    simp only at hr
    rw [hr] at hsub
    exact ⟨_, hsub⟩
  refine ⟨⟨hc, hP, hvisit⟩, ⟪y0 θ - m 1 0, u (al θ 0)⟫, ?_⟩
  rw [← hω]
  exact subset_exitStrip_of_image hθ (hϑ 1) hm.final

/-- Lemma 3.2.1, partial turns: a motion of net rotation `ω ∈ (θ − π, θ)` puts the sofa
in `S_ω`. -/
theorem mem_classOmega_of_hasNetRotation {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) {s : Set ℝ²}
    {m : I → E(2)} {ω : ℝ} (h : HasNetRotation θ s m ω) : s ∈ classOmega θ ω :=
  relaxed_of_hasNetRotation h₀ h₁ h

/-- Lemma 3.2.1, full turns: a motion of net rotation `ω ≥ θ` puts the sofa in `S_I`. -/
theorem mem_classI_of_hasNetRotation {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) {s : Set ℝ²}
    {m : I → E(2)} {ω : ℝ} (h : HasNetRotation θ s m ω) (hI : θ ≤ ω) : s ∈ classI θ := by
  refine relaxed_mono (fun t ht => ?_) (relaxed_of_hasNetRotation h₀ h₁ h).1
  rw [uIcc_of_le (h₀.le.trans hI)]
  exact ⟨ht.1, ht.2.trans hI⟩

/-- Lemma 3.2.1, reverse turns: a motion of net rotation `ω ≤ θ − π` puts the sofa in
`S_II`. -/
theorem mem_classII_of_hasNetRotation {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) {s : Set ℝ²}
    {m : I → E(2)} {ω : ℝ} (h : HasNetRotation θ s m ω) (hII : ω ≤ θ - π) :
    s ∈ classII θ := by
  refine relaxed_mono (fun t ht => ?_) (relaxed_of_hasNetRotation h₀ h₁ h).1
  rw [uIcc_of_ge (hII.trans (by linarith))]
  exact ⟨hII.trans ht.1, ht.2⟩

/-- **Corollary 19.7.6** for every set of `S_{θ−ε}`: if `(θ, ε) ∈ Ω` then `|S| ≤ µ*_I(θ)`,
and equality requires a congruent copy of `S` in `S_I`; otherwise `|S| ≤ 1/sin ε < M_lb(θ)`. -/
theorem cor1976_class {θ ε : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    {S : Set ℝ²} (hS : S ∈ classOmega θ (θ - ε)) :
    (InOmega θ ε → volume S ≤ muI θ ∧ (volume S = muI θ → ∃ g : E(2), g '' S ∈ classI θ)) ∧
    (¬ InOmega θ ε →
      volume S ≤ ENNReal.ofReal (1 / sin ε) ∧ ENNReal.ofReal (1 / sin ε) < Mlb θ) := by
  have hpi := pi_pos
  refine ⟨fun hΩ => ?_, fun hΩ => ?_⟩
  · rcases S.eq_empty_or_nonempty with hSe | hne
    · subst hSe
      refine ⟨by simp, fun _ => ⟨translateE2 0, ?_⟩⟩
      rw [image_empty]
      exact ⟨isCompact_empty, empty_subset _, fun t _ => ⟨0, empty_subset _⟩⟩
    rcases lem1971 θ h0 h1 ε hε0 hε1 S hS hne with ⟨g, hg⟩ | ⟨ε', hε', g, hg, hfull⟩
    · refine ⟨?_, fun _ => ⟨g, hg⟩⟩
      rw [← volume_image_E2 g]
      exact volume_le_muI hg
    · have hΩ' : InOmega θ ε' :=
        (sin_le_sin_of_le hε'.1.le hε'.2 hε1.le).trans hΩ
      obtain ⟨hr1, hr2⟩ := lem1975_range h0 h1 hε'.1 (hε'.2.trans_lt hε1) hΩ'
      obtain ⟨hle, heq⟩ := thm1974 θ h0 h1 ε' hε'.1 (hε'.2.trans_lt hε1) hr1 hr2.le _ hg hfull
      rw [volume_image_E2] at hle heq
      refine ⟨hle, fun he => ?_⟩
      obtain ⟨g', hg'⟩ := heq hr2 he
      refine ⟨g.trans g', ?_⟩
      rw [AffineIsometryEquiv.coe_trans, image_comp]
      exact hg'
  · have hb := Acute.prop334b θ (θ - ε) (by linarith) h1 (by linarith) (by linarith) S hS
    rw [sub_sub_cancel] at hb
    exact ⟨hb, lem1975_outside Ch21.po Ch21.obtuseLower five_thirds_lt_Tarea_θc h0 h1 hε0 hε1 hΩ⟩

/-- **Corollary 19.7.6 (Partial rotations next to pattern I).** Let `π/2 < θ < π` and
`0 < ε < π/2`. Every compact set `S` with a motion of net rotation `θ − ε` satisfies
`|S| ≤ µ*_I(θ)` if `(θ, ε) ∈ Ω`, and `|S| ≤ 1/sin ε < M_lb(θ)` otherwise. In the first case
equality requires a congruent copy of `S` in `S_I`. -/
theorem cor1976_full {θ ε : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    {S : Set ℝ²} {m : I → E(2)} (hm : HasNetRotation θ S m (θ - ε)) :
    (InOmega θ ε → volume S ≤ muI θ ∧ (volume S = muI θ → ∃ g : E(2), g '' S ∈ classI θ)) ∧
    (¬ InOmega θ ε →
      volume S ≤ ENNReal.ofReal (1 / sin ε) ∧ ENNReal.ofReal (1 / sin ε) < Mlb θ) :=
  cor1976_class h0 h1 hε0 hε1
    (mem_classOmega_of_hasNetRotation (by linarith [pi_pos]) h1 hm)

end AngledSofa.Obtuse.PatternI
