import SofaProof.Paper.Ch03_L321

/-!
# Lemma 3.4.2 (Unit strips and rotation), as printed

**Lemma 3.4.2 (Unit strips and rotation).** Let `Z ⊆ {0 ≤ p₂ ≤ 1}` be compact with
`w_r(Z) > 1` for every `r ∈ [0, π] ∖ {π/2}`. Let `S` be a compact set with `w_{π/2}(S) ≤ 1`, and
let `g(p) = R_ψ p + v` be a rigid motion with `g(S) = Z`. Then `ψ ∈ πℤ`. Moreover, for any motion
of a sofa congruent to `Z`, its net rotation `ω` satisfies `θ − ω ∈ πℤ`.

## Conventions

* `w_r = Sofa.width · r` (the width in the direction `u_r`), `R_ψ = Sofa.rot ψ`.
* "A motion of a sofa congruent to `Z`": a motion `(ϑ, b)` in the sense of Definition 3.1.1
  (`IsMotion θ (g '' Z) ϑ b`) of the set `g(Z)` for an isometry `g ∈ E(2)` (reflections allowed),
  with net rotation `ω = ϑ(0) − ϑ(1)`; the hallway angle is `0 < θ < π`.
* The second assertion does not use `Z ⊆ {0 ≤ p₂ ≤ 1}`; `lem342_motion` omits it.

## Main statements

* `lem342_rot`: the first assertion.
* `lem342_motion`: the second assertion, via Lemma 3.2.1 (`lem321_full`), which puts a copy of
  the sofa in the strips with normals `u_β(0)` and `u_α(ω)`, and the width form
  `Obtuse.lem342_width`.
* `lem342_full`: both assertions, under the printed hypotheses on `Z`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

/-- A set whose width exceeds one in some direction is nonempty. -/
theorem nonempty_of_one_lt_width {Z : Set ℝ²} {r : ℝ} (h : 1 < width Z r) : Z.Nonempty := by
  rcases Z.eq_empty_or_nonempty with hZ | hZ
  · subst hZ
    simp [width, supportFn] at h
    linarith
  · exact hZ

/-- **Lemma 3.4.2**, first assertion: let `Z ⊆ {0 ≤ p₂ ≤ 1}` be compact with `w_r(Z) > 1` for
every `r ∈ [0, π] ∖ {π/2}`, let `S` be compact with `w_{π/2}(S) ≤ 1`, and let
`g(p) = R_ψ p + v` satisfy `g(S) = Z`. Then `ψ ∈ πℤ`. -/
theorem lem342_rot {Z S : Set ℝ²} (hZc : IsCompact Z) (hZP : Z ⊆ Hstrip)
    (hZ : ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width Z r) (hS : IsCompact S)
    (hw : width S (π / 2) ≤ 1) (ψ : ℝ) (v : ℝ²) (hg : (fun p => rot ψ p + v) '' S = Z) :
    ∃ n : ℤ, ψ = n * π := by
  have hZne : Z.Nonempty :=
    nonempty_of_one_lt_width (hZ 0 ⟨le_rfl, pi_pos.le⟩ (by linarith [pi_pos]))
  have hSne : S.Nonempty := by
    rw [← hg] at hZne; exact hZne.of_image
  have h₁ : width Z (π / 2) ≤ 1 := by
    rw [width_le_one_iff hZc hZne]
    intro p hp q hq
    rw [inner_sub_left, inner_u_pi_div_two, inner_u_pi_div_two]
    have := hZP hp
    have := hZP hq
    simp only [Hstrip, mem_ofPred_eq] at *
    linarith
  have h₂ : width Z (π / 2 + ψ) ≤ 1 := by
    rw [width_le_one_iff hZc hZne, ← hg]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩
    rw [show rot ψ a + v - (rot ψ c + v) = rot ψ (a - c) by rw [rot_sub]; abel, inner_rot_u,
      add_sub_cancel_right]
    exact (width_le_one_iff hS hSne _).1 hw a ha c hc
  obtain ⟨n, hn⟩ := lem342_width (AffineIsometryEquiv.refl ℝ ℝ²) hZc hZne hZ h₁ h₂ (by simp)
  exact ⟨n, by rw [← hn]; ring⟩

/-- **Lemma 3.4.2**, second assertion: let `0 < θ < π` and let `Z` be compact with `w_r(Z) > 1`
for every `r ∈ [0, π] ∖ {π/2}`. For any motion `(ϑ, b)` (Definition 3.1.1) of a sofa `g(Z)`
congruent to `Z`, the net rotation `ω = ϑ(0) − ϑ(1)` satisfies `θ − ω ∈ πℤ`. -/
theorem lem342_motion {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) {Z : Set ℝ²} (hZc : IsCompact Z)
    (hZ : ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width Z r) (g : E(2)) {ϑ : ℝ → ℝ} {b : ℝ → ℝ²}
    (hm : IsMotion θ (g '' Z) ϑ b) : ∃ n : ℤ, θ - (ϑ 0 - ϑ 1) = n * π := by
  have hZne : Z.Nonempty :=
    nonempty_of_one_lt_width (hZ 0 ⟨le_rfl, pi_pos.le⟩ (by linarith [pi_pos]))
  obtain ⟨v, S₀, hS₀, hcS₀, ⟨hP, -⟩, -, ⟨h, hh⟩, -⟩ :=
    lem321_full h₀ h₁ (hZc.image g.continuous) hm
  set G : E(2) := g.trans (rigid (ϑ 0) 0 v) with hG
  have hGZ : S₀ = G '' Z := by
    rw [hS₀, hG, AffineIsometryEquiv.coe_trans, image_comp, image_image]
    simp only [rigid_apply, sub_zero]
    rw [image_image]
  have hne : S₀.Nonempty := by rw [hGZ]; exact hZne.image _
  have hw₁ : width S₀ (π / 2) ≤ 1 := by
    rw [width_le_one_iff hcS₀ hne]
    intro p hp q hq
    rw [inner_sub_left, inner_u_pi_div_two, inner_u_pi_div_two]
    have := hP hp
    have := hP hq
    simp only [Hstrip, mem_ofPred_eq] at *
    linarith
  have hw₂ : width S₀ (al θ (ϑ 0 - ϑ 1)) ≤ 1 := by
    rw [width_le_one_iff hcS₀ hne]
    intro p hp q hq
    rw [inner_sub_left]
    have hp' := hh hp
    have hq' := hh hq
    simp only [exitStrip, mem_ofPred_eq] at hp' hq'
    linarith [hp'.1, hq'.2]
  obtain ⟨n, hn⟩ := lem342_width G.symm hcS₀ hne hZ hw₁ hw₂ (eq_image_symm hGZ).symm
  refine ⟨-n, ?_⟩
  rw [al] at hn
  push_cast
  linarith

/-- **Lemma 3.4.2 (Unit strips and rotation)**, as printed. Let `0 < θ < π` and let
`Z ⊆ {0 ≤ p₂ ≤ 1}` be compact with `w_r(Z) > 1` for every `r ∈ [0, π] ∖ {π/2}`. (1) If `S` is
compact with `w_{π/2}(S) ≤ 1` and `g(p) = R_ψ p + v` satisfies `g(S) = Z`, then `ψ ∈ πℤ`.
(2) For any motion of a sofa congruent to `Z`, its net rotation `ω` satisfies `θ − ω ∈ πℤ`. -/
theorem lem342_full {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) {Z : Set ℝ²} (hZc : IsCompact Z)
    (hZP : Z ⊆ Hstrip) (hZ : ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width Z r) :
    (∀ (S : Set ℝ²), IsCompact S → width S (π / 2) ≤ 1 → ∀ (ψ : ℝ) (v : ℝ²),
      (fun p => rot ψ p + v) '' S = Z → ∃ n : ℤ, ψ = n * π) ∧
    (∀ (g : E(2)) (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ (g '' Z) ϑ b →
      ∃ n : ℤ, θ - (ϑ 0 - ϑ 1) = n * π) :=
  ⟨fun _ hS hw ψ v hg => lem342_rot hZc hZP hZ hS hw ψ v hg,
    fun g _ _ hm => lem342_motion h₀ h₁ hZc hZ g hm⟩

end AngledSofa.Paper
