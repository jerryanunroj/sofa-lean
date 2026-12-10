import SofaProof.Paper.Ch05_T525
import SofaProof.Obtuse.Classify
import Sofa.RotateSofa

/-!
# Lemma 3.2.1 (Reduction), as printed

**Lemma 3.2.1 (Reduction).** Let `S` be compact with a motion of net rotation `ω`. A congruent
copy `S₀` satisfies the following conditions.
  (a) `S₀ ⊂ P` and `S₀ ⊂ L_0(y₀)` with `(y₀)₂ = 1`.
  (b) For every `t` between `0` and `ω` there is `y_t` with `S₀ ⊂ L_t(y_t)`.
  (c) `S₀` lies in a strip `{h − 1 ≤ p · u_α(ω) ≤ h}`.
Consequently `S₀ ∈ S_I` if `ω ≥ θ`, `S₀ ∈ S_II` if `ω ≤ θ − π`, and `S₀ ∈ S_ω` if
`θ − π < ω < θ`.

## Conventions

* A motion is `AngledSofa.Paper.IsMotion θ S ϑ b` (Definition 3.1.1, `Paper/Ch05_T525.lean`),
  with net rotation `ω = ϑ(0) − ϑ(1)`. No connectedness or nonemptiness is assumed, as printed.
* `L_t(y) = y + R_t L` is `hallAt θ t y` (`hallAt_eq_image_hallL` below, with `L = hallL θ`).
  `P = {0 ≤ p₂ ≤ 1}` is `Sofa.Hstrip`. `S_I`, `S_II`, `S_ω` are `Obtuse.classI`, `Obtuse.classII`,
  `Obtuse.classOmega` (Definition 3.1.2).
* The congruent copy is explicit, as in the printed proof: `S₀ = R_{ϑ(0)} S + v`, the frozen
  sofa `S₁ = R_{ϑ(0)} S` translated so that the initial outer corner is `y₀ = (0, 1)` (a
  translation, not only a vertical one; this changes nothing in (a)–(c)).
* The hallway is that of Definition 1.1.1, so `0 < θ < π`.

## Main statements

* `hallAt_eq_image_hallL`: `L_t(y) = y + R_t L`.
* `lem321_full`: **Lemma 3.2.1** as printed.

The per-net-rotation forms for the specification's moving sofas are
`Obtuse.PatternI.mem_classOmega_of_hasNetRotation`, `mem_classI_of_hasNetRotation`,
`mem_classII_of_hasNetRotation` (`Paper/Ch19_C1976.lean`); `Obtuse.lem321` is the form used by
Theorem 21.2.1.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-- `L_t(y) = y + R_t L`: the hallway turned by `t` with outer corner `y` is the rotation by `t`
of `L = hallL θ` (outer corner at the origin), translated by `y` (Section 3.1). -/
theorem hallAt_eq_image_hallL (hθ : sin θ ≠ 0) (t : ℝ) (y : ℝ²) :
    hallAt θ t y = (fun p => y + rot t p) '' hallL θ := by
  have ea : al θ t - t = al θ 0 := by simp only [al]; ring
  have eb : be t - t = be 0 := by simp only [be]; ring
  ext x
  rw [hallL_eq hθ]
  constructor
  · intro hx
    refine ⟨rot (-t) (x - y), ?_, ?_⟩
    · rw [mem_hallAt_iff_sub, sub_zero, inner_rot_u, inner_rot_u, sub_neg_eq_add,
        sub_neg_eq_add, show al θ 0 + t = al θ t by simp only [al]; ring,
        show be 0 + t = be t by simp only [be]; ring]
      exact mem_hallAt_iff_sub.1 hx
    · simp only
      rw [rot_rot, add_neg_cancel, rot_zero, add_sub_cancel]
  · rintro ⟨p, hp, rfl⟩
    rw [mem_hallAt_iff_sub, sub_zero] at hp
    rw [mem_hallAt_iff_sub, add_sub_cancel_left, inner_rot_u, inner_rot_u, ea, eb]
    exact hp

/-- **Lemma 3.2.1 (Reduction)**, as printed. Let `0 < θ < π` and let `S` be compact with a
motion `(ϑ, b)` (Definition 3.1.1) of net rotation `ω = ϑ(0) − ϑ(1)`. The congruent copy
`S₀ = R_{ϑ(0)} S + v` (for a suitable `v`) is compact and satisfies
(a) `S₀ ⊆ P` and `S₀ ⊆ L_0(y₀)` with `(y₀)₂ = 1`;
(b) for every `t` between `0` and `ω` some `y_t` has `S₀ ⊆ L_t(y_t)`;
(c) `S₀ ⊆ {h − 1 ≤ p · u_α(ω) ≤ h}` for some `h`.
Consequently `S₀ ∈ S_I` if `ω ≥ θ`, `S₀ ∈ S_II` if `ω ≤ θ − π`, and `S₀ ∈ S_ω` if
`θ − π < ω < θ`. -/
theorem lem321_full (h₀ : 0 < θ) (h₁ : θ < π) {S : Set ℝ²} (hc : IsCompact S) {ϑ : ℝ → ℝ}
    {b : ℝ → ℝ²} (hm : IsMotion θ S ϑ b) :
    ∃ (v : ℝ²) (S₀ : Set ℝ²), S₀ = (fun p => rot (ϑ 0) p + v) '' S ∧ IsCompact S₀ ∧
      (S₀ ⊆ Hstrip ∧ ∃ y₀ : ℝ², y₀ 1 = 1 ∧ S₀ ⊆ hallAt θ 0 y₀) ∧
      (∀ t ∈ uIcc 0 (ϑ 0 - ϑ 1), ∃ y, S₀ ⊆ hallAt θ t y) ∧
      (∃ h, S₀ ⊆ exitStrip θ (ϑ 0 - ϑ 1) h) ∧
      (θ ≤ ϑ 0 - ϑ 1 → S₀ ∈ classI θ) ∧
      (ϑ 0 - ϑ 1 ≤ θ - π → S₀ ∈ classII θ) ∧
      (θ - π < ϑ 0 - ϑ 1 → ϑ 0 - ϑ 1 < θ → S₀ ∈ classOmega θ (ϑ 0 - ϑ 1)) := by
  have hθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h₀ h₁).ne'
  set ω := ϑ 0 - ϑ 1 with hω
  set e : ℝ² := !₂[0, 1] with he
  set v : ℝ² := b 0 + e with hv
  set S₀ := (fun p => rot (ϑ 0) p + v) '' S with hS₀
  have hcS₀ : IsCompact S₀ := hc.image ((continuous_rot _).add continuous_const)
  -- every position of the motion, seen from the frozen sofa `R_{ϑ(0)} S`
  have hpos : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ S,
      rot (ϑ 0) p ∈ hallAt θ (ϑ 0 - ϑ σ) (rot (ϑ 0 - ϑ σ) (0 - b σ)) := by
    intro σ hσ p hp
    have h := hm.subset σ hσ ⟨p, hp, rfl⟩
    rw [hallL_eq hθ] at h
    simp only at h
    rw [show rot (ϑ σ) p = rot (ϑ σ - ϑ 0) (rot (ϑ 0) p) by rw [rot_rot, sub_add_cancel]] at h
    have := mem_hallAt_of_rot h
    rwa [neg_sub] at this
  have hshift : ∀ (t : ℝ) (y : ℝ²), rot (ϑ 0) '' S ⊆ hallAt θ t y → S₀ ⊆ hallAt θ t (y + v) := by
    intro t y hsub
    have := translate_mem_hallAt hsub v
    rwa [image_image] at this
  -- (b)
  have hb : ∀ t ∈ uIcc 0 ω, ∃ y, S₀ ⊆ hallAt θ t y := by
    intro t ht
    have hcont : ContinuousOn (fun σ => ϑ 0 - ϑ σ) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.sub hm.continuousOn_angle
    have hivt := intermediate_value_uIcc hcont
    simp only [sub_self] at hivt
    obtain ⟨σ, hσ, hσt⟩ := hivt ht
    rw [uIcc_of_le zero_le_one] at hσ
    simp only at hσt
    refine ⟨_, hshift t (rot (ϑ 0 - ϑ σ) (0 - b σ)) ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have := hpos σ hσ p hp
    rw [hσt] at this ⊢
    exact this
  -- (a)
  have hP : S₀ ⊆ Hstrip := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hL, hlt⟩ := hm.start ⟨p, hp, rfl⟩
    rw [mem_hallL_iff hθ] at hL
    obtain ⟨-, h2, h3⟩ := hL
    have h3 := h3.resolve_left (by linarith)
    rw [be_zero, inner_u_pi_div_two] at h2 h3
    simp only [Hstrip, mem_ofPred_eq, hv, he, PiLp.add_apply] at h2 h3 ⊢
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor <;> linarith
  have ha : ∃ y₀ : ℝ², y₀ 1 = 1 ∧ S₀ ⊆ hallAt θ 0 y₀ := by
    refine ⟨rot 0 (0 - b 0) + v, ?_, ?_⟩
    · simp [hv, he, rot_zero]
    · have := hshift 0 (rot 0 (0 - b 0)) (by
        rintro _ ⟨p, hp, rfl⟩
        have := hpos 0 ⟨le_rfl, zero_le_one⟩ p hp
        rwa [sub_self] at this)
      exact this
  -- (c)
  have hcs : ∃ h, S₀ ⊆ exitStrip θ ω h := by
    refine ⟨-⟪b 1, u (al θ 0)⟫ + ⟪v, u (al θ ω)⟫, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hL, hlt⟩ := hm.finish ⟨p, hp, rfl⟩
    rw [mem_hallL_iff hθ] at hL
    obtain ⟨h1, -, h3⟩ := hL
    have h3 := h3.resolve_right (by rw [be_zero, inner_u_pi_div_two]; linarith)
    simp only at h1 h3
    have e1 : ⟪rot (ϑ 1) p + b 1, u (al θ 0)⟫ =
        ⟪rot (ϑ 0) p + v, u (al θ ω)⟫ - ⟪v, u (al θ ω)⟫ + ⟪b 1, u (al θ 0)⟫ := by
      rw [show rot (ϑ 1) p = rot (ϑ 1 - ϑ 0) (rot (ϑ 0) p) by rw [rot_rot, sub_add_cancel],
        inner_add_left, inner_add_left, inner_rot_u,
        show al θ 0 - (ϑ 1 - ϑ 0) = al θ ω by simp only [al, hω]; ring]
      ring
    rw [e1] at h1 h3
    exact ⟨by linarith, by linarith⟩
  have hrel : S₀ ∈ relaxed θ (uIcc 0 ω) := ⟨hcS₀, hP, hb⟩
  refine ⟨v, S₀, rfl, hcS₀, ⟨hP, ha⟩, hb, hcs, fun hI => ?_, fun hII => ?_,
    fun _ _ => ⟨hrel, hcs⟩⟩
  · refine relaxed_mono (fun t ht => ?_) hrel
    rw [uIcc_of_le (h₀.le.trans hI)]
    exact ⟨ht.1, ht.2.trans hI⟩
  · refine relaxed_mono (fun t ht => ?_) hrel
    rw [uIcc_of_ge (hII.trans (by linarith))]
    exact ⟨hII.trans ht.1, ht.2⟩

end AngledSofa.Paper
