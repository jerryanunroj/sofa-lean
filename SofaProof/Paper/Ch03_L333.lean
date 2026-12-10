import SofaProof.Acute.RotationBounds
import Sofa.Thm152

/-!
# Lemma 3.3.3 (Sections parallel to the bisector), as printed

**Lemma 3.3.3 (Sections parallel to the bisector).** Every line parallel to the bisector of the
two outer normals cuts the hallway in a segment of length `sec(θ/2)`. Thus any compact set in
the hallway whose projection perpendicular to the bisector is `E` has area at most
`|E| sec(θ/2)`.

## Conventions

* The hallway is any `L_t(y) = hallAt θ t y` (outer normals `u_α(t)`, `u_β(t)`, outer corner
  `y`), `0 < θ < π`. The bisector of the two outer normals has the direction `u_m`,
  `m = (α(t) + β(t))/2 = t + π/2 − θ/2`; the perpendicular direction is `u_{m + π/2}`.
* A line parallel to the bisector is `{p₀ + s u_m : s ∈ ℝ}` for a base point `p₀`, parametrized
  by arclength; its section is the set of parameters `s` on the hallway.
* The projection perpendicular to the bisector is `p ↦ p · u_{m + π/2}` (the coordinate along
  the perpendicular line), and `|E|` is the Lebesgue measure of its image `E ⊆ ℝ`.

## Main statements

* `lem333_section`: the section is a closed segment of length `sec(θ/2)`.
* `lem333_area`: `|S| ≤ |E| sec(θ/2)`.
* `lem333_full`: both.

`Acute.lem333` (`Acute/RotationBounds.lean`) is the special case `t = (θ − π)/2` (horizontal
bisector) with `S ⊆ P`, where `|E| ≤ 1`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ}

theorem lem333_inner_bis_al (θ t : ℝ) :
    ⟪u (t + π / 2 - θ / 2), u (al θ t)⟫ = cos (θ / 2) := by
  rw [inner_u_u_eq_cos, show t + π / 2 - θ / 2 - al θ t = θ / 2 by simp only [al]; ring]

theorem lem333_inner_bis_be (θ t : ℝ) :
    ⟪u (t + π / 2 - θ / 2), u (be t)⟫ = cos (θ / 2) := by
  rw [inner_u_u_eq_cos, show t + π / 2 - θ / 2 - be t = -(θ / 2) by simp only [be]; ring,
    cos_neg]

/-- **Lemma 3.3.3**, first sentence: every line `{p₀ + s u_m}` parallel to the bisector `u_m`
of the two outer normals cuts the hallway `L_t(y)` in a closed segment of length `sec(θ/2)`. -/
theorem lem333_section (h₀ : 0 < θ) (h₁ : θ < π) (t : ℝ) (y p₀ : ℝ²) :
    ∃ s₀ : ℝ, {s : ℝ | p₀ + s • u (t + π / 2 - θ / 2) ∈ hallAt θ t y} =
      Icc s₀ (s₀ + 1 / cos (θ / 2)) ∧
      volume {s : ℝ | p₀ + s • u (t + π / 2 - θ / 2) ∈ hallAt θ t y} =
        ENNReal.ofReal (1 / cos (θ / 2)) := by
  have hpi := pi_pos
  have hC : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set A := -⟪p₀ - y, u (al θ t)⟫ with hA
  set B := -⟪p₀ - y, u (be t)⟫ with hB
  set M := min A B with hM
  have hsec : {s : ℝ | p₀ + s • u (t + π / 2 - θ / 2) ∈ hallAt θ t y} =
      Icc ((M - 1) / cos (θ / 2)) ((M - 1) / cos (θ / 2) + 1 / cos (θ / 2)) := by
    ext s
    have e1 : ⟪p₀ + s • u (t + π / 2 - θ / 2) - y, u (al θ t)⟫ = s * cos (θ / 2) - A := by
      rw [show p₀ + s • u (t + π / 2 - θ / 2) - y = (p₀ - y) + s • u (t + π / 2 - θ / 2) by
        abel, inner_add_left, real_inner_smul_left, lem333_inner_bis_al, hA]
      ring
    have e2 : ⟪p₀ + s • u (t + π / 2 - θ / 2) - y, u (be t)⟫ = s * cos (θ / 2) - B := by
      rw [show p₀ + s • u (t + π / 2 - θ / 2) - y = (p₀ - y) + s • u (t + π / 2 - θ / 2) by
        abel, inner_add_left, real_inner_smul_left, lem333_inner_bis_be, hB]
      ring
    rw [mem_ofPred_eq, mem_hallAt_iff_sub, e1, e2, mem_Icc, ← add_div, sub_add_cancel,
      div_le_iff₀ hC, le_div_iff₀ hC]
    have hm1 := min_le_left A B
    have hm2 := min_le_right A B
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, le_min (by linarith) (by linarith)⟩
      rcases h3 with h | h <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rcases min_choice A B with h | h
      · left; rw [← hM] at h; rw [h] at h1; linarith
      · right; rw [← hM] at h; rw [h] at h1; linarith
  refine ⟨(M - 1) / cos (θ / 2), hsec, ?_⟩
  rw [hsec, Real.volume_Icc, add_sub_cancel_left]

/-- **Lemma 3.3.3**, second sentence: a compact set `S` in the hallway `L_t(y)` whose projection
perpendicular to the bisector is `E = {p · u_{m + π/2} : p ∈ S}` has `|S| ≤ |E| sec(θ/2)`. -/
theorem lem333_area (h₀ : 0 < θ) (h₁ : θ < π) {t : ℝ} {y : ℝ²} {S : Set ℝ²}
    (hS : IsCompact S) (hy : S ⊆ hallAt θ t y) :
    volume S ≤ volume ((fun p => ⟪p, u (t + π / 2 - θ / 2 + π / 2)⟫) '' S) *
      ENNReal.ofReal (1 / cos (θ / 2)) := by
  have hpi := pi_pos
  set m := t + π / 2 - θ / 2 with hm
  set E := (fun p => ⟪p, u (m + π / 2)⟫) '' S with hE
  have hEc : IsCompact E := hS.image (continuous_inner_u _)
  set T := rot (-m) '' S with hT
  have hTc : IsCompact T := hS.image (continuous_rot _)
  have hvol : volume T = volume S := volume_rot_image _ _
  have hmemT : ∀ x w : ℝ, !₂[x, w] ∈ T ↔ rot m !₂[x, w] ∈ S := by
    intro x w
    constructor
    · rintro ⟨p, hp, hpe⟩
      rw [← hpe, rot_rot, add_neg_cancel, rot_zero]
      exact hp
    · intro h
      exact ⟨_, h, rot_neg_rot _ _⟩
  have hin : ∀ (q : ℝ²) (φ : ℝ), ⟪rot m q, u φ⟫ = ⟪q, u (φ - m)⟫ := fun q φ => inner_rot_u _ _ _
  have hC : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [← hvol, volume_eq_lintegral_horizR hTc.measurableSet]
  calc ∫⁻ w, volume {x : ℝ | !₂[x, w] ∈ T}
      ≤ ∫⁻ w, E.indicator (fun _ => ENNReal.ofReal (1 / cos (θ / 2))) w := by
        refine lintegral_mono fun w => ?_
        by_cases hw : w ∈ E
        · rw [indicator_of_mem hw]
          set a := ⟪y, u (al θ t)⟫ + w * sin (θ / 2) with ha
          set b := ⟪y, u (be t)⟫ - w * sin (θ / 2) with hb
          calc volume {x : ℝ | !₂[x, w] ∈ T}
              ≤ volume (Icc ((min a b - 1) / cos (θ / 2)) (min a b / cos (θ / 2))) := by
                refine measure_mono fun x hx => ?_
                have hx' := (hmemT x w).1 hx
                have := mem_hallAt_iff_sub.1 (hy hx')
                rw [inner_sub_left, inner_sub_left, hin, hin, inner_vec_u, inner_vec_u,
                  show al θ t - m = -(θ / 2) by simp only [al, hm]; ring,
                  show be t - m = θ / 2 by simp only [be, hm]; ring, cos_neg, sin_neg] at this
                obtain ⟨hA, hB, hAB⟩ := this
                have hm1 := min_le_left a b
                have hm2 := min_le_right a b
                constructor
                · rw [div_le_iff₀ hC]
                  rcases hAB with h | h <;> linarith
                · rw [le_div_iff₀ hC]
                  exact le_min (by linarith) (by linarith)
            _ = ENNReal.ofReal (1 / cos (θ / 2)) := by
                rw [Real.volume_Icc]; congr 1; field_simp; ring
        · rw [indicator_of_notMem hw]
          have : {x : ℝ | !₂[x, w] ∈ T} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hx
            apply hw
            refine ⟨_, (hmemT x w).1 hx, ?_⟩
            simp only
            rw [hin, inner_vec_u, show m + π / 2 - m = π / 2 by ring, cos_pi_div_two,
              sin_pi_div_two]
            ring
          rw [this, measure_empty]
    _ = volume E * ENNReal.ofReal (1 / cos (θ / 2)) := by
        rw [lintegral_indicator_const hEc.measurableSet, mul_comm]

/-- **Lemma 3.3.3 (Sections parallel to the bisector)**, as printed, for `0 < θ < π` and the
hallway `L_t(y)`: every line parallel to the bisector `u_m`, `m = t + π/2 − θ/2`, of the two
outer normals cuts the hallway in a segment of length `sec(θ/2)`; hence every compact
`S ⊆ L_t(y)` with projection `E` perpendicular to the bisector has `|S| ≤ |E| sec(θ/2)`. -/
theorem lem333_full (h₀ : 0 < θ) (h₁ : θ < π) (t : ℝ) (y : ℝ²) :
    (∀ p₀ : ℝ², ∃ s₀ : ℝ, {s : ℝ | p₀ + s • u (t + π / 2 - θ / 2) ∈ hallAt θ t y} =
      Icc s₀ (s₀ + 1 / cos (θ / 2)) ∧
      volume {s : ℝ | p₀ + s • u (t + π / 2 - θ / 2) ∈ hallAt θ t y} =
        ENNReal.ofReal (1 / cos (θ / 2))) ∧
    (∀ S : Set ℝ², IsCompact S → S ⊆ hallAt θ t y →
      volume S ≤ volume ((fun p => ⟪p, u (t + π / 2 - θ / 2 + π / 2)⟫) '' S) *
        ENNReal.ofReal (1 / cos (θ / 2))) :=
  ⟨fun p₀ => lem333_section h₀ h₁ t y p₀, fun _ hS hy => lem333_area h₀ h₁ hS hy⟩

end AngledSofa.Acute
