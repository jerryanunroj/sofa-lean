import SofaProof.Paper.Ch19T1948Tail
import SofaProof.Paper.Ch19_L1922H

/-!
# Lemma 19.4.3 (Tail regions), as one statement

Printed: "If `X_α(φ) ∈ K` and `B_K` meets `Π_α` and the floor, then, up to a null set,
`R_B = {z ∈ K : z₂ > 0, A_z(φ) > 0, A_z(t) < 0 for some t ∈ (φ, θ)}`, and `R_B ⊂ K`. The
mirror statement holds for `R_D`."

In the repository `R_B` is `tailB θ φ K = conv({X_α(φ)} ∪ B_K) ∖ B_K` (the tangent-cap
construction of Section 19.2), the printed set is `tailB' θ K φ`, and the hypothesis is
`AdmAl θ φ K` (the `α`-half of Definition 19.4.1: `X_α(φ) ∈ K`, and `B_K` meets `Π_α` and the
floor). Here:

* `lem1943_B`: `R_B ⊆ K`, the printed set is contained in `R_B` (`tailB'_sub_tailB`), and
  `R_B` agrees with it up to a null set (`R_B ∖ printed` lies on the floor `z₂ = 0` and the cut
  line `A_z(φ) = 0`, by `tailB_sub`); stated both as `tailB =ᵐ tailB'` and as
  `|tailB ∆ tailB'| = 0`.
* `lem1943_D`: the mirror statement for `R_D = tailD θ χ K` and
  `{z ∈ K : z₂ > 0, B_z(χ) > 0, B_z(t) < 0 for some t ∈ (0, χ)}` (`tailD θ χ K`, `tailD'`).

The range is `π/2 < θ < π` and `0 < φ < θ` (resp. `0 < χ < θ`), for a cap `K` (`IsCapI`),
as in Section 19.4. `R_B` is not identified here with the region bounded by
`[Y_B, X_α(φ)] · [X_α(φ), Y_{B0}] · b̄_B` of Section 19.2; the repository uses the convex-hull
form throughout.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal symmDiff

namespace L1943N

variable {θ : ℝ} {K : Set ℝ²}

/-- The floor `z₂ = 0` is a null set. -/
theorem floor_null : volume {z : ℝ² | z 1 = 0} = 0 := by
  have h := L1922H.volume_line (L1922H.u_ne_zero (π / 2)) 0
  have e : {z : ℝ² | z 1 = 0} = {z : ℝ² | ⟪z, u (π / 2)⟫ = 0} := by
    ext z; simp [inner_eq, cos_pi_div_two, sin_pi_div_two]
  rw [e]; exact h

/-- The line `A_z(φ) = 0` is a null set. -/
theorem wallAz_line_null (φ : ℝ) : volume {z : ℝ² | wallAz θ K z φ = 0} = 0 := by
  have h := L1922H.volume_line (L1922H.u_ne_zero (al θ φ)) ⟪innerC θ K φ, u (al θ φ)⟫
  have e : {z : ℝ² | wallAz θ K z φ = 0} =
      {z : ℝ² | ⟪z, u (al θ φ)⟫ = ⟪innerC θ K φ, u (al θ φ)⟫} := by
    ext z; simp only [wallAz, inner_sub_left, mem_ofPred_eq, sub_eq_zero]
  rw [e]; exact h

/-- The line `B_z(χ) = 0` is a null set. -/
theorem wallBz_line_null (χ : ℝ) : volume {z : ℝ² | wallBz θ K z χ = 0} = 0 := by
  have h := L1922H.volume_line (L1922H.u_ne_zero (be χ)) ⟪innerC θ K χ, u (be χ)⟫
  have e : {z : ℝ² | wallBz θ K z χ = 0} =
      {z : ℝ² | ⟪z, u (be χ)⟫ = ⟪innerC θ K χ, u (be χ)⟫} := by
    ext z; simp only [wallBz, inner_sub_left, mem_ofPred_eq, sub_eq_zero]
  rw [e]; exact h

/-- **Lemma 19.4.3 (Tail regions)**, as printed (`π/2 < θ < π`, `0 < φ < θ`): if
`X_α(φ) ∈ K` and `B_K` meets `Π_α` and the floor, then `R_B ⊆ K`, and up to a null set
`R_B = {z ∈ K : z₂ > 0, A_z(φ) > 0, A_z(t) < 0 for some t ∈ (φ, θ)}`; more precisely the
printed set is contained in `R_B` and the difference is null. -/
theorem lem1943_B (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) {φ : ℝ} (hφ0 : 0 < φ)
    (hφθ : φ < θ) (hadm : AdmAl θ φ K) :
    tailB θ φ K ⊆ K ∧ tailB' θ K φ ⊆ tailB θ φ K ∧
      volume (tailB θ φ K \ tailB' θ K φ) = 0 ∧
      tailB θ φ K =ᵐ[volume] tailB' θ K φ ∧ volume (tailB θ φ K ∆ tailB' θ K φ) = 0 := by
  have hsub' := tailB'_sub_tailB hθ1 hθπ hK hφ0 hφθ hadm
  have hdiff : tailB θ φ K \ tailB' θ K φ ⊆
      {z : ℝ² | z 1 = 0} ∪ {z : ℝ² | wallAz θ K z φ = 0} := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨hzK, hz1, hzA, t, ht, hAt⟩ := tailB_sub hθ1 hθπ hK hφ0 hφθ hadm hz
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or] at hc
    exact hz' ⟨hzK, lt_of_le_of_ne hz1 (Ne.symm hc.1), lt_of_le_of_ne hzA (Ne.symm hc.2), t, ht,
      hAt⟩
  have h1 : volume (tailB θ φ K \ tailB' θ K φ) = 0 :=
    measure_mono_null hdiff (measure_union_null floor_null (wallAz_line_null φ))
  have h2 : volume (tailB' θ K φ \ tailB θ φ K) = 0 := by
    rw [sdiff_eq_empty.2 hsub', measure_empty]
  have hae : tailB θ φ K =ᵐ[volume] tailB' θ K φ := ae_eq_set.2 ⟨h1, h2⟩
  refine ⟨fun z hz => (tailB_sub hθ1 hθπ hK hφ0 hφθ hadm hz).1, hsub', h1, hae, ?_⟩
  rw [symmDiff_def]
  exact measure_union_null h1 h2

/-- **Lemma 19.4.3**, the mirror statement (`π/2 < θ < π`, `0 < χ < θ`): if `X_β(χ) ∈ K` and
`D_K` meets `Π_β` and the floor, then `R_D ⊆ K`, and up to a null set
`R_D = {z ∈ K : z₂ > 0, B_z(χ) > 0, B_z(t) < 0 for some t ∈ (0, χ)}`; the printed set is
contained in `R_D` and the difference is null. -/
theorem lem1943_D (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) {χ : ℝ} (hχ0 : 0 < χ)
    (hχθ : χ < θ) (hadm : AdmBe θ χ K) :
    tailD θ χ K ⊆ K ∧ tailD' θ K χ ⊆ tailD θ χ K ∧
      volume (tailD θ χ K \ tailD' θ K χ) = 0 ∧
      tailD θ χ K =ᵐ[volume] tailD' θ K χ ∧ volume (tailD θ χ K ∆ tailD' θ K χ) = 0 := by
  have hsub' := tailD'_sub_tailD hθ1 hθπ hK hχ0 hχθ hadm
  have hdiff : tailD θ χ K \ tailD' θ K χ ⊆
      {z : ℝ² | z 1 = 0} ∪ {z : ℝ² | wallBz θ K z χ = 0} := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨hzK, hz1, hzB, t, ht, hBt⟩ := tailD_sub hθ1 hθπ hK hχ0 hχθ hadm hz
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or] at hc
    exact hz' ⟨hzK, lt_of_le_of_ne hz1 (Ne.symm hc.1), lt_of_le_of_ne hzB (Ne.symm hc.2), t, ht,
      hBt⟩
  have h1 : volume (tailD θ χ K \ tailD' θ K χ) = 0 :=
    measure_mono_null hdiff (measure_union_null floor_null (wallBz_line_null χ))
  have h2 : volume (tailD' θ K χ \ tailD θ χ K) = 0 := by
    rw [sdiff_eq_empty.2 hsub', measure_empty]
  have hae : tailD θ χ K =ᵐ[volume] tailD' θ K χ := ae_eq_set.2 ⟨h1, h2⟩
  refine ⟨fun z hz => (tailD_sub hθ1 hθπ hK hχ0 hχθ hadm hz).1, hsub', h1, hae, ?_⟩
  rw [symmDiff_def]
  exact measure_union_null h1 h2

end L1943N

end AngledSofa.Obtuse.PatternI
