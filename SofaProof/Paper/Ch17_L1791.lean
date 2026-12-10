import SofaProof.Paper.Ch03_L333
import SofaProof.Obtuse.PatternII.Frame

/-!
# Lemma 17.9.1 (Slice bound), as printed

**Lemma 17.9.1 (Slice bound).** Let `S ⊂ H` be nonempty, compact and of pattern II, with height
`µ`. Put `E(S) = {h : S ∩ {z₂ = h} ≠ ∅}`. Then `|S| ≤ |E(S)|/sin(γ/2) ≤ µ/sin(γ/2)`.

## Conventions

* `H = Obtuse.Hc = {|z₂| ≤ 1/2}`, and a compact `S ⊂ H` is *of pattern II* if
  `S + (0, 1/2) ∈ S_II` (`Obtuse.cH = (0, 1/2)`, `Obtuse.classII θ`), as in Chapter 17.
* `E(S)` is the set of heights of `S`, the image `{z₂ : z ∈ S}`, and `|E(S)|` its Lebesgue
  measure.
* The height of `S` is `µ = sup E(S) − inf E(S)`.
* `γ = π − θ`; the angle range is that of the chapter, `π/2 < θ < π` (the proof works for
  `0 < θ < π`).

The hypotheses "`S ⊂ H`" and "nonempty" of the printed statement are not needed (for `S = ∅`
both sides vanish), so they are omitted, which makes the statement stronger.

## Proof (as printed)

At time `γ/2` the hallway normals are `(sin(γ/2), ±cos(γ/2))`; their bisector is horizontal, so
Lemma 3.3.3 (`Acute.lem333_area`, at the hallway time `(θ − π)/2` of the uncentered frame)
applies with `E = E(S)` and `cos(θ/2) = sin(γ/2)`. A vertical translation changes neither `|S|`
nor `|E(S)|`. Finally `E(S) ⊆ [inf E(S), sup E(S)]`.
-/

noncomputable section

namespace AngledSofa.Obtuse.L1791

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ}

/-- The set of heights `E(S) = {z₂ : z ∈ S}`. -/
def heights (S : Set ℝ²) : Set ℝ := (fun z : ℝ² => z 1) '' S

/-- `|E(S)| ≤ µ` with `µ = sup E(S) − inf E(S)`, for compact `S`. -/
theorem volume_heights_le {S : Set ℝ²} (hS : IsCompact S) :
    volume (heights S) ≤ ENNReal.ofReal (sSup (heights S) - sInf (heights S)) := by
  have hc : IsCompact (heights S) := hS.image (by fun_prop)
  have hsub : heights S ⊆ Icc (sInf (heights S)) (sSup (heights S)) := fun h hh =>
    ⟨csInf_le hc.bddBelow hh, le_csSup hc.bddAbove hh⟩
  exact (measure_mono hsub).trans (Real.volume_Icc).le

/-- **Lemma 17.9.1 (Slice bound)**, as printed: for `π/2 < θ < π` and a compact `S` with
`S + (0, 1/2) ∈ S_II` (a set of pattern II in `H`), with `γ = π − θ`, height set
`E(S) = {z₂ : z ∈ S}` and height `µ = sup E(S) − inf E(S)`,
`|S| ≤ |E(S)| / sin(γ/2) ≤ µ / sin(γ/2)`. -/
theorem lemma1791 (h0 : π / 2 < θ) (h1 : θ < π) {S : Set ℝ²}
    (hS : (fun z => z + cH) '' S ∈ classII θ) :
    volume S ≤ volume (heights S) * ENNReal.ofReal (1 / sin ((π - θ) / 2)) ∧
      volume (heights S) * ENNReal.ofReal (1 / sin ((π - θ) / 2)) ≤
        ENNReal.ofReal ((sSup (heights S) - sInf (heights S)) / sin ((π - θ) / 2)) := by
  have hpi := pi_pos
  set T := (fun z => z + cH) '' S with hT
  obtain ⟨hTc, -, hL⟩ := hS
  have hsin : sin ((π - θ) / 2) = cos (θ / 2) := by
    rw [show (π - θ) / 2 = π / 2 - θ / 2 by ring, sin_pi_div_two_sub]
  have hC : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- `S` is compact, being a translate of `T`
  have hSc : IsCompact S := by
    have : S = (fun z => z + -cH) '' T := by
      rw [hT, image_image]; simp
    rw [this]; exact hTc.image (by fun_prop)
  set t₀ := (θ - π) / 2 with ht₀
  obtain ⟨y, hy⟩ := hL t₀ ⟨by rw [ht₀]; linarith, by rw [ht₀]; linarith⟩
  have hA := lem333_area (by linarith) h1 hTc hy
  have hang : t₀ + π / 2 - θ / 2 + π / 2 = π / 2 := by rw [ht₀]; ring
  rw [hang] at hA
  have hvT : volume T = volume S := by
    rw [hT, ← image_translateE2, volume_image_E2]
  have hE : (fun p => ⟪p, u (π / 2)⟫) '' T = (fun h => h + 1 / 2) '' heights S := by
    rw [hT, heights, image_image, image_image]
    refine image_congr fun z _ => ?_
    have : z + cH = !₂[z 0, z 1 + 1 / 2] := by
      ext i; fin_cases i <;> simp [cH]
    rw [this, inner_vec_u, cos_pi_div_two, sin_pi_div_two]; ring
  have hvE : volume ((fun p => ⟪p, u (π / 2)⟫) '' T) = volume (heights S) := by
    rw [hE, image_add_right, measure_preimage_add_right]
  rw [hvT, hvE] at hA
  refine ⟨by rwa [hsin], ?_⟩
  rw [hsin]
  calc volume (heights S) * ENNReal.ofReal (1 / cos (θ / 2))
      ≤ ENNReal.ofReal (sSup (heights S) - sInf (heights S)) *
          ENNReal.ofReal (1 / cos (θ / 2)) := by gcongr; exact volume_heights_le hSc
    _ = ENNReal.ofReal ((sSup (heights S) - sInf (heights S)) / cos (θ / 2)) := by
        rw [← ENNReal.ofReal_mul' (by positivity)]; congr 1; ring

end AngledSofa.Obtuse.L1791
