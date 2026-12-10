import SofaProof.Acute.RotationReduction

/-!
# Elementary area bounds used by Lemma 11.1.1 (Lemma 3.3.3, Proposition 3.3.4(b))

Both bounds are Cavalieri arguments with horizontal slices. A set in the strip `P` has slices
only at heights `y ∈ [0, 1]`; if each slice has length at most `L`, the set has area at
most `L`.

* `lem333`: **Lemma 3.3.3** in the form `Lem333`. At time `(θ − π)/2` both outer normals have
  horizontal component `cos(θ/2)`, so each horizontal line meets the hallway in a segment of
  length `sec(θ/2)`.
* `prop334b`: **Proposition 3.3.4(b)** (exit bound) in the form `Prop334b`. Each horizontal slice
  of the exit strip `{h − 1 ≤ p · u_α(ω) ≤ h}` has length `1/sin(θ − ω)`.
* `thm1131_of'`, `sofaConstantLeArea_of'`: Theorem 11.3.1 from `Lem321`, `Lemma561Cap` and
  `CornerStep` alone.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-- The identification of the Euclidean plane with `ℝ × ℝ`. -/
def toProdR : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem toProdR_measurePreserving : MeasurePreserving toProdR :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

/-- Cavalieri's principle with horizontal slices. -/
theorem volume_eq_lintegral_horizR {A : Set ℝ²} (hA : MeasurableSet A) :
    volume A = ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ A} := by
  rw [← toProdR_measurePreserving.symm.measure_preimage_equiv A, Measure.volume_eq_prod,
    Measure.prod_apply_symm (toProdR.symm.measurable hA)]
  rfl

/-- A measurable set in the strip `P` whose horizontal slices have length at most `L` has area
at most `L`. -/
theorem volume_le_of_slices {A : Set ℝ²} (hA : MeasurableSet A) {L : ℝ}
    (hstrip : A ⊆ Hstrip) (hslice : ∀ y, volume {x : ℝ | !₂[x, y] ∈ A} ≤ ENNReal.ofReal L) :
    volume A ≤ ENNReal.ofReal L := by
  rw [volume_eq_lintegral_horizR hA]
  calc ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ A}
      ≤ ∫⁻ y, (Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal L) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Icc (0 : ℝ) 1
        · rw [indicator_of_mem hy]; exact hslice y
        · rw [indicator_of_notMem hy]
          have : {x : ℝ | !₂[x, y] ∈ A} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hx
            have h := hstrip hx
            simp only [Hstrip, mem_ofPred_eq] at h
            exact hy h
          rw [this, measure_empty]
    _ = ENNReal.ofReal L := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]; simp

theorem inner_vec_u (x y φ : ℝ) : ⟪(!₂[x, y] : ℝ²), u φ⟫ = x * cos φ + y * sin φ := by
  rw [inner_eq]; simp

/-- **Lemma 3.3.3** (bisector sections), in the form used by Lemma 11.1.1. -/
theorem lem333 : Lem333 := by
  intro θ hθ0 hθπ S y hc hP hy
  have hpi := pi_pos
  set t₀ := (θ - π) / 2 with ht₀
  have hC : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : cos (al θ t₀) = cos (θ / 2) := by
    rw [show al θ t₀ = -(θ / 2) by simp only [al, ht₀]; ring, cos_neg]
  have h2 : cos (be t₀) = cos (θ / 2) := by
    rw [show be t₀ = θ / 2 by simp only [be, ht₀]; ring]
  refine volume_le_of_slices hc.measurableSet hP fun yy => ?_
  set a := ⟪y, u (al θ t₀)⟫ - yy * sin (al θ t₀) with ha
  set b := ⟪y, u (be t₀)⟫ - yy * sin (be t₀) with hb
  calc volume {x : ℝ | !₂[x, yy] ∈ S}
      ≤ volume (Icc ((min a b - 1) / cos (θ / 2)) (min a b / cos (θ / 2))) := by
        refine measure_mono fun x hx => ?_
        have := mem_hallAt_iff_sub.1 (hy hx)
        rw [inner_sub_left, inner_sub_left, inner_vec_u, inner_vec_u, h1, h2] at this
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

/-- **Proposition 3.3.4(b)** (exit bound). -/
theorem prop334b : Prop334b := by
  intro θ ω hθ0 hθπ hω1 hω2 S hS
  obtain ⟨⟨hc, hP, -⟩, h, hh⟩ := hS
  have hsε : 0 < sin (θ - ω) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : cos (al θ ω) = sin (θ - ω) := by
    rw [show al θ ω = π / 2 - (θ - ω) by simp only [al]; ring, cos_pi_div_two_sub]
  refine volume_le_of_slices hc.measurableSet hP fun yy => ?_
  calc volume {x : ℝ | !₂[x, yy] ∈ S}
      ≤ volume (Icc ((h - 1 - yy * sin (al θ ω)) / sin (θ - ω))
          ((h - yy * sin (al θ ω)) / sin (θ - ω))) := by
        refine measure_mono fun x hx => ?_
        have := hh hx
        simp only [Obtuse.exitStrip, mem_ofPred_eq, inner_vec_u, hcos] at this
        constructor
        · rw [div_le_iff₀ hsε]; linarith [this.1]
        · rw [le_div_iff₀ hsε]; linarith [this.2]
    _ = ENNReal.ofReal (1 / sin (θ - ω)) := by
        rw [Real.volume_Icc]; congr 1; field_simp; ring

/-- **Theorem 11.3.1**, upper half, from Lemma 3.2.1, Lemma 5.6.1 (cap level) and the corner
step. -/
theorem sofaConstantLeArea_of' (h321 : Obtuse.Lem321) (h561 : Lemma561Cap)
    (hcorner : CornerStep) : SofaConstantLeArea :=
  sofaConstantLeArea_of h321 lem333 prop334b h561 hcorner

/-- **Theorem 11.3.1** from Lemma 3.2.1, Lemma 5.6.1 (cap level) and the corner step. -/
theorem thm1131_of' (h321 : Obtuse.Lem321) (h561 : Lemma561Cap) (hcorner : CornerStep) :
    Thm1131 :=
  thm1131_of h321 lem333 prop334b h561 hcorner

/-- **Lemma 5.6.1** from its cap-level form: a θ-cap `K` with `N(K) ⊆ K` and `H(θ) ≤ A(K)`
gives the sofa `K ∖ N(K)` rotating by `θ` (Theorem 5.5.5(a)), hence a moving sofa of area
`A(K) ≥ H(θ)` (Theorem 5.2.5). -/
theorem lemma561_of (h561 : Lemma561Cap) : Lemma561 := by
  intro θ hθ0 hθ1
  have hs : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩
  obtain ⟨K, hK, hN, hH⟩ := h561 θ hθ0 hθ1
  obtain ⟨hstd, -, -, hvol⟩ := thm555a θ θ K hs hK hN
  refine (ENNReal.ofReal_le_ofReal hH).trans ?_
  rw [← hvol, ENNReal.ofReal_toReal hstd.isCompact.measure_lt_top.ne]
  exact hstd.volume_le_sofaConstant hs

end AngledSofa.Acute
