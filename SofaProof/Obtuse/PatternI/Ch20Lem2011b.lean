import SofaProof.Obtuse.PatternI.Thm2094
import SofaProof.OnePhase.Area

/-!
# Lemma 20.1.1(b): closing the gaps of the projection

For a nonempty compact `S ⊆ P` with projection `K = π(S)` and `φ(x) = |K ∩ (−∞, x]|`, the map
`Φ(x, y) = (φ(x), y)` preserves area and `π(Φ(S)) = [0, |K|]` (`lem2011b : Lem2011b`).

* The projection: `φ` is continuous and nondecreasing, and it is constant across every gap of
  `K`, so `φ(K)` is the whole interval `[0, |K|]` (`phiS_image_projX`).
* The area. We do not use the area formula. `Φ` is 1-Lipschitz, so it does not increase
  two-dimensional Hausdorff measure, hence area (`volume_hcontr_image_le`). For the reverse
  inequality, put `B = K × [0, 1] ⊇ S`. Then `Φ(B) ⊇ [0, |K|] × [0, 1]` has area `|K| = |B|`,
  and `|Φ(B)| ≤ |Φ(S)| + |Φ(B ∖ S)| ≤ |Φ(S)| + |B| − |S|`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal NNReal

/-! ## The projection -/

theorem projX_hcontr_image (φ : ℝ → ℝ) (S : Set ℝ²) :
    projX (hcontr φ '' S) = φ '' projX S := by
  unfold projX
  rw [image_image, image_image]
  rfl

theorem volume_projX_inter_ne_top {S : Set ℝ²} (hS : IsCompact S) (x : ℝ) :
    volume (projX S ∩ Iic x) ≠ ∞ :=
  (measure_mono (μ := volume) (inter_subset_left : projX S ∩ Iic x ⊆ projX S)).trans_lt
    (isCompact_projX hS).measure_lt_top |>.ne

/-- The image of the projection under the gap-closing map is `[0, |π(S)|]`. -/
theorem phiS_image_projX {S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty) :
    phiS S '' projX S = Icc 0 (volume (projX S)).toReal := by
  set K := projX S with hKdef
  have hK : IsCompact K := isCompact_projX hS
  have hKne : K.Nonempty := hne.image _
  have hKfin : volume K ≠ ∞ := hK.measure_lt_top.ne
  have hfin := volume_projX_inter_ne_top hS
  have hcont : Continuous (phiS S) := (phiS_lipschitz hS).continuous
  have hφ : ∀ x, phiS S x = (volume (K ∩ Iic x)).toReal := fun x => rfl
  apply Subset.antisymm
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hKfin (measure_mono inter_subset_left)⟩
  intro c ⟨hc0, hcM⟩
  -- the minimum and the maximum of `K`
  set m := sInf K
  have hm : m ∈ K := hK.sInf_mem hKne
  have hφm : phiS S m = 0 := by
    rw [hφ]
    have hsub : K ∩ Iic m ⊆ {m} := fun w ⟨hw, hwm⟩ =>
      le_antisymm hwm (csInf_le hK.bddBelow hw)
    have : volume (K ∩ Iic m) = 0 :=
      le_antisymm ((measure_mono hsub).trans (measure_singleton m).le) zero_le
    rw [this, ENNReal.toReal_zero]
  set m' := sSup K
  have hm' : m' ∈ K := hK.sSup_mem hKne
  have hφm' : phiS S m' = (volume K).toReal := by
    rw [hφ, inter_eq_left.2 (show K ⊆ Iic m' from fun w hw => le_csSup hK.bddAbove hw)]
  -- the two closed pieces `A = K ∩ {φ ≤ c}` and `B = K ∩ {c ≤ φ}`
  set A := K ∩ {x | phiS S x ≤ c}
  set B := K ∩ {x | c ≤ phiS S x}
  have hA : IsCompact A := hK.inter_right (isClosed_le hcont continuous_const)
  have hB : IsCompact B := hK.inter_right (isClosed_le continuous_const hcont)
  have hAne : A.Nonempty := ⟨m, hm, by simp only [mem_ofPred_eq]; rw [hφm]; exact hc0⟩
  have hBne : B.Nonempty := ⟨m', hm', by simp only [mem_ofPred_eq]; rw [hφm']; exact hcM⟩
  set y := sSup A
  set x := sInf B
  have hy : y ∈ A := hA.sSup_mem hAne
  have hx : x ∈ B := hB.sInf_mem hBne
  by_contra hnot
  have hy' : phiS S y < c := by
    refine lt_of_le_of_ne hy.2 fun h => hnot ⟨y, hy.1, h⟩
  have hx' : c < phiS S x := by
    refine lt_of_le_of_ne hx.2 fun h => hnot ⟨x, hx.1, h.symm⟩
  -- `K ∩ (−∞, x] ⊆ (K ∩ (−∞, y]) ∪ {x}`, so `φ(x) ≤ φ(y)`
  have hsub : K ∩ Iic x ⊆ (K ∩ Iic y) ∪ {x} := by
    intro w ⟨hw, hwx⟩
    rcases eq_or_lt_of_le (mem_Iic.1 hwx) with h | h
    · exact Or.inr h
    · left
      refine ⟨hw, ?_⟩
      rcases le_total (phiS S w) c with h' | h'
      · exact le_csSup hA.bddAbove ⟨hw, h'⟩
      · exact absurd (csInf_le hB.bddBelow ⟨hw, h'⟩) (not_le.2 h)
  have h1 : volume (K ∩ Iic x) ≤ volume (K ∩ Iic y) := by
    calc volume (K ∩ Iic x) ≤ volume ((K ∩ Iic y) ∪ {x}) := measure_mono hsub
      _ ≤ volume (K ∩ Iic y) + volume ({x} : Set ℝ) := measure_union_le _ _
      _ = volume (K ∩ Iic y) := by rw [measure_singleton, add_zero]
  have h2 : phiS S x ≤ phiS S y := by
    rw [hφ, hφ]; exact ENNReal.toReal_mono (hfin y) h1
  linarith

/-! ## The area -/

theorem hcontr_apply_zero (φ : ℝ → ℝ) (z : ℝ²) : hcontr φ z 0 = φ (z 0) := by
  simp [hcontr]

theorem hcontr_apply_one (φ : ℝ → ℝ) (z : ℝ²) : hcontr φ z 1 = z 1 := by
  simp [hcontr]

/-- `Φ` is 1-Lipschitz when `φ` is. -/
theorem lipschitz_hcontr {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) : LipschitzWith 1 (hcontr φ) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply sqrt_le_sqrt
  simp only [Fin.sum_univ_two, hcontr_apply_zero, hcontr_apply_one]
  have h := hφ.dist_le_mul (p 0) (q 0)
  rw [NNReal.coe_one, one_mul] at h
  have h0 : 0 ≤ dist (φ (p 0)) (φ (q 0)) := dist_nonneg
  nlinarith

/-- A 1-Lipschitz map of the plane does not increase area. -/
theorem volume_image_le_of_lipschitz_one {f : ℝ² → ℝ²} (hf : LipschitzWith 1 f) (s : Set ℝ²) :
    volume (f '' s) ≤ volume s := by
  have hH := Measure.isAddLeftInvariant_eq_smul (volume : Measure ℝ²)
    (μH[((2 : ℕ) : ℝ)] : Measure ℝ²)
  rw [hH, Measure.smul_apply, Measure.smul_apply]
  simp only [ENNReal.smul_def, smul_eq_mul]
  have := hf.hausdorffMeasure_image_le (d := ((2 : ℕ) : ℝ)) (by positivity) s
  exact mul_le_mul' le_rfl (by simpa using this)

theorem volume_hcontr_image_le {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (s : Set ℝ²) :
    volume (hcontr φ '' s) ≤ volume s :=
  volume_image_le_of_lipschitz_one (lipschitz_hcontr hφ) s

/-- The area of `A × [0, 1]` is `|A|`. -/
theorem volume_prod_unit {A : Set ℝ} (hA : MeasurableSet A) :
    volume {z : ℝ² | z 0 ∈ A ∧ z ∈ Hstrip} = volume A := by
  have hmeas : MeasurableSet {z : ℝ² | z 0 ∈ A ∧ z ∈ Hstrip} := by
    refine MeasurableSet.inter ?_ ?_
    · exact hA.preimage (by fun_prop : Continuous fun z : ℝ² => z 0).measurable
    · exact isClosed_Hstrip.measurableSet
  rw [OnePhase.volume_eq_lintegral_vert hmeas]
  have hslice : ∀ x : ℝ, volume {y : ℝ | !₂[x, y] ∈ {z : ℝ² | z 0 ∈ A ∧ z ∈ Hstrip}} =
      A.indicator 1 x := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have : {y : ℝ | !₂[x, y] ∈ {z : ℝ² | z 0 ∈ A ∧ z ∈ Hstrip}} = Icc 0 1 := by
        ext y; simp [Hstrip, hx]
      rw [this, Real.volume_Icc]; simp
    · rw [indicator_of_notMem hx]
      have : {y : ℝ | !₂[x, y] ∈ {z : ℝ² | z 0 ∈ A ∧ z ∈ Hstrip}} = ∅ := by
        ext y; simp [hx]
      rw [this, measure_empty]
  simp_rw [hslice]
  exact lintegral_indicator_one hA

/-- **Lemma 20.1.1(b)**: for a nonempty compact `S ⊆ P`, the gap-closing map preserves area and
the projection of `Φ(S)` is `[0, |π(S)|]`. -/
theorem lem2011b : Lem2011b := by
  intro S hS hne hP
  set φ := phiS S
  have hlip : LipschitzWith 1 φ := phiS_lipschitz hS
  have himg := phiS_image_projX hS hne
  refine ⟨le_antisymm (volume_hcontr_image_le hlip S) ?_, by rw [projX_hcontr_image, himg]⟩
  set K := projX S
  have hK : IsCompact K := isCompact_projX hS
  have hKfin : volume K ≠ ∞ := hK.measure_lt_top.ne
  set B := {z : ℝ² | z 0 ∈ K ∧ z ∈ Hstrip}
  have hSB : S ⊆ B := fun z hz => ⟨⟨z, hz, rfl⟩, hP hz⟩
  have hB : volume B = volume K := volume_prod_unit hK.measurableSet
  have hSfin : volume S ≠ ∞ := hS.measure_lt_top.ne
  -- `Φ(B) ⊇ [0, |K|] × [0, 1]`
  have hΦB : {z : ℝ² | z 0 ∈ Icc 0 (volume K).toReal ∧ z ∈ Hstrip} ⊆ hcontr φ '' B := by
    intro w ⟨hw0, hw1⟩
    rw [← himg] at hw0
    obtain ⟨x, hx, hxw⟩ := hw0
    refine ⟨!₂[x, w 1], ⟨by simpa using hx, by simpa [Hstrip] using hw1⟩, ?_⟩
    ext i
    fin_cases i
    · simpa [hcontr] using hxw
    · simp [hcontr]
  have hvolΦB : volume K ≤ volume (hcontr φ '' B) := by
    calc volume K = ENNReal.ofReal (volume K).toReal := (ENNReal.ofReal_toReal hKfin).symm
      _ = volume (Icc 0 (volume K).toReal) := by rw [Real.volume_Icc, sub_zero]
      _ = volume {z : ℝ² | z 0 ∈ Icc 0 (volume K).toReal ∧ z ∈ Hstrip} :=
        (volume_prod_unit measurableSet_Icc).symm
      _ ≤ volume (hcontr φ '' B) := measure_mono hΦB
  have hsplit : hcontr φ '' B = hcontr φ '' S ∪ hcontr φ '' (B \ S) := by
    rw [← image_union, union_sdiff_cancel hSB]
  have hdiff : volume (B \ S) = volume K - volume S := by
    rw [measure_sdiff hSB hS.measurableSet.nullMeasurableSet hSfin, hB]
  have hSK : volume S ≤ volume K := hB ▸ measure_mono hSB
  have h1 : volume K ≤ volume (hcontr φ '' S) + (volume K - volume S) := by
    calc volume K ≤ volume (hcontr φ '' B) := hvolΦB
      _ ≤ volume (hcontr φ '' S) + volume (hcontr φ '' (B \ S)) := by
        rw [hsplit]; exact measure_union_le _ _
      _ ≤ volume (hcontr φ '' S) + volume (B \ S) := by
        exact add_le_add le_rfl (volume_hcontr_image_le hlip _)
      _ = volume (hcontr φ '' S) + (volume K - volume S) := by rw [hdiff]
  have h2 : volume K + volume S ≤ volume (hcontr φ '' S) + volume K := by
    calc volume K + volume S ≤ volume (hcontr φ '' S) + (volume K - volume S) + volume S := by
          gcongr
      _ = volume (hcontr φ '' S) + volume K := by
        rw [add_assoc, tsub_add_cancel_of_le hSK]
  rw [add_comm (volume (hcontr φ '' S))] at h2
  exact (ENNReal.add_le_add_iff_left hKfin).1 h2

end AngledSofa.Obtuse.PatternI
