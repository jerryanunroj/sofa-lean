import SofaProof.Paper.Ch19L1942Green
import SofaProof.Paper.Ch19L1944
import SofaProof.Obtuse.PatternI.S1948Cap

/-!
# Lemma 19.4.2: the defect identity

Let `K` be a regular cap admissible at the cuts `(φ, χ)` (Definition 19.4.1), with
`0 < φ < χ < θ`. The multiplicity of Section 19.4 is

  `ν_K = wind(Γ_core, ·) + 1_{R_B} + 1_{R_D}`,

where `Γ_core = q|[φ, χ] · [q(χ), X_β(χ)] · [X_β(χ), X_α(φ)] · [X_α(φ), q(φ)]` is the core cycle
(`coreCyc θ K φ χ` of `Ch19L1944.lean`) and `R_B = tailB θ φ K`, `R_D = tailD θ χ K` are the tail
regions of Lemma 19.2.2. **Lemma 19.4.2** states

  `A(K) − Q_θ(K, B_K, D_K) = ∫ (ν_K − 1_{K ∩ N(K)}) dz`.

The proof combines the decomposition of Lemma 19.2.2 (in the form `tail_identity` of
`S1948Cap.lean`, which expresses `|K| − Q_θ` by `J(Γ_core)` and the areas of the tails) with the
area formula (19.1) for the winding number (`Wind.integral_wind` of `Ch19L1942Green.lean`).

Hypotheses. As everywhere in Section 19.4, `K` is a regular cap (`IsRegularCapI`), the angle is
obtuse (`π/2 < θ < π`), and the cuts satisfy `0 < φ < χ < θ`, as in the paper's setting
`(K, B_K, D_K) ∈ L_θ(φ, χ)`. Tightness of `K` is not needed.

Main declarations: `nuK`, `coreCyc_C1`, `J_coreCyc`, `lemma_19_4_2`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa Filter Topology Classical MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Wind
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- The multiplicity `ν_K = wind(Γ_core, ·) + 1_{R_B} + 1_{R_D}` of Section 19.4. -/
def nuK (θ : ℝ) (K : Set ℝ²) (φ χ : ℝ) (z : ℝ²) : ℝ :=
  wind (coreCyc θ K φ χ) z + (tailB θ φ K).indicator 1 z + (tailD θ χ K).indicator 1 z

/-- The arcs of the core cycle are `C¹`: the corner path by (19.5), the others are segments. -/
theorem coreCyc_C1 (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {φ χ : ℝ}
    (hφ : 0 < φ) (hφχ : φ ≤ χ) (hχ : χ < θ) : ∀ i, (coreCyc θ K φ χ i).C1 := by
  have hv1 : Continuous fun t => v (al θ t) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_v_al θ t).continuousAt
  have hv2 : Continuous fun t => v (be t) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_v_be t).continuousAt
  have hsub : Icc φ χ ⊆ Icc 0 θ := Icc_subset_Icc hφ.le hχ.le
  intro i; fin_cases i
  · refine Arc.C1.of_hasDerivAt (c := ⟨innerC θ K, φ, χ⟩)
      (g := fun t => armG θ K t • v (al θ t) + armF θ K t • v (be t)) hφχ
      (fun t ht => hasDerivAt_innerC_reg hθ1 hθπ hK ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_
    exact (((continuousOn_armG_reg hθ1 hθπ hK).mono hsub).smul hv1.continuousOn).add
      (((continuousOn_armF_reg hθ1 hθπ hK).mono hsub).smul hv2.continuousOn)
  · exact Arc.seg_C1 _ _
  · exact Arc.seg_C1 _ _
  · exact Arc.seg_C1 _ _

/-- `J(Γ_core) = J(q|[φ, χ]) + J(q(χ), X_β(χ)) + J(X_α(φ), q(φ))`: the floor segment
`[X_β(χ), X_α(φ)]` contributes zero. -/
theorem J_coreCyc (hθπ : θ < π) {φ χ : ℝ} (hφ : 0 < φ) (hφθ : φ < θ) (hχ0 : 0 < χ)
    (hχ : χ < θ) :
    ∑ i, (coreCyc θ K φ χ i).J = Acute.curveJ (innerC θ K) φ χ +
      Acute.segJ (innerC θ K χ) (footBe θ K χ) + Acute.segJ (footAl θ K φ) (innerC θ K φ) := by
  have h1 : footAl θ K φ 1 = 0 :=
    footAl_one (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have h2 : footBe θ K χ 1 = 0 := footBe_one (sin_pos_of_pos_of_lt_pi hχ0 (by linarith)).ne'
  rw [Fin.sum_univ_four]
  simp only [coreCyc, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Arc.seg_J, Acute.segJ]
  have h0 : Acute.cross (footBe θ K χ) (footAl θ K φ) = 0 := by
    simp only [Acute.cross, h1, h2]; ring
  rw [h0]
  simp only [Arc.J, Acute.curveJ]
  ring

/-- **Lemma 19.4.2 (Defect identity).** If the regular cap `K` is admissible at the cuts
`(φ, χ)`, with `0 < φ < χ < θ` and `π/2 < θ < π`, then `ν_K − 1_{K ∩ N(K)}` is integrable and

  `A(K) − Q_θ(K, B_K, D_K) = ∫ (ν_K − 1_{K ∩ N(K)}) dz`. -/
theorem lemma_19_4_2 (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {φ χ : ℝ}
    (hφ : 0 < φ) (hφχ : φ < χ) (hχ : χ < θ) (hA : AdmAl θ φ K) (hB : AdmBe θ χ K) :
    Integrable (fun z => nuK θ K φ χ z - (K ∩ nicheI θ K).indicator 1 z) ∧
      (areaI θ K).toReal - QθI θ φ χ K (Bcut θ φ K) (DcutI χ K) =
        ∫ z, (nuK θ K φ χ z - (K ∩ nicheI θ K).indicator 1 z) := by
  have hKc := hK.isCap.isCompact
  have hKconv := hK.isCap.convex
  -- (19.1) for the core cycle
  obtain ⟨hwi, hw⟩ := integral_wind (coreCyc_closed θ K φ χ)
    (coreCyc_C1 hθ1 hθπ hK hφ hφχ.le hχ)
  rw [J_coreCyc hθπ hφ (by linarith) (by linarith) hχ] at hw
  -- the tails and the niche
  have hBc : IsCompact (Bcut θ φ K) := isCompact_Bcut_of hKc
  have hDc : IsCompact (DcutI χ K) := isCompact_DcutI_of hKc
  have hCB := isCompact_convexHull_insert hBc (convex_Bcut_of hKconv) ⟨_, hA.floor.choose_spec.1⟩
    (footAl θ K φ)
  have hCD := isCompact_convexHull_insert hDc (convex_DcutI_of hKconv) ⟨_, hB.floor.choose_spec.1⟩
    (footBe θ K χ)
  have hmB : MeasurableSet (tailB θ φ K) :=
    hCB.isClosed.measurableSet.diff hBc.isClosed.measurableSet
  have hmD : MeasurableSet (tailD θ χ K) :=
    hCD.isClosed.measurableSet.diff hDc.isClosed.measurableSet
  have hfB : volume (tailB θ φ K) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hCB.measure_lt_top).ne
  have hfD : volume (tailD θ χ K) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hCD.measure_lt_top).ne
  have hmN : MeasurableSet (nicheI θ K) := (isOpen_nicheI θ K).measurableSet
  have hmKN : MeasurableSet (K ∩ nicheI θ K) := hKc.isClosed.measurableSet.inter hmN
  have hfKN : volume (K ∩ nicheI θ K) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hKc.measure_lt_top).ne
  obtain ⟨i1, e1⟩ := ichain_step hwi hw hmB hfB 1
  obtain ⟨i2, e2⟩ := ichain_step i1 e1 hmD hfD 1
  obtain ⟨i3, e3⟩ := ichain_step i2 e2 hmKN hfKN (-1)
  have hfun : (fun z => nuK θ K φ χ z - (K ∩ nicheI θ K).indicator 1 z) = fun z =>
      wind (coreCyc θ K φ χ) z + 1 * (tailB θ φ K).indicator 1 z +
        1 * (tailD θ χ K).indicator 1 z + -1 * (K ∩ nicheI θ K).indicator 1 z := by
    funext z; simp only [nuK]; ring
  rw [hfun]
  refine ⟨i3, ?_⟩
  rw [e3]
  -- `A(K) = |K| − |K ∩ N(K)|`
  have hA' : (areaI θ K).toReal = (volume K).toReal - volume.real (K ∩ nicheI θ K) := by
    have h := measure_inter_add_sdiff (μ := volume) K hmN
    unfold areaI
    rw [← h, ENNReal.toReal_add hfKN (((measure_mono sdiff_subset).trans_lt
      hKc.measure_lt_top).ne), measureReal_def]
    ring
  rw [hA', sub_right_comm, tail_identity hθ1 hθπ hK.isCap hφ hφχ hχ hA hB]
  ring

end AngledSofa.Obtuse.PatternI
