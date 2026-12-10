import SofaProof.Obtuse.PatternI.S1948Count
import SofaProof.Obtuse.PatternI.S1948Fans

/-!
# Theorem 19.4.8: integrating the count

The exceptional set `excS` of `S1948Point.lean` is null. It is a union of lines, the floor,
the corner path and the two envelopes; the last three are images of graphs under the fans,
which are differentiable. So the pointwise count `point_ineq` integrates to an inequality
between areas (`count_integrated`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## The exceptional set is null -/

theorem volume_floor_line : volume {z : ℝ² | z 1 = 0} = 0 :=
  measure_mono_null (fun z (hz : z 1 = 0) =>
    (show z ∈ {p : ℝ² | p 0 ∈ univ ∧ p 1 = (fun _ => (0 : ℝ)) (p 0)} from ⟨trivial, hz⟩))
    (volume_graph_eq_zero MeasurableSet.univ measurable_const)

theorem volume_wallAz_zero (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    volume {z : ℝ² | wallAz θ K z t = 0} = 0 := by
  refine measure_mono_null (t := (fun p : ℝ² => innerC θ K t + p 0 • v (al θ t)) ''
    {p : ℝ² | p 0 ∈ univ ∧ p 1 = (fun _ => (0 : ℝ)) (p 0)}) ?_
    (volume_image_graph_eq_zero MeasurableSet.univ measurable_const fun p _ => ?_)
  · intro z hz
    exact ⟨!₂[⟪z - innerC θ K t, v (al θ t)⟫, 0], ⟨trivial, rfl⟩,
      (eq_add_v_al_of_wallAz (z := z) hz).symm⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.smul_const _).const_add _

theorem volume_wallBz_zero (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    volume {z : ℝ² | wallBz θ K z t = 0} = 0 := by
  refine measure_mono_null (t := (fun p : ℝ² => innerC θ K t + p 0 • v (be t)) ''
    {p : ℝ² | p 0 ∈ univ ∧ p 1 = (fun _ => (0 : ℝ)) (p 0)}) ?_
    (volume_image_graph_eq_zero MeasurableSet.univ measurable_const fun p _ => ?_)
  · intro z hz
    exact ⟨!₂[⟪z - innerC θ K t, v (be t)⟫, 0], ⟨trivial, rfl⟩,
      (eq_add_v_be_of_wallBz (z := z) hz).symm⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.smul_const _).const_add _

theorem volume_excS {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) : volume (excS θ K φ χ a b) = 0 := by
  have hA : ∀ g : ℝ → ℝ, Measurable g →
      volume (fanA θ K '' {p : ℝ² | p 0 ∈ Ioo 0 θ ∧ p 1 = g (p 0)}) = 0 := fun g hg =>
    volume_image_graph_eq_zero measurableSet_Ioo hg fun p hp =>
      (hasFDerivAt_fanA H.hθ1 H.hθπ H.reg hp).differentiableAt
  have hB : ∀ g : ℝ → ℝ, Measurable g →
      volume (fanB θ K '' {p : ℝ² | p 0 ∈ Ioo 0 θ ∧ p 1 = g (p 0)}) = 0 := fun g hg =>
    volume_image_graph_eq_zero measurableSet_Ioo hg fun p hp =>
      (hasFDerivAt_fanB H.hθ1 H.hθπ H.reg hp).differentiableAt
  have h8 := hA (fun _ => 0) measurable_const
  have h9 := hA (fun t => -(sin θ * armFc θ K t))
    (measurable_const.mul (continuous_armFc H.hθ1 H.hθπ H.reg).measurable).neg
  have h10 := hB (fun t => sin θ * armGc θ K t)
    (measurable_const.mul (continuous_armGc H.hθ1 H.hθπ H.reg).measurable)
  unfold excS
  refine measure_union_null (measure_union_null (measure_union_null (measure_union_null
    (measure_union_null (measure_union_null (measure_union_null (measure_union_null
    (measure_union_null volume_floor_line (volume_wallAz_zero θ K φ)) (volume_wallAz_zero θ K a))
    (volume_wallAz_zero θ K b)) (volume_wallBz_zero θ K a)) (volume_wallBz_zero θ K b))
    (volume_wallBz_zero θ K χ)) h8) h9) h10

/-! ## Measurability and finiteness -/

theorem measurableSet_halfA (θ : ℝ) (K : Set ℝ²) (t : ℝ) : MeasurableSet (halfA θ K t) :=
  measurableSet_lt measurable_const
    ((continuous_id.sub continuous_const).inner continuous_const).measurable

theorem measurableSet_halfB (θ : ℝ) (K : Set ℝ²) (t : ℝ) : MeasurableSet (halfB θ K t) :=
  measurableSet_lt measurable_const
    ((continuous_id.sub continuous_const).inner continuous_const).measurable

theorem measurableSet_boxS (X Y : ℝ) : MeasurableSet (boxS X Y) :=
  (measurableSet_lt measurable_const measurable_p0).inter
    ((measurableSet_lt measurable_p0 measurable_const).inter
      ((measurableSet_lt measurable_const measurable_p1).inter
        (measurableSet_lt measurable_p1 measurable_const)))

theorem measurableSet_triW (θ : ℝ) (K : Set ℝ²) (t : ℝ) : MeasurableSet (triW θ K t) :=
  (isOpen_wedgeS θ K t).measurableSet.inter (measurableSet_lt measurable_const measurable_p1)

theorem volume_boxS_lt (X Y : ℝ) : volume (boxS X Y) < ⊤ := by
  have e : boxS X Y = hslab 0 Y (fun _ => -X) (fun _ => X) := by
    ext z; simp only [boxS, hslab, mem_setOf_eq, mem_Ioo]; tauto
  rw [e, volume_hslab measurable_const measurable_const, setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-! ## Integrals of indicator sums -/

theorem nI_real (S : Set ℝ²) (z : ℝ²) : ((nI S z : ℕ) : ℝ) = S.indicator 1 z := by
  unfold nI; split_ifs with h <;> simp [h]

theorem ichain_base {S : Set ℝ²} (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) (c : ℝ) :
    Integrable (fun z => c * S.indicator (1 : ℝ² → ℝ) z) ∧
      ∫ z, c * S.indicator (1 : ℝ² → ℝ) z = c * volume.real S :=
  ⟨((integrable_indicator_iff hS).2 (integrableOn_const hfin)).const_mul c, by
    rw [integral_const_mul, integral_indicator_one hS]⟩

theorem ichain_step {f : ℝ² → ℝ} (hf : Integrable f) {I : ℝ} (hI : ∫ z, f z = I) {S : Set ℝ²}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) (c : ℝ) :
    Integrable (fun z => f z + c * S.indicator (1 : ℝ² → ℝ) z) ∧
      ∫ z, (f z + c * S.indicator (1 : ℝ² → ℝ) z) = I + c * volume.real S := by
  obtain ⟨h1, h2⟩ := ichain_base hS hfin c
  exact ⟨hf.add h1, by rw [integral_add hf h1, hI, h2]⟩

theorem measureReal_toMeasurable' (S : Set ℝ²) :
    volume.real (toMeasurable volume S) = volume.real S := by
  simp only [measureReal_def, measure_toMeasurable]

theorem ind_le_tm (S : Set ℝ²) (z : ℝ²) :
    S.indicator (1 : ℝ² → ℝ) z ≤ (toMeasurable volume S).indicator 1 z :=
  Set.indicator_le_indicator_of_subset (subset_toMeasurable _ _) (fun _ => zero_le_one) z

/-- **The integrated count** of Theorem 19.4.8. -/
theorem count_integrated {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) (hY : 1 < Y)
    (hX : ∀ z ∈ K, -X < z 0 ∧ z 0 < X) :
    2 * volume.real (tailB θ φ K) + 2 * volume.real (tailD θ χ K) +
        volume.real (boxS X Y ∩ halfA θ K b) + volume.real (triW θ K b) +
        volume.real (boxS X Y ∩ halfB θ K a) + volume.real (triW θ K a) ≤
      2 * volume.real (lowB θ K φ a) + 2 * volume.real (lowD θ K b χ) +
        volume.real (boxS X Y ∩ halfA θ K a) + volume.real (upA θ K a b Y) +
        volume.real (boxS X Y ∩ halfB θ K b) + volume.real (upB θ K a b Y) +
        2 * volume.real (K ∩ nicheI θ K) + 2 * volume.real (penB θ K φ) +
        2 * volume.real (penD θ K χ) := by
  have hKc := H.reg.isCap.isCompact
  have hKconv := H.reg.isCap.convex
  -- measurability
  have hBc : IsCompact (Bcut θ φ K) := isCompact_Bcut_of hKc
  have hDc : IsCompact (DcutI χ K) := isCompact_DcutI_of hKc
  have hmB : MeasurableSet (tailB θ φ K) :=
    (isCompact_convexHull_insert hBc (convex_Bcut_of hKconv) ⟨_, H.admA.floor.choose_spec.1⟩
      _).isClosed.measurableSet.diff hBc.isClosed.measurableSet
  have hmD : MeasurableSet (tailD θ χ K) :=
    (isCompact_convexHull_insert hDc (convex_DcutI_of hKconv) ⟨_, H.admB.floor.choose_spec.1⟩
      _).isClosed.measurableSet.diff hDc.isClosed.measurableSet
  have hfB : volume (tailB θ φ K) ≠ ⊤ :=
    ((measure_mono diff_subset).trans_lt (isCompact_convexHull_insert hBc (convex_Bcut_of hKconv)
      ⟨_, H.admA.floor.choose_spec.1⟩ _).measure_lt_top).ne
  have hfD : volume (tailD θ χ K) ≠ ⊤ :=
    ((measure_mono diff_subset).trans_lt (isCompact_convexHull_insert hDc (convex_DcutI_of hKconv)
      ⟨_, H.admB.floor.choose_spec.1⟩ _).measure_lt_top).ne
  have hmA : ∀ t, MeasurableSet (boxS X Y ∩ halfA θ K t) := fun t =>
    (measurableSet_boxS X Y).inter (measurableSet_halfA θ K t)
  have hmB' : ∀ t, MeasurableSet (boxS X Y ∩ halfB θ K t) := fun t =>
    (measurableSet_boxS X Y).inter (measurableSet_halfB θ K t)
  have hfA : ∀ t, volume (boxS X Y ∩ halfA θ K t) ≠ ⊤ := fun t =>
    ((measure_mono inter_subset_left).trans_lt (volume_boxS_lt X Y)).ne
  have hfB' : ∀ t, volume (boxS X Y ∩ halfB θ K t) ≠ ⊤ := fun t =>
    ((measure_mono inter_subset_left).trans_lt (volume_boxS_lt X Y)).ne
  have hKN : volume (K ∩ nicheI θ K) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hKc.measure_lt_top).ne
  have hmKN : MeasurableSet (K ∩ nicheI θ K) :=
    hKc.isClosed.measurableSet.inter (isOpen_nicheI θ K).measurableSet
  have hfT : ∀ t ∈ Icc a b, volume (triW θ K t) ≠ ⊤ := fun t ht =>
    ((measure_mono (triW_sub H ht)).trans_lt
      ((measure_mono inter_subset_left).trans_lt hKc.measure_lt_top)).ne
  have hamem : a ∈ Icc a b := ⟨le_rfl, H.hab.le⟩
  have hbmem : b ∈ Icc a b := ⟨H.hab.le, le_rfl⟩
  have ftm : ∀ S : Set ℝ², volume S ≠ ⊤ → volume (toMeasurable volume S) ≠ ⊤ := fun S h => by
    rwa [measure_toMeasurable]
  have mtm : ∀ S : Set ℝ², MeasurableSet (toMeasurable volume S) := fun S =>
    measurableSet_toMeasurable _ _
  have flt : ∀ (S : Set ℝ²) (x : ℝ), volume S ≤ ENNReal.ofReal x → volume S ≠ ⊤ := fun S x h =>
    (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hflB := flt _ _ (volume_lowB H)
  have hflD := flt _ _ (volume_lowD H)
  have hfuA : volume (upA θ K a b Y) ≠ ⊤ := by rw [volume_upA H hY]; exact ENNReal.ofReal_ne_top
  have hfuB : volume (upB θ K a b Y) ≠ ⊤ := by rw [volume_upB H hY]; exact ENNReal.ofReal_ne_top
  have hfpB := flt _ _ (volume_penB H)
  have hfpD := flt _ _ (volume_penD H)
  -- the two integrals
  have L1 := ichain_base hmB hfB 2
  have L2 := ichain_step L1.1 L1.2 hmD hfD 2
  have L3 := ichain_step L2.1 L2.2 (hmA b) (hfA b) 1
  have L4 := ichain_step L3.1 L3.2 (measurableSet_triW θ K b) (hfT b hbmem) 1
  have L5 := ichain_step L4.1 L4.2 (hmB' a) (hfB' a) 1
  have L6 := ichain_step L5.1 L5.2 (measurableSet_triW θ K a) (hfT a hamem) 1
  have R1 := ichain_base (mtm (lowB θ K φ a)) (ftm _ hflB) 2
  have R2 := ichain_step R1.1 R1.2 (mtm (lowD θ K b χ)) (ftm _ hflD) 2
  have R3 := ichain_step R2.1 R2.2 (hmA a) (hfA a) 1
  have R4 := ichain_step R3.1 R3.2 (mtm (upA θ K a b Y)) (ftm _ hfuA) 1
  have R5 := ichain_step R4.1 R4.2 (hmB' b) (hfB' b) 1
  have R6 := ichain_step R5.1 R5.2 (mtm (upB θ K a b Y)) (ftm _ hfuB) 1
  have R7 := ichain_step R6.1 R6.2 hmKN hKN 2
  have R8 := ichain_step R7.1 R7.2 (mtm (penB θ K φ)) (ftm _ hfpB) 2
  have R9 := ichain_step R8.1 R8.2 (mtm (penD θ K χ)) (ftm _ hfpD) 2
  have hint := integral_mono_ae L6.1 R9.1 (by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_excS H)] with z hz
    have hn := (Nat.cast_le (α := ℝ)).2 (point_ineq H hY hX hz)
    push_cast at hn
    simp only [nI_real] at hn
    have t1 := ind_le_tm (lowB θ K φ a) z
    have t2 := ind_le_tm (lowD θ K b χ) z
    have t3 := ind_le_tm (upA θ K a b Y) z
    have t4 := ind_le_tm (upB θ K a b Y) z
    have t5 := ind_le_tm (penB θ K φ) z
    have t6 := ind_le_tm (penD θ K χ) z
    linarith)
  rw [L6.2, R9.2] at hint
  simp only [measureReal_toMeasurable'] at hint
  linarith

end AngledSofa.Obtuse.PatternI
