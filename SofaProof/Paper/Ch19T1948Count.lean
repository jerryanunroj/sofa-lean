import SofaProof.Obtuse.PatternI.S1948Integ
import SofaProof.Paper.Ch19T1948Fans

/-!
# Theorem 19.4.8 without condition (O): the combined and the integrated count

`T1948.point_ineq` is the count `point_ineq` of `S1948Count.lean` with the additional term
`2·1_J` on the right, where `J = Δ↑ ∩ R_{B'} ∩ R_{D'} ∩ N(K)` (in the wall form `setJwI`).
This is the counting statement of the proof of Theorem 19.4.8: "the first three terms together
are at most `1_{K ∩ N(K)} + 1_J`" (the count here is doubled). `T1948.count_integrated` is its
integral, as `count_integrated` of `S1948Integ.lean`. The lemmas `tailB_mem_box`,
`tailD_mem_box`, `triW_mem_box` and `volume_excS` are repeated with unchanged proofs for
`T1948.Hyp1948`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.T1948

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

theorem tailB_mem_box {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) (hY : 1 < Y)
    (hX : ∀ z ∈ K, -X < z 0 ∧ z 0 < X) {z : ℝ²} (hg : Gen θ K φ χ a b z)
    (hz : z ∈ tailB θ φ K) : z ∈ boxS X Y := by
  obtain ⟨hzK, hz1, -⟩ :=
    tailB_sub H.hθ1 H.hθπ H.reg.isCap H.hφ (by linarith [H.hφa, H.hab, H.b_lt]) H.admA hz
  exact ⟨(hX z hzK).1, (hX z hzK).2, lt_of_le_of_ne hz1 (Ne.symm hg.z1),
    lt_of_le_of_lt (H.reg.isCap.subset hzK).2 hY⟩

theorem tailD_mem_box {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) (hY : 1 < Y)
    (hX : ∀ z ∈ K, -X < z 0 ∧ z 0 < X) {z : ℝ²} (hg : Gen θ K φ χ a b z)
    (hz : z ∈ tailD θ χ K) : z ∈ boxS X Y := by
  obtain ⟨hzK, hz1, -⟩ :=
    tailD_sub H.hθ1 H.hθπ H.reg.isCap (by linarith [H.a_pos, H.hab, H.hbχ]) H.hχ H.admB hz
  exact ⟨(hX z hzK).1, (hX z hzK).2, lt_of_le_of_ne hz1 (Ne.symm hg.z1),
    lt_of_le_of_lt (H.reg.isCap.subset hzK).2 hY⟩

theorem triW_mem_box {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) (hY : 1 < Y)
    (hX : ∀ z ∈ K, -X < z 0 ∧ z 0 < X) {t : ℝ} (ht : t ∈ Icc a b) {z : ℝ²}
    (hz : z ∈ triW θ K t) : z ∈ boxS X Y := by
  have hzK := (triW_sub H ht hz).1
  exact ⟨(hX z hzK).1, (hX z hzK).2, hz.2, lt_of_le_of_lt (H.reg.isCap.subset hzK).2 hY⟩


/-- **The count of Theorem 19.4.8** without (O), pointwise outside the exceptional null set:
the count of `point_ineq` with the overlap term `2·1_J` (`J` in the wall form `setJwI`). -/
theorem point_ineq {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) (hY : 1 < Y)
    (hX : ∀ z ∈ K, -X < z 0 ∧ z 0 < X) {z : ℝ²} (hz : z ∉ excS θ K φ χ a b) :
    2 * nI (tailB θ φ K) z + 2 * nI (tailD θ χ K) z + nI (boxS X Y ∩ halfA θ K b) z +
        nI (triW θ K b) z + nI (boxS X Y ∩ halfB θ K a) z + nI (triW θ K a) z ≤
      2 * nI (lowB θ K φ a) z + 2 * nI (lowD θ K b χ) z + nI (boxS X Y ∩ halfA θ K a) z +
        nI (upA θ K a b Y) z + nI (boxS X Y ∩ halfB θ K b) z + nI (upB θ K a b Y) z +
        2 * nI (K ∩ nicheI θ K) z + 2 * nI (penB θ K φ) z + 2 * nI (penD θ K χ) z +
        2 * nI (setJwI θ K a b) z := by
  have hg := gen_of_not_mem hz
  have hamem : a ∈ Icc a b := ⟨le_rfl, H.hab.le⟩
  have hbmem : b ∈ Icc a b := ⟨H.hab.le, le_rfl⟩
  by_cases hzb : z ∈ boxS X Y
  swap
  · have e1 : nI (tailB θ φ K) z = 0 :=
      nI_of_not_mem fun h => hzb (tailB_mem_box H hY hX hg h)
    have e2 : nI (tailD θ χ K) z = 0 :=
      nI_of_not_mem fun h => hzb (tailD_mem_box H hY hX hg h)
    have e3 : nI (boxS X Y ∩ halfA θ K b) z = 0 := nI_of_not_mem fun h => hzb h.1
    have e4 : nI (triW θ K b) z = 0 :=
      nI_of_not_mem fun h => hzb (triW_mem_box H hY hX hbmem h)
    have e5 : nI (boxS X Y ∩ halfB θ K a) z = 0 := nI_of_not_mem fun h => hzb h.1
    have e6 : nI (triW θ K a) z = 0 :=
      nI_of_not_mem fun h => hzb (triW_mem_box H hY hX hamem h)
    rw [e1, e2, e3, e4, e5, e6]
    omega
  have hi : nI (tailB θ φ K) z ≤
      nI (lowB θ K φ a) z + nI (tailB' θ K a ∩ nicheI θ K) z + nI (penB θ K φ) z :=
    nI_le_add3 fun h => tailB_cases H h hg
  have hii : nI (tailD θ χ K) z ≤
      nI (lowD θ K b χ) z + nI (tailD' θ K b ∩ nicheI θ K) z + nI (penD θ K χ) z :=
    nI_le_add3 fun h => tailD_cases H h hg
  have hwA : ∀ t, z ∈ triW θ K t → wallAz θ K z t < 0 := fun t h =>
    ((mem_wedgeS_iff H.hθ1 H.hθπ K z t).1 h.1).1
  have hwB : ∀ t, z ∈ triW θ K t → wallBz θ K z t < 0 := fun t h =>
    ((mem_wedgeS_iff H.hθ1 H.hθπ K z t).1 h.1).2
  have h1 : nI (tailB' θ K a ∩ nicheI θ K) z ≤ nI (boxS X Y ∩ halfA θ K a) z :=
    nI_le_of_imp fun h => ⟨hzb, h.1.2.2.1⟩
  have h2 : nI (tailB' θ K a ∩ nicheI θ K) z ≤ nI (K ∩ nicheI θ K) z :=
    nI_le_of_imp fun h => ⟨h.1.1, h.2⟩
  have h3 : nI (tailD' θ K b ∩ nicheI θ K) z ≤ nI (boxS X Y ∩ halfB θ K b) z :=
    nI_le_of_imp fun h => ⟨hzb, h.1.2.2.1⟩
  have h4 : nI (tailD' θ K b ∩ nicheI θ K) z ≤ nI (K ∩ nicheI θ K) z :=
    nI_le_of_imp fun h => ⟨h.1.1, h.2⟩
  have h5 : nI (triW θ K a) z ≤ nI (K ∩ nicheI θ K) z := nI_le_of_imp fun h => triW_sub H hamem h
  have h6 : nI (triW θ K b) z ≤ nI (K ∩ nicheI θ K) z := nI_le_of_imp fun h => triW_sub H hbmem h
  have h7 : nI (triW θ K a) z + nI (boxS X Y ∩ halfA θ K a) z ≤ 1 :=
    nI_add_le_one fun h h' => absurd h'.2 (not_lt.2 (hwA a h).le)
  have h8 : nI (triW θ K a) z + nI (boxS X Y ∩ halfB θ K a) z ≤ 1 :=
    nI_add_le_one fun h h' => absurd h'.2 (not_lt.2 (hwB a h).le)
  have h9 : nI (triW θ K b) z + nI (boxS X Y ∩ halfA θ K b) z ≤ 1 :=
    nI_add_le_one fun h h' => absurd h'.2 (not_lt.2 (hwA b h).le)
  have h10 : nI (triW θ K b) z + nI (boxS X Y ∩ halfB θ K b) z ≤ 1 :=
    nI_add_le_one fun h h' => absurd h'.2 (not_lt.2 (hwB b h).le)
  have h11 : nI (boxS X Y ∩ halfA θ K a) z = 1 ∨ nI (boxS X Y ∩ halfA θ K b) z = 0 ∨
      1 ≤ nI (upA θ K a b Y) z + nI (K ∩ nicheI θ K) z := by
    by_cases hA : 0 < wallAz θ K z a
    · exact Or.inl (nI_of_mem ⟨hzb, hA⟩)
    by_cases hB : 0 < wallAz θ K z b
    · exact Or.inr (Or.inr (one_le_nI_add (coreA H hzb hg hA hB)))
    · exact Or.inr (Or.inl (nI_of_not_mem fun h => hB h.2))
  have h12 : nI (boxS X Y ∩ halfB θ K b) z = 1 ∨ nI (boxS X Y ∩ halfB θ K a) z = 0 ∨
      1 ≤ nI (upB θ K a b Y) z + nI (K ∩ nicheI θ K) z := by
    by_cases hB : 0 < wallBz θ K z b
    · exact Or.inl (nI_of_mem ⟨hzb, hB⟩)
    by_cases hA : 0 < wallBz θ K z a
    · exact Or.inr (Or.inr (one_le_nI_add (coreB H hzb hg hB hA)))
    · exact Or.inr (Or.inl (nI_of_not_mem fun h => hA h.2))
  have h13 : nI (boxS X Y ∩ halfA θ K a) z = 1 ∨ nI (boxS X Y ∩ halfB θ K b) z = 0 ∨
      nI (boxS X Y ∩ halfA θ K b) z = 0 ∨ 1 ≤ nI (upA θ K a b Y) z + nI (upB θ K a b Y) z := by
    by_cases hA : 0 < wallAz θ K z a
    · exact Or.inl (nI_of_mem ⟨hzb, hA⟩)
    by_cases hB : 0 < wallBz θ K z b
    · by_cases hAb : 0 < wallAz θ K z b
      · exact Or.inr (Or.inr (Or.inr (one_le_nI_add (mixA H hzb hg hA hB hAb))))
      · exact Or.inr (Or.inr (Or.inl (nI_of_not_mem fun h => hAb h.2)))
    · exact Or.inr (Or.inl (nI_of_not_mem fun h => hB h.2))
  have h14 : nI (boxS X Y ∩ halfA θ K a) z = 0 ∨ nI (boxS X Y ∩ halfB θ K b) z = 1 ∨
      nI (boxS X Y ∩ halfB θ K a) z = 0 ∨ 1 ≤ nI (upA θ K a b Y) z + nI (upB θ K a b Y) z := by
    by_cases hA : 0 < wallAz θ K z a
    · by_cases hB : 0 < wallBz θ K z b
      · exact Or.inr (Or.inl (nI_of_mem ⟨hzb, hB⟩))
      by_cases hBa : 0 < wallBz θ K z a
      · exact Or.inr (Or.inr (Or.inr (one_le_nI_add (mixB H hzb hg hA hB hBa))))
      · exact Or.inr (Or.inr (Or.inl (nI_of_not_mem fun h => hBa h.2)))
    · exact Or.inl (nI_of_not_mem fun h => hA h.2)
  have h15 : nI (boxS X Y ∩ halfA θ K a) z = 0 ∨ nI (boxS X Y ∩ halfB θ K b) z = 0 ∨
      nI (tailB' θ K a ∩ nicheI θ K) z = 0 ∨ nI (tailD' θ K b ∩ nicheI θ K) z = 0 ∨
      (nI (boxS X Y ∩ halfA θ K b) z = 0 ∧ nI (boxS X Y ∩ halfB θ K a) z = 0) ∨
      nI (setJwI θ K a b) z = 1 := by
    by_cases hA : 0 < wallAz θ K z a
    · by_cases hB : 0 < wallBz θ K z b
      · rcases coreD H hA hB with hup | ⟨h, h'⟩
        · by_cases hr : z ∈ tailB' θ K a ∩ nicheI θ K
          · by_cases hd : z ∈ tailD' θ K b ∩ nicheI θ K
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (nI_of_mem ⟨⟨hup, hr⟩, hd⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (nI_of_not_mem hd))))
          · exact Or.inr (Or.inr (Or.inl (nI_of_not_mem hr)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨nI_of_not_mem fun h'' => h h''.2, nI_of_not_mem fun h'' => h' h''.2⟩))))
      · exact Or.inr (Or.inl (nI_of_not_mem fun h => hB h.2))
    · exact Or.inl (nI_of_not_mem fun h => hA h.2)
  have hc := count_comb _ _ _ _ _ _ _ _ _ _ _ (nI (setJwI θ K a b) z) (nI_le_one _ z) (nI_le_one _ z) (nI_le_one _ z)
    (nI_le_one _ z) (nI_le_one _ z) (nI_le_one _ z) (nI_le_one _ z) (nI_le_one _ z)
    (nI_le_one _ z) (nI_le_one _ z) (nI_le_one _ z) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15
  omega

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

/-- **The integrated count** of Theorem 19.4.8 without (O), with the overlap term `2 |J|`. -/
theorem count_integrated {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) (hY : 1 < Y)
    (hX : ∀ z ∈ K, -X < z 0 ∧ z 0 < X) :
    2 * volume.real (tailB θ φ K) + 2 * volume.real (tailD θ χ K) +
        volume.real (boxS X Y ∩ halfA θ K b) + volume.real (triW θ K b) +
        volume.real (boxS X Y ∩ halfB θ K a) + volume.real (triW θ K a) ≤
      2 * volume.real (lowB θ K φ a) + 2 * volume.real (lowD θ K b χ) +
        volume.real (boxS X Y ∩ halfA θ K a) + volume.real (upA θ K a b Y) +
        volume.real (boxS X Y ∩ halfB θ K b) + volume.real (upB θ K a b Y) +
        2 * volume.real (K ∩ nicheI θ K) + 2 * volume.real (penB θ K φ) +
        2 * volume.real (penD θ K χ) + 2 * volume.real (setJwI θ K a b) := by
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
  have hfJ : volume (setJwI θ K a b) ≠ ⊤ :=
    ((measure_mono fun z (hz : z ∈ setJwI θ K a b) => hz.1.2.1.1).trans_lt
      hKc.measure_lt_top).ne
  have R10 := ichain_step R9.1 R9.2 (mtm (setJwI θ K a b)) (ftm _ hfJ) 2
  have hint := integral_mono_ae L6.1 R10.1 (by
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
    have t7 := ind_le_tm (setJwI θ K a b) z
    linarith)
  rw [L6.2, R10.2] at hint
  simp only [measureReal_toMeasurable'] at hint
  linarith

end AngledSofa.Obtuse.PatternI.T1948
