import SofaProof.Obtuse.PatternI.S1948Point

/-!
# Theorem 19.4.8: the combined count

`point_ineq` combines the counting steps of `S1948Point.lean` into one inequality of counting
functions, valid outside the exceptional null set `excS`:

`2·1_{R_B} + 2·1_{R_D} + 1_{A_b} + 1_{T_b} + 1_{B_a} + 1_{T_a}
  ≤ 2·1_{lowB} + 2·1_{lowD} + 1_{A_a} + 1_{upA} + 1_{B_b} + 1_{upB} + 2·1_{K ∩ N(K)}
    + 2·1_{penB} + 2·1_{penD}`,

where `A_t = box ∩ {A_z(t) > 0}`, `B_t = box ∩ {B_z(t) > 0}` and `T_t = W(t) ∩ {p₂ > 0}`. After
integration, the half-plane terms and the fans give the signed areas of the closing curves of
Lemma 19.4.5 (the fan formula), so this is the counting statement in the proof of
Theorem 19.4.8 ("the first three terms together are at most `1_{K ∩ N(K)} + 1_J`", with
`|J| = 0` under (O)).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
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

/-- **The count of Theorem 19.4.8**, pointwise outside the exceptional null set. -/
theorem point_ineq {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) (hY : 1 < Y)
    (hX : ∀ z ∈ K, -X < z 0 ∧ z 0 < X) {z : ℝ²} (hz : z ∉ excS θ K φ χ a b) :
    2 * nI (tailB θ φ K) z + 2 * nI (tailD θ χ K) z + nI (boxS X Y ∩ halfA θ K b) z +
        nI (triW θ K b) z + nI (boxS X Y ∩ halfB θ K a) z + nI (triW θ K a) z ≤
      2 * nI (lowB θ K φ a) z + 2 * nI (lowD θ K b χ) z + nI (boxS X Y ∩ halfA θ K a) z +
        nI (upA θ K a b Y) z + nI (boxS X Y ∩ halfB θ K b) z + nI (upB θ K a b Y) z +
        2 * nI (K ∩ nicheI θ K) z + 2 * nI (penB θ K φ) z + 2 * nI (penD θ K χ) z := by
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
      (nI (boxS X Y ∩ halfA θ K b) z = 0 ∧ nI (boxS X Y ∩ halfB θ K a) z = 0) := by
    by_cases hA : 0 < wallAz θ K z a
    · by_cases hB : 0 < wallBz θ K z b
      · rcases coreD H hA hB with (h | h) | ⟨h, h'⟩
        · exact Or.inr (Or.inr (Or.inl (nI_of_not_mem fun h'' => h h''.1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (nI_of_not_mem fun h'' => h h''.1))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨nI_of_not_mem fun h'' => h h''.2, nI_of_not_mem fun h'' => h' h''.2⟩)))
      · exact Or.inr (Or.inl (nI_of_not_mem fun h => hB h.2))
    · exact Or.inl (nI_of_not_mem fun h => hA h.2)
  have hc := count_comb _ _ _ _ _ _ _ _ _ _ _ (nI_le_one _ z) (nI_le_one _ z) (nI_le_one _ z)
    (nI_le_one _ z) (nI_le_one _ z) (nI_le_one _ z) (nI_le_one _ z) (nI_le_one _ z)
    (nI_le_one _ z) (nI_le_one _ z) (nI_le_one _ z) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15
  omega

end AngledSofa.Obtuse.PatternI
