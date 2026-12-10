import SofaProof.Paper.Ch13_P1335J

/-!
# The region between two graphs over the height, as the interior of a Jordan curve

Let `L` be continuous on `[0, H]` (`H > 0`) with `2 L(y) < M` for `0 < y < H`.  The closed region
`C = {0 ≤ y ≤ H, L(y) ≤ x ≤ M - L(y)}` minus the open region
`O = {0 < y < H, L(y) < x < M - L(y)}` is the closed curve made of the graph `x = L(y)`, its
mirror image `x = M - L(y)` and the floor segment.  `insideOf_graph`: for `J = C \ O`, the
complement `ℝ² \ J` has exactly two connected components, the bounded one `O` and the unbounded
one `ℝ² \ C`; so `insideOf J = O` (the union of the bounded components of `ℝ² \ J`).

This is the argument of `P1335.Hyp.insideOf_sigma_base` (`Ch13_P1335J.lean`), with the data of
Proposition 13.3.5 replaced by the abstract graph.
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology FiveSofa Bornology

set_option linter.unusedSectionVars false

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The open region between the graphs `x = L(y)` and `x = M - L(y)`, `0 < y < H`. -/
def graphO (L : ℝ → ℝ) (H M : ℝ) : Set E2 :=
  {p | 0 < p 1 ∧ p 1 < H ∧ L (p 1) < p 0 ∧ p 0 < M - L (p 1)}

/-- The closed region between the graphs `x = L(y)` and `x = M - L(y)`, `0 ≤ y ≤ H`. -/
def graphC (L : ℝ → ℝ) (H M : ℝ) : Set E2 :=
  {p | 0 ≤ p 1 ∧ p 1 ≤ H ∧ L (p 1) ≤ p 0 ∧ p 0 ≤ M - L (p 1)}

section Graph

variable {L : ℝ → ℝ} {H M : ℝ}

theorem graphO_subset_graphC : graphO L H M ⊆ graphC L H M :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

theorem continuous_clampL (hL : ContinuousOn L (Icc 0 H)) (hH : 0 < H) :
    Continuous fun y => L (max 0 (min y H)) := by
  have hp : Continuous fun y : ℝ => max 0 (min y H) := by fun_prop
  exact hL.comp_continuous hp fun y => ⟨le_max_left _ _, max_le hH.le (min_le_right _ _)⟩

theorem clampL_eq {y : ℝ} (hy : y ∈ Icc 0 H) : L (max 0 (min y H)) = L y := by
  rw [min_eq_left hy.2, max_eq_right hy.1]

theorem isOpen_graphO (hL : ContinuousOn L (Icc 0 H)) (hH : 0 < H) :
    IsOpen (graphO L H M) := by
  have e : graphO L H M = {p : E2 | 0 < p 1 ∧ p 1 < H ∧ L (max 0 (min (p 1) H)) < p 0 ∧
      p 0 < M - L (max 0 (min (p 1) H))} := by
    ext p
    simp only [graphO, mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      rw [clampL_eq (L := L) ⟨h0.le, h1.le⟩]; exact ⟨h0, h1, h2, h3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      rw [clampL_eq (L := L) ⟨h0.le, h1.le⟩] at h2 h3; exact ⟨h0, h1, h2, h3⟩
  rw [e]
  have hc := continuous_clampL hL hH
  have c0 : Continuous fun p : E2 => p 0 := by fun_prop
  have c1 : Continuous fun p : E2 => p 1 := by fun_prop
  exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter
    ((isOpen_lt (hc.comp c1) c0).inter (isOpen_lt c0 (continuous_const.sub (hc.comp c1)))))

theorem isClosed_graphC (hL : ContinuousOn L (Icc 0 H)) (hH : 0 < H) :
    IsClosed (graphC L H M) := by
  have e : graphC L H M = {p : E2 | 0 ≤ p 1 ∧ p 1 ≤ H ∧ L (max 0 (min (p 1) H)) ≤ p 0 ∧
      p 0 ≤ M - L (max 0 (min (p 1) H))} := by
    ext p
    simp only [graphC, mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      rw [clampL_eq (L := L) ⟨h0, h1⟩]; exact ⟨h0, h1, h2, h3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      rw [clampL_eq (L := L) ⟨h0, h1⟩] at h2 h3; exact ⟨h0, h1, h2, h3⟩
  rw [e]
  have hc := continuous_clampL hL hH
  have c0 : Continuous fun p : E2 => p 0 := by fun_prop
  have c1 : Continuous fun p : E2 => p 1 := by fun_prop
  exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
    ((isClosed_le (hc.comp c1) c0).inter (isClosed_le c0 (continuous_const.sub (hc.comp c1)))))

/-- A lower bound of `L` on `[0, H]`. -/
theorem exists_lower (hL : ContinuousOn L (Icc 0 H)) (hH : 0 < H) :
    ∃ m, ∀ y ∈ Icc 0 H, m ≤ L y := by
  obtain ⟨y₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hH.le) hL
  exact ⟨L y₀, fun y hy => hmin hy⟩

theorem isBounded_graphC (hL : ContinuousOn L (Icc 0 H)) (hH : 0 < H) :
    IsBounded (graphC L H M) := by
  obtain ⟨m, hm⟩ := exists_lower hL hH
  refine (((isCompact_Icc (a := m) (b := M - m)).prod (isCompact_Icc (a := (0 : ℝ)) (b := H))).image
    continuous_pt2).isBounded.subset ?_
  intro p hp
  have := hm (p 1) ⟨hp.1, hp.2.1⟩
  refine ⟨(p 0, p 1), ⟨⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩,
    ⟨hp.1, hp.2.1⟩⟩, ?_⟩
  exact Obtuse.PatternI.pt_eta' p

theorem isPreconnected_graphO (hH : 0 < H) (hlt : ∀ y ∈ Ioo 0 H, 2 * L y < M) :
    IsPreconnected (graphO L H M) := by
  set x₀ := M / 2 with hx₀
  have hmid : ∀ y, 0 < y → y < H → pt x₀ y ∈ graphO L H M := fun y h0 h1 => by
    have := hlt y ⟨h0, h1⟩
    refine ⟨by simpa using h0, by simpa using h1, ?_, ?_⟩ <;> simp only [pt_zero, pt_one] <;>
      linarith
  refine isPreconnected_of_forall (pt x₀ (H / 2)) fun p hp => ?_
  rw [← Obtuse.PatternI.pt_eta' p] at hp ⊢
  obtain ⟨h0, h1, hl, hr⟩ := hp
  simp only [pt_zero, pt_one] at h0 h1 hl hr
  refine ⟨segment ℝ (pt x₀ (H / 2)) (pt x₀ (p 1)) ∪ segment ℝ (pt x₀ (p 1)) (pt (p 0) (p 1)),
    ?_, Or.inl (left_mem_segment _ _ _), Or.inr (right_mem_segment _ _ _),
    (seg_pre _ _).union _ (right_mem_segment _ _ _) (left_mem_segment _ _ _) (seg_pre _ _)⟩
  rintro z (hz | hz)
  · obtain ⟨e0, e1, e2⟩ := seg_v hz
    rw [← Obtuse.PatternI.pt_eta' z, e0]
    exact hmid _ (lt_of_lt_of_le (lt_min (half_pos hH) h0) e1)
      (lt_of_le_of_lt e2 (max_lt (by linarith) h1))
  · obtain ⟨e0, e1, e2⟩ := seg_h hz
    have := hlt (p 1) ⟨h0, h1⟩
    rw [← Obtuse.PatternI.pt_eta' z, e0]
    refine ⟨by simpa using h0, by simpa using h1, ?_, ?_⟩ <;> simp only [pt_zero, pt_one]
    · exact lt_of_lt_of_le (lt_min (by linarith) hl) e1
    · exact lt_of_le_of_lt e2 (max_lt (by linarith) hr)

theorem isPreconnected_compl_graphC (hL : ContinuousOn L (Icc 0 H)) (hH : 0 < H) :
    IsPreconnected (graphC L H M)ᶜ := by
  obtain ⟨m, hm⟩ := exists_lower hL hH
  set F := (graphC L H M)ᶜ
  set c₀ : E2 := pt 0 (-1)
  set C := connectedComponentIn F c₀
  have hPm : {p : E2 | p 1 < 0} ⊆ F := fun p hp hc => absurd hc.1 (not_le.2 hp)
  have hPp : {p : E2 | H < p 1} ⊆ F := fun p hp hc => absurd hc.2.1 (not_le.2 hp)
  have hPl : {p : E2 | p 0 < m} ⊆ F := fun p hp hc => by
    have := hm _ ⟨hc.1, hc.2.1⟩
    exact absurd hc.2.2.1 (by simp only [mem_ofPred_eq] at hp; linarith)
  have hPr : {p : E2 | M - m < p 0} ⊆ F := fun p hp hc => by
    have := hm _ ⟨hc.1, hc.2.1⟩
    exact absurd hc.2.2.2 (by simp only [mem_ofPred_eq] at hp; linarith)
  have hm' : {p : E2 | p 1 < 0} ⊆ C :=
    (convex_coord_lt 1 0).isPreconnected.subset_connectedComponentIn (by simp [c₀]) hPm
  have hl : {p : E2 | p 0 < m} ⊆ C :=
    subset_comp (convex_coord_lt 0 _).isPreconnected hPl (z := pt (m - 1) (-1))
      (by simp) (hm' (by simp))
  have hr : {p : E2 | M - m < p 0} ⊆ C :=
    subset_comp (convex_coord_gt 0 _).isPreconnected hPr (z := pt (M - m + 1) (-1))
      (by simp only [mem_ofPred_eq, pt_zero]; linarith) (hm' (by simp))
  have hp : {p : E2 | H < p 1} ⊆ C :=
    subset_comp (convex_coord_gt 1 _).isPreconnected hPp (z := pt (m - 1) (H + 1))
      (by simp) (hl (by simp))
  refine isPreconnected_of_subset_comp (c := c₀) fun p hpF => ?_
  rcases lt_or_ge (p 1) 0 with h0 | h0
  · exact hm' h0
  rcases lt_or_ge H (p 1) with h1 | h1
  · exact hp h1
  have hσ := hm (p 1) ⟨h0, h1⟩
  have hn : p 0 < L (p 1) ∨ M - L (p 1) < p 0 := by
    by_contra hc
    push Not at hc
    exact hpF ⟨h0, h1, hc.1, hc.2⟩
  rw [← Obtuse.PatternI.pt_eta' p] at hpF ⊢
  rcases hn with hn | hn
  · refine subset_comp (seg_pre (pt (p 0) (p 1)) (pt (m - 1) (p 1))) (fun z hz => ?_)
      (right_mem_segment _ _ _) (hl (by simp)) (left_mem_segment _ _ _)
    obtain ⟨e0, e1, e2⟩ := seg_h hz
    intro hz'
    have := hz'.2.2.1
    rw [e0] at this
    have : max (p 0) (m - 1) < L (p 1) := max_lt hn (by linarith)
    linarith
  · refine subset_comp (seg_pre (pt (p 0) (p 1)) (pt (M - m + 1) (p 1))) (fun z hz => ?_)
      (right_mem_segment _ _ _) (hr (by simp only [mem_ofPred_eq, pt_zero]; linarith))
      (left_mem_segment _ _ _)
    obtain ⟨e0, e1, e2⟩ := seg_h hz
    intro hz'
    have := hz'.2.2.2
    rw [e0] at this
    have : M - L (p 1) < min (p 0) (M - m + 1) := lt_min hn (by linarith)
    linarith

/-- **The region between two graphs is the interior of its boundary curve.**  If
`J = C \ O` (the two graphs `x = L(y)`, `x = M - L(y)` over `[0, H]` and the floor segment), then
`ℝ² \ J` is the disjoint union of the bounded open connected set `O` and the unbounded open
connected set `ℝ² \ C`; so `O` is a connected component of `ℝ² \ J`, the only bounded one, and
`insideOf J = O`. -/
theorem insideOf_graph (hL : ContinuousOn L (Icc 0 H)) (hH : 0 < H)
    (hlt : ∀ y ∈ Ioo 0 H, 2 * L y < M) {J : Set E2} (hJ : J = graphC L H M \ graphO L H M) :
    Jᶜ = graphO L H M ∪ (graphC L H M)ᶜ ∧
      insideOf J = graphO L H M ∧
      (∀ p ∈ graphO L H M, connectedComponentIn Jᶜ p = graphO L H M) ∧
      (∀ p ∈ (graphC L H M)ᶜ, connectedComponentIn Jᶜ p = (graphC L H M)ᶜ) ∧
      IsBounded (graphO L H M) ∧ ¬ IsBounded (graphC L H M)ᶜ := by
  have hsplit : Jᶜ = graphO L H M ∪ (graphC L H M)ᶜ := by
    rw [hJ]
    ext p
    simp only [mem_compl_iff, Set.mem_sdiff, mem_union, not_and, not_not]
    constructor
    · intro h; by_cases hc : p ∈ graphC L H M
      · exact Or.inl (h hc)
      · exact Or.inr hc
    · rintro (h | h) hc
      · exact h
      · exact absurd hc h
  have hd : Disjoint (graphO L H M) (graphC L H M)ᶜ :=
    Set.disjoint_left.2 fun _p hp hq => hq (graphO_subset_graphC hp)
  have hO := isOpen_graphO (M := M) hL hH
  have hC := (isClosed_graphC (M := M) hL hH).isOpen_compl
  have hOc := isPreconnected_graphO hH hlt
  have hCc := isPreconnected_compl_graphC (M := M) hL hH
  have hb : IsBounded (graphO L H M) := (isBounded_graphC hL hH).subset graphO_subset_graphC
  have hnb : ¬ IsBounded (graphC L H M)ᶜ :=
    fun h => not_isBounded_lower 0 (h.subset fun _p hp hc => absurd hc.1 (not_le.2 hp))
  refine ⟨hsplit, insideOf_eq_of_split hsplit hO hC hd hOc hCc hb hnb,
    fun p hp => comp_eq_of_split hsplit hO hC hd hOc hp,
    fun p hp => comp_eq_of_split (hsplit.trans (union_comm _ _)) hC hO hd.symm hCc hp, hb, hnb⟩

end Graph

end AngledSofa.Ch13.P1335
