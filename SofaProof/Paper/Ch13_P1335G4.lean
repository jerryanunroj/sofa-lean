import SofaProof.Paper.Ch13_P1335G3

/-!
# Proposition 13.3.5 as printed: `S` is a closed Jordan domain

Under the printed hypotheses (`HypP`), with `N = insideOf (Σ ∪ b)` and `U` the unbounded
component of `ℝ² \ (Σ ∪ b)`, the set `S = K \ (N ∪ b°)` (`sofaJ`) satisfies:

* `int S = int K ∩ U` (`HypP.interior_sofaJ`), and it is connected
  (`HypP.isConnected_interior_sofaJ`): `U` is connected, and the boundary arc `∂K \ b` of the
  convex cap lies in `U` and is connected (it is the top edge, the two outer arcs `c_β`, `c_α`
  and the two outer pieces of the bottom edge `[c_β(θ), c_α(0)] ⊋ b`), so a splitting of
  `int K ∩ U` would split `U`;
* `∂S = (∂K \ b°) ∪ Σ`, `S` is the closure of its interior, and `ℝ² \ S = (ℝ² \ K) ∪ N ∪ b°`
  is connected and unbounded;
* hence `int S` is a connected component of `ℝ² \ J_S`, `J_S = (∂K \ b°) ∪ Σ`, and it is the
  union of the bounded ones (`HypP.insideOf_jordanS`).
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono Bornology Metric

set_option linter.unusedSectionVars false

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem convex_floor_Ico (c d : ℝ) : Convex ℝ {p : E2 | p 1 = 0 ∧ c ≤ p 0 ∧ p 0 < d} := by
  intro p hp q hq a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  refine ⟨by rw [hp.1, hq.1]; ring, by nlinarith [hp.2.1, hq.2.1], ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hq.2.2
  · have h1 : a * p 0 < a * d := mul_lt_mul_of_pos_left hp.2.2 ha
    have h2 : (1 - a) * q 0 ≤ (1 - a) * d := mul_le_mul_of_nonneg_left hq.2.2.le hb
    linarith

theorem convex_floor_Ioc (c d : ℝ) : Convex ℝ {p : E2 | p 1 = 0 ∧ c < p 0 ∧ p 0 ≤ d} := by
  intro p hp q hq a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  refine ⟨by rw [hp.1, hq.1]; ring, ?_, by nlinarith [hp.2.2, hq.2.2]⟩
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hq.2.1
  · have h1 : a * c < a * p 0 := mul_lt_mul_of_pos_left hp.2.1 ha
    have h2 : (1 - a) * c ≤ (1 - a) * q 0 := mul_le_mul_of_nonneg_left hq.2.1.le hb
    linarith

namespace HypP

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ} (H : HypP θ f f' φ ψ Sb)
include H

/-! ### Closedness -/

theorem sofaJ_eq_diff : sofaJ θ φ ψ f = cap θ f \ sbO θ φ ψ f := by
  ext p
  simp only [sofaJ, sbO, Set.mem_sdiff, mem_union]
  constructor
  · rintro ⟨hK, hn⟩
    refine ⟨hK, ?_⟩
    rintro ((h | h) | h)
    · exact hn (Or.inl h)
    · exact hn (Or.inr h)
    · exact absurd h.2.2 (not_lt.2 (H.cap_y hK).1)
  · rintro ⟨hK, hn⟩
    exact ⟨hK, fun h => hn (by rcases h with h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h))⟩

theorem isClosed_sofaJ : IsClosed (sofaJ θ φ ψ f) := by
  rw [H.sofaJ_eq_diff]
  exact H.D.isCompact_cap.isClosed.sdiff H.isOpen_sbO

theorem isCompact_sofaJ : IsCompact (sofaJ θ φ ψ f) :=
  H.D.isCompact_cap.of_isClosed_subset H.isClosed_sofaJ Set.sdiff_subset

/-! ### The cap -/

theorem interior_cap_nonempty : (interior (cap θ f)).Nonempty := by
  refine ⟨pt (Q1 θ f (θ / 2)) (1 / 2), H.rectO_interior ?_ ?_⟩ <;> simp only [pt_zero, pt_one]
  · exact ⟨by linarith [H.hℓ], by linarith [H.hℓ]⟩
  · norm_num

theorem closure_interior_cap : closure (interior (cap θ f)) = cap θ f := by
  rw [(convex_cap θ f).closure_interior_eq_closure_of_nonempty_interior H.interior_cap_nonempty,
    H.D.isCompact_cap.isClosed.closure_eq]

theorem frontier_cap_eq : frontier (cap θ f) = capCurve θ f :=
  (H.D.lemma_13_3_3 H.hρ H.hℓ0).2.2.1

theorem frontier_cap_subset : frontier (cap θ f) ⊆ cap θ f :=
  H.D.isCompact_cap.isClosed.frontier_subset

theorem lower_notMem_cap {p : E2} (hp : p 1 < 0) : p ∉ cap θ f := fun h =>
  absurd (H.cap_y h).1 (not_le.2 hp)

/-- The only points of `Σ ∪ b` on `∂K` are those of `b`. -/
theorem frontier_J {p : E2} (hp : p ∈ frontier (cap θ f)) (hJ : p ∈ sigma θ φ ψ f ∪ base θ f) :
    p ∈ base θ f := by
  rcases hJ with hs | hb
  · rcases H.sigma_cases hs with rfl | rfl | ⟨h1, h2⟩
    · rw [base_eq_image]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · rw [base_eq_image]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    · exact absurd (H.rectO_interior h1 h2) (fun hi => hp.2 hi)
  · exact hb

/-- **The boundary arc `∂K \ b` lies in the unbounded component.** -/
theorem frontier_outside {p : E2} (hp : p ∈ frontier (cap θ f) \ base θ f) :
    p ∈ Jordan.outside (sigma θ φ ψ f ∪ base θ f) := by
  have hJ : p ∉ sigma θ φ ψ f ∪ base θ f := fun h => hp.2 (H.frontier_J hp.1 h)
  rcases (Jordan.compl_eq_inside_union_outside _).subset hJ with h | h
  · exact absurd (H.inside_subset_interior h) hp.1.2
  · exact h

/-! ### The boundary arc `∂K \ b` is connected -/

theorem Cb1_θ : Cb1 θ f θ = Q1 θ f (θ / 2) - 2 * ell θ f f' := H.D.lemma_13_3_2.2.2.2.1.1
theorem Ca1_0 : Ca1 θ f 0 = Q1 θ f (θ / 2) + 2 * ell θ f f' := H.D.lemma_13_3_2.2.2.2.2.1.1
theorem Ca2_0 : Ca2 θ f 0 = 0 := H.D.lemma_13_3_2.2.2.2.2.1.2
theorem Cb1_0 : Cb1 θ f 0 = Q1 θ f (θ / 2) - ell θ f f' := H.D.lemma_13_3_2.2.1.1
theorem Ca1_θ : Ca1 θ f θ = Q1 θ f (θ / 2) + ell θ f f' := H.D.lemma_13_3_2.2.2.1.1
theorem Ca2_θ : Ca2 θ f θ = 1 := H.D.lemma_13_3_2.2.2.1.2

theorem Cb_notMem_base {t : ℝ} (ht : t ∈ Icc 0 θ) :
    capPt (Cb1 θ f t) (Cb2 θ f t) ∉ base θ f := by
  intro hb
  obtain ⟨h1, h2, -⟩ := (H.mem_base_iff _).1 hb
  simp only [capPt_zero, capPt_one] at h1 h2
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [H.Cb2_zero] at h1; exact one_ne_zero h1
  have e := H.Cb1_eq_of_Cb2_eq ⟨ht0, ht.2⟩ ⟨H.h0, le_rfl⟩ (h1.trans H.Cb2_self.symm)
  rw [e, H.Cb1_θ] at h2
  linarith [H.hℓ]

theorem Ca_notMem_base {t : ℝ} (ht : t ∈ Icc 0 θ) :
    capPt (Ca1 θ f t) (Ca2 θ f t) ∉ base θ f := by
  intro hb
  obtain ⟨h1, h2, h3⟩ := (H.mem_base_iff _).1 hb
  simp only [capPt_zero, capPt_one] at h1 h2 h3
  refine H.Cb_notMem_base (t := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    ((H.mem_base_iff _).2 ?_)
  simp only [capPt_zero, capPt_one]
  rw [H.D.Ca1_eq, H.Mid_eq] at h2 h3
  rw [H.D.Ca2_eq] at h1
  exact ⟨h1, by linarith, by linarith⟩

theorem frontier_sdiff_base_eq : frontier (cap θ f) \ base θ f =
    segment ℝ (capPt (Ca1 θ f θ) (Ca2 θ f θ)) (capPt (Cb1 θ f 0) (Cb2 θ f 0)) ∪
      (fun t => capPt (Cb1 θ f t) (Cb2 θ f t)) '' Icc 0 θ ∪
      (fun t => capPt (Ca1 θ f t) (Ca2 θ f t)) '' Icc 0 θ ∪
      {p : E2 | p 1 = 0 ∧ Q1 θ f (θ / 2) - 2 * ell θ f f' ≤ p 0 ∧
        p 0 < Q1 θ f (θ / 2) - ell θ f f'} ∪
      {p : E2 | p 1 = 0 ∧ Q1 θ f (θ / 2) + ell θ f f' < p 0 ∧
        p 0 ≤ Q1 θ f (θ / 2) + 2 * ell θ f f'} := by
  have hl := H.hℓ
  have htop := H.D.topEdge_eq H.hℓ0
  have hbot := H.D.botEdge_eq H.hℓ0
  rw [H.frontier_cap_eq, capCurve, htop, hbot]
  ext p
  simp only [Set.mem_sdiff, mem_union, mem_ofPred_eq, mem_Icc, H.Cb1_θ, H.Ca1_0, H.Cb1_0,
    H.Ca1_θ, H.mem_base_iff]
  constructor
  · rintro ⟨(((h | h) | h) | h), hnb⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · obtain ⟨h1, h2, h3⟩ := h
      rcases lt_or_ge (p 0) (Q1 θ f (θ / 2) - ell θ f f') with h4 | h4
      · exact Or.inl (Or.inr ⟨h1, h2, h4⟩)
      · refine Or.inr ⟨h1, ?_, h3⟩
        by_contra h5
        exact hnb ⟨h1, h4, not_lt.1 h5⟩
    · exact Or.inl (Or.inl (Or.inr h))
  · rintro ((((h | h) | h) | h) | h)
    · refine ⟨Or.inl (Or.inl (Or.inl h)), fun hb => ?_⟩
      rw [h.1] at hb; exact one_ne_zero hb.1
    · refine ⟨Or.inl (Or.inl (Or.inr h)), fun hb => ?_⟩
      obtain ⟨t, ht, rfl⟩ := h
      exact H.Cb_notMem_base ht ((H.mem_base_iff _).2 hb)
    · refine ⟨Or.inr h, fun hb => ?_⟩
      obtain ⟨t, ht, rfl⟩ := h
      exact H.Ca_notMem_base ht ((H.mem_base_iff _).2 hb)
    · obtain ⟨h1, h2, h3⟩ := h
      exact ⟨Or.inl (Or.inr ⟨h1, h2, by linarith⟩), fun hb => by linarith [hb.2.1]⟩
    · obtain ⟨h1, h2, h3⟩ := h
      exact ⟨Or.inl (Or.inr ⟨h1, by linarith, h3⟩), fun hb => by linarith [hb.2.2]⟩

theorem isPreconnected_frontier_sdiff_base :
    IsPreconnected (frontier (cap θ f) \ base θ f) := by
  have hl := H.hℓ
  have hf := H.hf
  rw [H.frontier_sdiff_base_eq]
  have cCb : Continuous fun t => capPt (Cb1 θ f t) (Cb2 θ f t) := by
    have := continuous_Cb1 (θ := θ) hf; have := continuous_Cb2 (θ := θ) hf
    unfold capPt; fun_prop
  have cCa : Continuous fun t => capPt (Ca1 θ f t) (Ca2 θ f t) := by
    have := continuous_Ca1 (θ := θ) hf; have := continuous_Ca2 (θ := θ) hf
    unfold capPt; fun_prop
  have m0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, H.h0.le⟩
  have mθ : θ ∈ Icc 0 θ := ⟨H.h0.le, le_rfl⟩
  set T := segment ℝ (capPt (Ca1 θ f θ) (Ca2 θ f θ)) (capPt (Cb1 θ f 0) (Cb2 θ f 0))
  set Bi := (fun t => capPt (Cb1 θ f t) (Cb2 θ f t)) '' Icc 0 θ
  set Ai := (fun t => capPt (Ca1 θ f t) (Ca2 θ f t)) '' Icc 0 θ
  have hT : IsPreconnected T := (convex_segment _ _).isPreconnected
  have hBi : IsPreconnected Bi := isPreconnected_Icc.image _ cCb.continuousOn
  have hAi : IsPreconnected Ai := isPreconnected_Icc.image _ cCa.continuousOn
  have h1 : IsPreconnected (T ∪ Bi) := IsPreconnected.union (capPt (Cb1 θ f 0) (Cb2 θ f 0))
    (right_mem_segment _ _ _) (mem_image_of_mem _ m0) hT hBi
  have h2 : IsPreconnected (T ∪ Bi ∪ Ai) := IsPreconnected.union (capPt (Ca1 θ f θ) (Ca2 θ f θ))
    (Or.inl (left_mem_segment _ _ _)) (mem_image_of_mem _ mθ) h1 hAi
  have hL : IsPreconnected {p : E2 | p 1 = 0 ∧ Q1 θ f (θ / 2) - 2 * ell θ f f' ≤ p 0 ∧
      p 0 < Q1 θ f (θ / 2) - ell θ f f'} := (convex_floor_Ico _ _).isPreconnected
  have hR : IsPreconnected {p : E2 | p 1 = 0 ∧ Q1 θ f (θ / 2) + ell θ f f' < p 0 ∧
      p 0 ≤ Q1 θ f (θ / 2) + 2 * ell θ f f'} := (convex_floor_Ioc _ _).isPreconnected
  have h3 := IsPreconnected.union (capPt (Cb1 θ f θ) (Cb2 θ f θ))
    (Or.inl (Or.inr (mem_image_of_mem _ mθ)))
    (by simp only [mem_ofPred_eq, capPt_zero, capPt_one, H.Cb2_self, H.Cb1_θ]
        exact ⟨trivial, le_rfl, by linarith⟩) h2 hL
  exact IsPreconnected.union (capPt (Ca1 θ f 0) (Ca2 θ f 0))
    (Or.inl (Or.inr (mem_image_of_mem _ m0)))
    (by simp only [mem_ofPred_eq, capPt_zero, capPt_one, H.Ca2_0, H.Ca1_0]
        exact ⟨trivial, by linarith, le_rfl⟩) h3 hR

theorem top_mem_frontier : pt (Q1 θ f (θ / 2)) 1 ∈ frontier (cap θ f) \ base θ f := by
  rw [H.frontier_sdiff_base_eq]
  refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
  rw [H.D.topEdge_eq H.hℓ0]
  simp only [mem_ofPred_eq, pt_zero, pt_one, mem_Icc, H.Cb1_0, H.Ca1_θ]
  exact ⟨trivial, by linarith [H.hℓ], by linarith [H.hℓ]⟩

/-! ### The interior of `S` -/

theorem notMem_inside_of_sofaJ {p : E2} (hp : p ∈ sofaJ θ φ ψ f) :
    p ∉ insideOf (sigma θ φ ψ f ∪ base θ f) := fun h => hp.2 (Or.inl h)

/-- **`int S = int K ∩ U`.** -/
theorem interior_sofaJ : interior (sofaJ θ φ ψ f) =
    interior (cap θ f) ∩ Jordan.outside (sigma θ φ ψ f ∪ base θ f) := by
  set J := sigma θ φ ψ f ∪ base θ f
  have hs := H.split
  apply Subset.antisymm
  · intro p hp
    refine ⟨interior_mono Set.sdiff_subset hp, ?_⟩
    have hpS := interior_subset hp
    have hpJ : p ∉ J := by
      intro hJ
      have hcl := hs.cl_in hJ
      obtain ⟨q, hqS, hqN⟩ := mem_closure_iff.1 hcl _ isOpen_interior hp
      exact H.notMem_inside_of_sofaJ (interior_subset hqS) hqN
    rcases (Jordan.compl_eq_inside_union_outside J).subset hpJ with h | h
    · exact absurd h (H.notMem_inside_of_sofaJ hpS)
    · exact h
  · refine interior_maximal (fun p hp => ⟨interior_subset hp.1, ?_⟩)
      (isOpen_interior.inter hs.open_out)
    rintro (h | h)
    · exact Set.disjoint_left.1 (Jordan.disjoint_inside_outside J) h hp.2
    · exact hp.2.1 (Or.inr (openSegment_subset_segment ℝ _ _ h))

/-- **The interior of `S` is connected.** -/
theorem isPreconnected_V :
    IsPreconnected (interior (cap θ f) ∩ Jordan.outside (sigma θ φ ψ f ∪ base θ f)) := by
  set J := sigma θ φ ψ f ∪ base θ f
  set U := Jordan.outside J
  set V := interior (cap θ f) ∩ U
  have hs := H.split
  have hcl : ∀ z ∈ cap θ f, ∀ r > 0, (ball z r ∩ interior (cap θ f)).Nonempty := by
    intro z hz r hr
    rw [← H.closure_interior_cap] at hz
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hz _ isOpen_ball (mem_ball_self hr)
    exact ⟨q, hq1, hq2⟩
  set uA : Set E2 → Set E2 := fun C => {z | ∃ r > 0, ball z r ⊆ U ∧ ball z r ∩ interior (cap θ f) ⊆ C}
  have hopen : ∀ C, IsOpen (uA C) := by
    intro C
    refine Metric.isOpen_iff.2 fun z ⟨r, hr, h1, h2⟩ => ⟨r / 2, by linarith, fun z' hz' => ?_⟩
    have hsub : ball z' (r / 2) ⊆ ball z r := fun q hq => by
      rw [mem_ball] at hq hz' ⊢
      linarith [dist_triangle q z' z]
    exact ⟨r / 2, by linarith, hsub.trans h1, fun q hq => h2 ⟨hsub hq.1, hq.2⟩⟩
  -- the core argument, for either side
  have key : ∀ A B : Set E2, IsOpen A → IsOpen B → V ⊆ A ∪ B → V ∩ (A ∩ B) = ∅ →
      frontier (cap θ f) \ base θ f ⊆ uA A → V ⊆ A := by
    intro A B hA hB hcov hdisj hfr
    by_contra hnot
    obtain ⟨w, hwV, hwA⟩ := not_subset.1 hnot
    have hwB : w ∈ B := (hcov hwV).resolve_left hwA
    set T := V ∩ B
    have hT : IsOpen T := (isOpen_interior.inter hs.open_out).inter hB
    have hTcl : closure T ∩ U ⊆ T := by
      rintro z ⟨hzT, hzU⟩
      have hzK : z ∈ cap θ f := by
        have : closure T ⊆ cap θ f := by
          rw [← H.closure_interior_cap]; exact closure_mono fun q hq => hq.1.1
        exact this hzT
      by_cases hzi : z ∈ interior (cap θ f)
      · have hzV : z ∈ V := ⟨hzi, hzU⟩
        rcases hcov hzV with hzA | hzB
        · exfalso
          obtain ⟨q, hqA, hqT⟩ := mem_closure_iff.1 hzT A hA hzA
          have : q ∈ V ∩ (A ∩ B) := ⟨hqT.1, hqA, hqT.2⟩
          rw [hdisj] at this; exact this
        · exact ⟨hzV, hzB⟩
      · exfalso
        have hzf : z ∈ frontier (cap θ f) \ base θ f :=
          ⟨⟨subset_closure hzK, hzi⟩, fun hb => (Jordan.outside_subset_compl J) hzU (Or.inr hb)⟩
        obtain ⟨r, hr, -, hrA⟩ := hfr hzf
        obtain ⟨q, hqb, hqT⟩ := mem_closure_iff.1 hzT _ isOpen_ball (mem_ball_self hr)
        have : q ∈ V ∩ (A ∩ B) := ⟨hqT.1, hrA ⟨hqb, hqT.1.1⟩, hqT.2⟩
        rw [hdisj] at this; exact this
    have hUT := hs.conn_out.isPreconnected.subset_of_closure_inter_subset hT
      ⟨w, hwV.2, hwV, hwB⟩ hTcl
    have hlow : pt (Q1 θ f (θ / 2)) (-1) ∈ U := H.lower_outside (by simp)
    exact H.lower_notMem_cap (by simp) (interior_subset (hUT hlow).1.1)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hcov hdisj
  -- the boundary arc goes to one side
  have hside : ∀ z ∈ frontier (cap θ f) \ base θ f, z ∈ uA A ∪ uA B := by
    intro z hz
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hs.open_out z (H.frontier_outside hz)
    have hWc : IsPreconnected (ball z r ∩ interior (cap θ f)) :=
      ((convex_ball z r).inter (convex_cap θ f).interior).isPreconnected
    have hWV : ball z r ∩ interior (cap θ f) ⊆ V := fun q hq => ⟨hq.2, hb hq.1⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hWc A B hA hB (hWV.trans hcov)
      (eq_empty_of_subset_empty (hdisj ▸ inter_subset_inter_left _ hWV)) with h | h
    · exact Or.inl ⟨r, hr, hb, h⟩
    · exact Or.inr ⟨r, hr, hb, h⟩
  have hdisj' : (frontier (cap θ f) \ base θ f) ∩ (uA A ∩ uA B) = ∅ := by
    refine eq_empty_of_forall_notMem fun z ⟨hz, ⟨r1, hr1, hU1, h1⟩, ⟨r2, hr2, _, h2⟩⟩ => ?_
    obtain ⟨q, hq, hqi⟩ := hcl z (H.frontier_cap_subset hz.1) (min r1 r2) (lt_min hr1 hr2)
    have hq1 : q ∈ ball z r1 := ball_subset_ball (min_le_left _ _) hq
    have hq2 : q ∈ ball z r2 := ball_subset_ball (min_le_right _ _) hq
    have : q ∈ V ∩ (A ∩ B) := ⟨⟨hqi, hU1 hq1⟩, h1 ⟨hq1, hqi⟩, h2 ⟨hq2, hqi⟩⟩
    rw [hdisj] at this; exact this
  rcases isPreconnected_iff_subset_of_disjoint.1 H.isPreconnected_frontier_sdiff_base
    (uA A) (uA B) (hopen A) (hopen B) hside hdisj' with h | h
  · exact Or.inl (key A B hA hB hcov hdisj h)
  · refine Or.inr (key B A hB hA (fun q hq => (hcov hq).symm) ?_ h)
    rw [inter_comm B A]; exact hdisj

theorem isConnected_interior_sofaJ : IsConnected (interior (sofaJ θ φ ψ f)) := by
  rw [H.interior_sofaJ]
  refine ⟨?_, H.isPreconnected_V⟩
  have hz := H.top_mem_frontier
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 H.split.open_out _ (H.frontier_outside hz)
  have hK := H.frontier_cap_subset hz.1
  rw [← H.closure_interior_cap] at hK
  obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hK _ isOpen_ball (mem_ball_self hr)
  exact ⟨q, hq2, hb hq1⟩

theorem isBounded_interior_sofaJ : IsBounded (interior (sofaJ θ φ ψ f)) :=
  H.isCompact_sofaJ.isBounded.subset interior_subset

/-! ### The boundary of `S` -/

theorem baseO_subset_sigma_base : baseO θ f ⊆ sigma θ φ ψ f ∪ base θ f :=
  fun _ h => Or.inr (openSegment_subset_segment ℝ _ _ h)

/-- `S = (K ∩ U) ∪ Σ`. -/
theorem sofaJ_eq_union : sofaJ θ φ ψ f =
    (cap θ f ∩ Jordan.outside (sigma θ φ ψ f ∪ base θ f)) ∪ sigma θ φ ψ f := by
  set J := sigma θ φ ψ f ∪ base θ f
  ext p
  constructor
  · rintro ⟨hK, hn⟩
    by_cases hJ : p ∈ J
    · rcases hJ with h | h
      · exact Or.inr h
      · rcases H.base_cases h with h' | h'
        · exact absurd (Or.inr h') hn
        · exact Or.inr h'
    · rcases (Jordan.compl_eq_inside_union_outside J).subset hJ with h | h
      · exact absurd (Or.inl h) hn
      · exact Or.inl ⟨hK, h⟩
  · rintro (⟨hK, hU⟩ | hs)
    · refine ⟨hK, ?_⟩
      rintro (h | h)
      · exact Set.disjoint_left.1 (Jordan.disjoint_inside_outside J) h hU
      · exact (Jordan.outside_subset_compl J) hU (H.baseO_subset_sigma_base h)
    · refine ⟨H.J_subset_cap (Or.inl hs), ?_⟩
      rintro (h | h)
      · exact (Jordan.inside_subset_compl J) h (Or.inl hs)
      · exact H.baseO_notMem_sigma h hs

/-- **`∂S = (∂K \ b°) ∪ Σ`.** -/
theorem frontier_sofaJ :
    frontier (sofaJ θ φ ψ f) = (frontier (cap θ f) \ baseO θ f) ∪ sigma θ φ ψ f := by
  set J := sigma θ φ ψ f ∪ base θ f
  rw [H.isClosed_sofaJ.frontier_eq, H.interior_sofaJ]
  ext p
  constructor
  · rintro ⟨hS, hnot⟩
    rw [H.sofaJ_eq_union] at hS
    rcases hS with ⟨hK, hU⟩ | hs
    · refine Or.inl ⟨⟨subset_closure hK, fun hi => hnot ⟨hi, hU⟩⟩, fun hb => ?_⟩
      exact (Jordan.outside_subset_compl J) hU (H.baseO_subset_sigma_base hb)
    · exact Or.inr hs
  · rintro (⟨hf, hb⟩ | hs)
    · have hK := H.frontier_cap_subset hf
      refine ⟨?_, fun h => hf.2 h.1⟩
      by_cases hbase : p ∈ base θ f
      · rcases H.base_cases hbase with h | h
        · exact absurd h hb
        · rw [H.sofaJ_eq_union]; exact Or.inr h
      · rw [H.sofaJ_eq_union]; exact Or.inl ⟨hK, H.frontier_outside ⟨hf, hbase⟩⟩
    · refine ⟨by rw [H.sofaJ_eq_union]; exact Or.inr hs, fun h => ?_⟩
      exact (Jordan.outside_subset_compl J) h.2 (Or.inl hs)

/-- **`S` is the closure of its interior.** -/
theorem closure_interior_sofaJ : closure (interior (sofaJ θ φ ψ f)) = sofaJ θ φ ψ f := by
  set J := sigma θ φ ψ f ∪ base θ f
  have hs := H.split
  apply Subset.antisymm (closure_minimal interior_subset H.isClosed_sofaJ)
  rw [H.interior_sofaJ]
  set V := interior (cap θ f) ∩ Jordan.outside J
  -- points of `∂K \ b`
  have hfr : frontier (cap θ f) \ base θ f ⊆ closure V := by
    intro z hz
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hs.open_out z (H.frontier_outside hz)
    rw [_root_.mem_closure_iff]
    intro o ho hzo
    obtain ⟨ε, hε, hεo⟩ := Metric.isOpen_iff.1 ho z hzo
    have hK := H.frontier_cap_subset hz.1
    rw [← H.closure_interior_cap] at hK
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hK _ isOpen_ball (mem_ball_self (lt_min hr hε))
    exact ⟨q, hεo (ball_subset_ball (min_le_right _ _) hq1),
      hq2, hb (ball_subset_ball (min_le_left _ _) hq1)⟩
  -- points of `Σ` off the ends
  have hsig : ∀ z ∈ sigma θ φ ψ f, z ≠ sbP θ f → z ≠ sbQ θ f → z ∈ closure V := by
    intro z hz h1 h2
    obtain ⟨hx, hy⟩ := H.n1.2 z hz h1 h2
    have hzi := H.rectO_interior hx hy
    have hzU := hs.cl_out (Or.inl hz)
    rw [_root_.mem_closure_iff] at hzU ⊢
    intro o ho hzo
    obtain ⟨q, hq1, hq2⟩ := hzU _ (ho.inter isOpen_interior) ⟨hzo, hzi⟩
    exact ⟨q, hq1.1, hq1.2, hq2⟩
  -- the ends, as limits of the bottom edge outside `b`
  have hl := H.hℓ
  have hend : ∀ c : ℝ, (c = Q1 θ f (θ / 2) - ell θ f f' ∨ c = Q1 θ f (θ / 2) + ell θ f f') →
      pt c 0 ∈ closure V := by
    intro c hc
    have hseq : ∀ s : ℝ, 0 < s → s < ell θ f f' →
        pt (c + (if c = Q1 θ f (θ / 2) - ell θ f f' then -s else s)) 0 ∈ closure V := by
      intro s hs0 hsl
      refine hfr ?_
      rw [H.frontier_sdiff_base_eq]
      rcases hc with rfl | rfl
      · rw [if_pos rfl]
        refine Or.inl (Or.inr ⟨by simp, (by simp; linarith), (by simp; linarith)⟩)
      · rw [if_neg (by intro h; linarith)]
        refine Or.inr ⟨by simp, (by simp; linarith), (by simp; linarith)⟩
    set g : ℝ → E2 := fun s => pt (c + (if c = Q1 θ f (θ / 2) - ell θ f f' then -s else s)) 0
    have hg : Continuous g := by
      simp only [g]
      split_ifs <;> exact continuous_pt (by fun_prop) continuous_const
    have hlim : Filter.Tendsto g (𝓝[>] 0) (𝓝 (pt c 0)) := by
      have := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [g] using this
    refine isClosed_closure.mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hl] with s hs
    exact hseq s hs.1 hs.2
  intro p hp
  rw [H.sofaJ_eq_union] at hp
  rcases hp with ⟨hK, hU⟩ | hsg
  · by_cases hi : p ∈ interior (cap θ f)
    · exact subset_closure ⟨hi, hU⟩
    · exact hfr ⟨⟨subset_closure hK, hi⟩, fun hb =>
        (Jordan.outside_subset_compl J) hU (Or.inr hb)⟩
  · by_cases h1 : p = sbP θ f
    · rw [h1, H.sbP_eq]; exact hend _ (Or.inl rfl)
    by_cases h2 : p = sbQ θ f
    · rw [h2, H.sbQ_eq]; exact hend _ (Or.inr rfl)
    exact hsig p hsg h1 h2

/-! ### The complement of `S` -/

theorem compl_sofaJ : (sofaJ θ φ ψ f)ᶜ =
    (cap θ f)ᶜ ∪ (insideOf (sigma θ φ ψ f ∪ base θ f) ∪ baseO θ f) := by
  ext p
  simp only [sofaJ, mem_compl_iff, Set.mem_sdiff, not_and, not_not, mem_union]
  tauto

theorem isConnected_compl_sofaJ : IsConnected (sofaJ θ φ ψ f)ᶜ := by
  set J := sigma θ φ ψ f ∪ base θ f
  have hs := H.split
  have hKc := Jordan.isConnected_compl_convex (convex_cap θ f) H.D.isCompact_cap
    ⟨_, H.J_subset_cap (Or.inl H.sbP_mem)⟩
  have hb0 := H.pt_x0_baseO
  -- `Kᶜ ∪ b°` is preconnected
  have h1 : IsPreconnected ((cap θ f)ᶜ ∪ baseO θ f) := by
    refine hKc.isPreconnected.subset_closure subset_union_left (union_subset subset_closure ?_)
    intro p hp
    rw [_root_.mem_closure_iff]
    intro o ho hpo
    obtain ⟨ε, hε, hεo⟩ := Metric.isOpen_iff.1 ho p hpo
    refine ⟨pt (p 0) (-(ε / 2)), hεo ?_, H.lower_notMem_cap (by simp; linarith)⟩
    rw [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [pt_zero, pt_one, H.baseO_y hp, Real.dist_eq, sub_self, abs_zero]
    rw [show (0 : ℝ) ^ 2 + |-(ε / 2) - 0| ^ 2 = (ε / 2) ^ 2 by rw [sq_abs]; ring,
      Real.sqrt_sq (by linarith)]
    linarith
  -- `N ∪ b°` is preconnected
  have h2 : IsPreconnected (insideOf J ∪ baseO θ f) :=
    hs.conn_in.isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure fun p hp => hs.cl_in (H.baseO_subset_sigma_base hp))
  rw [H.compl_sofaJ]
  have h3 := h1.union (pt (Q1 θ f (θ / 2)) 0) (Or.inr hb0) (Or.inr hb0) h2
  refine ⟨⟨_, Or.inr (Or.inr hb0)⟩, ?_⟩
  convert h3 using 1
  ext p; simp only [mem_union]; tauto

theorem not_isBounded_compl_sofaJ : ¬ IsBounded (sofaJ θ φ ψ f)ᶜ := fun hb =>
  Jordan.not_isBounded_compl H.isCompact_sofaJ.isBounded hb

/-! ### `S` is the closed Jordan domain bounded by `J_S = (∂K \ b°) ∪ Σ` -/

theorem compl_jordanS' :
    (Hyp.jordanS θ φ ψ f)ᶜ = interior (sofaJ θ φ ψ f) ∪ (sofaJ θ φ ψ f)ᶜ := by
  rw [Hyp.jordanS, ← H.frontier_sofaJ, H.isClosed_sofaJ.frontier_eq]
  ext p
  simp only [mem_compl_iff, Set.mem_sdiff, not_and, not_not, mem_union]
  constructor
  · intro h; by_cases hp : p ∈ sofaJ θ φ ψ f
    · exact Or.inl (h hp)
    · exact Or.inr hp
  · rintro (h | h) hs
    · exact h
    · exact absurd hs h

theorem insideOf_jordanS' : insideOf (Hyp.jordanS θ φ ψ f) = interior (sofaJ θ φ ψ f) :=
  insideOf_eq_of_split H.compl_jordanS' isOpen_interior H.isClosed_sofaJ.isOpen_compl
    (Set.disjoint_left.2 fun _p hp hq => hq (interior_subset hp))
    H.isConnected_interior_sofaJ.isPreconnected H.isConnected_compl_sofaJ.isPreconnected
    H.isBounded_interior_sofaJ H.not_isBounded_compl_sofaJ

theorem comp_jordanS' {p : E2} (hp : p ∈ interior (sofaJ θ φ ψ f)) :
    connectedComponentIn (Hyp.jordanS θ φ ψ f)ᶜ p = interior (sofaJ θ φ ψ f) :=
  comp_eq_of_split H.compl_jordanS' isOpen_interior H.isClosed_sofaJ.isOpen_compl
    (Set.disjoint_left.2 fun _p hp hq => hq (interior_subset hp))
    H.isConnected_interior_sofaJ.isPreconnected hp

theorem isConnected_sofaJ : IsConnected (sofaJ θ φ ψ f) := by
  rw [← H.closure_interior_sofaJ]
  exact H.isConnected_interior_sofaJ.closure

end HypP

end AngledSofa.Ch13.P1335
