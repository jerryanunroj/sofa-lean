import SofaProof.Acute.Interfaces

/-!
# Monotone sofas and their caps (Sections 5.2, 5.3)

## Main statements

* `isCompact_capOf`, `isCompact_monoHull`: `C(S)` and `I(S)` are compact.
* `supportFn_eq_of_subset_capOf`: **Lemma 5.2.3**, `h_X = h_S` on `J` for `S ⊆ X ⊆ C(S)`.
* `thm534`: **Theorem 5.3.4**, `C(S)` is an ω-cap.
* `thm536`: **Theorem 5.3.6**, `I(S) = C(S) \ N(C(S))`.
* `monoHull_monoHull`, `capOf_monoHull`: `I(I(S)) = I(S)` and `C(I(S)) = C(S)`.

These port sofa-formal's `MonoSofa.lean` and `Cap.lean` (Baek's Section 2.3, Theorems 2.4.1,
2.4.3) with the normals `α(t) = t + π/2 − θ`, `β(t) = t + π/2`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {S K : Set ℝ²}

/-! ## Membership and boundedness -/

theorem mem_capOf_iff {p : ℝ²} :
    p ∈ capOf θ ω S ↔ p ∈ Pθ θ ω ∧ ∀ t ∈ Icc 0 ω, p ∈ QplusSθ θ S t := by
  simp [capOf]

theorem mem_monoHull_iff {p : ℝ²} :
    p ∈ monoHull θ ω S ↔ p ∈ Pθ θ ω ∧ ∀ t ∈ Icc 0 ω, p ∈ suppHall θ S t := by
  simp [monoHull]

/-- Points of `C(S)` satisfy `p · u_φ ≤ h_S(φ)` for every `φ ∈ J`. -/
theorem inner_le_of_mem_capOf {p : ℝ²} (hp : p ∈ capOf θ ω S) {φ : ℝ} (hφ : φ ∈ capJ θ ω) :
    ⟪p, u φ⟫ ≤ supportFn S φ := by
  rw [capOf_eq] at hp
  exact mem_iInter₂.1 hp.2 φ hφ

theorem isBounded_capOf (hs : Setup θ ω) (S : Set ℝ²) :
    Bornology.IsBounded (capOf θ ω S) := by
  have hsθ := hs.sin_pos
  have hcθ := hs.cos_nonneg
  have hsω : 0 < sin ω := Real.sin_pos_of_pos_of_lt_pi hs.ω_pos (by linarith [hs.ω_le_pi_div_two, pi_pos])
  have hcω : 0 ≤ cos ω := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.ω_pos, pi_pos], hs.ω_le_pi_div_two⟩
  set A := supportFn S (al θ 0)
  set B := supportFn S (be ω)
  refine isBounded_iff_forall_norm_le.2 ⟨(|A| / sin θ + |B| / sin ω) + 1, fun p hp => ?_⟩
  have hH : 0 ≤ p 1 ∧ p 1 ≤ 1 := hp.1.1
  have h0 := inner_le_of_mem_capOf hp (al_mem_capJ (θ := θ) ⟨le_rfl, hs.ω_pos.le⟩)
  have h1 := inner_le_of_mem_capOf hp (be_mem_capJ (θ := θ) ⟨hs.ω_pos.le, le_rfl⟩)
  rw [inner_u_al, sub_zero] at h0
  rw [inner_u_be] at h1
  refine norm_le_add_of_abs_coord_le ?_ (abs_le.2 ⟨by linarith [hH.1], hH.2⟩)
  have hA := le_abs_self A
  have hB := le_abs_self B
  have hC := div_nonneg (abs_nonneg B) hsω.le
  have hD := div_nonneg (abs_nonneg A) hsθ.le
  rw [abs_le]
  constructor
  · have e1 : -|B| ≤ p 0 * sin ω := by nlinarith [mul_nonneg hH.1 hcω]
    have e2 : -|B| / sin ω ≤ p 0 := by rw [div_le_iff₀ hsω]; exact e1
    rw [neg_div] at e2
    linarith
  · have e1 : p 0 * sin θ ≤ |A| := by nlinarith [mul_nonneg hH.1 hcθ]
    have e2 : p 0 ≤ |A| / sin θ := by rw [le_div_iff₀ hsθ]; exact e1
    linarith

theorem isCompact_capOf (hs : Setup θ ω) (S : Set ℝ²) : IsCompact (capOf θ ω S) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_capOf θ ω S) (isBounded_capOf hs S)

theorem isClosed_monoHull (θ ω : ℝ) (S : Set ℝ²) : IsClosed (monoHull θ ω S) := by
  refine (isClosed_Pθ θ ω).inter (isClosed_biInter fun t _ => ?_)
  rw [suppHall]
  refine (isClosed_hpLe _ _ |>.inter (isClosed_hpLe _ _)).sdiff ?_
  exact (isOpen_hpLt _ _).inter (isOpen_hpLt _ _)

theorem isCompact_monoHull (hs : Setup θ ω) (S : Set ℝ²) : IsCompact (monoHull θ ω S) :=
  (isCompact_capOf hs S).of_isClosed_subset (isClosed_monoHull θ ω S)
    (monoHull_subset_capOf θ ω S)

/-! ## Lemma 5.2.3 -/

/-- **Lemma 5.2.3.** If `S ⊆ X ⊆ C(S)` with `X` compact, then `h_X = h_S` on `J`. -/
theorem supportFn_eq_of_subset_capOf {X : Set ℝ²} (hX : IsCompact X) (hne : S.Nonempty)
    (hSX : S ⊆ X) (hXC : X ⊆ capOf θ ω S) {φ : ℝ} (hφ : φ ∈ capJ θ ω) :
    supportFn X φ = supportFn S φ := by
  apply le_antisymm
  · rw [supportFn_le_iff hX (hne.mono hSX)]
    intro p hp
    exact inner_le_of_mem_capOf (hXC hp) hφ
  · exact supportFn_mono hX hne hSX φ

theorem QplusSθ_congr {T : Set ℝ²} {t : ℝ} (h1 : supportFn S (al θ t) = supportFn T (al θ t))
    (h2 : supportFn S (be t) = supportFn T (be t)) : QplusSθ θ S t = QplusSθ θ T t := by
  simp only [QplusSθ, h1, h2]

theorem wedgeS_congr {T : Set ℝ²} {t : ℝ} (h1 : supportFn S (al θ t) = supportFn T (al θ t))
    (h2 : supportFn S (be t) = supportFn T (be t)) : wedgeS θ S t = wedgeS θ T t := by
  simp only [wedgeS, h1, h2]

theorem suppHall_congr {T : Set ℝ²} {t : ℝ} (h1 : supportFn S (al θ t) = supportFn T (al θ t))
    (h2 : supportFn S (be t) = supportFn T (be t)) : suppHall θ S t = suppHall θ T t := by
  simp only [suppHall, QplusSθ_congr h1 h2, wedgeS_congr h1 h2]

theorem capOf_congr {T : Set ℝ²} (h : ∀ φ ∈ capJ θ ω, supportFn S φ = supportFn T φ) :
    capOf θ ω S = capOf θ ω T := by
  simp only [capOf]
  congr 1
  refine iInter₂_congr fun t ht => ?_
  exact QplusSθ_congr (h _ (al_mem_capJ ht)) (h _ (be_mem_capJ ht))

theorem monoHull_congr {T : Set ℝ²} (h : ∀ φ ∈ capJ θ ω, supportFn S φ = supportFn T φ) :
    monoHull θ ω S = monoHull θ ω T := by
  simp only [monoHull]
  congr 1
  refine iInter₂_congr fun t ht => ?_
  exact suppHall_congr (h _ (al_mem_capJ ht)) (h _ (be_mem_capJ ht))

theorem nicheθ_congr {T : Set ℝ²} (h : ∀ φ ∈ capJ θ ω, supportFn S φ = supportFn T φ) :
    nicheθ θ ω S = nicheθ θ ω T := by
  simp only [nicheθ]
  congr 1
  refine iUnion₂_congr fun t ht => ?_
  exact wedgeS_congr (h _ (al_mem_capJ (Ioo_subset_Icc_self ht)))
    (h _ (be_mem_capJ (Ioo_subset_Icc_self ht)))

namespace IsStdSofa

theorem subset_capOf (h : IsStdSofa θ ω S) : S ⊆ capOf θ ω S :=
  h.subset_monoHull.trans (monoHull_subset_capOf θ ω S)

theorem supportFn_capOf (hs : Setup θ ω) (h : IsStdSofa θ ω S) {φ : ℝ} (hφ : φ ∈ capJ θ ω) :
    supportFn (capOf θ ω S) φ = supportFn S φ :=
  supportFn_eq_of_subset_capOf (isCompact_capOf hs S) h.nonempty h.subset_capOf le_rfl hφ

theorem supportFn_monoHull (hs : Setup θ ω) (h : IsStdSofa θ ω S) {φ : ℝ}
    (hφ : φ ∈ capJ θ ω) : supportFn (monoHull θ ω S) φ = supportFn S φ :=
  supportFn_eq_of_subset_capOf (isCompact_monoHull hs S) h.nonempty h.subset_monoHull
    (monoHull_subset_capOf θ ω S) hφ

/-! ## Theorem 5.3.4 -/

/-- **Theorem 5.3.4.** `C(S)` is an ω-cap. -/
theorem isCapθ_capOf (hs : Setup θ ω) (h : IsStdSofa θ ω S) : IsCapθ θ ω (capOf θ ω S) := by
  have hJ := fun φ (hφ : φ ∈ capJ θ ω) => h.supportFn_capOf hs hφ
  refine (isCapθ_iff hs).2 ⟨convex_capOf θ ω S, isCompact_capOf hs S,
    h.nonempty.mono h.subset_capOf, inter_subset_left, ?_, ?_, ?_⟩
  · rw [hJ _ (pi_div_two_mem_capJ hs.ω_pos.le)]; exact h.supp_top
  · rw [hJ _ (al_mem_capJ ⟨hs.ω_pos.le, le_rfl⟩)]; exact h.supp_end
  · have e : ⋂ φ ∈ capJ θ ω, hpLe φ (supportFn (capOf θ ω S) φ) =
        ⋂ φ ∈ capJ θ ω, hpLe φ (supportFn S φ) := iInter₂_congr fun φ hφ => by rw [hJ φ hφ]
    rw [e, ← capOf_eq]

/-! ## Theorem 5.3.6 -/

/-- The wedge at `t = ω` misses `P`. -/
theorem not_mem_wedgeS_end (h : IsStdSofa θ ω S) {p : ℝ²} (hp : p ∈ Pθ θ ω) :
    p ∉ wedgeS θ S ω := by
  intro hw
  have := hw.1
  simp only [hpLt, mem_ofPred_eq, h.supp_end, sub_self] at this
  exact absurd hp.2.1 (not_le.2 this)

/-- The wedge at `t = 0` misses `P`. -/
theorem not_mem_wedgeS_zero (h : IsStdSofa θ ω S) {p : ℝ²} (hp : p ∈ Pθ θ ω) :
    p ∉ wedgeS θ S 0 := by
  intro hw
  have := hw.2
  simp only [hpLt, mem_ofPred_eq, be_zero, h.supp_top, sub_self, inner_u_pi_div_two] at this
  exact absurd hp.1.1 (not_le.2 this)

/-- **Theorem 5.3.6.** `I(S) = K \ N(K)` for `K = C(S)`. -/
theorem monoHull_eq (hs : Setup θ ω) (h : IsStdSofa θ ω S) :
    monoHull θ ω S = capOf θ ω S \ nicheθ θ ω (capOf θ ω S) := by
  have hJ := fun φ (hφ : φ ∈ capJ θ ω) => h.supportFn_capOf hs hφ
  have hW : ∀ t ∈ Icc 0 ω, wedgeS θ (capOf θ ω S) t = wedgeS θ S t := fun t ht =>
    wedgeS_congr (hJ _ (al_mem_capJ ht)) (hJ _ (be_mem_capJ ht))
  ext p
  simp only [mem_sdiff, mem_monoHull_iff, mem_capOf_iff, nicheθ, mem_inter_iff,
    mem_iUnion₂, suppHall]
  constructor
  · rintro ⟨hP, hL⟩
    refine ⟨⟨hP, fun t ht => (hL t ht).1⟩, ?_⟩
    rintro ⟨-, t, ht, hpt⟩
    rw [hW t (Ioo_subset_Icc_self ht)] at hpt
    exact (hL t (Ioo_subset_Icc_self ht)).2 hpt
  · rintro ⟨⟨hP, hQp⟩, hN⟩
    refine ⟨hP, fun t ht => ⟨hQp t ht, fun hpt => ?_⟩⟩
    rcases ht.1.lt_or_eq with ht0 | ht0
    · rcases ht.2.lt_or_eq with ht1 | ht1
      · refine hN ⟨Pθ_subset_fanθ θ ω hP, t, ⟨ht0, ht1⟩, ?_⟩
        rw [hW t ht]; exact hpt
      · subst ht1; exact h.not_mem_wedgeS_end hP hpt
    · subst ht0; exact h.not_mem_wedgeS_zero hP hpt

/-- `I(I(S)) = I(S)`. -/
theorem monoHull_monoHull (hs : Setup θ ω) (h : IsStdSofa θ ω S) :
    monoHull θ ω (monoHull θ ω S) = monoHull θ ω S :=
  monoHull_congr fun _ hφ => h.supportFn_monoHull hs hφ

/-- `C(I(S)) = C(S)`. -/
theorem capOf_monoHull (hs : Setup θ ω) (h : IsStdSofa θ ω S) :
    capOf θ ω (monoHull θ ω S) = capOf θ ω S :=
  capOf_congr fun _ hφ => h.supportFn_monoHull hs hφ

end IsStdSofa

theorem thm534 : Thm534 := fun _ _ _ hs h => h.isCapθ_capOf hs

theorem thm536 : Thm536 := fun _ _ _ hs h => h.monoHull_eq hs

/-! ## Theorem 5.2.4 -/

/-- Corollary 2.4.5, the part used in Theorem 5.2.4: for `φ ∈ [ω, π − θ]` and `t ∈ [0, ω]`,
`−u_φ` has nonpositive projections on `u_α(t)` and `u_β(t)`. -/
theorem Setup.inner_neg_u_nonpos (hs : Setup θ ω) {t φ : ℝ} (ht : t ∈ Icc 0 ω)
    (hφ : φ ∈ Icc ω (π - θ)) :
    ⟪-u φ, u (al θ t)⟫ ≤ 0 ∧ ⟪-u φ, u (be t)⟫ ≤ 0 := by
  rw [inner_neg_left, inner_neg_left, inner_u_u_eq_cos, inner_u_u_eq_cos, neg_nonpos,
    neg_nonpos]
  have hθ := hs.θ_le
  constructor
  · refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> simp only [al] <;>
      linarith [ht.1, ht.2, hφ.1, hφ.2, hs.θ_pos]
  · have : φ - be t = (φ - t) - π / 2 := by simp only [be]; ring
    rw [this, cos_sub_pi_div_two]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2, hφ.1])
      (by linarith [ht.1, hφ.2, hs.θ_pos])

/-- The intermediate value step of Theorem 5.2.4: a point outside both open sectors at `p`
lies on a line through `p` with direction `u_φ`, `φ ∈ [ω, π − θ]`. -/
theorem exists_line_of_not_mem_sectors (hωθ : ω ≤ π - θ) {p q : ℝ²}
    (hR : ¬ (0 < ⟪q - p, u (al θ 0)⟫ ∧ ⟪q - p, u (be ω)⟫ < 0))
    (hL : ¬ (⟪q - p, u (al θ 0)⟫ < 0 ∧ 0 < ⟪q - p, u (be ω)⟫)) :
    ∃ φ ∈ Icc ω (π - θ), ⟪q - p, v φ⟫ = 0 := by
  set g : ℝ → ℝ := fun φ => ⟪q - p, v φ⟫ with hg
  have hgc : Continuous g := continuous_const.inner continuous_v
  have hg0 : g ω = ⟪q - p, u (be ω)⟫ := by
    simp only [hg, be, u_add_pi_div_two]
  have hg1 : g (π - θ) = -⟪q - p, u (al θ 0)⟫ := by
    have : π - θ + π / 2 = al θ 0 + π := by simp only [al]; ring
    simp only [hg, ← u_add_pi_div_two, this, u_add_pi, inner_neg_right]
  have hmem : (0 : ℝ) ∈ uIcc (g ω) (g (π - θ)) := by
    rw [hg0, hg1, mem_uIcc]
    set A := ⟪q - p, u (al θ 0)⟫
    set B := ⟪q - p, u (be ω)⟫
    rcases le_total B 0 with hB | hB <;> rcases le_total A 0 with hA | hA
    · exact Or.inl ⟨hB, by linarith⟩
    · rcases hB.lt_or_eq with hB' | hB'
      · rcases hA.lt_or_eq with hA' | hA'
        · exact absurd ⟨hA', hB'⟩ hR
        · exact Or.inl ⟨hB, by linarith⟩
      · exact Or.inr ⟨by linarith, hB'.ge⟩
    · rcases hB.lt_or_eq with hB' | hB'
      · rcases hA.lt_or_eq with hA' | hA'
        · exact absurd ⟨hA', hB'⟩ hL
        · exact Or.inr ⟨by linarith, hB⟩
      · exact Or.inl ⟨hB'.ge, by linarith⟩
    · exact Or.inr ⟨by linarith, hB⟩
  obtain ⟨φ, hφ, hφ0⟩ := intermediate_value_uIcc hgc.continuousOn hmem
  rw [uIcc_of_le hωθ] at hφ
  exact ⟨φ, hφ, hφ0⟩

/-- **Theorem 5.2.4.** `I(S)` is connected. -/
theorem IsStdSofa.isConnected_monoHull (hs : Setup θ ω) (h : IsStdSofa θ ω S) :
    IsConnected (monoHull θ ω S) := by
  have hS := h.isCompact
  have hconn := h.isConnected
  have hsub := h.subset_monoHull
  have hωθ : ω ≤ π - θ := by linarith [hs.ω_le, hs.θ_le]
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  refine ⟨⟨x₀, hsub hx₀⟩, isPreconnected_of_forall x₀ fun p hp => ?_⟩
  -- Step 1: a line through `p` with direction `u_φ`, `φ ∈ [ω, π − θ]`, meets `S`.
  obtain ⟨φ, hφ, q, hq, hpq⟩ : ∃ φ ∈ Icc ω (π - θ), ∃ q ∈ S, ⟪q - p, v φ⟫ = 0 := by
    by_contra hcon
    push Not at hcon
    set UR : Set ℝ² := {q | 0 < ⟪q - p, u (al θ 0)⟫ ∧ ⟪q - p, u (be ω)⟫ < 0} with hUR
    set UL : Set ℝ² := {q | ⟪q - p, u (al θ 0)⟫ < 0 ∧ 0 < ⟪q - p, u (be ω)⟫} with hUL
    have hc0 : Continuous fun q : ℝ² => ⟪q - p, u (al θ 0)⟫ :=
      (continuous_id.sub continuous_const).inner continuous_const
    have hc1 : Continuous fun q : ℝ² => ⟪q - p, u (be ω)⟫ :=
      (continuous_id.sub continuous_const).inner continuous_const
    have hURo : IsOpen UR :=
      (isOpen_lt continuous_const hc0).inter (isOpen_lt hc1 continuous_const)
    have hULo : IsOpen UL :=
      (isOpen_lt hc0 continuous_const).inter (isOpen_lt continuous_const hc1)
    have hdisj : Disjoint UR UL := by
      rw [Set.disjoint_left]
      rintro q ⟨h1, -⟩ ⟨h2, -⟩
      linarith
    have hcover : S ⊆ UR ∪ UL := by
      intro q hq
      by_contra hn
      simp only [mem_union, hUR, hUL, mem_ofPred_eq] at hn
      push Not at hn
      obtain ⟨φ, hφ, h0⟩ := exists_line_of_not_mem_sectors hωθ
        (fun h => absurd h.2 (not_lt.2 (hn.1 h.1)))
        (fun h => absurd h.2 (not_lt.2 (hn.2 h.1)))
      exact hcon φ hφ q hq h0
    have hpC := monoHull_subset_capOf θ ω S hp
    obtain ⟨e, he, he0⟩ := exists_supportFn_eq hS ⟨x₀, hx₀⟩ (al θ 0)
    obtain ⟨f, hf, hf0⟩ := exists_supportFn_eq hS ⟨x₀, hx₀⟩ (be ω)
    have hpe : ⟪p, u (al θ 0)⟫ ≤ ⟪e, u (al θ 0)⟫ := by
      rw [he0]; exact inner_le_of_mem_capOf hpC (al_mem_capJ ⟨le_rfl, hs.ω_pos.le⟩)
    have hpf : ⟪p, u (be ω)⟫ ≤ ⟪f, u (be ω)⟫ := by
      rw [hf0]; exact inner_le_of_mem_capOf hpC (be_mem_capJ ⟨hs.ω_pos.le, le_rfl⟩)
    have heL : e ∉ UL := by
      rintro ⟨h1, -⟩
      rw [inner_sub_left] at h1
      linarith
    have hfR : f ∉ UR := by
      rintro ⟨-, h2⟩
      rw [inner_sub_left] at h2
      linarith
    rcases hconn.isPreconnected.subset_or_subset hURo hULo hdisj hcover with h | h
    · exact hfR (h hf)
    · exact heL (h he)
  -- Step 2: the segment `[p, q]` lies in `I(S)`.
  have hqI := hsub hq
  have hseg : segment ℝ p q ⊆ monoHull θ ω S := by
    intro z hz
    have hzP : z ∈ Pθ θ ω := (convex_Pθ θ ω).segment_subset (mem_monoHull_iff.1 hp).1
      (mem_monoHull_iff.1 hqI).1 hz
    refine mem_monoHull_iff.2 ⟨hzP, fun t ht => ?_⟩
    have hpt := (mem_monoHull_iff.1 hp).2 t ht
    have hqt := (mem_monoHull_iff.1 hqI).2 t ht
    refine ⟨((convex_hpLe _ _).inter (convex_hpLe _ _)).segment_subset hpt.1 hqt.1 hz,
      fun hzm => ?_⟩
    have hdec := decomp_u_v φ (q - p)
    rw [hpq, zero_smul, add_zero] at hdec
    set μ := ⟪q - p, u φ⟫ with hμ
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hzp : a • p + b • q = p + b • (q - p) := by
      rw [show a = 1 - b by linarith]; module
    have hzq : a • p + b • q = q + a • (p - q) := by
      rw [show b = 1 - a by linarith]; module
    obtain ⟨hd1, hd2⟩ := hs.inner_neg_u_nonpos ht hφ
    rcases le_total 0 μ with hμ0 | hμ0
    · have : p = (a • p + b • q) + (b * μ) • (-u φ) := by
        rw [hzp, hdec]; module
      exact hpt.2 (this ▸ add_smul_mem_wedgeS hd1 hd2 hzm (mul_nonneg hb hμ0))
    · have : q = (a • p + b • q) + (a * -μ) • (-u φ) := by
        rw [hzq, show p - q = -(q - p) by abel, hdec]; module
      exact hqt.2 (this ▸ add_smul_mem_wedgeS hd1 hd2 hzm (mul_nonneg ha (neg_nonneg.2 hμ0)))
  refine ⟨S ∪ segment ℝ p q, union_subset hsub hseg, Or.inl hx₀,
    Or.inr (left_mem_segment ℝ p q), ?_⟩
  exact IsPreconnected.union q hq (right_mem_segment ℝ p q) hconn.isPreconnected
    (convex_segment p q).isPreconnected

theorem thm524 : Thm524 := fun _ _ _ hs h => h.isConnected_monoHull hs

end AngledSofa.Acute
