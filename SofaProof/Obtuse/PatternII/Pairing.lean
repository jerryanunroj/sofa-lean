import SofaProof.Obtuse.PatternII.Banach

/-!
# Pairing crossings (the combinatorics of the proof of Lemma 17.4.1)

Let `p` be continuous on `[a, b]` and let `h` be a regular height: the crossing set
`C = {t ∈ [a, b] : p t = h}` is finite and `p′ ≠ 0` at each crossing. In time order the crossings
alternate between down-crossings (`p′ < 0`) and up-crossings (`p′ > 0`). Write
`σ(h) = −∑_{t ∈ C} x(t) sgn p′(t)`, the sum of the abscissae `x` of the down-crossings minus the
sum for the up-crossings. This file proves the three estimates of the proof of Lemma 17.4.1:

* `pairing_strip`: if `p a > h > p b` and each up-crossing lies weakly to the right of all
  earlier crossings or of all later ones (condition (ii)), then `σ(h) ≤ x(c)` for some
  crossing `c`;
* `pairing_above`: if `p a, p b < h` and the abscissae are nonincreasing in time (condition
  (iii)), then `σ(h) ≤ 0`;
* `pairing_below`: if `p a, p b > h` and the abscissae are nondecreasing in time, then
  `σ(h) ≤ 0`.

The paper pairs each down-crossing other than a rightmost one with an adjacent up-crossing. Here
`altSum_le` removes adjacent pairs one at a time from a list.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Set Filter Topology

namespace Pairing

/-! ## Alternating sums of lists -/

variable {α : Type*}

/-- The alternating sum `x(c₀) − x(c₁) + x(c₂) − ⋯`. -/
def altSum (x : α → ℝ) : List α → ℝ
  | [] => 0
  | c :: l => x c - altSum x l

@[simp] theorem altSum_nil (x : α → ℝ) : altSum x [] = 0 := rfl

@[simp] theorem altSum_cons (x : α → ℝ) (c : α) (l : List α) :
    altSum x (c :: l) = x c - altSum x l := rfl

/-- Condition (ii) for a list: every entry at an odd position is at least every earlier entry
or at least every later entry. -/
def Good (x : α → ℝ) (l : List α) : Prop :=
  ∀ pre u post, l = pre ++ u :: post → Odd pre.length →
    (∀ c ∈ pre, x c ≤ x u) ∨ (∀ c ∈ post, x c ≤ x u)

theorem Good.drop_two {x : α → ℝ} {c₀ c₁ : α} {l : List α} (hg : Good x (c₀ :: c₁ :: l)) :
    Good x l := by
  intro pre u post hl hodd
  have := hg (c₀ :: c₁ :: pre) u post (by simp [hl]) (by simpa [Nat.odd_add] using hodd)
  rcases this with h | h
  · exact Or.inl fun c hc => h c (by simp [hc])
  · exact Or.inr h

theorem Good.drop_middle {x : α → ℝ} {c₀ c₁ c₂ : α} {l : List α}
    (hg : Good x (c₀ :: c₁ :: c₂ :: l)) : Good x (c₀ :: l) := by
  intro pre u post hl hodd
  rcases pre with _ | ⟨d, pre'⟩
  · simp at hodd
  · simp only [List.cons_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    have := hg (c₀ :: c₁ :: c₂ :: pre') u post (by simp)
      (by simpa [Nat.odd_add, Nat.even_add_one] using hodd)
    rcases this with h | h
    · exact Or.inl fun c hc => h c (by simp at hc ⊢; tauto)
    · exact Or.inr h

/-- **The pairing estimate.** An alternating sum of odd length satisfying condition (ii) is at
most any upper bound of its entries. -/
theorem altSum_le (x : α → ℝ) (M : ℝ) :
    ∀ l : List α, Odd l.length → Good x l → (∀ c ∈ l, x c ≤ M) → altSum x l ≤ M
  | [], hodd, _, _ => by simp at hodd
  | [c], _, _, hM => by simpa using hM c (by simp)
  | [_, _], hodd, _, _ => by
    simp only [List.length_cons, List.length_nil] at hodd
    exact absurd hodd (by decide)
  | c₀ :: c₁ :: c₂ :: l, hodd, hg, hM => by
    rcases hg [c₀] c₁ (c₂ :: l) rfl (by simp) with h1 | h1
    · -- pair `c₀` with `c₁`
      have h01 : x c₀ ≤ x c₁ := h1 c₀ (by simp)
      have := altSum_le x M (c₂ :: l) (by simpa [Nat.odd_add] using hodd) hg.drop_two
        (fun c hc => hM c (by simp at hc ⊢; tauto))
      simp only [altSum_cons] at this ⊢
      linarith
    · -- pair `c₁` with `c₂`
      have h21 : x c₂ ≤ x c₁ := h1 c₂ (by simp)
      have := altSum_le x M (c₀ :: l) (by simpa [Nat.odd_add] using hodd) hg.drop_middle
        (fun c hc => hM c (by simp at hc ⊢; tauto))
      simp only [altSum_cons] at this ⊢
      linarith
termination_by l => l.length

theorem altSum_nonneg (x : α → ℝ) :
    ∀ l : List α, Even l.length → l.Pairwise (fun c d => x d ≤ x c) → 0 ≤ altSum x l
  | [], _, _ => by simp
  | [_], h, _ => by simp at h
  | c :: d :: l, h, hp => by
    have hcd : x d ≤ x c := List.rel_of_pairwise_cons hp (by simp)
    have := altSum_nonneg x l (by simpa [Nat.even_add] using h) (hp.of_cons.of_cons)
    simp only [altSum_cons]
    linarith

theorem altSum_nonpos (x : α → ℝ) :
    ∀ l : List α, Even l.length → l.Pairwise (fun c d => x c ≤ x d) → altSum x l ≤ 0
  | [], _, _ => by simp
  | [_], h, _ => by simp at h
  | c :: d :: l, h, hp => by
    have hcd : x c ≤ x d := List.rel_of_pairwise_cons hp (by simp)
    have := altSum_nonpos x l (by simpa [Nat.even_add] using h) (hp.of_cons.of_cons)
    simp only [altSum_cons]
    linarith

/-- Alternation of a sign function along a list. -/
def Alt (ε : α → ℝ) (l : List α) : Prop :=
  ∀ pre c d post, l = pre ++ c :: d :: post → ε d = -ε c

theorem Alt.tail {ε : α → ℝ} {c : α} {l : List α} (h : Alt ε (c :: l)) : Alt ε l :=
  fun pre d e post hl => h (c :: pre) d e post (by simp [hl])

theorem sum_eq_altSum (x ε : α → ℝ) :
    ∀ (c : α) (l : List α), Alt ε (c :: l) →
      ((c :: l).map fun t => x t * ε t).sum = ε c * altSum x (c :: l)
  | c, [], _ => by simp; ring
  | c, d :: l, h => by
    have hd : ε d = -ε c := h [] c d l rfl
    have := sum_eq_altSum x ε d l h.tail
    simp only [List.map_cons, List.sum_cons] at this ⊢
    rw [this, hd]
    simp only [altSum_cons]
    ring

theorem Alt.sign_eq {ε : α → ℝ} {c : α} {l : List α} (h : Alt ε (c :: l)) :
    ∀ k pre u post, pre.length = k → c :: l = pre ++ u :: post → ε u = (-1) ^ k * ε c := by
  intro k
  induction k with
  | zero =>
    intro pre u post hk hl
    rw [List.length_eq_zero_iff] at hk
    subst hk
    simp only [List.nil_append, List.cons.injEq] at hl
    rw [hl.1]; ring
  | succ k ih =>
    intro pre u post hk hl
    rcases List.eq_nil_or_concat pre with hpre | ⟨pre', v, rfl⟩
    · subst hpre; simp at hk
    · have hk' : pre'.length = k := by simpa using hk
      have hl' : c :: l = pre' ++ v :: u :: post := by simp [hl]
      rw [h pre' v u post hl', ih pre' v (u :: post) hk' hl', pow_succ]
      ring

/-! ## Crossings in time order -/

variable {p : ℝ → ℝ} {a b h : ℝ}

/-- The crossings in increasing time order. -/
def timeList {C : Set ℝ} (hC : C.Finite) : List ℝ := Finset.sort hC.toFinset

theorem mem_timeList {C : Set ℝ} (hC : C.Finite) {t : ℝ} : t ∈ timeList hC ↔ t ∈ C := by
  simp [timeList]

theorem timeList_lt {C : Set ℝ} (hC : C.Finite) : (timeList hC).Pairwise (· < ·) :=
  ((Finset.pairwise_sort hC.toFinset (· ≤ ·)).and (Finset.sort_nodup hC.toFinset _)).imp
    fun h => lt_of_le_of_ne h.1 h.2

theorem finsum_eq_timeList {C : Set ℝ} (hC : C.Finite) (φ : ℝ → ℝ) :
    ∑ᶠ t ∈ C, φ t = ((timeList hC).map φ).sum := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hC, timeList,
    ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem lt_of_mem_pre {l pre post : List ℝ} {u : ℝ} (hl : l.Pairwise (· < ·))
    (he : l = pre ++ u :: post) {c : ℝ} (hc : c ∈ pre) : c < u := by
  subst he
  rw [List.pairwise_append] at hl
  exact hl.2.2 c hc u (by simp)

theorem lt_of_mem_post {l pre post : List ℝ} {u : ℝ} (hl : l.Pairwise (· < ·))
    (he : l = pre ++ u :: post) {c : ℝ} (hc : c ∈ post) : u < c := by
  subst he
  rw [List.pairwise_append, List.pairwise_cons] at hl
  exact hl.2.1.1 c hc

/-- Just after a down-crossing the path is below the level, just before it above. -/
theorem exists_after {t d : ℝ} (hd : HasDerivAt p d t) (hd0 : d ≠ 0) {t' : ℝ} (ht' : t < t') :
    ∃ s ∈ Ioo t t', (d < 0 → p s < p t) ∧ (0 < d → p t < p s) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · have hev : ∀ᶠ s in 𝓝[>] t, slope p t s < 0 :=
      (hs.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)).eventually (Iio_mem_nhds hneg)
    obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT ht')).exists
    refine ⟨s, hs2, fun _ => ?_, fun h => absurd h (not_lt.2 hneg.le)⟩
    rw [slope_def_field] at hs1
    have : 0 < s - t := sub_pos.2 hs2.1
    have := (div_neg_iff.1 hs1)
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  · have hev : ∀ᶠ s in 𝓝[>] t, 0 < slope p t s :=
      (hs.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)).eventually (Ioi_mem_nhds hpos)
    obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT ht')).exists
    refine ⟨s, hs2, fun h => absurd h (not_lt.2 hpos.le), fun _ => ?_⟩
    rw [slope_def_field] at hs1
    have : 0 < s - t := sub_pos.2 hs2.1
    have := (div_pos_iff.1 hs1)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

theorem exists_before {t d : ℝ} (hd : HasDerivAt p d t) (hd0 : d ≠ 0) {t' : ℝ} (ht' : t' < t) :
    ∃ s ∈ Ioo t' t, (d < 0 → p t < p s) ∧ (0 < d → p s < p t) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · have hev : ∀ᶠ s in 𝓝[<] t, slope p t s < 0 :=
      (hs.mono_left (nhdsWithin_mono _ fun s hs => ne_of_lt hs)).eventually (Iio_mem_nhds hneg)
    obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsLT ht')).exists
    refine ⟨s, hs2, fun _ => ?_, fun h => absurd h (not_lt.2 hneg.le)⟩
    rw [slope_def_field] at hs1
    have : s - t < 0 := sub_neg.2 hs2.2
    have := (div_neg_iff.1 hs1)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  · have hev : ∀ᶠ s in 𝓝[<] t, 0 < slope p t s :=
      (hs.mono_left (nhdsWithin_mono _ fun s hs => ne_of_lt hs)).eventually (Ioi_mem_nhds hpos)
    obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsLT ht')).exists
    refine ⟨s, hs2, fun h => absurd h (not_lt.2 hpos.le), fun _ => ?_⟩
    rw [slope_def_field] at hs1
    have : s - t < 0 := sub_neg.2 hs2.2
    have := (div_pos_iff.1 hs1)
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

/-- The intermediate value theorem, in the form used here. -/
theorem exists_crossing (hpc : ContinuousOn p (Icc a b)) {s s' : ℝ} (hs : a ≤ s) (hss' : s ≤ s')
    (hs' : s' ≤ b) (hne : (p s < h ∧ h < p s') ∨ (p s' < h ∧ h < p s)) :
    ∃ r ∈ Ioo s s', r ∈ crossings p a b h := by
  have hc : ContinuousOn p (Icc s s') := hpc.mono (Icc_subset_Icc hs hs')
  rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, hr, hpr⟩ := intermediate_value_Ioo hss' hc ⟨h1, h2⟩
    exact ⟨r, hr, ⟨hs.trans hr.1.le, hr.2.le.trans hs'⟩, hpr⟩
  · obtain ⟨r, hr, hpr⟩ := intermediate_value_Ioo' hss' hc ⟨h1, h2⟩
    exact ⟨r, hr, ⟨hs.trans hr.1.le, hr.2.le.trans hs'⟩, hpr⟩

/-- The standing hypotheses at a regular height. -/
structure Regular (p : ℝ → ℝ) (a b h : ℝ) : Prop where
  cont : ContinuousOn p (Icc a b)
  reg : ∀ t ∈ crossings p a b h, t ∈ Ioo a b ∧ HasDerivAt p (deriv p t) t ∧ deriv p t ≠ 0

/-- The sign of the derivative at a crossing. -/
def sgn (p : ℝ → ℝ) (t : ℝ) : ℝ := (SignType.sign (deriv p t) : ℝ)

theorem sgn_of_neg {t : ℝ} (h : deriv p t < 0) : sgn p t = -1 := by simp [sgn, h]

theorem sgn_of_pos {t : ℝ} (h : 0 < deriv p t) : sgn p t = 1 := by simp [sgn, h]

theorem sgn_cases (hR : Regular p a b h) {t : ℝ} (ht : t ∈ crossings p a b h) :
    (deriv p t < 0 ∧ sgn p t = -1) ∨ (0 < deriv p t ∧ sgn p t = 1) := by
  rcases lt_or_gt_of_ne (hR.reg t ht).2.2 with h | h
  · exact Or.inl ⟨h, sgn_of_neg h⟩
  · exact Or.inr ⟨h, sgn_of_pos h⟩

/-- Consecutive crossings have opposite types. -/
theorem sgn_consecutive (hR : Regular p a b h) {c c' : ℝ} (hc : c ∈ crossings p a b h)
    (hc' : c' ∈ crossings p a b h) (hcc' : c < c')
    (hno : ∀ r ∈ crossings p a b h, ¬(c < r ∧ r < c')) : sgn p c' = -sgn p c := by
  obtain ⟨hcI, hcd, hc0⟩ := hR.reg c hc
  obtain ⟨hcI', hcd', hc0'⟩ := hR.reg c' hc'
  obtain ⟨s, hs, hs1, hs2⟩ := exists_after hcd hc0 hcc'
  obtain ⟨s', hs', hs1', hs2'⟩ := exists_before hcd' hc0' hs.2
  have hpc : p c = h := hc.2
  have hpc' : p c' = h := hc'.2
  have hIVT : ¬((p s < h ∧ h < p s') ∨ (p s' < h ∧ h < p s)) := by
    intro hne
    obtain ⟨r, hr, hrC⟩ := exists_crossing hR.cont (hcI.1.le.trans hs.1.le) hs'.1.le
      (hs'.2.le.trans hcI'.2.le) hne
    exact hno r hrC ⟨hs.1.trans hr.1, hr.2.trans hs'.2⟩
  rcases sgn_cases hR hc with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases sgn_cases hR hc' with ⟨h2, e2⟩ | ⟨h2, e2⟩
  · exact absurd (Or.inl ⟨hpc ▸ hs1 h1, hpc' ▸ hs1' h2⟩) hIVT
  · simp [e1, e2]
  · simp [e1, e2]
  · exact absurd (Or.inr ⟨hpc' ▸ hs2' h2, hpc ▸ hs2 h1⟩) hIVT

theorem alt_timeList (hR : Regular p a b h) (hC : (crossings p a b h).Finite) :
    Alt (sgn p) (timeList hC) := by
  intro pre c d post hl
  have hlt := timeList_lt hC
  have hc : c ∈ crossings p a b h := (mem_timeList hC).1 (by rw [hl]; simp)
  have hd : d ∈ crossings p a b h := (mem_timeList hC).1 (by rw [hl]; simp)
  have hcd : c < d := lt_of_mem_post hlt hl (by simp)
  refine sgn_consecutive hR hc hd hcd fun r hr ⟨h1, h2⟩ => ?_
  have hrl : r ∈ timeList hC := (mem_timeList hC).2 hr
  rw [hl] at hrl
  simp only [List.mem_append, List.mem_cons] at hrl
  rcases hrl with hr' | rfl | rfl | hr'
  · exact absurd (lt_of_mem_pre hlt hl hr') (not_lt.2 h1.le)
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2
  · have : d < r := lt_of_mem_post hlt (show timeList hC = (pre ++ [c]) ++ d :: post by simp [hl])
      hr'
    linarith

/-- The first crossing goes down if the path starts above the level. -/
theorem sgn_first (hR : Regular p a b h) (hC : (crossings p a b h).Finite) {c : ℝ}
    {l : List ℝ} (hl : timeList hC = c :: l) (ha : p a ≠ h) :
    sgn p c = if h < p a then -1 else 1 := by
  have hlt := timeList_lt hC
  have hc : c ∈ crossings p a b h := (mem_timeList hC).1 (by rw [hl]; simp)
  obtain ⟨hcI, hcd, hc0⟩ := hR.reg c hc
  obtain ⟨s, hs, hs1, hs2⟩ := exists_before hcd hc0 hcI.1
  have hfirst : ∀ r ∈ crossings p a b h, c ≤ r := by
    intro r hr
    have hrl : r ∈ timeList hC := (mem_timeList hC).2 hr
    rw [hl] at hrl
    rcases List.mem_cons.1 hrl with rfl | hr'
    · exact le_rfl
    · exact (lt_of_mem_post hlt (show timeList hC = [] ++ c :: l by simp [hl]) hr').le
  have hIVT : ¬((p a < h ∧ h < p s) ∨ (p s < h ∧ h < p a)) := by
    intro hne
    obtain ⟨r, hr, hrC⟩ := exists_crossing hR.cont le_rfl hs.1.le (hs.2.le.trans hcI.2.le) hne
    exact absurd (hfirst r hrC) (not_le.2 (hr.2.trans hs.2))
  have hpc : p c = h := hc.2
  rcases sgn_cases hR hc with ⟨h1, e1⟩ | ⟨h1, e1⟩
  · rw [e1]
    have := hpc ▸ hs1 h1
    split_ifs with hh
    · rfl
    · exact absurd (Or.inl ⟨lt_of_le_of_ne (not_lt.1 hh) ha, this⟩) hIVT
  · rw [e1]
    have := hpc ▸ hs2 h1
    split_ifs with hh
    · exact absurd (Or.inr ⟨this, hh⟩) hIVT
    · rfl

/-- The last crossing goes down if the path ends below the level. -/
theorem sgn_last (hR : Regular p a b h) (hC : (crossings p a b h).Finite) {c : ℝ}
    {l : List ℝ} (hl : timeList hC = l ++ [c]) (hb : p b ≠ h) :
    sgn p c = if p b < h then -1 else 1 := by
  have hlt := timeList_lt hC
  have hc : c ∈ crossings p a b h := (mem_timeList hC).1 (by rw [hl]; simp)
  obtain ⟨hcI, hcd, hc0⟩ := hR.reg c hc
  obtain ⟨s, hs, hs1, hs2⟩ := exists_after hcd hc0 hcI.2
  have hlast : ∀ r ∈ crossings p a b h, r ≤ c := by
    intro r hr
    have hrl : r ∈ timeList hC := (mem_timeList hC).2 hr
    rw [hl] at hrl
    rcases List.mem_append.1 hrl with hr' | hr'
    · exact (lt_of_mem_pre hlt (show timeList hC = l ++ c :: [] by simp [hl]) hr').le
    · rw [List.mem_singleton.1 hr']
  have hIVT : ¬((p s < h ∧ h < p b) ∨ (p b < h ∧ h < p s)) := by
    intro hne
    obtain ⟨r, hr, hrC⟩ := exists_crossing hR.cont (hcI.1.le.trans hs.1.le) hs.2.le le_rfl hne
    exact absurd (hlast r hrC) (not_le.2 (hs.1.trans hr.1))
  have hpc : p c = h := hc.2
  rcases sgn_cases hR hc with ⟨h1, e1⟩ | ⟨h1, e1⟩
  · rw [e1]
    have := hpc ▸ hs1 h1
    split_ifs with hh
    · rfl
    · exact absurd (Or.inl ⟨this, lt_of_le_of_ne (not_lt.1 hh) hb.symm⟩) hIVT
  · rw [e1]
    have := hpc ▸ hs2 h1
    split_ifs with hh
    · exact absurd (Or.inr ⟨hh, this⟩) hIVT
    · rfl

theorem sum_eq (hR : Regular p a b h) (hC : (crossings p a b h).Finite) {c : ℝ} {l : List ℝ}
    (hl : timeList hC = c :: l) (x : ℝ → ℝ) :
    ∑ᶠ t ∈ crossings p a b h, x t * sgn p t = sgn p c * altSum x (timeList hC) := by
  rw [finsum_eq_timeList hC, hl]
  exact sum_eq_altSum x (sgn p) c l (hl ▸ alt_timeList hR hC)

/-- The first and last crossings determine the parity of their number. -/
theorem sgn_last_eq (hR : Regular p a b h) (hC : (crossings p a b h).Finite) {c : ℝ}
    {l : List ℝ} (hl : timeList hC = c :: l) :
    sgn p ((timeList hC).getLast (by simp [hl])) =
      (-1) ^ ((timeList hC).length - 1) * sgn p c := by
  have hne : timeList hC ≠ [] := by simp [hl]
  have hA := alt_timeList hR hC
  rw [hl] at hA
  have key := hA.sign_eq ((timeList hC).length - 1) (timeList hC).dropLast
    ((timeList hC).getLast hne) [] (by simp) (by rw [← hl]; exact (List.dropLast_append_getLast hne).symm)
  exact key

theorem timeList_eq_dropLast {C : Set ℝ} (hC : C.Finite) (hne : timeList hC ≠ []) :
    timeList hC = (timeList hC).dropLast ++ [(timeList hC).getLast hne] :=
  (List.dropLast_append_getLast hne).symm

/-- **Pairing inside the strip** (proof of Lemma 17.4.1): if the path starts above the level
and ends below it, and condition (ii) holds, then `σ(h) ≤ x(c)` for some crossing `c`. -/
theorem pairing_strip (hR : Regular p a b h) (hC : (crossings p a b h).Finite) (hab : a ≤ b)
    (ha : h < p a) (hb : p b < h) (x : ℝ → ℝ)
    (hii : ∀ u ∈ crossings p a b h, 0 < deriv p u →
      (∀ c ∈ crossings p a b h, c < u → x c ≤ x u) ∨
        (∀ c ∈ crossings p a b h, u < c → x c ≤ x u)) :
    ∃ c ∈ crossings p a b h, -(∑ᶠ t ∈ crossings p a b h, x t * sgn p t) ≤ x c := by
  obtain ⟨r, -, hr⟩ := exists_crossing hR.cont le_rfl hab le_rfl (Or.inr ⟨hb, ha⟩)
  have hne : timeList hC ≠ [] := fun h0 => by
    have := (mem_timeList hC).2 hr; rw [h0] at this; simp at this
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have hc1 : sgn p c = -1 := by rw [sgn_first hR hC hl (ne_of_gt ha), if_pos ha]
  have hu1 : sgn p ((timeList hC).getLast hne) = -1 := by
    rw [sgn_last hR hC (timeList_eq_dropLast hC hne) (ne_of_lt hb), if_pos hb]
  have hpar := sgn_last_eq hR hC hl
  rw [hu1, hc1] at hpar
  have hev : Even ((timeList hC).length - 1) :=
    (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).1 (by linarith)
  have hodd : Odd (timeList hC).length := by
    have h0 : 0 < (timeList hC).length := List.length_pos_iff.2 hne
    have := hev.add_one; rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0.ne')] at this
  have hlt := timeList_lt hC
  have hgood : Good x (timeList hC) := by
    intro pre u post he hpre
    have hu : u ∈ crossings p a b h := (mem_timeList hC).1 (by rw [he]; simp)
    have hsu := (hl ▸ alt_timeList hR hC).sign_eq pre.length pre u post rfl (hl ▸ he)
    rw [hc1, hpre.neg_one_pow] at hsu
    have hpos : 0 < deriv p u := by
      rcases sgn_cases hR hu with ⟨_, e⟩ | ⟨h1, _⟩
      · rw [e] at hsu; norm_num at hsu
      · exact h1
    rcases hii u hu hpos with h1 | h1
    · refine Or.inl fun c hc => h1 c ((mem_timeList hC).1 (by rw [he]; simp [hc]))
        (lt_of_mem_pre hlt he hc)
    · refine Or.inr fun c hc => h1 c ((mem_timeList hC).1 (by rw [he]; simp [hc]))
        (lt_of_mem_post hlt he hc)
  have hFne : hC.toFinset.Nonempty := ⟨r, hC.mem_toFinset.2 hr⟩
  obtain ⟨m, hm, hmax⟩ := hC.toFinset.exists_max_image x hFne
  refine ⟨m, hC.mem_toFinset.1 hm, ?_⟩
  rw [sum_eq hR hC hl, hc1]
  have := altSum_le x (x m) (timeList hC) hodd hgood fun c hc =>
    hmax c (hC.mem_toFinset.2 ((mem_timeList hC).1 hc))
  linarith

/-- **Pairing above the strip** (proof of Lemma 17.4.1): if the path starts and ends below
the level and the abscissae of the crossings are nonincreasing in time, then `σ(h) ≤ 0`. -/
theorem pairing_above (hR : Regular p a b h) (hC : (crossings p a b h).Finite)
    (ha : p a < h) (hb : p b < h) (x : ℝ → ℝ)
    (hiii : ∀ c ∈ crossings p a b h, ∀ c' ∈ crossings p a b h, c < c' → x c' ≤ x c) :
    -(∑ᶠ t ∈ crossings p a b h, x t * sgn p t) ≤ 0 := by
  by_cases hne : timeList hC = []
  · rw [finsum_eq_timeList hC, hne]; simp
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have hc1 : sgn p c = 1 := by rw [sgn_first hR hC hl (ne_of_lt ha), if_neg (not_lt.2 ha.le)]
  have hu1 : sgn p ((timeList hC).getLast hne) = -1 := by
    rw [sgn_last hR hC (timeList_eq_dropLast hC hne) (ne_of_lt hb), if_pos hb]
  have hpar := sgn_last_eq hR hC hl
  rw [hu1, hc1, mul_one] at hpar
  have hodd' : Odd ((timeList hC).length - 1) :=
    (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ) ≠ 1)).1 hpar.symm
  have hev : Even (timeList hC).length := by
    have h0 : 0 < (timeList hC).length := List.length_pos_iff.2 hne
    have := hodd'.add_one; rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0.ne')] at this
  have hpw : (timeList hC).Pairwise (fun c d => x d ≤ x c) :=
    (timeList_lt hC).imp_of_mem fun hc hd hcd =>
      hiii _ ((mem_timeList hC).1 hc) _ ((mem_timeList hC).1 hd) hcd
  rw [sum_eq hR hC hl, hc1, one_mul]
  linarith [altSum_nonneg x (timeList hC) hev hpw]

/-- **Pairing below the strip** (proof of Lemma 17.4.1): if the path starts and ends above
the level and the abscissae of the crossings are nondecreasing in time, then `σ(h) ≤ 0`. -/
theorem pairing_below (hR : Regular p a b h) (hC : (crossings p a b h).Finite)
    (ha : h < p a) (hb : h < p b) (x : ℝ → ℝ)
    (hiii : ∀ c ∈ crossings p a b h, ∀ c' ∈ crossings p a b h, c < c' → x c ≤ x c') :
    -(∑ᶠ t ∈ crossings p a b h, x t * sgn p t) ≤ 0 := by
  by_cases hne : timeList hC = []
  · rw [finsum_eq_timeList hC, hne]; simp
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have hc1 : sgn p c = -1 := by rw [sgn_first hR hC hl (ne_of_gt ha), if_pos ha]
  have hu1 : sgn p ((timeList hC).getLast hne) = 1 := by
    rw [sgn_last hR hC (timeList_eq_dropLast hC hne) (ne_of_gt hb), if_neg (not_lt.2 hb.le)]
  have hpar := sgn_last_eq hR hC hl
  rw [hu1, hc1] at hpar
  have hodd' : Odd ((timeList hC).length - 1) :=
    (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ) ≠ 1)).1 (by linarith)
  have hev : Even (timeList hC).length := by
    have h0 : 0 < (timeList hC).length := List.length_pos_iff.2 hne
    have := hodd'.add_one; rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0.ne')] at this
  have hpw : (timeList hC).Pairwise (fun c d => x c ≤ x d) :=
    (timeList_lt hC).imp_of_mem fun hc hd hcd =>
      hiii _ ((mem_timeList hC).1 hc) _ ((mem_timeList hC).1 hd) hcd
  rw [sum_eq hR hC hl, hc1]
  linarith [altSum_nonpos x (timeList hC) hev hpw]

end Pairing

end AngledSofa.Obtuse
