import SofaProof.Paper.Ch06T641
import SofaProof.Paper.Ch06_L643B

/-!
# Definition 6.4.2: `τ_K` as the total length of the segments of `p_K`

**Definition 6.4.2.** For `φ ∈ Θ⋄` let `τ_K(φ)` be the total length of the segments of `p_K` on
the line `ℓ(φ, h_K(φ) − 1)`. The polygon cap `K` is balanced if `σ_K({φ}) = τ_K(φ)` for every
`φ ∈ Θ⋄`.

Here `p_K` is the polyline of Theorem 6.4.1 (`T641.polylineK`, the graph of `ϕ = T641.polyRoof`
over `[(V_L)₁, (V_R)₁]`), and its segments are the pieces between consecutive break points of a
finite set `T` as produced by Theorem 6.4.1 (`T641.thm641`, last conjunct). We formalize the
printed definition literally:

* `IsBreakSetθ`: a finite set `T ⊆ [(V_L)₁, (V_R)₁]` containing both ends such that between
  consecutive points of `T` the polyline lies on one line `ℓ(φ, h_K(φ) − 1)`, `φ ∈ Θ⋄` (exactly
  the property of Theorem 6.4.1); `isBreakSetθ_exists` (from `thm641`).
* `consecPairs T`: the pairs `(a, b)` of consecutive points of `T`.
* `polyPtθ x = (x, ϕ(x))`, the point of `p_K` over `x`.
* `tauSegθ T φ = Σ |(a, ϕ(a)) − (b, ϕ(b))|` over the consecutive pairs whose segment of `p_K`
  lies on `ℓ(φ, h_K(φ) − 1)`: the total length of the segments of `p_K` on that line.
* `tauD642θ`: `tauSegθ` for a break set chosen by `Classical.epsilon` (the value does not depend
  on the choice, by `tauSegθ_eq_tauθ`).

Main results, for every polygon cap `K ∈ K_Θ` under the standing hypotheses `PolySetupθ` of
Chapter 6 and every `φ ∈ Θ⋄` (the full printed range):

* `polylineK_eq_polylineθ`: the polyline of Theorem 6.4.1 is the `polylineθ` of
  `Paper/Ch06_L643.lean`;
* `tauSegθ_eq_tauθ`: for **every** break set `T`, the segment sum equals `Acute.tauθ`, the
  quantity through which `IsBalancedθ` and the defects are defined; likewise
  `tauSegθ_eq_tauPolyθ` (`= H¹(p_K ∩ ℓ(φ, h_K(φ) − 1))`) and `tauD642θ_eq_tauθ`;
* `isBalancedθ_iff_tauD642θ`, `isBalancedθ_iff_tauSegθ`: `IsBalancedθ` is the printed balance
  condition `σ_K({φ}) = τ_K(φ)` for all `φ ∈ Θ⋄` with the printed `τ_K`;
* `defectθ_eq_tauD642θ`: the defect of Lemma 6.5.1 with the printed `τ_K`;
* `lemma643_D642`: Lemma 6.4.3 (both parts, part (2) as a real identity) with the printed `τ_K`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute AngledSofa.Paper.T641
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {Θ : Finset ℝ}

/-! ## Definitions -/

/-- The pairs `(a, b)` of consecutive points of a finite set `T ⊆ ℝ`: `a < b` and no point of
`T` lies strictly between them. -/
def consecPairs (T : Finset ℝ) : Finset (ℝ × ℝ) :=
  open Classical in
  (T ×ˢ T).filter fun ab => ab.1 < ab.2 ∧ ∀ c ∈ T, c ∉ Ioo ab.1 ab.2

variable (θ ω Θ) in
/-- The point `(x, ϕ(x))` of the polyline `p_K` over `x` (Theorem 6.4.1). -/
def polyPtθ (hΘ : Θ.Nonempty) (K : Set ℝ²) (x : ℝ) : ℝ² := !₂[x, polyRoof θ ω Θ hΘ K x]

variable (θ ω Θ) in
/-- The piece of `p_K` over `[a, b]`. -/
def polyPieceθ (hΘ : Θ.Nonempty) (K : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  {p ∈ polylineK θ ω Θ hΘ K | p 0 ∈ Icc a b}

variable (θ ω Θ) in
/-- A break set of the polyline `p_K` (Theorem 6.4.1(2)): a finite set `T ⊆ [(V_L)₁, (V_R)₁]`
containing both ends, such that between consecutive points of `T` the polyline lies on a line
`ℓ(φ, h_K(φ) − 1)` with `φ ∈ Θ⋄`. Its pieces are the segments of `p_K`. -/
def IsBreakSetθ (hΘ : Θ.Nonempty) (K : Set ℝ²) (T : Finset ℝ) : Prop :=
  cornerL θ ω K 0 ∈ T ∧ cornerR θ K 0 ∈ T ∧
    (∀ x ∈ T, x ∈ Icc (cornerL θ ω K 0) (cornerR θ K 0)) ∧
    ∀ a ∈ T, ∀ b ∈ T, a < b → (∀ c ∈ T, c ∉ Ioo a b) →
      ∃ φ ∈ diamondθ θ ω Θ, polyPieceθ θ ω Θ hΘ K a b ⊆ line φ (supportFn K φ - 1)

variable (θ ω Θ) in
/-- **Definition 6.4.2** (with the segments of `p_K` cut at a break set `T`): the total length
of the segments of `p_K` on the line `ℓ(φ, h_K(φ) − 1)`, i.e. the sum of the lengths
`|(a, ϕ(a)) − (b, ϕ(b))|` over the consecutive pairs `(a, b)` of `T` whose piece of `p_K` lies on
that line. By `tauSegθ_eq_tauθ` the value does not depend on the break set. -/
def tauSegθ (hΘ : Θ.Nonempty) (K : Set ℝ²) (T : Finset ℝ) (φ : ℝ) : ℝ :=
  open Classical in
  ∑ ab ∈ (consecPairs T).filter
      (fun ab => polyPieceθ θ ω Θ hΘ K ab.1 ab.2 ⊆ line φ (supportFn K φ - 1)),
    dist (polyPtθ θ ω Θ hΘ K ab.1) (polyPtθ θ ω Θ hΘ K ab.2)

variable (θ ω Θ) in
/-- **Definition 6.4.2.** `τ_K(φ)`: the total length of the segments of the polyline `p_K` of
Theorem 6.4.1 on the line `ℓ(φ, h_K(φ) − 1)`, the segments being cut at a break set of `p_K`
(chosen by `Classical.epsilon`; a break set exists by Theorem 6.4.1, `isBreakSetθ_exists`, and
the value does not depend on the choice, `tauSegθ_eq_tauθ`). -/
def tauD642θ (hΘ : Θ.Nonempty) (K : Set ℝ²) (φ : ℝ) : ℝ :=
  tauSegθ θ ω Θ hΘ K (Classical.epsilon (IsBreakSetθ θ ω Θ hΘ K)) φ

/-! ## Basic facts -/

/-- The polyline `p_K` of Theorem 6.4.1 is the `polylineθ` used for `tauPolyθ`. -/
theorem polylineK_eq_polylineθ (hΘ : Θ.Nonempty) (K : Set ℝ²) :
    polylineK θ ω Θ hΘ K = polylineθ θ ω Θ hΘ K := rfl

/-- Theorem 6.4.1 provides a break set. -/
theorem isBreakSetθ_exists (hP : PolySetupθ θ ω Θ) {K : Set ℝ²} (hK : IsPolyCapθ θ ω Θ K) :
    ∃ T, IsBreakSetθ θ ω Θ hP.nonempty K T := by
  obtain ⟨T, h1, h2, h3, h4⟩ := (thm641 hP hK).2.2.2.2.2.2.2.2.2.2.2
  exact ⟨T, h1, h2, h3, h4⟩

theorem isBreakSetθ_epsilon (hP : PolySetupθ θ ω Θ) {K : Set ℝ²} (hK : IsPolyCapθ θ ω Θ K) :
    IsBreakSetθ θ ω Θ hP.nonempty K (Classical.epsilon (IsBreakSetθ θ ω Θ hP.nonempty K)) :=
  Classical.epsilon_spec (isBreakSetθ_exists hP hK)

theorem mem_consecPairs {T : Finset ℝ} {a b : ℝ} :
    (a, b) ∈ consecPairs T ↔ a ∈ T ∧ b ∈ T ∧ a < b ∧ ∀ c ∈ T, c ∉ Ioo a b := by
  classical
  simp [consecPairs, and_assoc]

/-- The open intervals between consecutive points are pairwise disjoint. -/
theorem consecPairs_pairwiseDisjoint (T : Finset ℝ) (F : Finset (ℝ × ℝ))
    (hF : F ⊆ consecPairs T) :
    (F : Set (ℝ × ℝ)).PairwiseDisjoint fun ab => Ioo ab.1 ab.2 := by
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' hne
  obtain ⟨ha, hb, hlt, hc⟩ := mem_consecPairs.1 (hF hab)
  obtain ⟨ha', hb', hlt', hc'⟩ := mem_consecPairs.1 (hF hab')
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨hx1, hx2⟩ ⟨hx1', hx2'⟩
  simp only at hx1 hx2 hx1' hx2'
  rcases lt_trichotomy a a' with h | h | h
  · exact hc a' ha' ⟨h, by linarith⟩
  · subst h
    rcases lt_trichotomy b b' with h' | h' | h'
    · exact hc' b hb ⟨hlt, h'⟩
    · exact hne (by rw [h'])
    · exact hc b' hb' ⟨hlt', h'⟩
  · exact hc' a ha ⟨h, by linarith⟩

/-- A point of `p_K` on a line `ℓ(φ, c)` with `sin φ > 0`. -/
lemma polyRoof_eq_lineFn_of_piece {hΘ : Θ.Nonempty} {K : Set ℝ²} {a b x φ c : ℝ}
    (hs : 0 < sin φ) (hVL : cornerL θ ω K 0 ≤ a) (hVR : b ≤ cornerR θ K 0)
    (hsub : polyPieceθ θ ω Θ hΘ K a b ⊆ line φ c) (hx : x ∈ Icc a b) :
    polyRoof θ ω Θ hΘ K x = lineFn φ c x := by
  have hmem : polyPtθ θ ω Θ hΘ K x ∈ polyPieceθ θ ω Θ hΘ K a b := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [polyPtθ]
      simp only [Matrix.cons_val_zero]
      exact ⟨hVL.trans hx.1, hx.2.trans hVR⟩
    · simp [polyPtθ]
    · simpa [polyPtθ] using hx
  have := (inner_u_eq_iff_lineFn hs c _).1 (hsub hmem)
  simpa [polyPtθ] using this

/-- The length of a segment of `p_K` on a line with normal `φ`, `sin φ > 0`, over `[a, b]`, is
`(b − a) / sin φ`. -/
lemma dist_polyPtθ {hΘ : Θ.Nonempty} {K : Set ℝ²} {a b φ c : ℝ} (hs : 0 < sin φ) (hab : a ≤ b)
    (ha : polyRoof θ ω Θ hΘ K a = lineFn φ c a) (hb : polyRoof θ ω Θ hΘ K b = lineFn φ c b) :
    dist (polyPtθ θ ω Θ hΘ K a) (polyPtθ θ ω Θ hΘ K b) = (b - a) / sin φ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [polyPtθ, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.dist_eq, sq_abs, ha, hb, lineFn]
  have hs0 : sin φ ≠ 0 := hs.ne'
  have key : (a - b) ^ 2 + ((c - a * cos φ) / sin φ - (c - b * cos φ) / sin φ) ^ 2 =
      ((b - a) / sin φ) ^ 2 := by
    field_simp
    have := sin_sq_add_cos_sq φ
    linear_combination (b - a) ^ 2 * this
  rw [key, Real.sqrt_sq (div_nonneg (by linarith) hs.le)]

/-! ## The segment sum equals `tauθ` -/

section Main

variable (hP : PolySetupθ θ ω Θ) {K : Set ℝ²}
include hP

/-- **Definition 6.4.2 = the `H¹` form.** For every break set `T` of `p_K` and `φ ∈ Θ⋄`, the
total length of the segments of `p_K` on `ℓ(φ, h_K(φ) − 1)` equals
`H¹(p_K ∩ ℓ(φ, h_K(φ) − 1))` (`tauPolyθ`). (Only the break-set property of `T` is used.) -/
theorem tauSegθ_eq_tauPolyθ {T : Finset ℝ}
    (hT : IsBreakSetθ θ ω Θ hP.nonempty K T) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    tauSegθ θ ω Θ hP.nonempty K T φ = tauPolyθ θ ω Θ hP.nonempty K φ := by
  classical
  obtain ⟨hLT, hRT, hTI, hpc⟩ := hT
  have hsφ := hP.sin_pos hφ
  set hΘ := hP.nonempty
  set h := supportFn K with hh
  set c := h φ - 1 with hc
  set VL := cornerL θ ω K 0 with hVL
  set VR := cornerR θ K 0 with hVR
  set g := polyRoof θ ω Θ hΘ K with hg
  set G := {x | g x = lineFn φ c x} with hG
  set F := (consecPairs T).filter
      (fun ab => polyPieceθ θ ω Θ hΘ K ab.1 ab.2 ⊆ line φ c) with hF
  set U := ⋃ ab ∈ F, Ioo ab.1 ab.2 with hU
  -- `p_K ∩ ℓ` lies over `[V_L, V_R] ∩ G`
  have hset : polylineθ θ ω Θ hΘ K ∩ line φ c = lineOver φ c (Icc VL VR ∩ G) := by
    ext p
    simp only [polylineθ, line, lineOver, mem_inter_iff, mem_ofPred_eq, hG,
      inner_u_eq_iff_lineFn hsφ]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, h1, h2.symm.trans h3⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨h1, h3.trans h2.symm⟩, h3⟩
  have hFsub : ∀ ab ∈ F, ab ∈ consecPairs T := fun ab hab => (Finset.mem_filter.1 hab).1
  have hFline : ∀ ab ∈ F, polyPieceθ θ ω Θ hΘ K ab.1 ab.2 ⊆ line φ c :=
    fun ab hab => (Finset.mem_filter.1 hab).2
  have hFmem : ∀ ab ∈ F, ab.1 ∈ T ∧ ab.2 ∈ T ∧ ab.1 < ab.2 ∧ ∀ c ∈ T, c ∉ Ioo ab.1 ab.2 :=
    fun ab hab => mem_consecPairs.1 (hFsub ab hab)
  -- on the segments on `ℓ`, `ϕ` is the line
  have hFeq : ∀ ab ∈ F, ∀ x ∈ Icc ab.1 ab.2, g x = lineFn φ c x := by
    intro ab hab x hx
    obtain ⟨ha, hb, -, -⟩ := hFmem ab hab
    exact polyRoof_eq_lineFn_of_piece hsφ (hTI _ ha).1 (hTI _ hb).2 (hFline ab hab) hx
  -- `U ⊆ [V_L, V_R] ∩ G ⊆ U ∪ (T ∪ tie set)`
  have hUS : U ⊆ Icc VL VR ∩ G := by
    intro x hx
    obtain ⟨ab, hab, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨ha, hb, -, -⟩ := hFmem ab hab
    exact ⟨⟨(hTI _ ha).1.trans hx.1.le, hx.2.le.trans (hTI _ hb).2⟩,
      hFeq ab hab x (Ioo_subset_Icc_self hx)⟩
  have hSU : Icc VL VR ∩ G ⊆ U ∪ ((T : Set ℝ) ∪ tieAllθ θ ω Θ h) := by
    rintro x ⟨hxI, hxG⟩
    by_cases hxT : x ∈ T
    · exact Or.inr (Or.inl hxT)
    by_cases hxt : x ∈ tieAllθ θ ω Θ h
    · exact Or.inr (Or.inr hxt)
    left
    have hLx : VL < x := lt_of_le_of_ne hxI.1 (fun he => hxT (he ▸ hLT))
    have hxR : x < VR := lt_of_le_of_ne hxI.2 (fun he => hxT (he.symm ▸ hRT))
    set Tl := T.filter (· < x) with hTl
    set Tr := T.filter (x < ·) with hTr
    have hTl_ne : Tl.Nonempty := ⟨VL, Finset.mem_filter.2 ⟨hLT, hLx⟩⟩
    have hTr_ne : Tr.Nonempty := ⟨VR, Finset.mem_filter.2 ⟨hRT, hxR⟩⟩
    set a := Tl.max' hTl_ne with ha
    set b := Tr.min' hTr_ne with hb
    have haT : a ∈ Tl := Tl.max'_mem hTl_ne
    have hbT : b ∈ Tr := Tr.min'_mem hTr_ne
    have hax : a < x := (Finset.mem_filter.1 haT).2
    have hxb : x < b := (Finset.mem_filter.1 hbT).2
    have hcons : ∀ d ∈ T, d ∉ Ioo a b := by
      rintro d hd ⟨h1, h2⟩
      rcases lt_trichotomy d x with h3 | h3 | h3
      · exact absurd (Tl.le_max' d (Finset.mem_filter.2 ⟨hd, h3⟩)) (not_le.2 h1)
      · exact hxT (h3 ▸ hd)
      · exact absurd (Tr.min'_le d (Finset.mem_filter.2 ⟨hd, h3⟩)) (not_le.2 h2)
    have haT' : a ∈ T := (Finset.mem_filter.1 haT).1
    have hbT' : b ∈ T := (Finset.mem_filter.1 hbT).1
    obtain ⟨φ', hφ', hsub⟩ := hpc a haT' b hbT' (hax.trans hxb) hcons
    have hφ'F : φ' ∈ diamondθFin θ ω Θ := mem_diamondθFin.2 hφ'
    have hx' : g x = lineFn φ' (h φ' - 1) x :=
      polyRoof_eq_lineFn_of_piece (hP.sin_pos hφ'F) (hTI _ haT').1 (hTI _ hbT').2 hsub
        ⟨hax.le, hxb.le⟩
    by_cases hφφ : φ' = φ
    · subst hφφ
      refine mem_iUnion₂.2 ⟨(a, b), Finset.mem_filter.2
        ⟨mem_consecPairs.2 ⟨haT', hbT', hax.trans hxb, hcons⟩, hsub⟩, hax, hxb⟩
    · exact absurd (hx'.symm.trans hxG) (lineFn_ne_11θ hxt hφ'F hφ hφφ)
  have hZ : ((T : Set ℝ) ∪ tieAllθ θ ω Θ h).Finite :=
    (Finset.finite_toSet T).union (tieAll_finiteθ hP h)
  have hvol : volume (Icc VL VR ∩ G) = volume U := volume_eq_of_subset_union hUS hSU hZ
  have hvolU : volume U = ∑ ab ∈ F, ENNReal.ofReal (ab.2 - ab.1) := by
    rw [hU, measure_biUnion_finset (consecPairs_pairwiseDisjoint T F hFsub)
      (fun _ _ => measurableSet_Ioo)]
    simp only [Real.volume_Ioo]
  have hnn : ∀ ab ∈ F, 0 ≤ ab.2 - ab.1 := fun ab hab => by linarith [(hFmem ab hab).2.2.1]
  -- the segment lengths
  have hdist : ∀ ab ∈ F, dist (polyPtθ θ ω Θ hΘ K ab.1) (polyPtθ θ ω Θ hΘ K ab.2) =
      (sin φ)⁻¹ * (ab.2 - ab.1) := by
    intro ab hab
    have hlt := (hFmem ab hab).2.2.1
    rw [dist_polyPtθ hsφ hlt.le (hFeq ab hab _ ⟨le_rfl, hlt.le⟩)
      (hFeq ab hab _ ⟨hlt.le, le_rfl⟩)]
    ring
  rw [tauPolyθ, ← hh, hset, hausdorffMeasure_lineOver hsφ, hvol, hvolU,
    ← ENNReal.ofReal_sum_of_nonneg hnn, ← ENNReal.ofReal_mul (inv_nonneg.2 hsφ.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hsφ.le) (Finset.sum_nonneg hnn)),
    Finset.mul_sum, tauSegθ]
  exact Finset.sum_congr rfl hdist

/-- **Definition 6.4.2 = `tauθ`.** For every polygon cap `K`, every break set `T` of its polyline
`p_K` (Theorem 6.4.1) and every `φ ∈ Θ⋄`, the total length of the segments of `p_K` on
`ℓ(φ, h_K(φ) − 1)` equals `tauθ θ ω Θ K φ`. -/
theorem tauSegθ_eq_tauθ (hK : IsPolyCapθ θ ω Θ K) {T : Finset ℝ}
    (hT : IsBreakSetθ θ ω Θ hP.nonempty K T) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    tauSegθ θ ω Θ hP.nonempty K T φ = tauθ θ ω Θ K φ := by
  rw [tauSegθ_eq_tauPolyθ hP hT hφ, tauPolyθ_eq_tauθ hP hK hφ]

/-- The printed `τ_K(φ)` of Definition 6.4.2 equals `tauθ θ ω Θ K φ` for every polygon cap `K`
and every `φ ∈ Θ⋄`. -/
theorem tauD642θ_eq_tauθ (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    tauD642θ θ ω Θ hP.nonempty K φ = tauθ θ ω Θ K φ :=
  tauSegθ_eq_tauθ hP hK (isBreakSetθ_epsilon hP hK) hφ

/-- The printed `τ_K(φ)` equals `H¹(p_K ∩ ℓ(φ, h_K(φ) − 1))` (`tauPolyθ`). -/
theorem tauD642θ_eq_tauPolyθ (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ}
    (hφ : φ ∈ diamondθFin θ ω Θ) :
    tauD642θ θ ω Θ hP.nonempty K φ = tauPolyθ θ ω Θ hP.nonempty K φ :=
  tauSegθ_eq_tauPolyθ hP (isBreakSetθ_epsilon hP hK) hφ

/-- The segment sum does not depend on the break set. -/
theorem tauSegθ_indep (hK : IsPolyCapθ θ ω Θ K) {T T' : Finset ℝ}
    (hT : IsBreakSetθ θ ω Θ hP.nonempty K T) (hT' : IsBreakSetθ θ ω Θ hP.nonempty K T')
    {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    tauSegθ θ ω Θ hP.nonempty K T φ = tauSegθ θ ω Θ hP.nonempty K T' φ := by
  rw [tauSegθ_eq_tauθ hP hK hT hφ, tauSegθ_eq_tauθ hP hK hT' hφ]

/-- **Definition 6.4.2** (balance). `IsBalancedθ` is the printed balance condition:
`σ_K({φ}) = τ_K(φ)` for every `φ ∈ Θ⋄`, with `τ_K` the total length of the segments of `p_K`
on `ℓ(φ, h_K(φ) − 1)`. -/
theorem isBalancedθ_iff_tauD642θ (hK : IsPolyCapθ θ ω Θ K) :
    IsBalancedθ θ ω Θ K ↔
      ∀ φ ∈ diamondθFin θ ω Θ, edgeLength K φ = tauD642θ θ ω Θ hP.nonempty K φ := by
  refine forall₂_congr fun φ hφ => ?_
  rw [tauD642θ_eq_tauθ hP hK hφ]

/-- **Definition 6.4.2** (balance), for any break set `T` of `p_K`. -/
theorem isBalancedθ_iff_tauSegθ (hK : IsPolyCapθ θ ω Θ K) {T : Finset ℝ}
    (hT : IsBreakSetθ θ ω Θ hP.nonempty K T) :
    IsBalancedθ θ ω Θ K ↔
      ∀ φ ∈ diamondθFin θ ω Θ, edgeLength K φ = tauSegθ θ ω Θ hP.nonempty K T φ := by
  refine forall₂_congr fun φ hφ => ?_
  rw [tauSegθ_eq_tauθ hP hK hT hφ]

/-- The defect of Lemma 6.5.1, `d_K(φ) = σ_K({φ}) − τ_K(φ)`, with the printed `τ_K`. -/
theorem defectθ_eq_tauD642θ (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    defectθ θ ω Θ K φ = edgeLength K φ - tauD642θ θ ω Θ hP.nonempty K φ := by
  rw [defectθ, tauD642θ_eq_tauθ hP hK hφ]

/-- **Lemma 6.4.3**, as printed (both parts, part (2) as a real identity), with `τ_K` the
printed quantity of Definition 6.4.2: the total length of the segments of the polyline `p_K` of
Theorem 6.4.1 on `ℓ(φ, h_K(φ) − 1)`. -/
theorem lemma643_D642 (hK : IsPolyCapθ θ ω Θ K) :
    (∀ t ∈ Θ,
      (Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩
          line (al θ t) (supportFn K (al θ t) - 1)) =
        ENNReal.ofReal (tauD642θ θ ω Θ hP.nonempty K (al θ t)) ∧
      ((frontier (polyNicheθ θ ω Θ K) ∩ line (al θ t) (supportFn K (al θ t) - 1)) \
        {p | ∃ l : ℝ, 0 ≤ l ∧ p = innerC θ K t - l • v (al θ t)}).Finite) ∧
      (Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩
          line (be t) (supportFn K (be t) - 1)) =
        ENNReal.ofReal (tauD642θ θ ω Θ hP.nonempty K (be t)) ∧
      ((frontier (polyNicheθ θ ω Θ K) ∩ line (be t) (supportFn K (be t) - 1)) \
        {p | ∃ l : ℝ, 0 ≤ l ∧ p = innerC θ K t + l • v (be t)}).Finite)) ∧
    (∀ φ ∈ fanθFin θ ω,
      Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) =
          Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩ line φ 0) ∧
        Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) ≠ ⊤ ∧
        (Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0)).toReal =
          edgeLength K (φ + π) - tauD642θ θ ω Θ hP.nonempty K φ ∧
        0 ≤ tauD642θ θ ω Θ hP.nonempty K φ ∧
        tauD642θ θ ω Θ hP.nonempty K φ ≤ edgeLength K (φ + π)) := by
  obtain ⟨h1, h2⟩ := lemma643_real hP hK
  refine ⟨fun t ht => ?_, fun φ hφF => ?_⟩
  · rw [tauD642θ_eq_tauPolyθ hP hK (al_mem_diamondθFin ht),
      tauD642θ_eq_tauPolyθ hP hK (be_mem_diamondθFin ht)]
    exact h1 t ht
  · rw [tauD642θ_eq_tauPolyθ hP hK (mem_diamondθFin_of_fan hφF)]
    exact h2 φ hφF

end Main

end AngledSofa.Paper
