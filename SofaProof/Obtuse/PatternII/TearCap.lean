import SofaProof.Obtuse.PatternII.Visits
import SofaProof.Teardrop.AreaSlice

/-!
# Pattern II: the teardrop cap (Proposition 17.6.1)

* `dataA_teardrop`, `dataB_teardrop`: the data of `T_θ` are `a_T = e₁ · A = e₁ · q + 1` and
  `b_T = e₂ · C = e₂ · q + 1` (Proposition 17.6.1, the contact relations).
* `qII_capT`: `q_{K_T} = q`, the corner path of the teardrop (Proposition 17.6.1(a)).
* `teardrop_subset_capT_sdiff`: `T_θ ⊆ K_T ∖ N(K_T)` (Proposition 17.6.1(d), first half).
* `prop1761d_of`: Proposition 17.6.1(d) from `TearCapCover`, the second half: every point of
  `K_T ∖ T_θ` lies in an open wedge `W(t, q(t))` with `0 < t < γ`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

theorem A_mem_teardrop (θ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    Teardrop.A θ t ∈ teardrop θ :=
  subset_convexHull ℝ _ (Or.inl (Or.inl ⟨t, ht, rfl⟩))

theorem C_mem_teardrop (θ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    Teardrop.C θ t ∈ teardrop θ :=
  subset_convexHull ℝ _ (Or.inl (Or.inr ⟨t, ht, rfl⟩))

variable {θ : ℝ}

theorem bdd_teardrop (h : Teardrop.Angle θ) :
    ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' teardrop θ) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' teardrop θ) :=
  bdd_of_LII fun _ ht => ⟨_, fun _ hz => (teardrop_subset_LII h ht hz).2⟩

theorem teardrop_subset_Hc (h : Teardrop.Angle θ) : teardrop θ ⊆ Hc := fun _ hz =>
  (teardrop_subset_LII h ⟨le_rfl, h.gamma_pos.le⟩ hz).1

/-- The datum `a_T(t) = e₁ · A(t) = e₁ · q(t) + 1` (Proposition 17.6.1). -/
theorem dataA_teardrop (h : Teardrop.Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    dataA (teardrop θ) θ t = ⟪Teardrop.q θ t, e1 θ t⟫ + 1 := by
  refine le_antisymm (csSup_le ⟨_, _, A_mem_teardrop θ ht, rfl⟩ ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    have := (mem_LII_iff.1 (teardrop_subset_LII h ht hz).2).1
    rw [inner_sub_left] at this
    simp only; linarith
  · have hA := le_dataA (bdd_teardrop h t ht).1 (A_mem_teardrop θ ht)
    have h1 := h.W1_A_self t
    have : ⟪Teardrop.A θ t - Teardrop.q θ t, e1 θ t⟫ = 1 := by
      rw [inner_sub_e1_eq_W1, ← h1, Teardrop.A_eq]; simp
    rw [inner_sub_left] at this
    linarith

/-- The datum `b_T(t) = e₂ · C(t) = e₂ · q(t) + 1` (Proposition 17.6.1). -/
theorem dataB_teardrop (h : Teardrop.Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    dataB (teardrop θ) t = ⟪Teardrop.q θ t, e2 t⟫ + 1 := by
  refine le_antisymm (csSup_le ⟨_, _, C_mem_teardrop θ ht, rfl⟩ ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    have := (mem_LII_iff.1 (teardrop_subset_LII h ht hz).2).2.1
    rw [inner_sub_left] at this
    simp only; linarith
  · have hC := le_dataB (bdd_teardrop h t ht).2 (C_mem_teardrop θ ht)
    have h1 := h.W2_C_self t
    have : ⟪Teardrop.C θ t - Teardrop.q θ t, e2 t⟫ = 1 := by
      rw [inner_sub_e2_eq_W2, ← h1, Teardrop.C_eq]; simp
    rw [inner_sub_left] at this
    linarith

/-- The teardrop cap has the data of the teardrop (Lemma 17.1.3(b)). -/
theorem dataA_capT (h : Teardrop.Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    dataA (capT θ) θ t = dataA (teardrop θ) θ t :=
  dataA_capII ⟨0, Teardrop.zero_mem_teardrop h.gamma_pos.le⟩ (teardrop_subset_Hc h)
    (bdd_teardrop h) ht

theorem dataB_capT (h : Teardrop.Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    dataB (capT θ) t = dataB (teardrop θ) t :=
  dataB_capII ⟨0, Teardrop.zero_mem_teardrop h.gamma_pos.le⟩ (teardrop_subset_Hc h)
    (bdd_teardrop h) ht

/-- **Proposition 17.6.1(a)**: `q_{K_T} = q` on `[0, γ]`. -/
theorem qII_capT (h : Teardrop.Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    qII (capT θ) θ t = Teardrop.q θ t := by
  have hs := h.sin_pos.ne'
  have hc := (one_add_cos_pos (by linarith [pi_pos, h.ge]) h.lt).ne'
  refine eq_of_inner_e1_e2 hs (t := t) ?_ ?_
  · rw [inner_qII_e1 hs hc, dataA_capT h ht, dataA_teardrop h ht]; ring
  · rw [inner_qII_e2 hs hc, dataB_capT h ht, dataB_teardrop h ht]; ring

/-- **Proposition 17.6.1(d)**, first half: `T_θ ⊆ K_T ∖ N(K_T)`. -/
theorem teardrop_subset_capT_sdiff (h : Teardrop.Angle θ) :
    teardrop θ ⊆ capT θ \ nicheII (capT θ) θ := by
  have hs := h.sin_pos
  have hc := (one_add_cos_pos (by linarith [pi_pos, h.ge]) h.lt).ne'
  exact subset_capII_sdiff_nicheII hs hc ⟨0, Teardrop.zero_mem_teardrop h.gamma_pos.le⟩
    (teardrop_subset_Hc h) fun t ht => ⟨_, fun z hz => (teardrop_subset_LII h ht hz).2⟩

/-- **Proposition 17.6.1(a), (d)**, the covering half (track U2b): for `π/2 < θ < π`, every
point of `K_T ∖ T_θ` lies in an open wedge `W(t, q(t))` at an interior time `0 < t < γ`. The
proof in the paper writes such a point as `q(t) − (r, 0)` with `r > 0`, using the boundary
structure of `K_T`, and handles the two horizontal edges by a one-sided argument. -/
def TearCapCover : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ z ∈ capT θ, z ∉ teardrop θ →
    ∃ t ∈ Ioo 0 (π - θ), z ∈ WII θ t (Teardrop.q θ t)

/-- **Proposition 17.6.1(d)** from its covering half. -/
theorem prop1761d_of (hcov : TearCapCover) : Prop1761d := by
  intro θ h0 h1
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  refine (Subset.antisymm ?_ (teardrop_subset_capT_sdiff h))
  rintro z ⟨hz, hzN⟩
  by_contra hzT
  obtain ⟨t, ht, hW⟩ := hcov θ h0 h1 z hz hzT
  refine hzN ⟨hz.1, mem_iUnion₂.2 ⟨t, ht, ?_⟩⟩
  rwa [qII_capT h (Ioo_subset_Icc_self ht)]

/-! ## The covering half at interior heights -/

theorem mem_capT_W1_le (h : Teardrop.Angle θ) {z : ℝ²} (hz : z ∈ capT θ) {t : ℝ}
    (ht : t ∈ Icc 0 (π - θ)) : Teardrop.W1 θ t (z 0) (z 1) ≤ 1 := by
  have := (capII_subset_halfplanes ht hz).1
  rw [dataA_teardrop h ht] at this
  rw [← inner_sub_e1_eq_W1, inner_sub_left]; linarith

theorem mem_capT_W2_le (h : Teardrop.Angle θ) {z : ℝ²} (hz : z ∈ capT θ) {t : ℝ}
    (ht : t ∈ Icc 0 (π - θ)) : Teardrop.W2 θ t (z 0) (z 1) ≤ 1 := by
  have := (capII_subset_halfplanes ht hz).2
  rw [dataB_teardrop h ht] at this
  rw [← inner_sub_e2_eq_W2, inner_sub_left]; linarith

/-- **Proposition 17.6.1(d)**, covering half, at heights `|z₂| < 1/2`: a point of `K_T` that is
not in `T_θ` lies to the left of the corner path, hence in the wedge `W(t, q(t))` at the
interior time `t` where `q₂(t) = z₂` (proof of Proposition 17.6.1(d)). -/
theorem tearCapCover_interior (h : Teardrop.Angle θ) {z : ℝ²} (hz : z ∈ capT θ)
    (hzT : z ∉ teardrop θ) (hy : |z 1| < 1 / 2) :
    ∃ t ∈ Ioo 0 (π - θ), z ∈ WII θ t (Teardrop.q θ t) := by
  obtain ⟨hyl, hyr⟩ := abs_lt.1 hy
  have hy' : z 1 ∈ Ioo (-1 / 2) (1 / 2) := ⟨by linarith, hyr⟩
  have hzeq : z = !₂[z 0, z 1] := by ext i; fin_cases i <;> simp
  have hslice : z 0 ∉ Icc (Teardrop.xL θ (z 1)) (Teardrop.xR θ (z 1)) := by
    rw [← h.slice_eq hy']
    intro hm
    exact hzT (hzeq ▸ hm)
  rw [mem_Icc, not_and_or, not_le, not_le] at hslice
  rcases hslice with hL | hR
  · -- left of the corner path
    obtain ⟨hu, hqy⟩ := h.uq_spec (y := z 1) ⟨hy'.1.le, hy'.2.le⟩
    set u := Teardrop.uq θ (z 1)
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun he => by
      rw [← he, Teardrop.qy_zero] at hqy; linarith
    have hu1 : u < π - θ := lt_of_le_of_ne hu.2 fun he => by
      rw [he, h.qy_end] at hqy; linarith
    have s1 : 0 < sin (θ + u) := sin_pos_of_pos_of_lt_pi (by linarith [h.ge, pi_pos])
      (by linarith)
    have s2 : 0 < sin u := sin_pos_of_pos_of_lt_pi hu0 (by linarith [h.ge])
    have hx : z 0 - Teardrop.qx θ u < 0 := by
      have : Teardrop.xL θ (z 1) = Teardrop.qx θ u := rfl
      linarith
    refine ⟨u, ⟨hu0, hu1⟩, ?_, ?_⟩
    · rw [inner_sub_e1_eq_W1]; unfold Teardrop.W1
      rw [hqy, sub_self, mul_zero, sub_zero]; exact mul_neg_of_pos_of_neg s1 hx
    · rw [inner_sub_e2_eq_W2]; unfold Teardrop.W2
      rw [hqy, sub_self, mul_zero, sub_zero]; exact mul_neg_of_pos_of_neg s2 hx
  · -- right of the walls: impossible in `K_T`
    exfalso
    by_cases h0 : 0 ≤ z 1
    · obtain ⟨ht, hAy⟩ := h.uA_spec (y := z 1) ⟨h0, hy'.2.le⟩
      set t := Teardrop.uA θ (z 1)
      have ht1 : t < π - θ := lt_of_le_of_ne ht.2 fun he => by
        rw [he, Teardrop.Angle.Ay_end h] at hAy; linarith
      have s1 : 0 < sin (θ + t) := sin_pos_of_pos_of_lt_pi (by linarith [h.ge, pi_pos, ht.1])
        (by linarith)
      have hxR : Teardrop.xR θ (z 1) = Teardrop.Ax θ t := by rw [Teardrop.xR, if_pos h0]
      have hW := mem_capT_W1_le h hz ht
      have hself := h.W1_A_self t
      unfold Teardrop.W1 at hW hself
      rw [hAy] at hself
      rw [hxR] at hR
      nlinarith
    · rw [not_le] at h0
      obtain ⟨ht, hCy⟩ := h.uC_spec (y := z 1) ⟨hy'.1.le, h0.le⟩
      set t := Teardrop.uC θ (z 1)
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun he => by
        rw [← he, Teardrop.Angle.Cy_zero h] at hCy; linarith
      have s2 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [h.ge, ht.2])
      have hxR : Teardrop.xR θ (z 1) = Teardrop.Cx θ t := by rw [Teardrop.xR, if_neg (not_le.2 h0)]
      have hW := mem_capT_W2_le h hz ht
      have hself := h.W2_C_self t
      unfold Teardrop.W2 at hW hself
      rw [hCy] at hself
      rw [hxR] at hR
      nlinarith

/-- **Proposition 17.6.1(d)**, covering half on the two horizontal edges (track U2b): for
`π/2 < θ < π`, every point of `K_T ∖ T_θ` on a line `z₂ = ±1/2` lies in an open wedge
`W(t, q(t))`, `0 < t < γ` (the one-sided argument at the end of the proof of
Proposition 17.6.1(d)). -/
def TearCapEdges : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ z ∈ capT θ, z ∉ teardrop θ → |z 1| = 1 / 2 →
    ∃ t ∈ Ioo 0 (π - θ), z ∈ WII θ t (Teardrop.q θ t)

theorem tearCapCover_of (hE : TearCapEdges) : TearCapCover := by
  intro θ h0 h1 z hz hzT
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have habs : |z 1| ≤ 1 / 2 := abs_le.2 hz.1
  rcases habs.lt_or_eq with hlt | heq
  · exact tearCapCover_interior h hz hzT hlt
  · exact hE θ h0 h1 z hz hzT heq

/-! ## The two horizontal edges -/

theorem continuous_qx'' (θ : ℝ) : Continuous (Teardrop.qx θ) :=
  continuous_iff_continuousAt.2 fun t => (Teardrop.hasDerivAt_qx θ t).continuousAt

theorem continuous_qy'' (θ : ℝ) : Continuous (Teardrop.qy θ) :=
  continuous_iff_continuousAt.2 fun t => (Teardrop.hasDerivAt_qy θ t).continuousAt

/-- On each edge, the teardrop contains the segment from the corner path to the arc. -/
theorem teardrop_top_le (h : Teardrop.Angle θ) {x : ℝ} (hz : !₂[x, 1 / 2] ∈ teardrop θ) :
    Teardrop.qx θ 0 ≤ x := by
  have := h.xL_le hz
  rwa [Teardrop.xL, show (1 : ℝ) / 2 = Teardrop.qy θ 0 from (Teardrop.qy_zero θ).symm,
    h.uq_qy ⟨le_rfl, h.gamma_pos.le⟩] at this

theorem teardrop_bot_le (h : Teardrop.Angle θ) {x : ℝ} (hz : !₂[x, -(1 / 2)] ∈ teardrop θ) :
    Teardrop.qx θ (π - θ) ≤ x := by
  have := h.xL_le hz
  rwa [Teardrop.xL, show -((1 : ℝ) / 2) = Teardrop.qy θ (π - θ) by rw [h.qy_end]; ring,
    h.uq_qy ⟨h.gamma_pos.le, le_rfl⟩] at this

/-- **Proposition 17.6.1(a)**, the right side of `K_T` on the two edges (track U2b): for
`π/2 < θ < π`, the points of `K_T` on the line `z₂ = 1/2` lie weakly left of `A(γ)`, and those
on `z₂ = −1/2` weakly left of `C(0)`. (In the paper: the boundary of `K_T` is that of `T_θ` with
the corner path replaced by two half-lines; a second-order estimate at the arc ends.) -/
def TearCapRight : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ z ∈ capT θ,
    (z 1 = 1 / 2 → z 0 ≤ Teardrop.Ax θ (π - θ)) ∧ (z 1 = -(1 / 2) → z 0 ≤ Teardrop.Cx θ 0)

/-- The covering half on the edges, from `TearCapRight` (the one-sided argument of the proof
of Proposition 17.6.1(d)). -/
theorem tearCapEdges_of (hR : TearCapRight) : TearCapEdges := by
  intro θ h0 h1 z hz hzT hy
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hγ := h.gamma_pos
  have hzeq : z = !₂[z 0, z 1] := by ext i; fin_cases i <;> simp
  have hcx := continuous_qx'' θ
  have hcy := continuous_qy'' θ
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hy with htop | hbot
  · -- top edge: `z` lies left of `q(0)`
    have hx : z 0 < Teardrop.qx θ 0 := by
      by_contra hc
      rw [not_lt] at hc
      have hA := h.A_mem_teardrop ⟨hγ.le, le_rfl⟩
      rw [h.Ay_end] at hA
      have hq := h.q_mem_teardrop ⟨le_rfl, hγ.le⟩
      rw [Teardrop.qy_zero] at hq
      apply hzT
      rw [hzeq, htop]
      exact Teardrop.mem_of_horizontal (convex_convexHull ℝ _) hq hA hc
        ((hR θ h0 h1 z hz).1 htop)
    -- near `t = 0⁺` both wall functions are negative
    have hf : Continuous fun t => Teardrop.W1 θ t (z 0) (1 / 2) := by
      unfold Teardrop.W1; fun_prop
    have hf0 : Teardrop.W1 θ 0 (z 0) (1 / 2) < 0 := by
      unfold Teardrop.W1
      rw [add_zero, Teardrop.qy_zero, sub_self, mul_zero, sub_zero]
      exact mul_neg_of_pos_of_neg h.sin_pos (by linarith)
    have hev := ((hf.tendsto 0).eventually (gt_mem_nhds hf0)).and
      ((hcx.tendsto 0).eventually (lt_mem_nhds hx))
    obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min δ (min (π - θ) (π / 2)) / 2
    have hm : 0 < min δ (min (π - θ) (π / 2)) := lt_min hδ (lt_min hγ (by positivity))
    have ht0 : 0 < t := by positivity
    have htδ : t < δ := by
      have := min_le_left δ (min (π - θ) (π / 2)); simp only [t]; linarith
    have htγ : t < π - θ := by
      have := (min_le_right δ _).trans (min_le_left (π - θ) (π / 2)); simp only [t]; linarith
    have htπ : t < π / 2 := by
      have := (min_le_right δ _).trans (min_le_right (π - θ) (π / 2)); simp only [t]; linarith
    obtain ⟨hW1, hqx⟩ := hδP (show dist t 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ)
    have hqy : Teardrop.qy θ t < 1 / 2 := by
      have := h.strictAntiOn_qy ⟨le_rfl, hγ.le⟩ ⟨ht0.le, htγ.le⟩ ht0
      rwa [Teardrop.qy_zero] at this
    refine ⟨t, ⟨ht0, htγ⟩, ?_, ?_⟩
    · rw [inner_sub_e1_eq_W1, htop]; exact hW1
    · rw [inner_sub_e2_eq_W2, htop]; unfold Teardrop.W2
      have s2 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
      have c2 : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, htπ⟩
      nlinarith [mul_pos s2 (show 0 < Teardrop.qx θ t - z 0 by linarith),
        mul_pos c2 (show 0 < 1 / 2 - Teardrop.qy θ t by linarith)]
  · -- bottom edge: `z` lies left of `q(γ)`
    have hx : z 0 < Teardrop.qx θ (π - θ) := by
      by_contra hc
      rw [not_lt] at hc
      have hC := h.C_mem_teardrop ⟨le_rfl, hγ.le⟩
      rw [h.Cy_zero] at hC
      have hq := h.q_mem_teardrop ⟨hγ.le, le_rfl⟩
      rw [h.qy_end] at hq
      apply hzT
      rw [hzeq, hbot]
      have e : (-1 / 2 : ℝ) = -(1 / 2) := by ring
      rw [e] at hC hq
      exact Teardrop.mem_of_horizontal (convex_convexHull ℝ _) hq hC hc
        ((hR θ h0 h1 z hz).2 hbot)
    have hf : Continuous fun t => Teardrop.W2 θ t (z 0) (-(1 / 2)) := by
      unfold Teardrop.W2; fun_prop
    have hf0 : Teardrop.W2 θ (π - θ) (z 0) (-(1 / 2)) < 0 := by
      unfold Teardrop.W2
      rw [h.qy_end, show -(1 / 2 : ℝ) - -1 / 2 = 0 by ring, mul_zero, sub_zero]
      exact mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi hγ (by linarith [h.ge, pi_pos]))
        (by linarith)
    have hev := ((hf.tendsto (π - θ)).eventually (gt_mem_nhds hf0)).and
      ((hcx.tendsto (π - θ)).eventually (lt_mem_nhds hx))
    obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
    set t := π - θ - min δ (π - θ) / 2
    have hm : 0 < min δ (π - θ) := lt_min hδ hγ
    have hmδ := min_le_left δ (π - θ)
    have hmγ := min_le_right δ (π - θ)
    have ht0 : 0 < t := by simp only [t]; linarith
    have htγ : t < π - θ := by simp only [t]; linarith
    obtain ⟨hW2, hqx⟩ := hδP (show dist t (π - θ) < δ by
      rw [Real.dist_eq, abs_lt]; simp only [t]; constructor <;> linarith)
    have hqy : -(1 / 2) < Teardrop.qy θ t := by
      have := h.strictAntiOn_qy ⟨ht0.le, htγ.le⟩ ⟨hγ.le, le_rfl⟩ htγ
      rw [h.qy_end] at this; linarith
    refine ⟨t, ⟨ht0, htγ⟩, ?_, ?_⟩
    · rw [inner_sub_e1_eq_W1, hbot]; unfold Teardrop.W1
      have s1 : 0 < sin (θ + t) := sin_pos_of_pos_of_lt_pi (by linarith [h.ge, pi_pos])
        (by linarith)
      have c1 : cos (θ + t) < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith [h.ge])
        (by linarith [pi_pos])
      nlinarith [mul_pos s1 (show 0 < Teardrop.qx θ t - z 0 by linarith),
        mul_pos (neg_pos.2 c1) (show 0 < Teardrop.qy θ t + 1 / 2 by linarith)]
    · rw [inner_sub_e2_eq_W2, hbot]; exact hW2

/-- **Proposition 17.6.1(d)** from `TearCapRight`. -/
theorem prop1761d_of_right (hR : TearCapRight) : Prop1761d :=
  prop1761d_of (tearCapCover_of (tearCapEdges_of hR))

/-- **`TearCapRight`**: the right side of `K_T` on the edges. If `z ∈ K_T` lies on the top line
right of `A(γ)`, then for `t < γ` near `γ` it lies beyond the wall `e₁(t)` through `A(t)`,
since `A₂(t) ≤ 1/2`; symmetrically on the bottom line with the wall `e₂(t)` through `C(t)`. -/
theorem tearCapRight : TearCapRight := by
  intro θ h0 h1 z hz
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hγ := h.gamma_pos
  have hcAx : Continuous (Teardrop.Ax θ) :=
    continuous_iff_continuousAt.2 fun t => (Teardrop.hasDerivAt_Ax θ t).continuousAt
  have hcCx : Continuous (Teardrop.Cx θ) :=
    continuous_iff_continuousAt.2 fun t => (Teardrop.hasDerivAt_Cx θ t).continuousAt
  constructor
  · intro htop
    by_contra hc
    rw [not_le] at hc
    obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1
      ((hcAx.tendsto (π - θ)).eventually (gt_mem_nhds hc))
    set m := min δ (min (π - θ) (π / 2))
    have hm : 0 < m := lt_min hδ (lt_min hγ (by positivity))
    have hm1 := min_le_left δ (min (π - θ) (π / 2))
    have hm2 := (min_le_right δ _).trans (min_le_left (π - θ) (π / 2))
    have hm3 := (min_le_right δ _).trans (min_le_right (π - θ) (π / 2))
    set t := π - θ - m / 2
    have ht : t ∈ Icc 0 (π - θ) := ⟨by simp only [t]; linarith, by simp only [t]; linarith⟩
    have hAx := hδP (show dist t (π - θ) < δ by
      rw [Real.dist_eq, abs_lt]; simp only [t]; constructor <;> linarith)
    have hW := mem_capT_W1_le h hz ht
    have hself := h.W1_A_self t
    have hAy : Teardrop.Ay θ t ≤ 1 / 2 := by
      have := h.strictMonoOn_Ay.monotoneOn ht ⟨hγ.le, le_rfl⟩ ht.2
      rwa [h.Ay_end] at this
    have s1 : 0 < sin (θ + t) := sin_pos_of_pos_of_lt_pi (by linarith [h.ge, pi_pos, ht.1])
      (by simp only [t]; linarith)
    have c1 : 0 ≤ -cos (θ + t) := by
      have : cos (θ + t) = -cos (m / 2) := by
        rw [show θ + t = π - m / 2 by simp only [t]; ring, cos_pi_sub]
      rw [this, neg_neg]
      exact (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
    unfold Teardrop.W1 at hW hself
    rw [htop] at hW
    nlinarith [mul_pos s1 (show 0 < z 0 - Teardrop.Ax θ t by linarith),
      mul_nonneg c1 (show 0 ≤ 1 / 2 - Teardrop.Ay θ t by linarith)]
  · intro hbot
    by_contra hc
    rw [not_le] at hc
    obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1
      ((hcCx.tendsto 0).eventually (gt_mem_nhds hc))
    set m := min δ (min (π - θ) (π / 2))
    have hm : 0 < m := lt_min hδ (lt_min hγ (by positivity))
    have hm1 := min_le_left δ (min (π - θ) (π / 2))
    have hm2 := (min_le_right δ _).trans (min_le_left (π - θ) (π / 2))
    have hm3 := (min_le_right δ _).trans (min_le_right (π - θ) (π / 2))
    set t := m / 2
    have ht : t ∈ Icc 0 (π - θ) := ⟨by simp only [t]; linarith, by simp only [t]; linarith⟩
    have hCx := hδP (show dist t 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_lt]; simp only [t]; constructor <;> linarith)
    have hW := mem_capT_W2_le h hz ht
    have hself := h.W2_C_self t
    have hCy : -1 / 2 ≤ Teardrop.Cy θ t := by
      have := h.strictMonoOn_Cy.monotoneOn ⟨le_rfl, hγ.le⟩ ht ht.1
      rwa [h.Cy_zero] at this
    have s2 : 0 < sin t := sin_pos_of_pos_of_lt_pi (by simp only [t]; linarith)
      (by simp only [t]; linarith [pi_pos])
    have c2 : 0 < cos t := cos_pos_of_mem_Ioo ⟨by simp only [t]; linarith,
      by simp only [t]; linarith⟩
    unfold Teardrop.W2 at hW hself
    rw [hbot] at hW
    nlinarith [mul_pos s2 (show 0 < z 0 - Teardrop.Cx θ t by linarith),
      mul_nonneg c2.le (show 0 ≤ 1 / 2 + Teardrop.Cy θ t by linarith)]

/-- **`TearCapEdges`** (proved). -/
theorem tearCapEdges : TearCapEdges := tearCapEdges_of tearCapRight

/-- **Proposition 17.6.1(d)** (proved): `K_T ∖ N(K_T) = T_θ`. -/
theorem prop1761d : Prop1761d := prop1761d_of_right tearCapRight

end AngledSofa.Obtuse
