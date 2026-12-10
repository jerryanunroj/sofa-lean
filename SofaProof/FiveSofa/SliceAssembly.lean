import SofaProof.FiveSofa.Connected

/-!
# Connectedness of a sofa from its horizontal slices (Proposition 13.3.5, topology)

For an obtuse turn the wedges `W(t)` do not contain the downward vertical direction, so the
vertical-segment argument of the acute case (`Setup.isConnected_sofa`) does not apply.  Following
Lemma 8.5.5 ("The region swept by the wedges") we use horizontal slices instead.

* `inWedge_iff`: the wedge `W(t)` in coordinates relative to the inner corner `q(t)`; in
  particular every point of `W(t)` lies strictly below `q(t)` (`lt_Q2_of_inWedge`, Lemma 13.2.6,
  "Shape of a wedge").
* `wedgeSlice θ f y`, the union of the wedges at height `y`: for `y ≥ 0` it is the union of the
  open slices `(L_t(y), R_t(y))`, `0 < t < θ` (`wedgeSlice_eq`); it is preconnected when the
  times with apex above `y` form an interval (`isPreconnected_wedgeSlice`), and then it is the
  open interval between any two points `l < r` of its closure that it avoids
  (`eq_Ioo_of_mem_closure`).  This is Lemma 8.5.5 ("The region swept by the wedges").
* `isConnected_of_slices`: if at each height `0 ≤ y ≤ H` the union of the wedges is the open
  interval between the points `(σ_L(y), y)`, `(σ_R(y), y)` of two preconnected arcs `Γ_L`, `Γ_R`
  that meet at height `H`, no wedge reaches height `H`, and the arcs lie in a rectangle
  `[a, b] × [0, 1]` contained in the cap and miss the wedges, then the sofa `sofaOfArm θ f` is
  connected.  This is the topological half of Proposition 13.3.5 (Assembly), without the
  Jordan curve theorem: every point of the sofa is joined to `Γ_L ∪ Γ_R` by a horizontal
  segment, followed (above `H`) by a vertical one.
* `isConnected_of_sweep`: the same, with the slice description derived from Lemma 8.5.5.

Nothing here assumes `θ < π / 2`.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set

variable {θ : ℝ} {f : ℝ → ℝ}

/-- The wedge at time `t` relative to the inner corner `q(t)`. -/
theorem inWedge_iff (hs : sin θ ≠ 0) (t x y : ℝ) :
    InWedge θ f t x y ↔
      (x - Q1 θ f t) * sin (θ - t) + (y - Q2 θ f t) * cos (θ - t) < 0 ∧
        -((x - Q1 θ f t) * sin t) + (y - Q2 θ f t) * cos t < 0 := by
  rw [InWedge, aval_sub θ f t x y (Q1 θ f t) (Q2 θ f t), aval_Q_self hs,
    bval_sub θ f t x y (Q1 θ f t) (Q2 θ f t), bval_Q_self]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Every point of a wedge lies strictly below its apex** (Lemma 13.2.6), for
`0 < θ < π` and `t ∈ [0, θ]`. -/
theorem lt_Q2_of_inWedge (h0 : 0 < θ) (hπ : θ < π) {t x y : ℝ} (ht : t ∈ Icc 0 θ)
    (hw : InWedge θ f t x y) : y < Q2 θ f t := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  obtain ⟨h1, h2⟩ := (inWedge_iff hs.ne' t x y).mp hw
  have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
  have hsθt : 0 ≤ sin (θ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
    (by linarith [ht.1])
  set A := x - Q1 θ f t
  set B := y - Q2 θ f t
  have e : B * sin θ = sin t * (A * sin (θ - t) + B * cos (θ - t)) +
      sin (θ - t) * (-(A * sin t) + B * cos t) := by
    have : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
      rw [← sin_add]; ring_nf
    rw [this]; ring
  have hB : B * sin θ < 0 := by
    rcases eq_or_lt_of_le hst with h | h
    · have e2 : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
        rw [← sin_add]; ring_nf
      rw [← h, mul_zero, add_zero] at e2
      have hpos : 0 < sin (θ - t) := by
        rcases eq_or_lt_of_le hsθt with h' | h'
        · rw [← h', zero_mul] at e2; linarith
        · exact h'
      rw [e, ← h]; rw [← h] at h2
      simp only [zero_mul, mul_zero, neg_zero, zero_add] at h2 ⊢
      exact mul_neg_of_pos_of_neg hpos h2
    · rw [e]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hsθt h2.le]
  have : B < 0 := by nlinarith
  linarith

/-! ### Horizontal slices of the wedges (Lemma 8.5.5) -/

/-- Left end of the slice of `W(t)` at height `y`: the point at height `y` on the line through
`q(t)` with direction `u_t`. -/
def Lw (θ : ℝ) (f : ℝ → ℝ) (t y : ℝ) : ℝ := Q1 θ f t + (y - Q2 θ f t) * cos t / sin t

/-- Right end of the slice of `W(t)` at height `y`: the point at height `y` on the line through
`q(t)` with direction `u_{t - θ}`. -/
def Rw (θ : ℝ) (f : ℝ → ℝ) (t y : ℝ) : ℝ :=
  Q1 θ f t - (y - Q2 θ f t) * cos (θ - t) / sin (θ - t)

/-- The union of the wedges at height `y`. -/
def wedgeSlice (θ : ℝ) (f : ℝ → ℝ) (y : ℝ) : Set ℝ := {x | ∃ t ∈ Icc 0 θ, InWedge θ f t x y}

section slices

variable (h0 : 0 < θ) (hπ : θ < π)
include h0 hπ
set_option linter.unusedSectionVars false

theorem sin_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 θ) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])

theorem sin_sub_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 θ) : 0 < sin (θ - t) :=
  sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])

/-- **Slice of a wedge** (Lemma 13.2.6): for `0 < t < θ` the wedge `W(t)` meets the line at
height `y` in the open interval `(L_t(y), R_t(y))`. -/
theorem inWedge_iff_slice {t : ℝ} (ht : t ∈ Ioo 0 θ) (x y : ℝ) :
    InWedge θ f t x y ↔ Lw θ f t y < x ∧ x < Rw θ f t y := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have h1 := sin_pos_of_mem_Ioo h0 hπ ht
  have h2 := sin_sub_pos_of_mem_Ioo h0 hπ ht
  rw [inWedge_iff hs.ne', Lw, Rw, and_comm]
  apply and_congr
  · constructor
    · intro h
      have : (y - Q2 θ f t) * cos t / sin t < x - Q1 θ f t := by
        rw [div_lt_iff₀ h1]; linarith
      linarith
    · intro h
      have := (div_lt_iff₀ h1).mp (by linarith : (y - Q2 θ f t) * cos t / sin t < x - Q1 θ f t)
      linarith
  · rw [show Q1 θ f t - (y - Q2 θ f t) * cos (θ - t) / sin (θ - t) =
      Q1 θ f t + (-(y - Q2 θ f t) * cos (θ - t)) / sin (θ - t) by ring]
    constructor
    · intro h
      have : x - Q1 θ f t < (-(y - Q2 θ f t) * cos (θ - t)) / sin (θ - t) := by
        rw [lt_div_iff₀ h2]; linarith
      linarith
    · intro h
      have := (lt_div_iff₀ h2).mp
        (by linarith : x - Q1 θ f t < (-(y - Q2 θ f t) * cos (θ - t)) / sin (θ - t))
      linarith

/-- The width of the slice: `R_t(y) - L_t(y) = (q₂(t) - y) sin θ / (sin t sin (θ - t))`. -/
theorem Rw_sub_Lw {t : ℝ} (ht : t ∈ Ioo 0 θ) (y : ℝ) :
    Rw θ f t y - Lw θ f t y = (Q2 θ f t - y) * sin θ / (sin t * sin (θ - t)) := by
  have h1 := sin_pos_of_mem_Ioo h0 hπ ht
  have h2 := sin_sub_pos_of_mem_Ioo h0 hπ ht
  have e : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  rw [Lw, Rw, e]
  field_simp
  ring

theorem Lw_lt_Rw {t : ℝ} (ht : t ∈ Ioo 0 θ) {y : ℝ} (hy : y < Q2 θ f t) :
    Lw θ f t y < Rw θ f t y := by
  have := Rw_sub_Lw (f := f) h0 hπ ht y
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have : 0 < Rw θ f t y - Lw θ f t y := by
    rw [this]
    exact div_pos (mul_pos (by linarith) hs)
      (mul_pos (sin_pos_of_mem_Ioo h0 hπ ht) (sin_sub_pos_of_mem_Ioo h0 hπ ht))
  linarith

/-- If a point `(x₀, y₀)` lies on the `β`-boundary line of `W(t)` (for example `E_D(t)`), then
`L_t(y) = x₀ + (y - y₀) cot t`. -/
theorem Lw_eq_of_bval {t : ℝ} (ht : t ∈ Ioo 0 θ) {x₀ y₀ : ℝ} (hb : bval θ f t x₀ y₀ = -1)
    (y : ℝ) : Lw θ f t y = x₀ + (y - y₀) * cos t / sin t := by
  have h1 := sin_pos_of_mem_Ioo h0 hπ ht
  have e := bval_sub θ f t (Q1 θ f t) (Q2 θ f t) x₀ y₀
  rw [bval_Q_self, hb] at e
  rw [Lw]
  field_simp
  linear_combination (by linarith [e] : (Q1 θ f t - x₀) * sin t - (Q2 θ f t - y₀) * cos t = 0)

/-- If a point `(x₀, y₀)` lies on the `α`-boundary line of `W(t)` (for example `E_B(t)`), then
`R_t(y) = x₀ - (y - y₀) cot (θ - t)`. -/
theorem Rw_eq_of_aval {t : ℝ} (ht : t ∈ Ioo 0 θ) {x₀ y₀ : ℝ} (ha : aval θ f t x₀ y₀ = -1)
    (y : ℝ) : Rw θ f t y = x₀ - (y - y₀) * cos (θ - t) / sin (θ - t) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have h2 := sin_sub_pos_of_mem_Ioo h0 hπ ht
  have e := aval_sub θ f t (Q1 θ f t) (Q2 θ f t) x₀ y₀
  rw [aval_Q_self hs.ne', ha] at e
  rw [Rw]
  field_simp
  linear_combination
    (by linarith [e] : (Q1 θ f t - x₀) * sin (θ - t) + (Q2 θ f t - y₀) * cos (θ - t) = 0)

/-- No wedge at the end times reaches the floor or above. -/
theorem not_inWedge_ends (hf : Continuous f) {t : ℝ} (ht : t = 0 ∨ t = θ) {x y : ℝ}
    (hy : 0 ≤ y) : ¬ InWedge θ f t x y := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  intro hw
  have hmem : t ∈ Icc 0 θ := by rcases ht with rfl | rfl <;> constructor <;> linarith
  have := lt_Q2_of_inWedge h0 hπ hmem hw
  have hQ0 : Q2 θ f 0 = 0 := by simp [Q2, Y2_zero]
  have hQθ : Q2 θ f θ = 0 := by
    have := Q2_sub (f := f) hs.ne' hf 0
    rw [sub_zero] at this; rw [this, hQ0]
  rcases ht with rfl | rfl
  · linarith
  · linarith

/-- The union of the wedges at a height `y ≥ 0` is the union of the slices for `0 < t < θ`. -/
theorem wedgeSlice_eq (hf : Continuous f) {y : ℝ} (hy : 0 ≤ y) :
    wedgeSlice θ f y = ⋃ t ∈ Ioo 0 θ, Ioo (Lw θ f t y) (Rw θ f t y) := by
  ext x
  simp only [wedgeSlice, mem_ofPred_eq, mem_iUnion, mem_Ioo, exists_prop]
  constructor
  · rintro ⟨t, ht, hw⟩
    have ht' : t ∈ Ioo 0 θ := by
      refine ⟨lt_of_le_of_ne ht.1 fun h => not_inWedge_ends h0 hπ hf (Or.inl h.symm) hy hw,
        lt_of_le_of_ne ht.2 fun h => not_inWedge_ends h0 hπ hf (Or.inr h) hy hw⟩
    exact ⟨t, ht', (inWedge_iff_slice h0 hπ ht' x y).mp hw⟩
  · rintro ⟨t, ht, hw⟩
    exact ⟨t, Ioo_subset_Icc_self ht, (inWedge_iff_slice h0 hπ ht x y).mpr hw⟩

theorem isOpen_wedgeSlice (hf : Continuous f) {y : ℝ} (hy : 0 ≤ y) :
    IsOpen (wedgeSlice θ f y) := by
  rw [wedgeSlice_eq h0 hπ hf hy]
  exact isOpen_biUnion fun _ _ => isOpen_Ioo

theorem continuousOn_Lw (hf : Continuous f) (y : ℝ) : ContinuousOn (fun t => Lw θ f t y) (Ioo 0 θ) := by
  have hQ1 := continuous_Q1 (θ := θ) hf
  have hQ2 := continuous_Q2 (θ := θ) hf
  intro t ht
  apply ContinuousAt.continuousWithinAt
  unfold Lw
  exact (hQ1.continuousAt).add ((((continuous_const.sub hQ2).mul continuous_cos).continuousAt).div
    continuous_sin.continuousAt (sin_pos_of_mem_Ioo h0 hπ ht).ne')

theorem continuousOn_Rw (hf : Continuous f) (y : ℝ) : ContinuousOn (fun t => Rw θ f t y) (Ioo 0 θ) := by
  have hQ1 := continuous_Q1 (θ := θ) hf
  have hQ2 := continuous_Q2 (θ := θ) hf
  intro t ht
  apply ContinuousAt.continuousWithinAt
  unfold Rw
  exact (hQ1.continuousAt).sub ((((continuous_const.sub hQ2).mul
    (continuous_cos.comp (continuous_const.sub continuous_id))).continuousAt).div
    ((continuous_sin.comp (continuous_const.sub continuous_id)).continuousAt)
    (sin_sub_pos_of_mem_Ioo h0 hπ ht).ne')

/-- **The wedges sweep an interval** (Lemma 8.5.5, first step): if the times whose apex is
above height `y ≥ 0` form a preconnected set, the slices overlap and their union is
preconnected. -/
theorem isPreconnected_wedgeSlice (hf : Continuous f) {y : ℝ} (hy : 0 ≤ y)
    (hT : IsPreconnected {t | t ∈ Ioo 0 θ ∧ y < Q2 θ f t}) :
    IsPreconnected (wedgeSlice θ f y) := by
  set T := {t | t ∈ Ioo 0 θ ∧ y < Q2 θ f t}
  have e : wedgeSlice θ f y =
      (fun p : ℝ × ℝ => Lw θ f p.1 y + p.2 * (Rw θ f p.1 y - Lw θ f p.1 y)) '' (T ×ˢ Ioo 0 1) := by
    rw [wedgeSlice_eq h0 hπ hf hy]
    ext x
    simp only [mem_iUnion, mem_Ioo, exists_prop, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      have hlt : Lw θ f t y < Rw θ f t y := h1.trans h2
      have hT' : y < Q2 θ f t := by
        by_contra hc
        have := Rw_sub_Lw (f := f) h0 hπ ht y
        have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
        have hden := mul_pos (sin_pos_of_mem_Ioo h0 hπ ht) (sin_sub_pos_of_mem_Ioo h0 hπ ht)
        have : (Q2 θ f t - y) * sin θ / (sin t * sin (θ - t)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
            hs.le) hden.le
        linarith
      have hd : 0 < Rw θ f t y - Lw θ f t y := by linarith
      refine ⟨t, (x - Lw θ f t y) / (Rw θ f t y - Lw θ f t y), ⟨⟨ht, hT'⟩, ?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith) hd
      · rw [div_lt_one hd]; linarith
      · field_simp; ring
    · rintro ⟨t, u, ⟨⟨ht, hT'⟩, hu0, hu1⟩, rfl⟩
      have hd : 0 < Rw θ f t y - Lw θ f t y := by linarith [Lw_lt_Rw (f := f) h0 hπ ht hT']
      exact ⟨t, ht, by nlinarith, by nlinarith⟩
  rw [e]
  refine (hT.prod isPreconnected_Ioo).image _ ?_
  have hL := continuousOn_Lw (f := f) h0 hπ hf y
  have hR := continuousOn_Rw (f := f) h0 hπ hf y
  have hsub : MapsTo Prod.fst (T ×ˢ Ioo (0 : ℝ) 1) (Ioo 0 θ) := fun p hp => hp.1.1
  have hL' := hL.comp continuousOn_fst hsub
  have hR' := hR.comp continuousOn_fst hsub
  exact hL'.add (continuousOn_snd.mul (hR'.sub hL'))

/-- The left end of a nonempty slice is in the closure of the union of the wedges. -/
theorem Lw_mem_closure (hf : Continuous f) {t y : ℝ} (ht : t ∈ Ioo 0 θ) (hy : 0 ≤ y)
    (hyt : y < Q2 θ f t) : Lw θ f t y ∈ closure (wedgeSlice θ f y) := by
  have hsub : Ioo (Lw θ f t y) (Rw θ f t y) ⊆ wedgeSlice θ f y := by
    rw [wedgeSlice_eq h0 hπ hf hy]
    exact subset_biUnion_of_mem (u := fun t => Ioo (Lw θ f t y) (Rw θ f t y)) ht
  apply closure_mono hsub
  rw [closure_Ioo (Lw_lt_Rw h0 hπ ht hyt).ne]
  exact left_mem_Icc.mpr (Lw_lt_Rw h0 hπ ht hyt).le

/-- The right end of a nonempty slice is in the closure of the union of the wedges. -/
theorem Rw_mem_closure (hf : Continuous f) {t y : ℝ} (ht : t ∈ Ioo 0 θ) (hy : 0 ≤ y)
    (hyt : y < Q2 θ f t) : Rw θ f t y ∈ closure (wedgeSlice θ f y) := by
  have hsub : Ioo (Lw θ f t y) (Rw θ f t y) ⊆ wedgeSlice θ f y := by
    rw [wedgeSlice_eq h0 hπ hf hy]
    exact subset_biUnion_of_mem (u := fun t => Ioo (Lw θ f t y) (Rw θ f t y)) ht
  apply closure_mono hsub
  rw [closure_Ioo (Lw_lt_Rw h0 hπ ht hyt).ne]
  exact right_mem_Icc.mpr (Lw_lt_Rw h0 hπ ht hyt).le

/-- A limit of left ends of nonempty slices is in the closure of the union of the wedges. -/
theorem mem_closure_of_tendsto_Lw (hf : Continuous f) {y a : ℝ} (hy : 0 ≤ y)
    {l : Filter ℝ} [l.NeBot] (hl : Filter.Tendsto (fun t => Lw θ f t y) l (nhds a))
    (hev : ∀ᶠ t in l, t ∈ Ioo 0 θ ∧ y < Q2 θ f t) : a ∈ closure (wedgeSlice θ f y) :=
  isClosed_closure.mem_of_tendsto hl (hev.mono fun _ ht => Lw_mem_closure h0 hπ hf ht.1 hy ht.2)

/-- A limit of right ends of nonempty slices is in the closure of the union of the wedges. -/
theorem mem_closure_of_tendsto_Rw (hf : Continuous f) {y a : ℝ} (hy : 0 ≤ y)
    {l : Filter ℝ} [l.NeBot] (hl : Filter.Tendsto (fun t => Rw θ f t y) l (nhds a))
    (hev : ∀ᶠ t in l, t ∈ Ioo 0 θ ∧ y < Q2 θ f t) : a ∈ closure (wedgeSlice θ f y) :=
  isClosed_closure.mem_of_tendsto hl (hev.mono fun _ ht => Rw_mem_closure h0 hπ hf ht.1 hy ht.2)

end slices

/-- A preconnected subset of `ℝ` that avoids two points `l < r` of its closure is the
open interval between them (the last step of Lemma 8.5.5). -/
theorem eq_Ioo_of_mem_closure {U : Set ℝ} (hU : IsPreconnected U) {l r : ℝ} (hlr : l < r)
    (hl : l ∉ U) (hr : r ∉ U) (hlc : l ∈ closure U) (hrc : r ∈ closure U) : U = Ioo l r := by
  have hoc := hU.ordConnected
  have meet : ∀ {a : ℝ} {o : Set ℝ}, a ∈ closure U → IsOpen o → a ∈ o → ∃ z ∈ U, z ∈ o :=
    fun ha ho hao => by
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp ha _ ho hao
      exact ⟨z, hz2, hz1⟩
  have h1 : ∀ x ∈ U, l < x := fun x hx => by
    by_contra h
    have hxl : x < l := lt_of_le_of_ne (not_lt.mp h) fun e => hl (e ▸ hx)
    obtain ⟨z, hz, hz'⟩ := meet hrc isOpen_Ioi (show r ∈ Ioi l from hlr)
    exact hl (hoc.out hx hz ⟨hxl.le, (mem_Ioi.mp hz').le⟩)
  have h2 : ∀ x ∈ U, x < r := fun x hx => by
    by_contra h
    have hxr : r < x := lt_of_le_of_ne (not_lt.mp h) fun e => hr (e ▸ hx)
    obtain ⟨z, hz, hz'⟩ := meet hlc isOpen_Iio (show l ∈ Iio r from hlr)
    exact hr (hoc.out hz hx ⟨(mem_Iio.mp hz').le, hxr.le⟩)
  ext x
  refine ⟨fun hx => ⟨h1 x hx, h2 x hx⟩, fun hx => ?_⟩
  obtain ⟨z₁, hz₁, hz₁'⟩ := meet hlc isOpen_Iio (show l ∈ Iio x from hx.1)
  obtain ⟨z₂, hz₂, hz₂'⟩ := meet hrc isOpen_Ioi (show r ∈ Ioi x from hx.2)
  exact hoc.out hz₁ hz₂ ⟨(mem_Iio.mp hz₁').le, (mem_Ioi.mp hz₂').le⟩

/-- The times whose apex lies above a given height form an interval when the apex height
rises up to the midpoint and is symmetric. -/
theorem isPreconnected_times {Q : ℝ → ℝ} (hmono : MonotoneOn Q (Icc 0 (θ / 2)))
    (hsym : ∀ t, Q (θ - t) = Q t) (y : ℝ) : IsPreconnected {t | t ∈ Ioo 0 θ ∧ y < Q t} := by
  refine OrdConnected.isPreconnected ⟨fun a ha b hb t ht => ⟨⟨ha.1.1.trans_le ht.1,
    ht.2.trans_lt hb.1.2⟩, ?_⟩⟩
  rcases le_or_gt t (θ / 2) with h | h
  · exact ha.2.trans_le (hmono ⟨ha.1.1.le, ht.1.trans h⟩ ⟨ha.1.1.le.trans ht.1, h⟩ ht.1)
  · have := hmono ⟨by linarith [hb.1.2], by linarith [ht.2]⟩ ⟨by linarith [hb.1.2, ht.2],
      by linarith⟩ (show θ - b ≤ θ - t by linarith [ht.2])
    rw [hsym, hsym] at this
    exact hb.2.trans_le this

/-- **Connectedness from horizontal slices** (the topological part of Proposition 13.3.5).
Let `Γ_L`, `Γ_R` be preconnected sets (the two halves of the niche boundary `Σ`) with a common
point `(σ_L(H), H)`, lying in a rectangle `[a, b] × [0, 1]` contained in the cap and meeting no
wedge.  Suppose that at each height `0 ≤ y ≤ H` the points `(σ_L(y), y) ∈ Γ_L` and
`(σ_R(y), y) ∈ Γ_R` bound the union of the wedges, in the sense that a point at height `y` lies
in some wedge exactly when it is strictly between them, and that no wedge reaches height `H`.
Then `sofaOfArm θ f` is connected. -/
theorem isConnected_of_slices (h0 : 0 < θ) (hs : sin θ ≠ 0) (hf : Continuous f)
    {H a b : ℝ} (ΓL ΓR : Set (EuclideanSpace ℝ (Fin 2))) (σL σR : ℝ → ℝ) (hH0 : 0 ≤ H)
    (hΓL : IsPreconnected ΓL) (hΓR : IsPreconnected ΓR) (htop : σL H = σR H)
    (hrect : ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1, InCap θ f x y)
    (hΓ : ∀ p ∈ ΓL ∪ ΓR, p 0 ∈ Icc a b ∧ p 1 ∈ Icc (0 : ℝ) 1 ∧
      ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t (p 0) (p 1))
    (hσL : ∀ y ∈ Icc 0 H, pt (σL y) y ∈ ΓL) (hσR : ∀ y ∈ Icc 0 H, pt (σR y) y ∈ ΓR)
    (hslice : ∀ y ∈ Icc 0 H, ∀ x, (∃ t ∈ Icc 0 θ, InWedge θ f t x y) ↔ σL y < x ∧ x < σR y)
    (hhigh : ∀ y, H ≤ y → ∀ x, ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t x y) :
    IsConnected (sofaOfArm θ f) := by
  have hmem := mem_sofaOfArm_iff' h0 hs hf
  have hHmem : H ∈ Icc 0 H := ⟨hH0, le_rfl⟩
  set σ₀ := pt (σL H) H
  have hσ₀L : σ₀ ∈ ΓL := hσL H hHmem
  have hσ₀R : σ₀ ∈ ΓR := by simp only [σ₀, htop]; exact hσR H hHmem
  set Γ := ΓL ∪ ΓR
  have hΓc : IsPreconnected Γ := hΓL.union σ₀ hσ₀L hσ₀R hΓR
  -- points of the rectangle with no wedge are in the sofa
  have hin : ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc 0 θ, ¬ InWedge θ f t x y) →
      pt x y ∈ sofaOfArm θ f := fun x hx y hy hw => (hmem _).mpr
    ⟨by simpa using hrect x hx y hy, by simpa using hw⟩
  have hΓsub : Γ ⊆ sofaOfArm θ f := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hΓ p hp
    have e : p = pt (p 0) (p 1) := by ext i; fin_cases i <;> simp [pt]
    rw [e]; exact hin _ h1 _ h2 h3
  refine ⟨⟨σ₀, hΓsub (Or.inl hσ₀L)⟩, isPreconnected_of_forall σ₀ fun p hp => ?_⟩
  have hp' := (hmem p).mp hp
  have hy0 : 0 ≤ p 1 := hp'.1.1
  have hy1 : p 1 ≤ 1 := hp'.1.2.1
  rcases le_or_gt (p 1) H with hle | hgt
  · have hy : p 1 ∈ Icc 0 H := ⟨hy0, hle⟩
    have hnot : ¬ (σL (p 1) < p 0 ∧ p 0 < σR (p 1)) := fun h => by
      obtain ⟨t, ht, hw⟩ := (hslice _ hy _).mpr h
      exact hp'.2 t ht hw
    -- the endpoint on `Σ` at the same height
    obtain ⟨q, hqΓ, hq0, hside⟩ : ∃ q ∈ Γ, q 1 = p 1 ∧
        ∀ x ∈ uIcc (q 0) (p 0), ¬ (σL (p 1) < x ∧ x < σR (p 1)) := by
      rcases le_or_gt (p 0) (σL (p 1)) with h | h
      · refine ⟨pt (σL (p 1)) (p 1), Or.inl (hσL _ hy), by simp, fun x hx hx' => ?_⟩
        simp only [pt_zero] at hx
        rw [uIcc_of_ge h] at hx
        linarith [hx.2, hx'.1]
      · have h' : σR (p 1) ≤ p 0 := by
          by_contra h''; exact hnot ⟨h, not_le.mp h''⟩
        refine ⟨pt (σR (p 1)) (p 1), Or.inr (hσR _ hy), by simp, fun x hx hx' => ?_⟩
        simp only [pt_zero] at hx
        rw [uIcc_of_le h'] at hx
        linarith [hx.1, hx'.2]
    refine ⟨Γ ∪ segment ℝ q p, union_subset hΓsub ?_, Or.inl (Or.inl hσ₀L),
      Or.inr (right_mem_segment ℝ _ _),
      hΓc.union q hqΓ (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected⟩
    intro r hr
    obtain ⟨u, v, hu, hv, huv, e0, e1⟩ := segment_coord' hr
    have hr1 : r 1 = p 1 := by rw [e1, hq0]; linear_combination (p 1) * huv
    have hr0 : r 0 ∈ uIcc (q 0) (p 0) := by
      have e : r 0 = q 0 + v * (p 0 - q 0) := by rw [e0]; linear_combination (q 0) * huv
      have hv1 : v ≤ 1 := by linarith
      rw [e]
      rcases le_total (q 0) (p 0) with h | h
      · rw [uIcc_of_le h]
        constructor <;> nlinarith [mul_nonneg hv (sub_nonneg.mpr h),
          mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr h)]
      · rw [uIcc_of_ge h]
        constructor <;> nlinarith [mul_nonneg hv (sub_nonneg.mpr h),
          mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr h)]
    have hqcap : InCap θ f (q 0) (q 1) := hrect _ (hΓ q hqΓ).1 _ (hΓ q hqΓ).2.1
    refine (hmem r).mpr ⟨(convex_cap θ f).segment_subset (show q ∈ cap θ f from hqcap) hp'.1 hr,
      fun t ht hw => hside _ hr0 ?_⟩
    rw [← hr1]
    exact (hslice _ (hr1 ▸ hy) _).mp ⟨t, ht, hw⟩
  · -- above `H`: horizontal to `(σ_L(H), p₁)`, then down to `σ₀`
    have hc : σL H ∈ Icc a b := by simpa [σ₀] using (hΓ σ₀ (Or.inl hσ₀L)).1
    set m := pt (σL H) (p 1)
    have hm : m ∈ sofaOfArm θ f :=
      hin _ hc _ ⟨hy0, hy1⟩ fun t ht => hhigh _ hgt.le _ t ht
    have hv : segment ℝ σ₀ m ⊆ sofaOfArm θ f := by
      intro r hr
      obtain ⟨u, v, hu, hv, huv, e0, e1⟩ := segment_coord' hr
      simp only [σ₀, m, pt_zero, pt_one] at e0 e1
      have hr0 : r 0 = σL H := by rw [e0]; linear_combination (σL H) * huv
      rw [show r = pt (r 0) (r 1) by ext i; fin_cases i <;> simp [pt], hr0]
      refine hin _ hc _ ⟨by rw [e1]; nlinarith, by rw [e1]; nlinarith⟩ fun t ht => ?_
      exact hhigh _ (by rw [e1]; nlinarith) _ t ht
    have hh : segment ℝ m p ⊆ sofaOfArm θ f := by
      intro r hr
      obtain ⟨u, v, hu, hv, huv, e0, e1⟩ := segment_coord' hr
      simp only [m, pt_one] at e1
      have hr1 : r 1 = p 1 := by rw [e1]; linear_combination (p 1) * huv
      have hmcap : InCap θ f (m 0) (m 1) := by simpa [m] using hrect _ hc _ ⟨hy0, hy1⟩
      refine (hmem r).mpr ⟨(convex_cap θ f).segment_subset (show m ∈ cap θ f from hmcap)
        hp'.1 hr, fun t ht => ?_⟩
      rw [hr1]; exact hhigh _ hgt.le _ t ht
    refine ⟨Γ ∪ segment ℝ σ₀ m ∪ segment ℝ m p, union_subset (union_subset hΓsub hv) hh,
      Or.inl (Or.inl (Or.inl hσ₀L)), Or.inr (right_mem_segment ℝ _ _), ?_⟩
    exact (hΓc.union σ₀ (Or.inl hσ₀L) (left_mem_segment ℝ _ _)
      (convex_segment _ _).isPreconnected).union m (Or.inr (right_mem_segment ℝ _ _))
      (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected

/-- **Connectedness from the swept slices** (Proposition 13.3.5, topology, with Lemma 8.5.5).
Let `0 < θ < π`.  Suppose the apex height `q₂` rises on `[0, θ / 2]` (it is symmetric) and stays
below `H`, and let `Γ_L`, `Γ_R` be preconnected sets with a common point at height `H`, lying in
a rectangle `[a, b] × [0, 1]` of the cap and meeting no wedge.  If at each height `0 ≤ y < H` the
points `(σ_L(y), y) ∈ Γ_L` and `(σ_R(y), y) ∈ Γ_R` satisfy `σ_L(y) < σ_R(y)` and lie in the
closure of the union of the wedges, then the sofa is connected. -/
theorem isConnected_of_sweep (h0 : 0 < θ) (hπ : θ < π) (hf : Continuous f)
    {H a b : ℝ} (ΓL ΓR : Set (EuclideanSpace ℝ (Fin 2))) (σL σR : ℝ → ℝ) (hH0 : 0 ≤ H)
    (hΓL : IsPreconnected ΓL) (hΓR : IsPreconnected ΓR) (htop : σL H = σR H)
    (hrect : ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1, InCap θ f x y)
    (hΓ : ∀ p ∈ ΓL ∪ ΓR, p 0 ∈ Icc a b ∧ p 1 ∈ Icc (0 : ℝ) 1 ∧
      ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t (p 0) (p 1))
    (hσL : ∀ y ∈ Icc 0 H, pt (σL y) y ∈ ΓL) (hσR : ∀ y ∈ Icc 0 H, pt (σR y) y ∈ ΓR)
    (hQmono : MonotoneOn (Q2 θ f) (Icc 0 (θ / 2))) (hQmax : ∀ t ∈ Icc 0 θ, Q2 θ f t ≤ H)
    (hlt : ∀ y ∈ Ico 0 H, σL y < σR y)
    (hcl : ∀ y ∈ Ico 0 H,
      σL y ∈ closure (wedgeSlice θ f y) ∧ σR y ∈ closure (wedgeSlice θ f y)) :
    IsConnected (sofaOfArm θ f) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have hhigh : ∀ y, H ≤ y → ∀ x, ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t x y := fun y hy x t ht hw =>
    absurd (lt_Q2_of_inWedge h0 hπ ht hw) (not_lt.mpr ((hQmax t ht).trans hy))
  refine isConnected_of_slices h0 hs.ne' hf ΓL ΓR σL σR hH0 hΓL hΓR htop hrect hΓ hσL hσR
    ?_ hhigh
  intro y hy x
  change x ∈ wedgeSlice θ f y ↔ x ∈ Ioo (σL y) (σR y)
  rcases eq_or_lt_of_le hy.2 with hyH | hyH
  · subst hyH
    rw [htop, Ioo_self]
    exact iff_of_false (fun ⟨t, ht, hw⟩ => hhigh _ le_rfl x t ht hw) (notMem_empty x)
  · have hy' : y ∈ Ico 0 H := ⟨hy.1, hyH⟩
    have hnot : ∀ p ∈ ΓL ∪ ΓR, p 1 = y → p 0 ∉ wedgeSlice θ f y := fun p hp hp1 ⟨t, ht, hw⟩ =>
      (hΓ p hp).2.2 t ht (hp1 ▸ hw)
    have hL : σL y ∉ wedgeSlice θ f y := by
      simpa using hnot _ (Or.inl (hσL y hy)) (by simp)
    have hR : σR y ∉ wedgeSlice θ f y := by
      simpa using hnot _ (Or.inr (hσR y hy)) (by simp)
    have hT := isPreconnected_times (θ := θ) hQmono (Q2_sub hs.ne' hf) y
    rw [eq_Ioo_of_mem_closure (isPreconnected_wedgeSlice h0 hπ hf hy.1 hT) (hlt y hy') hL hR
      (hcl y hy').1 (hcl y hy').2]

end FiveSofa

end AngledSofa
