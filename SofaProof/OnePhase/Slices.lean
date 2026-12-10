import SofaProof.OnePhase.Connected

/-!
# Slices of the one-phase cap and of its niche

Throughout `0 < θ ≤ φ*`.  We describe

* the horizontal slices of the cap `K`: for `0 ≤ y < 1` the slice is the interval
  `[c_β₁(σ_β(y)), c_α₁(σ_α(y))]`, where `σ_α`, `σ_β` invert the heights of the two contact
  points (`slice_cap`);
* the vertical slices of `K \ S_θ`, the part of the cap swept by the wedges: for
  `2m ≤ x ≤ 0` the slice is `[0, q₂(σ_q(x)))`, where `σ_q` inverts `q₁`, and it is empty
  otherwise (`slice_niche`).  So `K \ S_θ` is the region below the graph of the corner path
  (proof of Theorem 8.1.3, with Lemma 8.5.5).
-/

noncomputable section

namespace AngledSofa

namespace OnePhase

open Real Set MeasureTheory

section

variable {θ : ℝ}

theorem bval_Cb_self (θ t : ℝ) : bval θ t (Cb1 θ t) (Cb2 θ t) = 0 := by
  rw [bval_eq_aval, Cb1_eq, Cb2_eq, sub_sub_cancel]
  exact aval_Ca_self θ (θ - t)

theorem Cb2_strictAntiOn (h0 : 0 < θ) (h1 : θ < π / 2) : StrictAntiOn (Cb2 θ) (Icc 0 θ) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  refine strictAntiOn_Icc_of_hasDerivAt (hasDerivAt_Cb2 hs.ne' hc.ne') fun x hx => ?_
  have := F_pos h0 h1 (t := x) hx.1.le
  have : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
  have : 0 < F θ x * sin x := by positivity
  exact div_neg_of_neg_of_pos (by linarith) hs

theorem Q1_strictAntiOn (h0 : 0 < θ) (h1 : θ < π / 2) : StrictAntiOn (Q1 θ) (Icc 0 θ) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  refine strictAntiOn_Icc_of_hasDerivAt (hasDerivAt_Q1 hs.ne' hc.ne') fun x hx => ?_
  have := F_pos h0 h1 (t := x) hx.1.le
  have := G_pos h0 h1 (t := x) hx.2.le
  have : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  have : 0 < cos (θ - x) := cos_pos_of_mem_Ioo ⟨by linarith [hx.2, pi_pos], by linarith [hx.1]⟩
  have : 0 < G θ x * cos (θ - x) + F θ x * cos x := by positivity
  exact div_neg_of_neg_of_pos (by linarith) hs

theorem m_neg (h0 : 0 < θ) (h1 : θ < π / 2) : 2 * m θ < 0 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have := Q1_strictAntiOn h0 h1 ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0
  rwa [Q1_zero hs.ne' hc.ne', Q1_self hs.ne' hc.ne'] at this

theorem continuous_Ca2 (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Continuous (Ca2 θ) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Ca2 hs hc t).continuousAt

theorem continuous_Cb2 (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Continuous (Cb2 θ) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Cb2 hs hc t).continuousAt

theorem Cb2_self {θ : ℝ} (hs : sin θ ≠ 0) : Cb2 θ θ = 0 := by
  rw [Cb2_eq, sub_self, Ca2_zero hs]

theorem image_Ca2 (h0 : 0 < θ) (h1 : θ < π / 2) : Ca2 θ '' Icc 0 θ = Icc 0 1 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; exact Ca2_mem_Icc h0 h1 hu
  · have := intermediate_value_Icc h0.le (continuous_Ca2 hs.ne' hc.ne').continuousOn
    rwa [Ca2_zero hs.ne', Ca2_self hc.ne'] at this

theorem image_Cb2 (h0 : 0 < θ) (h1 : θ < π / 2) : Cb2 θ '' Icc 0 θ = Icc 0 1 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; rw [Cb2_eq]; exact Ca2_mem_Icc h0 h1 (mem_Icc_sub hu)
  · have := intermediate_value_Icc' h0.le (continuous_Cb2 hs.ne' hc.ne').continuousOn
    rwa [Cb2_zero hc.ne', Cb2_self hs.ne'] at this

theorem image_Q1 (h0 : 0 < θ) (h1 : θ < π / 2) : Q1 θ '' Icc 0 θ = Icc (2 * m θ) 0 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hanti := Q1_strictAntiOn h0 h1
  refine Subset.antisymm ?_ ?_
  · have := hanti.antitoneOn.image_Icc_subset
    rwa [Q1_zero hs.ne' hc.ne', Q1_self hs.ne' hc.ne'] at this
  · have := intermediate_value_Icc' h0.le (continuous_Q1 hs.ne' hc.ne').continuousOn
    rwa [Q1_zero hs.ne' hc.ne', Q1_self hs.ne' hc.ne'] at this

/-- The inverse of the height of `c_α`. -/
def σa (θ : ℝ) : ℝ → ℝ := Function.invFunOn (Ca2 θ) (Icc 0 θ)

/-- The inverse of the height of `c_β`. -/
def σb (θ : ℝ) : ℝ → ℝ := Function.invFunOn (Cb2 θ) (Icc 0 θ)

/-- The inverse of the abscissa of `q`. -/
def σq (θ : ℝ) : ℝ → ℝ := Function.invFunOn (Q1 θ) (Icc 0 θ)

/-- The right end of the horizontal slice of the cap at height `y`. -/
def Rk (θ y : ℝ) : ℝ := Ca1 θ (σa θ y)

/-- The left end of the horizontal slice of the cap at height `y`. -/
def Lk (θ y : ℝ) : ℝ := Cb1 θ (σb θ y)

/-- The height of the graph of the corner path above `x`. -/
def Yq (θ x : ℝ) : ℝ := Q2 θ (σq θ x)

theorem σa_spec (h0 : 0 < θ) (h1 : θ < π / 2) {y : ℝ} (hy : y ∈ Icc 0 1) :
    σa θ y ∈ Icc 0 θ ∧ Ca2 θ (σa θ y) = y := by
  rw [← image_Ca2 h0 h1] at hy
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

theorem σb_spec (h0 : 0 < θ) (h1 : θ < π / 2) {y : ℝ} (hy : y ∈ Icc 0 1) :
    σb θ y ∈ Icc 0 θ ∧ Cb2 θ (σb θ y) = y := by
  rw [← image_Cb2 h0 h1] at hy
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

theorem σq_spec (h0 : 0 < θ) (h1 : θ < π / 2) {x : ℝ} (hx : x ∈ Icc (2 * m θ) 0) :
    σq θ x ∈ Icc 0 θ ∧ Q1 θ (σq θ x) = x := by
  rw [← image_Q1 h0 h1] at hx
  exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩

/-- **The horizontal slices of the cap.** -/
theorem inCap_iff_of_lt_one (h0 : 0 < θ) (h1 : θ < π / 2) {x y : ℝ} (hy : y ∈ Ico 0 1) :
    InCap θ x y ↔ x ∈ Icc (Lk θ y) (Rk θ y) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  obtain ⟨ha, ea⟩ := σa_spec h0 h1 (Ico_subset_Icc_self hy)
  obtain ⟨hb, eb⟩ := σb_spec h0 h1 (Ico_subset_Icc_self hy)
  set ta := σa θ y
  set tb := σb θ y
  have hta : ta < θ := by
    rcases eq_or_lt_of_le ha.2 with e | e
    · rw [e, Ca2_self hc.ne'] at ea; linarith [hy.2]
    · exact e
  have htb : 0 < tb := by
    rcases eq_or_lt_of_le hb.1 with e | e
    · rw [← e, Cb2_zero hc.ne'] at eb; linarith [hy.2]
    · exact e
  constructor
  · rintro ⟨-, -, h⟩
    constructor
    · -- the wall with normal `u_β(tb)` passes through `c_β(tb)`
      have h2 := (h tb hb).2
      have e := bval_sub θ tb x y (Cb1 θ tb) (Cb2 θ tb)
      rw [bval_Cb_self, eb, sub_self, zero_mul, add_zero] at e
      have hsin : 0 < sin tb := sin_pos_of_pos_of_lt_pi htb (by linarith [hb.2, pi_pos])
      by_contra hlt
      have : 0 < (Cb1 θ tb - x) * sin tb := mul_pos (by simp only [Lk] at hlt; linarith) hsin
      linarith
    · -- the wall with normal `u_α(ta)` passes through `c_α(ta)`
      have h2 := (h ta ha).1
      have e := aval_sub θ ta x y (Ca1 θ ta) (Ca2 θ ta)
      rw [aval_Ca_self, ea, sub_self, zero_mul, add_zero] at e
      have hsin : 0 < sin (θ - ta) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1, pi_pos])
      by_contra hlt
      have : 0 < (x - Ca1 θ ta) * sin (θ - ta) :=
        mul_pos (by simp only [Rk] at hlt; linarith) hsin
      linarith
  · rintro ⟨hl, hr⟩
    have hA := inCap_Ca h0 h1 ha
    have hB := inCap_Cb h0 h1 hb
    rw [ea] at hA
    rw [eb] at hB
    simp only [Lk, Rk] at hl hr
    rcases eq_or_lt_of_le (hl.trans hr) with e | e
    · rw [show x = Ca1 θ ta by linarith]; exact hA
    · have hd : 0 < Ca1 θ ta - Cb1 θ tb := by linarith
      have := inCap_combo (a := (Ca1 θ ta - x) / (Ca1 θ ta - Cb1 θ tb))
        (b := (x - Cb1 θ tb) / (Ca1 θ ta - Cb1 θ tb)) (div_nonneg (by linarith) hd.le)
        (div_nonneg (by linarith) hd.le) (by field_simp; ring) hB hA
      convert this using 1
      · field_simp; ring
      · field_simp; ring

/-- **The vertical slices of the swept region `K \ S_θ`.** -/
theorem mem_cap_diff_iff (h0 : 0 < θ) (hφ : θ ≤ φStar) (x y : ℝ) :
    (InCap θ x y ∧ ¬ (InCap θ x y ∧ ∀ t ∈ Icc 0 θ, ¬ InWedge θ t x y)) ↔
      x ∈ Icc (2 * m θ) 0 ∧ y ∈ Ico 0 (Yq θ x) := by
  have h1 : θ < π / 2 := lt_of_le_of_lt hφ φStar_lt_pi_div_two'
  have hE := exp_ge_of_le_φStar h0 hφ
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  constructor
  · rintro ⟨hcap, hnot⟩
    have hy0 : 0 ≤ y := hcap.1
    have hw : ∃ t ∈ Icc 0 θ, InWedge θ t x y := by
      by_contra h
      push Not at h
      exact hnot ⟨hcap, h⟩
    obtain ⟨t, ht, hwt⟩ := hw
    have hx0 : x ≤ 0 := by
      by_contra hx; exact not_inWedge_right h0 h1 hE ht (not_le.mp hx).le hy0 hwt
    have hx1 : 2 * m θ ≤ x := by
      by_contra hx; exact not_inWedge_left h0 h1 hE ht (not_le.mp hx).le hy0 hwt
    refine ⟨⟨hx1, hx0⟩, hy0, ?_⟩
    obtain ⟨hq, eq⟩ := σq_spec h0 h1 ⟨hx1, hx0⟩
    by_contra hle
    push Not at hle
    apply hnot
    refine ⟨hcap, fun t' ht' => ?_⟩
    have := not_inWedge_up h1 (h := y - Yq θ x) ht' (by linarith)
      (not_inWedge_Q h0 h1 hE ht' hq)
    rwa [eq, show Q2 θ (σq θ x) + (y - Yq θ x) = y by simp only [Yq]; ring] at this
  · rintro ⟨hx, hy0, hy⟩
    obtain ⟨hq, eq⟩ := σq_spec h0 h1 hx
    set t₀ := σq θ x
    have hQpos : 0 < Q2 θ t₀ := lt_of_le_of_lt hy0 hy
    -- `(x, 0)` lies on the floor segment from `q(θ)` to `q(0)`
    have hfloor : InCap θ x 0 := by
      have hm := m_neg h0 h1
      have hm0 : m θ ≠ 0 := by linarith
      have hA := inCap_Q h0 h1 (t := 0) ⟨le_rfl, h0.le⟩
      have hB := inCap_Q h0 h1 (t := θ) ⟨h0.le, le_rfl⟩
      rw [Q1_zero hs.ne' hc.ne', Q2_zero hc.ne'] at hA
      rw [Q1_self hs.ne' hc.ne', Q2_self hs.ne' hc.ne'] at hB
      have := inCap_combo (a := 1 - x / (2 * m θ)) (b := x / (2 * m θ))
        (by rw [sub_nonneg, div_le_one_of_neg hm]; exact hx.1)
        (div_nonneg_of_nonpos hx.2 hm.le) (by ring) hA hB
      convert this using 1
      · field_simp; ring
      · ring
    have hcap : InCap θ x y := by
      have hA := inCap_Q h0 h1 hq
      rw [eq] at hA
      have := inCap_combo (a := 1 - y / Q2 θ t₀) (b := y / Q2 θ t₀)
        (by rw [sub_nonneg, div_le_one hQpos]; exact hy.le) (div_nonneg hy0 hQpos.le) (by ring)
        hfloor hA
      convert this using 1
      · ring
      · field_simp; ring
    refine ⟨hcap, fun h => h.2 t₀ hq ?_⟩
    rw [← eq]
    exact inWedge_below h0 h1 hq hy

end

end OnePhase

end AngledSofa
