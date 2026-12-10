import SofaProof.Obtuse.PatternI.P2086Tool

/-!
# Section 20.8: the comparison principles of Lemma 20.8.3

Lemma 20.8.3 (comparison from opposite ends), in the time `t` of the arms (the paper uses
`y = t/s`). With `s > 0`, `h ≥ 0`:

* `quarter_turn`: part (a), through the quarter-turn comparison of Lemma 7.4.1
  (quarter-turn comparison), here with the explicit weights `cos(2(t−p)/s)`,
  `sin(2(t−p)/s)` of angular speed `2/s`: if `A, B ≥ 0`, `A(p) = B(r) = 0`,
  `sA' + hA ≤ 2B`, `−sB' + hB ≤ 2A` a.e. and `r − p < sπ/4`, then `A = B = 0`.
* `ratio_compare`: the comparison of part (b) below the constant solution `H` with
  `1 + hH = 2H`, through the ratio argument of the paper.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

lemma hasDerivAt_cos_lin (k p t : ℝ) :
    HasDerivAt (fun t => cos (k * (t - p))) (-sin (k * (t - p)) * k) t := by
  have : HasDerivAt (fun t => k * (t - p)) k t := by
    simpa using ((hasDerivAt_id t).sub_const p).const_mul k
  exact this.cos

lemma hasDerivAt_sin_lin (k p t : ℝ) :
    HasDerivAt (fun t => sin (k * (t - p))) (cos (k * (t - p)) * k) t := by
  have : HasDerivAt (fun t => k * (t - p)) k t := by
    simpa using ((hasDerivAt_id t).sub_const p).const_mul k
  exact this.sin

/-- A nonnegative function vanishing at an interior point has derivative zero there. -/
lemma deriv_eq_zero_of_nonneg_of_eq_zero {A : ℝ → ℝ} {p r t : ℝ} (ht : t ∈ Ioo p r)
    (h0 : ∀ x ∈ Icc p r, 0 ≤ A x) (hAt : A t = 0) : deriv A t = 0 := by
  have hmin : IsLocalMin A t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [hAt]; exact h0 x (Ioo_subset_Icc_self hx)
  exact hmin.deriv_eq_zero

/-- **Lemma 20.8.3(a)** (via the quarter-turn comparison): two nonnegative absolutely
continuous functions with `A(p) = B(r) = 0`, `sA' + hA ≤ 2B` and `−sB' + hB ≤ 2A` a.e. on an
interval of length `< sπ/4` vanish identically. -/
theorem quarter_turn {A B : ℝ → ℝ} {p r s h : ℝ} (hpr : p ≤ r) (hs : 0 < s) (hh : 0 ≤ h)
    (hA : AbsolutelyContinuousOnInterval A p r) (hB : AbsolutelyContinuousOnInterval B p r)
    (hA0 : ∀ t ∈ Icc p r, 0 ≤ A t) (hB0 : ∀ t ∈ Icc p r, 0 ≤ B t) (hAp : A p = 0)
    (hBr : B r = 0) (hdA : ∀ᵐ t, t ∈ Ioo p r → s * deriv A t + h * A t ≤ 2 * B t)
    (hdB : ∀ᵐ t, t ∈ Ioo p r → -(s * deriv B t) + h * B t ≤ 2 * A t)
    (hlen : r - p < s * π / 4) : ∀ t ∈ Icc p r, A t = 0 ∧ B t = 0 := by
  set k := 2 / s with hk
  have hkpos : 0 < k := by positivity
  -- the angle stays in `[0, π/2)`
  have hang : ∀ t ∈ Icc p r, 0 ≤ k * (t - p) ∧ k * (t - p) + k * (r - t) < π / 2 := by
    intro t ht
    refine ⟨mul_nonneg hkpos.le (by linarith [ht.1]), ?_⟩
    have : k * (t - p) + k * (r - t) = 2 * (r - p) / s := by rw [hk]; ring
    rw [this, div_lt_iff₀ hs]; linarith
  -- forward functional
  set W : ℝ → ℝ := fun t => cos (k * (t - p)) * A t - sin (k * (t - p)) * B t with hW
  have hWac : AbsolutelyContinuousOnInterval W p r :=
    ((ac_of_contDiff (by fun_prop)).fun_mul hA).fun_sub ((ac_of_contDiff (by fun_prop)).fun_mul hB)
  -- backward functional
  set W' : ℝ → ℝ := fun t => cos (k * (r - t)) * B t - sin (k * (r - t)) * A t with hW'
  have hW'ac : AbsolutelyContinuousOnInterval W' p r :=
    ((ac_of_contDiff (by fun_prop)).fun_mul hB).fun_sub ((ac_of_contDiff (by fun_prop)).fun_mul hA)
  have hAd := hA.ae_differentiableAt
  have hBd := hB.ae_differentiableAt
  have hWd : ∀ᵐ t, t ∈ Ioo p r → deriv W t ≤ 0 := by
    filter_upwards [hdA, hdB, hAd, hBd] with t h1 h2 h3 h4 ht
    have htI : t ∈ uIcc p r := by rw [uIcc_of_le hpr]; exact Ioo_subset_Icc_self ht
    have hDA := (h3 htI).hasDerivAt
    have hDB := (h4 htI).hasDerivAt
    have hD : HasDerivAt W _ t :=
      ((hasDerivAt_cos_lin k p t).mul hDA).sub ((hasDerivAt_sin_lin k p t).mul hDB)
    rw [hD.deriv]
    obtain ⟨hφ0, hφ1⟩ := hang t (Ioo_subset_Icc_self ht)
    have hφ2 : k * (t - p) ≤ π / 2 := by
      have : 0 ≤ k * (r - t) := mul_nonneg hkpos.le (by linarith [ht.2]); linarith
    have hc : 0 ≤ cos (k * (t - p)) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hφ2⟩
    have hsn : 0 ≤ sin (k * (t - p)) :=
      sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [pi_pos])
    have hAt := hA0 t (Ioo_subset_Icc_self ht)
    have hBt := hB0 t (Ioo_subset_Icc_self ht)
    have e1 := mul_le_mul_of_nonneg_left (h1 ht) hc
    have e2 := mul_le_mul_of_nonneg_left (h2 ht) hsn
    have hks : k * s = 2 := by rw [hk]; field_simp
    -- `s · W' ≤ −h (cos A + sin B) ≤ 0`
    have : s * (-sin (k * (t - p)) * k * A t + cos (k * (t - p)) * deriv A t -
        (cos (k * (t - p)) * k * B t + sin (k * (t - p)) * deriv B t)) ≤ 0 := by
      have key : s * (-sin (k * (t - p)) * k * A t + cos (k * (t - p)) * deriv A t -
          (cos (k * (t - p)) * k * B t + sin (k * (t - p)) * deriv B t)) =
          -2 * sin (k * (t - p)) * A t + cos (k * (t - p)) * (s * deriv A t) -
          2 * cos (k * (t - p)) * B t - sin (k * (t - p)) * (s * deriv B t) := by
        rw [← hks]; ring
      rw [key]
      nlinarith [mul_nonneg hh (mul_nonneg hc hAt), mul_nonneg hh (mul_nonneg hsn hBt)]
    by_contra hcon; push Not at hcon; nlinarith [mul_pos hs hcon]
  have hW'd : ∀ᵐ t, t ∈ Ioo p r → 0 ≤ deriv W' t := by
    filter_upwards [hdA, hdB, hAd, hBd] with t h1 h2 h3 h4 ht
    have htI : t ∈ uIcc p r := by rw [uIcc_of_le hpr]; exact Ioo_subset_Icc_self ht
    have hDA := (h3 htI).hasDerivAt
    have hDB := (h4 htI).hasDerivAt
    have hc1 : HasDerivAt (fun t => cos (k * (r - t))) (sin (k * (r - t)) * k) t := by
      have : HasDerivAt (fun t => k * (r - t)) (-k) t := by
        simpa using ((hasDerivAt_id t).const_sub r).const_mul k
      convert this.cos using 1; ring
    have hs1 : HasDerivAt (fun t => sin (k * (r - t))) (-(cos (k * (r - t)) * k)) t := by
      have : HasDerivAt (fun t => k * (r - t)) (-k) t := by
        simpa using ((hasDerivAt_id t).const_sub r).const_mul k
      convert this.sin using 1; ring
    have hD : HasDerivAt W' _ t := (hc1.mul hDB).sub (hs1.mul hDA)
    rw [hD.deriv]
    obtain ⟨hφ0, hφ1⟩ := hang t (Ioo_subset_Icc_self ht)
    have hψ0 : 0 ≤ k * (r - t) := mul_nonneg hkpos.le (by linarith [ht.2])
    have hψ2 : k * (r - t) ≤ π / 2 := by linarith
    have hc : 0 ≤ cos (k * (r - t)) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hψ2⟩
    have hsn : 0 ≤ sin (k * (r - t)) :=
      sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [pi_pos])
    have hAt := hA0 t (Ioo_subset_Icc_self ht)
    have hBt := hB0 t (Ioo_subset_Icc_self ht)
    have e1 := mul_le_mul_of_nonneg_left (h1 ht) hsn
    have e2 := mul_le_mul_of_nonneg_left (h2 ht) hc
    have hks : k * s = 2 := by rw [hk]; field_simp
    have : 0 ≤ s * (sin (k * (r - t)) * k * B t + cos (k * (r - t)) * deriv B t -
        (-(cos (k * (r - t)) * k) * A t + sin (k * (r - t)) * deriv A t)) := by
      have key : s * (sin (k * (r - t)) * k * B t + cos (k * (r - t)) * deriv B t -
          (-(cos (k * (r - t)) * k) * A t + sin (k * (r - t)) * deriv A t)) =
          2 * sin (k * (r - t)) * B t + cos (k * (r - t)) * (s * deriv B t) +
          2 * cos (k * (r - t)) * A t - sin (k * (r - t)) * (s * deriv A t) := by
        rw [← hks]; ring
      rw [key]
      nlinarith [mul_nonneg hh (mul_nonneg hc hBt), mul_nonneg hh (mul_nonneg hsn hAt)]
    by_contra hcon; push Not at hcon; nlinarith [mul_pos hs (neg_pos.2 hcon)]
  intro t ht
  -- `W(t) ≤ 0` and `W'(t) ≤ 0`
  have hWt : W t ≤ 0 := by
    have hac : AbsolutelyContinuousOnInterval W p t :=
      hWac.mono (by rw [uIcc_of_le hpr, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)
    have := ac_le_of_deriv_nonpos hac ht.1 (by
      filter_upwards [hWd] with x hx hxI using hx ⟨hxI.1, hxI.2.trans_le ht.2⟩)
    have hWp : W p = 0 := by simp [hW, hAp]
    linarith
  have hW't : W' t ≤ 0 := by
    have hac : AbsolutelyContinuousOnInterval W' t r :=
      hW'ac.mono (by rw [uIcc_of_le hpr, uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl)
    have := ac_le_of_deriv_nonneg hac ht.2 (by
      filter_upwards [hW'd] with x hx hxI using hx ⟨ht.1.trans_lt hxI.1, hxI.2⟩)
    have hW'r : W' r = 0 := by simp [hW', hBr]
    linarith
  simp only [hW, hW'] at hWt hW't
  obtain ⟨hφ0, hφ1⟩ := hang t ht
  have hψ0 : 0 ≤ k * (r - t) := mul_nonneg hkpos.le (by linarith [ht.2])
  set φ := k * (t - p)
  set ψ := k * (r - t)
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hcψ : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsφ : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [pi_pos])
  have hsum : 0 < cos (φ + ψ) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hφ1⟩
  rw [cos_add] at hsum
  have hAt := hA0 t ht
  have hBt := hB0 t ht
  -- `A cos(φ+ψ) ≤ 0`
  have k1 : A t * cos φ * cos ψ ≤ B t * sin φ * cos ψ := by nlinarith
  have k2 : B t * cos ψ * sin φ ≤ A t * sin ψ * sin φ := by nlinarith
  have hA' : A t = 0 := by
    have : A t * (cos φ * cos ψ - sin φ * sin ψ) ≤ 0 := by nlinarith
    have := (mul_nonpos_iff.1 this)
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  refine ⟨hA', ?_⟩
  rw [hA'] at hW't
  have : B t * cos ψ ≤ 0 := by nlinarith
  nlinarith

/-- **Lemma 20.8.3(b)**, the comparison below the constant solution: let `1 + hH = 2H`, let
`0 ≤ U, V < H` satisfy `sU' + hU ≤ −1 + 2V` a.e. where `U > 0` and `−sV' + hV ≤ −1 + 2U` a.e.
where `V > 0`, and let `0 ≤ u, w < H` satisfy the reverse inequalities a.e. on `[p, r]`. If
`U(p) ≤ u(p)` and `V(r) ≤ w(r)`, then `U ≤ u` and `V ≤ w` on `[p, r]` (the ratio argument). -/
theorem ratio_compare {U V u w : ℝ → ℝ} {p r s h H : ℝ} (hpr : p ≤ r) (hs : 0 < s)
    (hHH : 1 + h * H = 2 * H)
    (hU : AbsolutelyContinuousOnInterval U p r) (hV : AbsolutelyContinuousOnInterval V p r)
    (hu : AbsolutelyContinuousOnInterval u p r) (hw : AbsolutelyContinuousOnInterval w p r)
    (hU0 : ∀ t ∈ Icc p r, 0 ≤ U t ∧ U t < H) (hV0 : ∀ t ∈ Icc p r, 0 ≤ V t ∧ V t < H)
    (hu0 : ∀ t ∈ Icc p r, 0 ≤ u t ∧ u t < H) (hw0 : ∀ t ∈ Icc p r, 0 ≤ w t ∧ w t < H)
    (hUp : U p ≤ u p) (hVr : V r ≤ w r)
    (hdU : ∀ᵐ t, t ∈ Ioo p r → 0 < U t → s * deriv U t + h * U t ≤ -1 + 2 * V t)
    (hdV : ∀ᵐ t, t ∈ Ioo p r → 0 < V t → -(s * deriv V t) + h * V t ≤ -1 + 2 * U t)
    (hdu : ∀ᵐ t, t ∈ Ioo p r → -1 + 2 * w t ≤ s * deriv u t + h * u t)
    (hdw : ∀ᵐ t, t ∈ Ioo p r → -1 + 2 * u t ≤ -(s * deriv w t) + h * w t) :
    ∀ t ∈ Icc p r, U t ≤ u t ∧ V t ≤ w t := by
  have hcU := hU.continuousOn; have hcV := hV.continuousOn
  have hcu := hu.continuousOn; have hcw := hw.continuousOn
  rw [uIcc_of_le hpr] at hcU hcV hcu hcw
  set R : ℝ → ℝ := fun t => min ((H - U t) / (H - u t)) ((H - V t) / (H - w t)) with hR
  have hRc : ContinuousOn R (Icc p r) := by
    refine ContinuousOn.inf ?_ ?_
    · exact (continuousOn_const.sub hcU).div (continuousOn_const.sub hcu)
        (fun t ht => by linarith [(hu0 t ht).2])
    · exact (continuousOn_const.sub hcV).div (continuousOn_const.sub hcw)
        (fun t ht => by linarith [(hw0 t ht).2])
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpr) hRc
  set m := R t₀ with hm
  have hratio1 : ∀ t ∈ Icc p r, m * (H - u t) ≤ H - U t := fun t ht => by
    have h1 : m ≤ R t := hmin ht
    have h2 : R t ≤ (H - U t) / (H - u t) := min_le_left _ _
    have := (le_div_iff₀ (by linarith [(hu0 t ht).2])).1 (h1.trans h2)
    linarith
  have hratio2 : ∀ t ∈ Icc p r, m * (H - w t) ≤ H - V t := fun t ht => by
    have h1 : m ≤ R t := hmin ht
    have h2 : R t ≤ (H - V t) / (H - w t) := min_le_right _ _
    have := (le_div_iff₀ (by linarith [(hw0 t ht).2])).1 (h1.trans h2)
    linarith
  have hm0 : 0 < m := by
    have h1 := (hU0 t₀ ht₀); have h2 := (hu0 t₀ ht₀); have h3 := hV0 t₀ ht₀
    have h4 := hw0 t₀ ht₀
    exact lt_min (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))
  have hH : 0 < H := by linarith [(hU0 p (left_mem_Icc.2 hpr)).1, (hU0 p (left_mem_Icc.2 hpr)).2]
  have hm1 : 1 ≤ m := by
    by_contra hlt
    push Not at hlt
    set D1 : ℝ → ℝ := fun t => H - U t - m * (H - u t) with hD1
    set D2 : ℝ → ℝ := fun t => H - V t - m * (H - w t) with hD2
    have hD1ac : AbsolutelyContinuousOnInterval D1 p r :=
      ((ac_of_contDiff contDiff_const).fun_sub hU).fun_sub
        (((ac_of_contDiff contDiff_const).fun_sub hu).const_mul m)
    have hD2ac : AbsolutelyContinuousOnInterval D2 p r :=
      ((ac_of_contDiff contDiff_const).fun_sub hV).fun_sub
        (((ac_of_contDiff contDiff_const).fun_sub hw).const_mul m)
    have hD1nn : ∀ t ∈ Icc p r, 0 ≤ D1 t := fun t ht => by
      simp only [hD1]; linarith [hratio1 t ht]
    have hD2nn : ∀ t ∈ Icc p r, 0 ≤ D2 t := fun t ht => by
      simp only [hD2]; linarith [hratio2 t ht]
    have hUd := hU.ae_differentiableAt
    have hud := hu.ae_differentiableAt
    have hVd := hV.ae_differentiableAt
    have hwd := hw.ae_differentiableAt
    -- `D1 > 0` by forward integration
    have hpos1 : ∀ t ∈ Icc p r, -(exp (h / s * t) * D1 t) < 0 := by
      refine barrier_strict' (u := U) hpr ((ac_exp_mul hD1ac _).fun_neg) hcU ?_ ?_ ?_
      · have : 0 < D1 p := by
          simp only [hD1]
          have := (hu0 p (left_mem_Icc.2 hpr)).2
          nlinarith
        have := exp_pos (h / s * p); nlinarith
      · intro t ht hUt
        have hU' : U t = 0 := le_antisymm hUt (hU0 t ht).1
        have : 0 < D1 t := by
          simp only [hD1, hU']; have := (hu0 t ht).1; nlinarith
        have := exp_pos (h / s * t); nlinarith
      · filter_upwards [hdU, hdu, hdV.and hdw, hUd, hud] with t h1 h2 _ h4 h5 ht hUt
        have htI : t ∈ uIcc p r := by rw [uIcc_of_le hpr]; exact Ioo_subset_Icc_self ht
        have hDD : HasDerivAt D1 (0 - deriv U t - m * (0 - deriv u t)) t :=
          (((hasDerivAt_const t H).sub (h4 htI).hasDerivAt).sub
            (((hasDerivAt_const t H).sub (h5 htI).hasDerivAt).const_mul m))
        have hφ : HasDerivAt (fun t => -(exp (h / s * t) * D1 t)) _ t :=
          (hasDerivAt_exp_mul hDD (h / s)).neg
        rw [hφ.deriv]
        have k1 := h1 ht hUt
        have k2 := h2 ht
        have k3 := hD2nn t (Ioo_subset_Icc_self ht)
        simp only [hD1, hD2] at k3 ⊢
        have key : 0 ≤ h / s * (H - U t - m * (H - u t)) + (0 - deriv U t - m * (0 - deriv u t)) := by
          have e : h / s * (H - U t - m * (H - u t)) + (0 - deriv U t - m * (0 - deriv u t)) =
            (h * (H - U t - m * (H - u t)) - s * deriv U t + m * (s * deriv u t)) / s := by
            field_simp; ring
          rw [e]
          apply div_nonneg _ hs.le
          nlinarith
        have := exp_pos (h / s * t)
        nlinarith
    -- `D2 > 0` by backward integration
    have hpos2 : ∀ t ∈ Icc p r, -(exp (-(h / s) * t) * D2 t) < 0 := by
      refine barrier_strict_back (u := V) hpr ((ac_exp_mul hD2ac _).fun_neg) hcV ?_ ?_ ?_
      · have : 0 < D2 r := by
          simp only [hD2]
          have := (hw0 r (right_mem_Icc.2 hpr)).2
          nlinarith
        have := exp_pos (-(h / s) * r); nlinarith
      · intro t ht hVt
        have hV' : V t = 0 := le_antisymm hVt (hV0 t ht).1
        have : 0 < D2 t := by
          simp only [hD2, hV']; have := (hw0 t ht).1; nlinarith
        have := exp_pos (-(h / s) * t); nlinarith
      · filter_upwards [hdV, hdw, hVd, hwd] with t h1 h2 h4 h5 ht hVt
        have htI : t ∈ uIcc p r := by rw [uIcc_of_le hpr]; exact Ioo_subset_Icc_self ht
        have hDD : HasDerivAt D2 (0 - deriv V t - m * (0 - deriv w t)) t :=
          (((hasDerivAt_const t H).sub (h4 htI).hasDerivAt).sub
            (((hasDerivAt_const t H).sub (h5 htI).hasDerivAt).const_mul m))
        have hφ : HasDerivAt (fun t => -(exp (-(h / s) * t) * D2 t)) _ t :=
          (hasDerivAt_exp_mul hDD (-(h / s))).neg
        rw [hφ.deriv]
        have k1 := h1 ht hVt
        have k2 := h2 ht
        have k3 := hD1nn t (Ioo_subset_Icc_self ht)
        simp only [hD1, hD2] at k3 ⊢
        have key : -(h / s) * (H - V t - m * (H - w t)) + (0 - deriv V t - m * (0 - deriv w t))
            ≤ 0 := by
          have e : -(h / s) * (H - V t - m * (H - w t)) + (0 - deriv V t - m * (0 - deriv w t)) =
            -((h * (H - V t - m * (H - w t)) + s * deriv V t - m * (s * deriv w t)) / s) := by
            field_simp; ring
          rw [e, neg_nonpos]
          apply div_nonneg _ hs.le
          nlinarith
        have := exp_pos (-(h / s) * t)
        nlinarith
    -- at the minimum one of the two vanishes
    have h1 := hpos1 t₀ ht₀
    have h2 := hpos2 t₀ ht₀
    have e1 : 0 < D1 t₀ := by
      by_contra hc; push Not at hc; have := exp_pos (h / s * t₀); nlinarith
    have e2 : 0 < D2 t₀ := by
      by_contra hc; push Not at hc; have := exp_pos (-(h / s) * t₀); nlinarith
    simp only [hD1, hD2] at e1 e2
    have hu1 := (hu0 t₀ ht₀).2
    have hw1 := (hw0 t₀ ht₀).2
    rcases min_choice ((H - U t₀) / (H - u t₀)) ((H - V t₀) / (H - w t₀)) with hc | hc
    · have : m = (H - U t₀) / (H - u t₀) := by rw [hm]; exact hc
      rw [this, div_mul_cancel₀ _ (by linarith)] at e1
      linarith
    · have : m = (H - V t₀) / (H - w t₀) := by rw [hm]; exact hc
      rw [this, div_mul_cancel₀ _ (by linarith)] at e2
      linarith
  intro t ht
  have hu1 := (hu0 t ht).2
  have hw1 := (hw0 t ht).2
  constructor
  · have := hratio1 t ht; nlinarith
  · have := hratio2 t ht; nlinarith

end AngledSofa.Obtuse.PatternI.P2086
