import SofaProof.Obtuse.PatternI.P2086Cmp

/-!
# Section 20.8: the linear comparison of Lemma 20.8.3(b)

With incoming values at most `a < H`, compare with the piecewise linear pair
`u = ℓ + (h/2) ρ`, `w = (h/2) ℓ + ρ`, where `ℓ` falls from `a` at the left end with slope `-1/s`
and `ρ` rises to `a` at the right end with slope `1/s`. The time variable is `t = s y`, so the
slopes of the paper become `∓ 1/s`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

/-- The falling ramp `ℓ(t) = (a − (t − p)/s)₊`. -/
def rampL (a p s : ℝ) (t : ℝ) : ℝ := max (a - (t - p) / s) 0

/-- The rising ramp `ρ(t) = (a − (r − t)/s)₊`. -/
def rampR (a r s : ℝ) (t : ℝ) : ℝ := max (a - (r - t) / s) 0

lemma rampL_nonneg (a p s t : ℝ) : 0 ≤ rampL a p s t := le_max_right _ _
lemma rampR_nonneg (a r s t : ℝ) : 0 ≤ rampR a r s t := le_max_right _ _

lemma rampL_le {a p s t : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (ht : p ≤ t) : rampL a p s t ≤ a :=
  max_le (by have : 0 ≤ (t - p) / s := div_nonneg (by linarith) hs.le; linarith) ha

lemma rampR_le {a r s t : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (ht : t ≤ r) : rampR a r s t ≤ a :=
  max_le (by have : 0 ≤ (r - t) / s := div_nonneg (by linarith) hs.le; linarith) ha

lemma rampL_eq_zero {a p s t : ℝ} (hs : 0 < s) (ht : p + s * a ≤ t) : rampL a p s t = 0 := by
  refine max_eq_right ?_
  have : a ≤ (t - p) / s := by rw [le_div_iff₀ hs]; linarith
  linarith

lemma rampR_eq_zero {a r s t : ℝ} (hs : 0 < s) (ht : t ≤ r - s * a) : rampR a r s t = 0 := by
  refine max_eq_right ?_
  have : a ≤ (r - t) / s := by rw [le_div_iff₀ hs]; linarith
  linarith

lemma rampL_pos {a p s t : ℝ} (hs : 0 < s) (ht : t < p + s * a) : 0 < a - (t - p) / s := by
  have : (t - p) / s < a := by rw [div_lt_iff₀ hs]; linarith
  linarith

lemma rampR_pos {a r s t : ℝ} (hs : 0 < s) (ht : r - s * a < t) : 0 < a - (r - t) / s := by
  have : (r - t) / s < a := by rw [div_lt_iff₀ hs]; linarith
  linarith

lemma rampL_neg {a p s t : ℝ} (hs : 0 < s) (ht : p + s * a < t) : a - (t - p) / s < 0 := by
  have : a < (t - p) / s := by rw [lt_div_iff₀ hs]; linarith
  linarith

lemma rampR_neg {a r s t : ℝ} (hs : 0 < s) (ht : t < r - s * a) : a - (r - t) / s < 0 := by
  have : a < (r - t) / s := by rw [lt_div_iff₀ hs]; linarith
  linarith

lemma hasDerivAt_rampL_arg (a p s t : ℝ) :
    HasDerivAt (fun x => a - (x - p) / s) (0 - 1 / s) t :=
  (hasDerivAt_const t a).sub (((hasDerivAt_id' t).sub_const p).div_const s)

lemma hasDerivAt_rampR_arg (a r s t : ℝ) :
    HasDerivAt (fun x => a - (r - x) / s) (0 - (0 - 1) / s) t :=
  (hasDerivAt_const t a).sub (((hasDerivAt_const t r).sub (hasDerivAt_id' t)).div_const s)

lemma ac_rampL (a p s c d : ℝ) : AbsolutelyContinuousOnInterval (rampL a p s) c d :=
  ac_posPart (f := fun x => a - (x - p) / s)
    (ac_of_contDiff (contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const s)))

lemma ac_rampR (a r s c d : ℝ) : AbsolutelyContinuousOnInterval (rampR a r s) c d :=
  ac_posPart (f := fun x => a - (r - x) / s)
    (ac_of_contDiff (contDiff_const.sub ((contDiff_const.sub contDiff_id).div_const s)))

/-- The derivatives of the ramps away from their kinks. -/
lemma hasDerivAt_rampL {a p s t : ℝ} (hs : 0 < s) (ht : t ≠ p + s * a) :
    (t < p + s * a ∧ HasDerivAt (rampL a p s) (-(1 / s)) t ∧ rampL a p s t = a - (t - p) / s) ∨
    (p + s * a < t ∧ HasDerivAt (rampL a p s) 0 t ∧ rampL a p s t = 0) := by
  rcases lt_or_gt_of_ne ht with h1 | h1
  · left
    have hpos := rampL_pos hs h1
    refine ⟨h1, ?_, max_eq_left hpos.le⟩
    have := hasDerivAt_posPart_of_pos (hasDerivAt_rampL_arg a p s t) hpos
    exact this.congr_deriv (by ring)
  · right
    have hneg := rampL_neg hs h1
    exact ⟨h1, hasDerivAt_posPart_of_neg (hasDerivAt_rampL_arg a p s t).continuousAt hneg,
      max_eq_right hneg.le⟩

lemma hasDerivAt_rampR {a r s t : ℝ} (hs : 0 < s) (ht : t ≠ r - s * a) :
    (r - s * a < t ∧ HasDerivAt (rampR a r s) (1 / s) t ∧ rampR a r s t = a - (r - t) / s) ∨
    (t < r - s * a ∧ HasDerivAt (rampR a r s) 0 t ∧ rampR a r s t = 0) := by
  rcases lt_or_gt_of_ne ht with h1 | h1
  · right
    have hneg := rampR_neg hs h1
    exact ⟨h1, hasDerivAt_posPart_of_neg (hasDerivAt_rampR_arg a r s t).continuousAt hneg,
      max_eq_right hneg.le⟩
  · left
    have hpos := rampR_pos hs h1
    refine ⟨h1, ?_, max_eq_left hpos.le⟩
    have := hasDerivAt_posPart_of_pos (hasDerivAt_rampR_arg a r s t) hpos
    exact this.congr_deriv (by ring)

/-- **Lemma 20.8.3(b)**, the linear comparison: below `H`, the negative parts are dominated by
the piecewise linear pair `ℓ + (h/2) ρ`, `(h/2) ℓ + ρ`. -/
theorem linear_compare {U V : ℝ → ℝ} {p r s h H a : ℝ} (hpr : p ≤ r) (hs : 0 < s)
    (hh : 0 ≤ h) (hHH : 1 + h * H = 2 * H)
    (hU : AbsolutelyContinuousOnInterval U p r) (hV : AbsolutelyContinuousOnInterval V p r)
    (hU0 : ∀ t ∈ Icc p r, 0 ≤ U t ∧ U t < H) (hV0 : ∀ t ∈ Icc p r, 0 ≤ V t ∧ V t < H)
    (ha0 : 0 ≤ a) (haH : a < H) (hUp : U p ≤ a) (hVr : V r ≤ a)
    (hgap : 2 * (s * a) ≤ r - p)
    (hdU : ∀ᵐ t, t ∈ Ioo p r → 0 < U t → s * deriv U t + h * U t ≤ -1 + 2 * V t)
    (hdV : ∀ᵐ t, t ∈ Ioo p r → 0 < V t → -(s * deriv V t) + h * V t ≤ -1 + 2 * U t) :
    ∀ t ∈ Icc p r, U t ≤ rampL a p s t + h / 2 * rampR a r s t ∧
      V t ≤ h / 2 * rampL a p s t + rampR a r s t := by
  have hH0 : 0 < H := ha0.trans_lt haH
  have h2h : (2 - h) * H = 1 := by linarith
  have h2 : 0 < 2 - h := by
    by_contra hc; push Not at hc; nlinarith
  -- at every point one of the two ramps vanishes
  have hdisj : ∀ t, rampL a p s t = 0 ∨ rampR a r s t = 0 := by
    intro t
    by_cases ht : p + s * a ≤ t
    · exact Or.inl (rampL_eq_zero hs ht)
    · exact Or.inr (rampR_eq_zero hs (by push Not at ht; linarith))
  have hbd : ∀ t ∈ Icc p r, rampL a p s t ≤ a ∧ rampR a r s t ≤ a := fun t ht =>
    ⟨rampL_le hs ha0 ht.1, rampR_le hs ha0 ht.2⟩
  have hsmall : ∀ x, 0 ≤ x → x ≤ a → h / 2 * x < H := by
    intro x hx0 hxa
    have : h / 2 * x ≤ x := by nlinarith
    linarith
  refine ratio_compare hpr hs hHH hU hV ((ac_rampL a p s p r).fun_add
    ((ac_rampR a r s p r).const_mul (h / 2))) (((ac_rampL a p s p r).const_mul (h / 2)).fun_add
    (ac_rampR a r s p r)) hU0 hV0 ?_ ?_ ?_ ?_ hdU hdV ?_ ?_
  · intro t ht
    have hL := rampL_nonneg a p s t; have hR := rampR_nonneg a r s t
    obtain ⟨hL1, hR1⟩ := hbd t ht
    refine ⟨by positivity, ?_⟩
    rcases hdisj t with h0 | h0
    · rw [h0]; linarith [hsmall _ hR hR1]
    · rw [h0]; linarith
  · intro t ht
    have hL := rampL_nonneg a p s t; have hR := rampR_nonneg a r s t
    obtain ⟨hL1, hR1⟩ := hbd t ht
    refine ⟨by positivity, ?_⟩
    rcases hdisj t with h0 | h0
    · rw [h0]; linarith
    · rw [h0]; linarith [hsmall _ hL hL1]
  · have : rampL a p s p = a := by
      rw [rampL, sub_self, zero_div, sub_zero]; exact max_eq_left ha0
    have := rampR_nonneg a r s p
    nlinarith
  · have : rampR a r s r = a := by
      rw [rampR, sub_self, zero_div, sub_zero]; exact max_eq_left ha0
    have := rampL_nonneg a p s r
    nlinarith
  · filter_upwards [Measure.ae_ne volume (p + s * a), Measure.ae_ne volume (r - s * a)]
      with t h1 h2' ht
    have hs0 : s ≠ 0 := hs.ne'
    rcases hasDerivAt_rampL hs h1 with ⟨hl, hdl, hvl⟩ | ⟨hl, hdl, hvl⟩ <;>
    rcases hasDerivAt_rampR hs h2' with ⟨hr, hdr, hvr⟩ | ⟨hr, hdr, hvr⟩
    · exfalso; linarith
    · have hD : deriv (fun t => rampL a p s t + h / 2 * rampR a r s t) t = _ :=
        (hdl.add (hdr.const_mul (h / 2))).deriv
      rw [hD, hvl, hvr]
      field_simp; ring_nf; linarith
    · have hD : deriv (fun t => rampL a p s t + h / 2 * rampR a r s t) t = _ :=
        (hdl.add (hdr.const_mul (h / 2))).deriv
      rw [hD, hvl, hvr]
      have hρ : a - (r - t) / s ≤ a := rampR_le hs ha0 ht.2.le |>.trans' (le_max_left _ _)
      have hρ' : (2 - h) * (a - (r - t) / s) ≤ 1 := by nlinarith
      have e : s * (0 + h / 2 * (1 / s)) = h / 2 := by field_simp; ring
      nlinarith
    · have hD : deriv (fun t => rampL a p s t + h / 2 * rampR a r s t) t = _ :=
        (hdl.add (hdr.const_mul (h / 2))).deriv
      rw [hD, hvl, hvr]; norm_num
  · filter_upwards [Measure.ae_ne volume (p + s * a), Measure.ae_ne volume (r - s * a)]
      with t h1 h2' ht
    have hs0 : s ≠ 0 := hs.ne'
    rcases hasDerivAt_rampL hs h1 with ⟨hl, hdl, hvl⟩ | ⟨hl, hdl, hvl⟩ <;>
    rcases hasDerivAt_rampR hs h2' with ⟨hr, hdr, hvr⟩ | ⟨hr, hdr, hvr⟩
    · exfalso; linarith
    · have hD : deriv (fun t => h / 2 * rampL a p s t + rampR a r s t) t = _ :=
        ((hdl.const_mul (h / 2)).add hdr).deriv
      rw [hD, hvl, hvr]
      have hℓ : a - (t - p) / s ≤ a := rampL_le hs ha0 ht.1.le |>.trans' (le_max_left _ _)
      have hℓ' : (2 - h) * (a - (t - p) / s) ≤ 1 := by nlinarith
      have e : s * (h / 2 * -(1 / s) + 0) = -(h / 2) := by field_simp; ring
      nlinarith
    · have hD : deriv (fun t => h / 2 * rampL a p s t + rampR a r s t) t = _ :=
        ((hdl.const_mul (h / 2)).add hdr).deriv
      rw [hD, hvl, hvr]
      field_simp; ring_nf; linarith
    · have hD : deriv (fun t => h / 2 * rampL a p s t + rampR a r s t) t = _ :=
        ((hdl.const_mul (h / 2)).add hdr).deriv
      rw [hD, hvl, hvr]; norm_num

end AngledSofa.Obtuse.PatternI.P2086
