import SofaProof.Obtuse.PatternI.C2076Props

/-!
# Lemma 20.7.4: floor width from two fixed contacts

For `0 < δ < π/2` with `sin δ < √3 − 1`, the function
`L(x) = min_{0 ≤ t ≤ x} (sec(x − t) + t/2)` on `[0, δ]` is convex. It agrees with `sec` up to
`δ*` (where `sec'(δ*) = 1/2`, i.e. `sin δ* = √2 − 1`) and continues along the tangent there.
Moreover `δ/2 < δ*` and `L(δ) − 1 > (3/4) sin δ (sec δ − 1)` (20.10).

## Proof

Following the printed proof, substitute `r = x − t`. The function minimized is then
`x/2 + (sec r − r/2)`, with `r ∈ [0, x]`.

* The derivative `k(r) = sec' r = sin r / cos² r` increases on `[0, π/2)`. So `sec` lies above
  its tangents (`tangent`), and `k(δ*) = 1/2`.
* The minimizing `r` is `min(x, δ*)` (`Lfun_eq`). Below `δ*` the tangent at `x` has slope
  `k(x) ≤ 1/2`. Above `δ*` the tangent at `δ*` has slope `1/2`.
* Convexity: `L` is the infimal convolution of the convex `sec` and the linear `t/2`. The
  minimizers of a convex combination of two points can be combined.
* `δ/2 < δ*`: from `cos δ > 2/3` we get `sin²(δ/2) = (1 − cos δ)/2 < 1/6 < (√2 − 1)²`.
* (20.10): with `y = δ/2`, the tangent of `sec` at `y` gives `L(δ) ≥ sec y + y sec' y`. Then
  `y ≥ sin y`, `sec y − 1 ≥ sin² y/2`, `cos δ > 2/3` and `sin δ < 3/4` finish the bound.

## Main statements

* `C2076.lem2074 : Lem2074`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set

namespace L2074

/-- `k(r) = sec' r = sin r / cos² r`. -/
def kk (r : ℝ) : ℝ := sin r / cos r ^ 2

theorem cos_pos_of {r : ℝ} (h0 : 0 ≤ r) (h1 : r < π / 2) : 0 < cos r :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩

theorem hasDerivAt_sec {r : ℝ} (hc : cos r ≠ 0) :
    HasDerivAt (fun x => 1 / cos x) (kk r) r := by
  have h := (hasDerivAt_cos r).inv hc
  have e : (fun x => 1 / cos x) = fun y => (cos y)⁻¹ := funext fun _ => one_div _
  have hk : kk r = -(-sin r) / cos r ^ 2 := by rw [kk]; ring
  rw [e, hk]; exact h

theorem kk_le {r r' : ℝ} (h0 : 0 ≤ r) (hrr : r ≤ r') (h1 : r' < π / 2) : kk r ≤ kk r' := by
  have hs : sin r ≤ sin r' :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1.le hrr
  have hc : cos r' ≤ cos r := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) hrr
  have hc' := cos_pos_of (h0.trans hrr) h1
  have hs0 : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  unfold kk
  calc sin r / cos r ^ 2 ≤ sin r / cos r' ^ 2 := by gcongr
    _ ≤ sin r' / cos r' ^ 2 := by gcongr

theorem monoOn_of {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hf x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hf x (Ioo_subset_Icc_self hx)).deriv]; exact h x hx)

theorem antiOn_of {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hf x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hf x (Ioo_subset_Icc_self hx)).deriv]; exact h x hx)

/-- `sec` lies above its tangents on `[0, π/2)`. -/
theorem tangent {y r : ℝ} (hy0 : 0 ≤ y) (hy1 : y < π / 2) (hr0 : 0 ≤ r) (hr1 : r < π / 2) :
    1 / cos y + kk y * (r - y) ≤ 1 / cos r := by
  set φ : ℝ → ℝ := fun x => 1 / cos x - kk y * x with hφ
  have hd : ∀ x, 0 ≤ x → x < π / 2 → HasDerivAt φ (kk x - kk y) x := fun x h0 h1 => by
    have := (hasDerivAt_sec (cos_pos_of h0 h1).ne').sub ((hasDerivAt_id' x).const_mul (kk y))
    rw [mul_one] at this
    exact this
  rcases le_total y r with h | h
  · have hm := monoOn_of (f := φ) (a := y) (b := r)
      (fun x hx => hd x (hy0.trans hx.1) (hx.2.trans_lt hr1))
      (fun x hx => sub_nonneg.2 (kk_le hy0 hx.1.le (hx.2.trans hr1)))
      ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    simp only [hφ] at hm
    linarith
  · have hm := antiOn_of (f := φ) (a := r) (b := y)
      (fun x hx => hd x (hr0.trans hx.1) (hx.2.trans_lt hy1))
      (fun x hx => sub_nonpos.2 (kk_le (hr0.trans hx.1.le) hx.2.le hy1))
      ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    simp only [hφ] at hm
    linarith

/-! ## The angle `δ*` -/

theorem sqrt2_lt : √2 < 1.415 := by
  rw [sqrt_lt' (by norm_num)]; norm_num

theorem one_lt_sqrt2 : 1 < √2 := by
  rw [lt_sqrt (by norm_num)]; norm_num

theorem sin_δstar : sin δstar = √2 - 1 :=
  sin_arcsin (by linarith [one_lt_sqrt2]) (by linarith [sqrt2_lt])

theorem δstar_pos : 0 < δstar := arcsin_pos.2 (by linarith [one_lt_sqrt2])

theorem δstar_lt : δstar < π / 2 := arcsin_lt_pi_div_two.2 (by linarith [sqrt2_lt])

theorem cos_sq_δstar : cos δstar ^ 2 = 2 * √2 - 2 := by
  have h2 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [cos_sq', sin_δstar]
  linear_combination (-1 : ℝ) * h2

theorem kk_δstar : kk δstar = 1 / 2 := by
  rw [kk, sin_δstar, cos_sq_δstar, div_eq_iff (by linarith [one_lt_sqrt2])]
  ring

/-! ## The minimum -/

/-- The lower bound: every value of the minimized function is at least the value at
`r = min(x, δ*)`. -/
theorem lower {x t : ℝ} (hx0 : 0 ≤ x) (hx1 : x < π / 2) (ht : t ∈ Icc 0 x) :
    1 / cos (min x δstar) + (x - min x δstar) / 2 ≤ 1 / cos (x - t) + t / 2 := by
  have hr0 : 0 ≤ x - t := by linarith [ht.2]
  have hr1 : x - t < π / 2 := by linarith [ht.1]
  rcases le_total x δstar with h | h
  · rw [min_eq_left h]
    have T := tangent hx0 hx1 hr0 hr1
    have hk : kk x ≤ 1 / 2 := kk_δstar ▸ kk_le hx0 h δstar_lt
    have : (1 / 2) * (x - t - x) ≤ kk x * (x - t - x) :=
      mul_le_mul_of_nonpos_right hk (by linarith [ht.1])
    linarith
  · rw [min_eq_right h]
    have T := tangent δstar_pos.le δstar_lt hr0 hr1
    rw [kk_δstar] at T
    linarith

/-- **The minimum**: `L(x) = sec(min(x, δ*)) + (x − min(x, δ*))/2` on `[0, π/2)`. -/
theorem Lfun_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < π / 2) :
    Lfun x = 1 / cos (min x δstar) + (x - min x δstar) / 2 := by
  unfold Lfun
  apply IsLeast.csInf_eq
  constructor
  · have hm : 0 ≤ min x δstar := le_min hx0 δstar_pos.le
    refine ⟨x - min x δstar, ⟨sub_nonneg.2 (min_le_left _ _), by linarith⟩, ?_⟩
    simp only [sub_sub_cancel]
  · rintro _ ⟨t, ht, rfl⟩
    exact lower hx0 hx1 ht

theorem Lfun_le {x t : ℝ} (hx0 : 0 ≤ x) (hx1 : x < π / 2) (ht : t ∈ Icc 0 x) :
    Lfun x ≤ 1 / cos (x - t) + t / 2 := by
  rw [Lfun_eq hx0 hx1]; exact lower hx0 hx1 ht

/-! ## Convexity -/

theorem convexOn_Lfun {δ : ℝ} (hδ : δ < π / 2) : ConvexOn ℝ (Icc 0 δ) Lfun := by
  refine ⟨convex_Icc 0 δ, fun x₁ hx₁ x₂ hx₂ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : x₁ < π / 2 := hx₁.2.trans_lt hδ
  have h2 : x₂ < π / 2 := hx₂.2.trans_lt hδ
  have hm₁ : 0 ≤ min x₁ δstar := le_min hx₁.1 δstar_pos.le
  have hm₂ : 0 ≤ min x₂ δstar := le_min hx₂.1 δstar_pos.le
  have hm₁' : min x₁ δstar ≤ δstar := min_le_right _ _
  have hm₂' : min x₂ δstar ≤ δstar := min_le_right _ _
  have hm₁x : min x₁ δstar ≤ x₁ := min_le_left _ _
  have hm₂x : min x₂ δstar ≤ x₂ := min_le_left _ _
  -- the combined minimizer
  set r := a * min x₁ δstar + b * min x₂ δstar with hr
  set t := a * (x₁ - min x₁ δstar) + b * (x₂ - min x₂ δstar) with ht
  have hr0 : 0 ≤ r := by positivity
  have hrδ : r ≤ δstar := by nlinarith
  have hr1 : r < π / 2 := hrδ.trans_lt δstar_lt
  have hx0 : 0 ≤ a * x₁ + b * x₂ := by nlinarith [hx₁.1, hx₂.1]
  have hxδ : a * x₁ + b * x₂ ≤ δ := by
    nlinarith [mul_le_mul_of_nonneg_left hx₁.2 ha, mul_le_mul_of_nonneg_left hx₂.2 hb]
  have hx1 : a * x₁ + b * x₂ < π / 2 := hxδ.trans_lt hδ
  have htI : t ∈ Icc 0 (a * x₁ + b * x₂) := ⟨by nlinarith, by nlinarith⟩
  have hL := Lfun_le hx0 hx1 htI
  have hxt : a * x₁ + b * x₂ - t = r := by rw [hr, ht]; ring
  rw [hxt] at hL
  have T1 := mul_le_mul_of_nonneg_left (tangent hr0 hr1 hm₁ (hm₁'.trans_lt δstar_lt)) ha
  have T2 := mul_le_mul_of_nonneg_left (tangent hr0 hr1 hm₂ (hm₂'.trans_lt δstar_lt)) hb
  have e : a * (1 / cos r + kk r * (min x₁ δstar - r)) +
      b * (1 / cos r + kk r * (min x₂ δstar - r)) = 1 / cos r := by
    rw [hr]; linear_combination (1 / cos r - kk r * r) * hab
  rw [Lfun_eq hx₁.1 h1, Lfun_eq hx₂.1 h2]
  nlinarith

/-! ## The two inequalities -/

theorem cos_gt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) :
    2 / 3 < cos δ := by
  have hc := cos_pos_of h0.le h1
  have hs0 := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h3' : 1.732 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hsc := sin_sq_add_cos_sq δ
  have hsq := mul_self_lt_mul_self hs0.le hs
  have hc2 : 4 / 9 < cos δ ^ 2 := by nlinarith
  by_contra hn; push Not at hn
  nlinarith [mul_le_mul hn hn hc.le (by norm_num : (0:ℝ) ≤ 2 / 3)]

theorem half_lt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) :
    δ / 2 < δstar := by
  have hC := cos_gt h0 h1 hs
  have e : cos δ = 1 - 2 * sin (δ / 2) ^ 2 := by
    have h2 := sin_sq_add_cos_sq (δ / 2)
    have := cos_two_mul (δ / 2)
    rw [show 2 * (δ / 2) = δ by ring] at this
    linarith
  have hy0 : 0 ≤ sin (δ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hlt : sin (δ / 2) < sin δstar := by
    rw [sin_δstar]
    have := sqrt2_lt
    have h2 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    by_contra hc; push Not at hc
    have hsq := mul_self_le_mul_self (by linarith [one_lt_sqrt2]) hc
    nlinarith
  by_contra hc; push Not at hc
  have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [δstar_pos, pi_pos])
    (by linarith) hc
  linarith

theorem ineq2010 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) :
    3 / 4 * sin δ * (1 / cos δ - 1) < Lfun δ - 1 := by
  set y := δ / 2 with hy
  have hy0 : 0 < y := by linarith
  have hy1 : y < π / 2 := by linarith
  have hyδ := half_lt h0 h1 hs
  -- `L(δ) ≥ sec y + y k(y)`
  have hlow : 1 / cos y + y * kk y ≤ Lfun δ := by
    rw [Lfun_eq h0.le h1]
    have hm0 : 0 ≤ min δ δstar := le_min h0.le δstar_pos.le
    have hmδ : min δ δstar ≤ δ := min_le_left _ _
    have T := tangent hy0.le hy1 hm0 (hmδ.trans_lt h1)
    have hk : kk y ≤ 1 / 2 := kk_δstar ▸ kk_le hy0.le hyδ.le δstar_lt
    nlinarith [mul_nonneg (show 0 ≤ δ - min δ δstar by linarith) (show 0 ≤ 1 / 2 - kk y by linarith)]
  -- the trigonometric bounds
  set c := cos y with hcdef
  set s1 := sin y with hs1def
  have hc : 0 < c := cos_pos_of hy0.le hy1
  have hc1 : c < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) hy1.le hy0
    rwa [cos_zero] at this
  have hs10 : 0 ≤ s1 := sin_nonneg_of_nonneg_of_le_pi hy0.le (by linarith [pi_pos])
  have hs1y : s1 ≤ y := sin_le hy0.le
  have hsq : s1 ^ 2 = 1 - c ^ 2 := by rw [hs1def, hcdef]; linarith [sin_sq_add_cos_sq y]
  have hCd : cos δ = 2 * c ^ 2 - 1 := by
    rw [hcdef, hy, ← cos_two_mul]; ring_nf
  have hC := cos_gt h0 h1 hs
  have hC1 : cos δ < 1 := by nlinarith
  have hS0 : 0 < sin δ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hS : sin δ < 3 / 4 := by
    have h3' : √3 < 1.75 := by rw [sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hc2 : 5 / 6 < c ^ 2 := by nlinarith
  -- `sec y − 1 ≥ (1 − c²)/2` and `y k(y) ≥ (1 − c²)/c²`
  have A1 : (1 - c ^ 2) / 2 ≤ 1 / c - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    nlinarith [mul_nonneg (sq_nonneg (c - 1)) (show 0 ≤ c + 2 by linarith)]
  have A2 : (1 - c ^ 2) / c ^ 2 ≤ y * kk y := by
    rw [kk, ← hcdef, ← hs1def, ← hsq, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg c)
  have hP : 9 / 8 * (1 - c ^ 2) / cos δ ≤ (1 - c ^ 2) / 2 + (1 - c ^ 2) / c ^ 2 := by
    rw [div_add_div _ _ two_ne_zero (by positivity), div_le_div_iff₀ (by linarith) (by positivity),
      hCd]
    have h16 : 0 ≤ 16 * c ^ 4 + 6 * c ^ 2 - 16 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ 1 - c ^ 2 by nlinarith) h16]
  have hR1 : 0 < 1 / cos δ - 1 := by
    rw [sub_pos, lt_div_iff₀ (by linarith)]; linarith
  have hR : 3 / 4 * sin δ * (1 / cos δ - 1) < 9 / 16 * (1 / cos δ - 1) := by
    nlinarith [mul_lt_mul_of_pos_right hS hR1]
  have hE : 9 / 16 * (1 / cos δ - 1) = 9 / 8 * (1 - c ^ 2) / cos δ := by
    have hne : cos δ ≠ 0 := by linarith
    field_simp
    rw [hCd]; ring
  linarith

end L2074

open L2074 in
/-- **Lemma 20.7.4** (floor width from two fixed contacts). -/
theorem lem2074 : Lem2074 := by
  intro δ h0 h1 hs
  refine ⟨convexOn_Lfun h1, fun x hx hxs => ?_, fun x hx hxs => ?_, ?_, half_lt h0 h1 hs,
    ineq2010 h0 h1 hs⟩
  · rw [Lfun_eq hx.1 (hx.2.trans_lt h1), min_eq_left hxs, sub_self, zero_div, add_zero]
  · rw [Lfun_eq hx.1 (hx.2.trans_lt h1), min_eq_right hxs]
  · have := kk_δstar; rwa [kk] at this

end AngledSofa.Obtuse.PatternI.C2076
