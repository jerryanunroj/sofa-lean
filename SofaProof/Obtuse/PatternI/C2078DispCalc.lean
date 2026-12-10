import SofaProof.Obtuse.PatternI.C2076Lem2074

/-!
# The displacement bound of Theorem 20.7.5: the real-variable part

This file proves the comparison of speeds in the proof of Theorem 20.7.5 ("Displacement of the
inner wall"), for an abstract excess speed `E`. Write `t = π/2 + x`, `B = sin δ`, `s = cos δ`,
`D = sec δ` and `A = B(D − 1)/4 · (1 − x₀/δ)` (20.12). The printed proof measures the leftward
motion `X(x) = ∫_{x₀}^x (ρ_α(π/2 + y) − 1)⁺ cos(δ − y) dy` and shows:

* "`F > 0 : ρ_α ≤ G ≤ D cot(t/2) = D(sec x − tan x)`, `F < 0 : ρ_α ≤ −G ≤ D tan(t/2) =
  D(sec x + tan x)`." These are `gp` and `gm`.
* "To bound the contribution from `F > 0`, let `λ` be the angle where `D(sec λ − tan λ) = 1`.
  Then `sin λ = B²/(1 + s²) < B/2`, `λ < δ/2` … The bound `D cot(π/4 + x/2)` is convex, so its
  excess over one lies below the chord from `D − 1` to zero on `[0, λ]`. Also `cos(δ − x) ≤ cos λ`
  there. Integrating this triangle bounds the entire contribution from `F > 0` by
  `(D − 1)/2 · λ cos λ (1 − x₀/λ)²₊ ≤ A` (20.12), using `λ cos λ ≤ sin λ`" (`int_k_le`).
* "the faster motion requires `X(x) > D − sec x`. Let `ν` be the first point of equality …
  Only the first contribution is possible up to `ν`, hence `D − sec ν = X(ν) ≤ A`."
* "For `ν ≤ x ≤ δ` … `D(Q + Y) − 1 ≤ 2 sec' x`" with `Q = sec x`, `Y = tan x` (`gm_le`).
  "The contribution from `F < 0` is therefore at most `2(D − sec ν) ≤ 2A`. Together the two signs
  give `X(δ) ≤ 3A`."

The hypothesis on `E` (`core`) records, almost everywhere, the dichotomy of the printed proof:
either `E ≤ cos(δ − x)(gp − 1)⁺` (the slower motion), or `E ≤ gm − 1` and the faster motion has
begun, `D − sec x < X(x)`. After `ν` we bound both motions by the faster one, which gives the same
total `A + 2A`.

## Main statements

* `Disp.core`: `X(y) ≤ 3A` for `x₀ ≤ y < δ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.Disp

open Real Set MeasureTheory intervalIntegral

/-- `D(sec x − tan x) = D cot(π/4 + x/2)`, the bound for `ρ_α` where `F > 0`. -/
def gp (δ x : ℝ) : ℝ := (1 - sin x) / (cos δ * cos x)

/-- `D(sec x + tan x) = D tan(π/4 + x/2)`, the bound for `ρ_α` where `F < 0`. -/
def gm (δ x : ℝ) : ℝ := (1 + sin x) / (cos δ * cos x)

/-- `A = B(D − 1)/4 · (1 − x₀/δ)` (20.12), with `B = sin δ`, `D = sec δ`. -/
def Acst (δ x₀ : ℝ) : ℝ := sin δ * (1 / cos δ - 1) / 4 * (1 - x₀ / δ)

/-- `σ = sin λ = B²/(1 + s²) = (1 − s²)/(1 + s²)`. -/
def sig (δ : ℝ) : ℝ := (1 - cos δ ^ 2) / (1 + cos δ ^ 2)

/-- The angle `λ` with `D(sec λ − tan λ) = 1`. -/
def lam (δ : ℝ) : ℝ := arcsin (sig δ)

/-- The chord bound `(D − 1) cos λ (1 − x/λ)⁺` for the slower motion. -/
def kfun (δ x : ℝ) : ℝ := (1 / cos δ - 1) * cos (lam δ) * max (1 - x / lam δ) 0

/-! ## An integral bound from an antiderivative -/

theorem integral_le_of_deriv {f F f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (f' x) x) (hc : ContinuousOn f' (Icc a b))
    (hf : IntervalIntegrable f volume a b) (hle : ∀ᵐ x, x ∈ Ioo a b → f x ≤ f' x) :
    ∫ x in a..b, f x ≤ F b - F a := by
  have hi : IntervalIntegrable f' volume a b := hc.intervalIntegrable_of_Icc hab
  rw [← integral_eq_sub_of_hasDerivAt (fun x hx => hF x (by rwa [uIcc_of_le hab] at hx)) hi]
  refine integral_mono_ae_restrict hab hf hi ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (ae_restrict_iff' measurableSet_Ioo).2 hle

/-- An a.e. comparison on `(a, b)` gives the comparison of integrals. -/
theorem integral_mono_ae_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hle : ∀ᵐ x, x ∈ Ioo a b → f x ≤ g x) : ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  refine integral_mono_ae_restrict hab hf hg ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (ae_restrict_iff' measurableSet_Ioo).2 hle

/-! ## Basic facts -/

section Basic

variable {δ : ℝ}

theorem cos_pos' (h0 : 0 < δ) (h1 : δ < π / 2) : 0 < cos δ :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩

theorem sin_pos' (h0 : 0 < δ) (h1 : δ < π / 2) : 0 < sin δ :=
  sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])

theorem sin_lt_34 (hs : sin δ < √3 - 1) : sin δ < 3 / 4 := by
  have h3' : √3 < 1.75 := by rw [sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- `B² + 2B < 2`. -/
theorem sq_add_two_mul_lt (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) :
    sin δ ^ 2 + 2 * sin δ < 2 := by
  have hB := sin_pos' h0 h1
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h1' : sin δ + 1 < √3 := by linarith
  have := mul_self_lt_mul_self (by linarith) h1'
  nlinarith

theorem sig_pos (h0 : 0 < δ) (h1 : δ < π / 2) : 0 < sig δ := by
  have hB := sin_pos' h0 h1
  have e := sin_sq_add_cos_sq δ
  unfold sig
  apply div_pos _ (by positivity)
  nlinarith

theorem sig_lt_half (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) :
    sig δ < sin δ / 2 := by
  have hB := sin_pos' h0 h1
  have e := sin_sq_add_cos_sq δ
  have h := sq_add_two_mul_lt h0 h1 hs
  unfold sig
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem sig_lt_one (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) : sig δ < 1 := by
  have := sig_lt_half h0 h1 hs
  have := sin_le_one δ
  linarith

theorem sin_lam (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) : sin (lam δ) = sig δ :=
  sin_arcsin (by linarith [sig_pos h0 h1]) (sig_lt_one h0 h1 hs).le

theorem cos_lam (h0 : 0 < δ) (h1 : δ < π / 2) : cos (lam δ) = 2 * cos δ / (1 + cos δ ^ 2) := by
  have hc := cos_pos' h0 h1
  unfold lam
  rw [cos_arcsin]
  have hd : (0 : ℝ) < 1 + cos δ ^ 2 := by positivity
  have e : 1 - sig δ ^ 2 = (2 * cos δ / (1 + cos δ ^ 2)) ^ 2 := by
    unfold sig; field_simp; ring
  rw [e, sqrt_sq (by positivity)]

theorem lam_pos (h0 : 0 < δ) (h1 : δ < π / 2) : 0 < lam δ := arcsin_pos.2 (sig_pos h0 h1)

/-- `λ < δ/2`: "`sin δ = 2 sin(δ/2) cos(δ/2)`". -/
theorem lam_lt (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) : lam δ < δ / 2 := by
  unfold lam
  rw [arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
  have h2 : sin δ = 2 * sin (δ / 2) * cos (δ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hs2 : 0 < sin (δ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc2 := cos_le_one (δ / 2)
  have := sig_lt_half h0 h1 hs
  nlinarith

theorem lam_lt_pi2 (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) : lam δ < π / 2 := by
  have := lam_lt h0 h1 hs; linarith

theorem cos_lam_pos (h0 : 0 < δ) (h1 : δ < π / 2) : 0 < cos (lam δ) := by
  rw [cos_lam h0 h1]; have := cos_pos' h0 h1; positivity

/-- `λ cos λ ≤ sin λ`. -/
theorem lam_mul_cos_le (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) :
    lam δ * cos (lam δ) ≤ sin (lam δ) := by
  have hl := le_tan (lam_pos h0 h1).le (lam_lt_pi2 h0 h1 hs)
  have hc := cos_lam_pos h0 h1
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at hl
  exact hl

end Basic

/-! ## The bound `gp` and its chord -/

section Chord

/-- `φ(x) = cos x/(1 + sin x) = sec x − tan x`. -/
def phi (x : ℝ) : ℝ := cos x / (1 + sin x)

theorem hasDerivAt_phi {x : ℝ} (hx : 1 + sin x ≠ 0) :
    HasDerivAt phi (-1 / (1 + sin x)) x := by
  have h := (hasDerivAt_cos x).div ((hasDerivAt_sin x).const_add 1) hx
  refine h.congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 hx) hx]
  nlinarith [sin_sq_add_cos_sq x]

theorem one_add_sin_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) : 0 < 1 + sin x := by
  have := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos]); linarith

theorem convexOn_phi {l : ℝ} (hl : l ≤ π / 2) : ConvexOn ℝ (Icc 0 l) phi := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 l) ?_ ?_ ?_
  · intro x hx
    exact ((continuous_cos.continuousAt).div (continuous_const.add continuous_sin).continuousAt
      (one_add_sin_pos hx.1 (hx.2.trans hl)).ne').continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_phi (one_add_sin_pos hx.1.le (hx.2.le.trans hl)).ne').differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_phi (one_add_sin_pos hx.1.le (hx.2.le.trans hl)).ne').deriv,
      (hasDerivAt_phi (one_add_sin_pos hy.1.le (hy.2.le.trans hl)).ne').deriv]
    have hsx := one_add_sin_pos hx.1.le (hx.2.le.trans hl)
    have hsxy : sin x ≤ sin y :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, pi_pos]) (hy.2.le.trans hl) hxy
    have : 1 / (1 + sin y) ≤ 1 / (1 + sin x) := one_div_le_one_div_of_le hsx (by linarith)
    rw [neg_div, neg_div]; linarith

variable {δ : ℝ}

theorem gp_eq_phi {x : ℝ} (hc : cos δ ≠ 0) (hx : cos x ≠ 0) (hs : 1 + sin x ≠ 0) :
    gp δ x = phi x / cos δ := by
  unfold gp phi
  field_simp
  nlinarith [sin_sq_add_cos_sq x]

theorem phi_lam (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) :
    phi (lam δ) = cos δ := by
  unfold phi
  rw [cos_lam h0 h1, sin_lam h0 h1 hs]
  unfold sig
  have hd : (0 : ℝ) < 1 + cos δ ^ 2 := by positivity
  have e : 1 + (1 - cos δ ^ 2) / (1 + cos δ ^ 2) = 2 / (1 + cos δ ^ 2) := by field_simp; ring
  rw [e]; field_simp

/-- The chord: `gp(x) − 1 ≤ (D − 1)(1 − x/λ)` on `[0, λ]`. -/
theorem gp_sub_one_le_chord (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) {x : ℝ}
    (hx : x ∈ Icc 0 (lam δ)) : gp δ x - 1 ≤ (1 / cos δ - 1) * (1 - x / lam δ) := by
  have hl0 := lam_pos h0 h1
  have hlπ := lam_lt_pi2 h0 h1 hs
  have hc := cos_pos' h0 h1
  have hconv := convexOn_phi hlπ.le
  have ha : 0 ≤ 1 - x / lam δ := by
    rw [sub_nonneg, div_le_one hl0]; exact hx.2
  have hb : 0 ≤ x / lam δ := div_nonneg hx.1 hl0.le
  have h := hconv.2 (⟨le_rfl, hl0.le⟩ : (0 : ℝ) ∈ Icc 0 (lam δ))
    (⟨hl0.le, le_rfl⟩ : lam δ ∈ Icc 0 (lam δ)) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  rw [div_mul_cancel₀ _ hl0.ne', phi_lam h0 h1 hs] at h
  have hp0 : phi 0 = 1 := by simp [phi]
  rw [hp0] at h
  have hxπ : x < π / 2 := by linarith [hx.2]
  have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hxπ⟩
  rw [gp_eq_phi hc.ne' hcx.ne' (one_add_sin_pos hx.1 hxπ.le).ne', div_sub_one hc.ne',
    div_le_iff₀ hc]
  have e : (1 / cos δ - 1) * (1 - x / lam δ) * cos δ = (1 - cos δ) * (1 - x / lam δ) := by
    field_simp
  rw [e]
  nlinarith

/-- Beyond `λ`, `gp ≤ 1`. -/
theorem gp_le_one (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) {x : ℝ}
    (hx1 : lam δ ≤ x) (hx2 : x < π / 2) : gp δ x ≤ 1 := by
  have hl0 := lam_pos h0 h1
  have hc := cos_pos' h0 h1
  have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx2⟩
  have hsx := one_add_sin_pos (by linarith) hx2.le
  have hsl := one_add_sin_pos hl0.le (lam_lt_pi2 h0 h1 hs).le
  rw [gp_eq_phi hc.ne' hcx.ne' hsx.ne', div_le_one hc, ← phi_lam h0 h1 hs]
  unfold phi
  have hcc : cos x ≤ cos (lam δ) :=
    cos_le_cos_of_nonneg_of_le_pi hl0.le (by linarith [pi_pos]) hx1
  have hss : sin (lam δ) ≤ sin x :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hx2.le hx1
  rw [div_le_div_iff₀ hsx hsl]
  have := cos_lam_pos h0 h1
  nlinarith

theorem kfun_nonneg (h0 : 0 < δ) (h1 : δ < π / 2) (x : ℝ) : 0 ≤ kfun δ x := by
  have hc := cos_pos' h0 h1
  have hD : 0 ≤ 1 / cos δ - 1 := by
    rw [sub_nonneg, le_div_iff₀ hc, one_mul]; exact cos_le_one δ
  exact mul_nonneg (mul_nonneg hD (cos_lam_pos h0 h1).le) (le_max_right _ _)

/-- `cos(δ − x)(gp(x) − 1)⁺ ≤ (D − 1) cos λ (1 − x/λ)⁺` on `[0, δ]`. -/
theorem slow_le_kfun (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) {x : ℝ}
    (hx : x ∈ Icc 0 δ) : cos (δ - x) * max (gp δ x - 1) 0 ≤ kfun δ x := by
  have hl0 := lam_pos h0 h1
  have hlδ := lam_lt h0 h1 hs
  have hcos : 0 ≤ cos (δ - x) :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hx.2, pi_pos], by linarith [hx.1]⟩).le
  rcases le_or_gt x (lam δ) with h | h
  · have hch := gp_sub_one_le_chord h0 h1 hs ⟨hx.1, h⟩
    have ha : 0 ≤ 1 - x / lam δ := by rw [sub_nonneg, div_le_one hl0]; exact h
    have hc := cos_pos' h0 h1
    have hD : 0 ≤ 1 / cos δ - 1 := by
      rw [sub_nonneg, le_div_iff₀ hc, one_mul]; exact cos_le_one δ
    have hm : max (gp δ x - 1) 0 ≤ (1 / cos δ - 1) * (1 - x / lam δ) :=
      max_le hch (mul_nonneg hD ha)
    have hcl : cos (δ - x) ≤ cos (lam δ) :=
      cos_le_cos_of_nonneg_of_le_pi hl0.le (by linarith [pi_pos, hx.1]) (by linarith)
    unfold kfun
    rw [max_eq_left ha]
    calc cos (δ - x) * max (gp δ x - 1) 0 ≤ cos (lam δ) * ((1 / cos δ - 1) * (1 - x / lam δ)) :=
          mul_le_mul hcl hm (le_max_right _ _) (cos_lam_pos h0 h1).le
      _ = _ := by ring
  · have hg := gp_le_one h0 h1 hs h.le (by linarith [hx.2])
    rw [max_eq_right (by linarith)]
    simpa using kfun_nonneg h0 h1 x

theorem continuous_kfun (δ : ℝ) : Continuous (kfun δ) := by
  unfold kfun; fun_prop

/-- **(20.12)**: the triangle under the chord has area at most `A`. -/
theorem int_k_le (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) {x₀ y : ℝ}
    (hx0 : 0 < x₀) (hxy : x₀ ≤ y) (hy : y ≤ δ) : ∫ x in x₀..y, kfun δ x ≤ Acst δ x₀ := by
  have hl0 := lam_pos h0 h1
  have hlδ := lam_lt h0 h1 hs
  have hc := cos_pos' h0 h1
  have hB := sin_pos' h0 h1
  have hD : 0 ≤ 1 / cos δ - 1 := by
    rw [sub_nonneg, le_div_iff₀ hc, one_mul]; exact cos_le_one δ
  have hA0 : 0 ≤ Acst δ x₀ := by
    unfold Acst
    have : 0 ≤ 1 - x₀ / δ := by rw [sub_nonneg, div_le_one h0]; linarith
    positivity
  have hzero : ∀ x, lam δ ≤ x → kfun δ x = 0 := by
    intro x hx
    unfold kfun
    rw [max_eq_right (by rw [sub_nonpos, le_div_iff₀ hl0, one_mul]; exact hx)]; ring
  have hint : ∀ a b : ℝ, IntervalIntegrable (kfun δ) volume a b :=
    fun a b => (continuous_kfun δ).intervalIntegrable a b
  rcases le_or_gt (lam δ) x₀ with hle | hlt
  · have : ∫ x in x₀..y, kfun δ x = ∫ x in x₀..y, (0 : ℝ) :=
      integral_congr fun x hx => by
        rw [uIcc_of_le hxy] at hx; exact hzero x (hle.trans hx.1)
    rw [this, intervalIntegral.integral_zero]; exact hA0
  · set m := min y (lam δ) with hm
    have hxm : x₀ ≤ m := le_min hxy hlt.le
    have hmy : m ≤ y := min_le_left _ _
    have hml : m ≤ lam δ := min_le_right _ _
    rw [← integral_add_adjacent_intervals (hint x₀ m) (hint m y)]
    have h2 : ∫ x in m..y, kfun δ x = 0 := by
      rcases le_total y (lam δ) with h | h
      · rw [hm, min_eq_left h, integral_same]
      · have : ∫ x in m..y, kfun δ x = ∫ x in m..y, (0 : ℝ) :=
          integral_congr fun x hx => by
            rw [uIcc_of_le hmy] at hx
            exact hzero x (by rw [hm, min_eq_right h] at hx; exact hx.1)
        rw [this, intervalIntegral.integral_zero]
    rw [h2, add_zero]
    set κ := (1 / cos δ - 1) * cos (lam δ) with hκ
    have h1' := integral_le_of_deriv (f := kfun δ)
      (F := fun x => κ * (x - x ^ 2 / (2 * lam δ))) (f' := fun x => κ * (1 - x / lam δ)) hxm
      (fun x _ => by
        have := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const (2 * lam δ))).const_mul κ
        refine this.congr_deriv ?_
        have hl' : lam δ ≠ 0 := hl0.ne'
        field_simp
        ring)
      (by fun_prop) (hint x₀ m)
      (Filter.Eventually.of_forall fun x hx => by
        unfold kfun
        rw [max_eq_left (by rw [sub_nonneg, div_le_one hl0]; linarith [hx.2])])
    refine h1'.trans ?_
    -- `F(m) − F(x₀) ≤ κ (λ − x₀)²/(2λ) ≤ A`
    have hκ0 : 0 ≤ κ := mul_nonneg hD (cos_lam_pos h0 h1).le
    have e1 : κ * (m - m ^ 2 / (2 * lam δ)) - κ * (x₀ - x₀ ^ 2 / (2 * lam δ)) =
        κ * ((lam δ - x₀) ^ 2 - (lam δ - m) ^ 2) / (2 * lam δ) := by
      field_simp; ring
    rw [e1]
    have hw := lam_mul_cos_le h0 h1 hs
    rw [sin_lam h0 h1 hs] at hw
    have hσ := sig_lt_half h0 h1 hs
    set w := 1 - x₀ / lam δ with hwdef
    have hw0 : 0 ≤ w := by rw [hwdef, sub_nonneg, div_le_one hl0]; exact hlt.le
    have hw1 : w ≤ 1 - x₀ / δ := by
      rw [hwdef]
      have : x₀ / δ ≤ x₀ / lam δ := div_le_div_of_nonneg_left hx0.le hl0 (by linarith)
      linarith
    have hw2 : w ≤ 1 := by rw [hwdef]; have := div_pos hx0 hl0; linarith
    have hlx : lam δ - x₀ = lam δ * w := by rw [hwdef]; field_simp
    have step1 : κ * ((lam δ - x₀) ^ 2 - (lam δ - m) ^ 2) / (2 * lam δ) ≤
        κ * (lam δ - x₀) ^ 2 / (2 * lam δ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (lam δ - m)]) hκ0
    refine step1.trans ?_
    rw [hlx]
    have e2 : κ * (lam δ * w) ^ 2 / (2 * lam δ) =
        (1 / cos δ - 1) * (lam δ * cos (lam δ)) * w ^ 2 / 2 := by
      rw [hκ]; field_simp
    rw [e2]
    unfold Acst
    have hww : w ^ 2 ≤ 1 - x₀ / δ := by nlinarith
    have hsw : 0 ≤ 1 - x₀ / δ := hw0.trans hw1
    calc (1 / cos δ - 1) * (lam δ * cos (lam δ)) * w ^ 2 / 2
        ≤ (1 / cos δ - 1) * (sin δ / 2) * (1 - x₀ / δ) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          apply mul_le_mul _ hww (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (hw.trans hσ.le) hD
      _ = sin δ * (1 / cos δ - 1) / 4 * (1 - x₀ / δ) := by ring

end Chord

/-! ## The faster motion after the switch -/

section Fast

variable {δ : ℝ}

/-- `gp ≤ gm`. -/
theorem gp_le_gm (h0 : 0 < δ) (h1 : δ < π / 2) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < π / 2) :
    gp δ x ≤ gm δ x := by
  have hc := cos_pos' h0 h1
  have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx1⟩
  have hsx := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [pi_pos])
  unfold gp gm
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem one_le_gm (h0 : 0 < δ) (h1 : δ < π / 2) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < π / 2) :
    1 ≤ gm δ x := by
  have hc := cos_pos' h0 h1
  have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx1⟩
  have hsx := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [pi_pos])
  unfold gm
  rw [le_div_iff₀ (by positivity), one_mul]
  nlinarith [cos_le_one δ, cos_le_one x]

/-- "`D(Q + Y) − 1 ≤ 2 sec' x`" once `D − sec x ≤ B(D − 1)/4`. -/
theorem gm_le (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ δ) (hgap : 1 / cos δ - 1 / cos x ≤ sin δ * (1 / cos δ - 1) / 4) :
    gm δ x - 1 ≤ 2 * (sin x / cos x ^ 2) := by
  have hc := cos_pos' h0 h1
  have hB := sin_pos' h0 h1
  have hB34 := sin_lt_34 hs
  have hc23 := L2074.cos_gt h0 h1 hs
  have hx1' : x < π / 2 := by linarith
  have hC : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx1'⟩
  have hS : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  have hSB : sin x ≤ sin δ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1.le hx1
  have hcC : cos δ ≤ cos x := cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith [pi_pos]) hx1
  have eS := sin_sq_add_cos_sq x
  have eB := sin_sq_add_cos_sq δ
  set S := sin x
  set C := cos x
  set c := cos δ
  set B := sin δ
  -- the hypothesis in polynomial form: `4(C − c) ≤ B C (1 − c)`
  have hg : 4 * (C - c) ≤ B * C * (1 - c) := by
    have e1 : 1 / c - 1 / C = (C - c) / (c * C) := by field_simp
    have e2 : B * (1 / c - 1) / 4 = B * (1 - c) / (4 * c) := by field_simp
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)] at hgap
    nlinarith
  have h1' : (4 - B) * (C - c) ≤ B * c * (1 - C) := by nlinarith
  have h2' : (1 - C) * (1 + c) ≤ S * B := by
    have : (1 - C) * (1 + c) ≤ (1 - C) * (1 + C) :=
      mul_le_mul_of_nonneg_left (by linarith) (by nlinarith [cos_le_one x])
    nlinarith
  have hnum : B ^ 2 * (1 + S) ≤ (1 - S) * (4 - B) * (1 + c) := by
    have hA : B ^ 2 * (1 + S) ≤ B ^ 2 * (1 + B) := by nlinarith
    have hB' : (1 - B) * (4 - B) * (1 + c) ≤ (1 - S) * (4 - B) * (1 + c) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hC' : B ^ 2 * (1 + B) ≤ (1 - B) * (4 - B) * (1 + c) := by
      have : (1 - B) * (4 - B) * (5 / 3) ≤ (1 - B) * (4 - B) * (1 + c) :=
        mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
      nlinarith
    linarith
  have h3 : (C - c) * (1 + S) ≤ c * S * (1 - S) := by
    have hpos : 0 < (4 - B) * (1 + c) := mul_pos (by linarith) (by linarith)
    have k1 : (4 - B) * (1 + c) * (C - c) ≤ B ^ 2 * c * S := by
      have := mul_le_mul_of_nonneg_right h1' (by linarith : (0 : ℝ) ≤ 1 + c)
      nlinarith [mul_le_mul_of_nonneg_left h2' (mul_pos hB hc).le]
    have hCc : 0 ≤ C - c := by linarith
    have k2 : (4 - B) * (1 + c) * ((C - c) * (1 + S)) ≤ (4 - B) * (1 + c) * (c * S * (1 - S)) := by
      have := mul_le_mul_of_nonneg_right k1 (by linarith : (0 : ℝ) ≤ 1 + S)
      have := mul_le_mul_of_nonneg_left hnum (mul_pos hc hS).le
      nlinarith
    exact le_of_mul_le_mul_left k2 hpos
  unfold gm
  rw [div_sub_one (mul_pos hc hC).ne', div_le_iff₀ (mul_pos hc hC)]
  have e : 2 * (S / C ^ 2) * (c * C) = 2 * c * S / C := by field_simp
  rw [e, le_div_iff₀ hC]
  nlinarith

/-- `2 sec` is an antiderivative of `2 sec'`. -/
theorem hasDerivAt_two_sec {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (fun y => 2 * (1 / cos y)) (2 * (sin x / cos x ^ 2)) x :=
  (L2074.hasDerivAt_sec hx).const_mul 2

end Fast

/-! ## The first switch -/

/-- **The displacement bound** (proof of Theorem 20.7.5): if, almost everywhere on `(x₀, δ)`,
either the slower motion `E ≤ cos(δ − x)(gp − 1)⁺` applies, or `E ≤ gm − 1` and the faster motion
has begun, `D − sec x < X(x)`, then `X(y) ≤ 3A` for `x₀ ≤ y < δ`. -/
theorem core {δ x₀ : ℝ} (h0 : 0 < δ) (h1 : δ < π / 2) (hs : sin δ < √3 - 1) (hx0 : 0 < x₀)
    (hxδ : x₀ < δ) {E : ℝ → ℝ} (hEi : ∀ y ∈ Ico x₀ δ, IntervalIntegrable E volume x₀ y)
    (hlaw : ∀ᵐ x, x ∈ Ioo x₀ δ →
      E x ≤ cos (δ - x) * max (gp δ x - 1) 0 ∨
      (E x ≤ gm δ x - 1 ∧ 1 / cos δ - 1 / cos x < ∫ y in x₀..x, E y)) :
    ∀ y ∈ Ico x₀ δ, ∫ x in x₀..y, E x ≤ 3 * Acst δ x₀ := by
  intro y hy
  have hc := cos_pos' h0 h1
  have hB := sin_pos' h0 h1
  have hD : 0 ≤ 1 / cos δ - 1 := by
    rw [sub_nonneg, le_div_iff₀ hc, one_mul]; exact cos_le_one δ
  have hA0 : 0 ≤ Acst δ x₀ := by
    unfold Acst
    have : 0 ≤ 1 - x₀ / δ := by rw [sub_nonneg, div_le_one h0]; linarith
    positivity
  have hAle : Acst δ x₀ ≤ sin δ * (1 / cos δ - 1) / 4 := by
    unfold Acst
    have : 1 - x₀ / δ ≤ 1 := by have := div_pos hx0 h0; linarith
    have : 0 ≤ sin δ * (1 / cos δ - 1) / 4 := by positivity
    nlinarith
  have hEy := hEi y hy
  have hEsub : ∀ z ∈ Icc x₀ y, IntervalIntegrable E volume x₀ z := fun z hz =>
    hEy.mono_set (by rw [uIcc_of_le hz.1, uIcc_of_le hy.1]; exact Icc_subset_Icc le_rfl hz.2)
  set X := fun z => ∫ x in x₀..z, E x with hX
  have hXc : ContinuousOn X (Icc x₀ y) := by
    have := continuousOn_primitive_interval (μ := volume) (f := E) (a := x₀) (b := y)
      (by rw [← intervalIntegrable_iff']; exact hEy)
    rwa [uIcc_of_le hy.1] at this
  have hsecc : ContinuousOn (fun z : ℝ => 1 / cos z) (Icc x₀ y) := by
    intro z hz
    exact (continuousAt_const.div continuous_cos.continuousAt
      (cos_pos_of_mem_Ioo ⟨by linarith [hz.1, pi_pos], by linarith [hz.2, hy.2]⟩).ne')
      |>.continuousWithinAt
  set Φ := fun z => X z - (1 / cos δ - 1 / cos z) with hΦ
  have hΦc : ContinuousOn Φ (Icc x₀ y) := hXc.sub (continuousOn_const.sub hsecc)
  -- before the switch only the slower motion contributes
  have first : ∀ z ∈ Icc x₀ y, (∀ w ∈ Ico x₀ z, Φ w < 0) → X z ≤ Acst δ x₀ := by
    intro z hz hneg
    have hzδ : z ≤ δ := hz.2.trans hy.2.le
    refine (integral_mono_ae_Ioo hz.1 (hEsub z hz) ((continuous_kfun δ).intervalIntegrable _ _)
      ?_).trans (int_k_le h0 h1 hs hx0 hz.1 hzδ)
    filter_upwards [hlaw] with x hx hxz
    have hxδ' : x ∈ Ioo x₀ δ := ⟨hxz.1, hxz.2.trans_le hzδ⟩
    rcases hx hxδ' with h | ⟨-, h⟩
    · exact h.trans (slow_le_kfun h0 h1 hs ⟨by linarith [hxz.1], hxδ'.2.le⟩)
    · have := hneg x ⟨hxz.1.le, hxz.2⟩
      simp only [hΦ, hX] at this
      linarith
  set T := {z ∈ Icc x₀ y | 0 ≤ Φ z} with hT
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · have := first y ⟨hy.1, le_rfl⟩ fun w hw => by
      by_contra hw'
      have : w ∈ T := ⟨⟨hw.1, hw.2.le⟩, not_lt.1 hw'⟩
      rw [hTe] at this; exact this
    linarith
  · have hTc : IsClosed T := hΦc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hTb : BddBelow T := ⟨x₀, fun z hz => hz.1.1⟩
    set ν := sInf T with hν
    have hνT : ν ∈ T := hTc.csInf_mem hTne hTb
    have hνI := hνT.1
    have hXν : X ν ≤ Acst δ x₀ := first ν hνI fun w hw => by
      by_contra hw'
      have : w ∈ T := ⟨⟨hw.1, hw.2.le.trans hνI.2⟩, not_lt.1 hw'⟩
      have := csInf_le hTb this
      linarith [hw.2]
    have hgapν : 1 / cos δ - 1 / cos ν ≤ Acst δ x₀ := by
      have := hνT.2; simp only [hΦ] at this; linarith
    have hνπ : ν < π / 2 := by linarith [hνI.2, hy.2]
    have hcν : 0 < cos ν := cos_pos_of_mem_Ioo ⟨by linarith [hνI.1, pi_pos], hνπ⟩
    -- after the switch the faster motion bounds everything
    have hint2 : IntervalIntegrable E volume ν y :=
      hEy.mono_set (by
        rw [uIcc_of_le hνI.2, uIcc_of_le hy.1]; exact Icc_subset_Icc hνI.1 le_rfl)
    have hfast : ∫ x in ν..y, E x ≤ 2 * (1 / cos y) - 2 * (1 / cos ν) := by
      refine integral_le_of_deriv hνI.2 (fun x hx => hasDerivAt_two_sec
        (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, hνI.1, pi_pos], by linarith [hx.2, hy.2]⟩).ne')
        ?_ hint2 ?_
      · intro x hx
        have hcx : cos x ≠ 0 :=
          (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, hνI.1, pi_pos], by linarith [hx.2, hy.2]⟩).ne'
        exact (continuousAt_const.mul (continuous_sin.continuousAt.div
          (continuous_cos.continuousAt.pow 2) (pow_ne_zero 2 hcx))).continuousWithinAt
      · filter_upwards [hlaw] with x hx hxν
        have hx0' : 0 < x := by linarith [hxν.1, hνI.1]
        have hxδ' : x ∈ Ioo x₀ δ := ⟨by linarith [hxν.1, hνI.1], by linarith [hxν.2, hy.2]⟩
        have hxπ : x < π / 2 := by linarith [hxδ'.2]
        have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hxπ⟩
        have hsec : 1 / cos ν ≤ 1 / cos x := by
          apply one_div_le_one_div_of_le hcx
          exact cos_le_cos_of_nonneg_of_le_pi (by linarith [hνI.1]) (by linarith [pi_pos])
            hxν.1.le
        have hg := gm_le h0 h1 hs hx0' hxδ'.2.le (by linarith)
        have hgm1 := one_le_gm h0 h1 hx0'.le hxπ
        rcases hx hxδ' with h | ⟨h, -⟩
        · refine h.trans ?_
          have hgg := gp_le_gm h0 h1 hx0'.le hxπ
          have hcos0 : 0 ≤ cos (δ - x) :=
            (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).le
          have hcos1 := cos_le_one (δ - x)
          have hm : max (gp δ x - 1) 0 ≤ gm δ x - 1 := max_le (by linarith) (by linarith)
          calc cos (δ - x) * max (gp δ x - 1) 0 ≤ 1 * (gm δ x - 1) :=
                mul_le_mul hcos1 hm (le_max_right _ _) zero_le_one
            _ ≤ _ := by rw [one_mul]; exact hg
        · exact h.trans hg
    have hcy : cos δ ≤ cos y :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [pi_pos]) hy.2.le
    have hsecy : 1 / cos y ≤ 1 / cos δ := one_div_le_one_div_of_le hc hcy
    have hsplit : X y = X ν + ∫ x in ν..y, E x := by
      simp only [hX]
      rw [integral_add_adjacent_intervals (hEsub ν hνI) hint2]
    rw [show (∫ x in x₀..y, E x) = X y from rfl, hsplit]
    linarith

end AngledSofa.Obtuse.PatternI.C2076.Disp
