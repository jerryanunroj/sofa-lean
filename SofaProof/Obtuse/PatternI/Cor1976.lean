import SofaProof.Obtuse.Main
import SofaProof.Obtuse.PartialII.Result

/-!
# Corollary 19.7.6 (partial rotations next to pattern I)

Section 19.7. For `π/2 < θ < π` and `0 < ε < π/2` put `ω = θ − ε`. Corollary 19.7.6 states
that every set of `S_ω` has area `≤ µ*_I(θ)` on the region
`Ω = {sin ε ≤ min(3/5, sin θ)}`, with a congruent copy in `S_I` in case of equality, and area
`≤ 1/sin ε < M_lb(θ)` outside `Ω`.

## Main definitions

* `Delta ε = ∆(ε) = x − arctan x` with `x = tan(ε/2)`, the area of the corner cut `R_ε`.
* `zeta0 θ ε = ζ₀ = √(2∆(ε) sin ω/(s sin ε))`, the length that replaces the corner cut
  (Lemma 19.7.2).
* `InOmega θ ε`: `(θ, ε) ∈ Ω`.

## Named steps (each a `Prop`)

* `Lem1971`: **Lemma 19.7.1** (turning further).
* `Thm1974`: **Theorem 19.7.4** (full sets).

## Main statements

* `arctan_gt`: `arctan x > x − x³/3` for `x > 0` (used for `∆(ε) < x³/3`, before (19.19)).
* `lem1975_range`: **Lemma 19.7.5**, first part: on `Ω` both inequalities of (19.20) hold,
  the second strictly.
* `lem1975_outside`: **Lemma 19.7.5**, second part: outside `Ω`, `1/sin ε < M_lb(θ)`.
* `cor1976_of`: **Corollary 19.7.6** (`Cor1976`) from `Lem1971`, `Thm1974` and the inputs
  `ObtuseParameters`, `ObtuseLower` and `5/3 < T(θc)` (from `Bounds1527`, `cor1976_of'`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-! ## Definitions -/

/-- `∆(ε) = x − arctan x`, `x = tan(ε/2)`: the area of the region `R_ε` cut off by the corner
cut of Proposition 3.3.4(c). -/
def Delta (ε : ℝ) : ℝ := tan (ε / 2) - arctan (tan (ε / 2))

/-- `ζ₀ = √(2∆(ε) sin ω / (s sin ε))` with `ω = θ − ε` (Lemma 19.7.2). -/
def zeta0 (θ ε : ℝ) : ℝ := √(2 * Delta ε * sin (θ - ε) / (sin θ * sin ε))

/-- The region `Ω = {(θ, ε) : sin ε ≤ min(3/5, sin θ)}` (Lemma 19.7.5). -/
def InOmega (θ ε : ℝ) : Prop := sin ε ≤ min (3 / 5) (sin θ)

/-! ## Named steps -/

/-- **Lemma 19.7.1** (turning further). For `π/2 < θ < π` and `0 < ε < π/2`, every nonempty
`S ∈ S_{θ−ε}` has a congruent copy in `S_I` or a full copy in `S_{θ−ε'}` for some
`0 < ε' ≤ ε` (full: both strips are tight, `IsFullOmega`). -/
def Lem1971 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    ∀ S ∈ classOmega θ (θ - ε), S.Nonempty →
      (∃ g : E(2), g '' S ∈ classI θ) ∨
      ∃ ε' ∈ Ioc 0 ε, ∃ g : E(2), g '' S ∈ classOmega θ (θ - ε') ∧
        IsFullOmega θ (θ - ε') (g '' S)

/-- **Theorem 19.7.4** (full sets). Let `π/2 < θ < π`, `0 < ε < π/2`, `ω = θ − ε`, and assume
(19.20): `θ + ε ≤ π` and `ζ₀ + sin ε / sin ω ≤ 1`. Then every full `S ∈ S_ω` has
`|S| ≤ µ*_I(θ)`. If the second inequality is strict, equality requires a congruent copy of `S`
in `S_I`. -/
def Thm1974 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ε : ℝ, 0 < ε → ε < π / 2 → θ + ε ≤ π →
    zeta0 θ ε + sin ε / sin (θ - ε) ≤ 1 →
    ∀ S ∈ classOmega θ (θ - ε), IsFullOmega θ (θ - ε) S →
      volume S ≤ muI θ ∧
        (zeta0 θ ε + sin ε / sin (θ - ε) < 1 → volume S = muI θ → ∃ g : E(2), g '' S ∈ classI θ)

/-! ## `arctan x > x − x³/3` -/

theorem arctan_gt {x : ℝ} (hx : 0 < x) : x - x ^ 3 / 3 < arctan x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => arctan y - y + y ^ 3 / 3) (y ^ 4 / (1 + y ^ 2)) y := by
    intro y
    have := (((hasDerivAt_arctan y).sub (hasDerivAt_id' y)).add
      ((hasDerivAt_pow 3 y).div_const 3))
    refine this.congr_deriv ?_
    have : (1 + y ^ 2) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have hmono : StrictMonoOn (fun y => arctan y - y + y ^ 3 / 3) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    have hy0 : 0 < y := hy
    positivity
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx
  simp only [arctan_zero] at this
  linarith

/-! ## Lemma 19.7.5 -/

theorem tan_half_mul {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < π) :
    tan (ε / 2) * (1 + cos ε) = sin ε := by
  have hc : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  rw [tan_eq_sin_div_cos, show ε = 2 * (ε / 2) by ring, sin_two_mul, cos_two_mul,
    show 2 * (ε / 2) / 2 = ε / 2 by ring]
  field_simp
  ring

/-- The fillet estimate behind Lemma 19.7.5: with `0 < x ≤ 1/3`, `0 ≤ z ≤ 1`, `D < x³/3`,
`D (1 + z)(1 − x²)/x < (x (1 + 2z)/((1 + x)(1 + z)))²`. -/
theorem fillet_alg {x z D : ℝ} (hx0 : 0 < x) (hx13 : x ≤ 1 / 3) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hD : D < x ^ 3 / 3) :
    D * (1 + z) * (1 - x ^ 2) / x < (x * (1 + 2 * z) / ((1 + x) * (1 + z))) ^ 2 := by
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith
  have h1 : D * (1 + z) * (1 - x ^ 2) / x < x ^ 2 * (1 - x ^ 2) * (1 + z) / 3 := by
    rw [div_lt_div_iff₀ hx0 (by norm_num)]
    have : 0 < (1 + z) * (1 - x ^ 2) := by positivity
    nlinarith [mul_lt_mul_of_pos_right hD this]
  refine h1.trans_le ?_
  rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
  have hz3 : (1 + z) ^ 3 ≤ (1 + 2 * z) ^ 2 := by nlinarith [mul_nonneg hz0 (sub_nonneg.2 hz1)]
  have hxx : (1 - x ^ 2) * (1 + x) ^ 2 ≤ 3 := by nlinarith
  have key : (1 - x ^ 2) * (1 + x) ^ 2 * (1 + z) ^ 3 ≤ 3 * (1 + 2 * z) ^ 2 :=
    calc (1 - x ^ 2) * (1 + x) ^ 2 * (1 + z) ^ 3 ≤ 3 * (1 + z) ^ 3 :=
          mul_le_mul_of_nonneg_right hxx (by positivity)
      _ ≤ 3 * (1 + 2 * z) ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left key (sq_nonneg x)
  have e1 : x ^ 2 * (1 - x ^ 2) * (1 + z) * ((1 + x) * (1 + z)) ^ 2 =
      x ^ 2 * ((1 - x ^ 2) * (1 + x) ^ 2 * (1 + z) ^ 3) := by ring
  have e2 : (x * (1 + 2 * z)) ^ 2 * 3 = x ^ 2 * (3 * (1 + 2 * z) ^ 2) := by ring
  rw [e1, e2]
  exact this

/-- The chord bound in the proof of Lemma 19.7.5: `t/s ≤ (1 − z) t + z/ce`, where
`t = tan ε`, `z = −c t/s`, `0 ≤ z ≤ 1`, `s² + c² = 1`. -/
theorem chord_alg {s c se ce : ℝ} (hs : 0 < s) (hsc : s ^ 2 + c ^ 2 = 1) (hse : 0 < se)
    (hce : 0 < ce) (hsce : se ^ 2 + ce ^ 2 = 1) (hz0 : 0 ≤ -c * se / (s * ce))
    (hz1 : -c * se / (s * ce) ≤ 1) :
    se / ce / s ≤ (1 - -c * se / (s * ce)) * (se / ce) + -c * se / (s * ce) / ce := by
  set t := se / ce with ht
  set z := -c * se / (s * ce) with hz
  have ht0 : 0 < t := by positivity
  have hsq : (t / s) ^ 2 = t ^ 2 + z ^ 2 := by
    rw [hz, ht]; field_simp; nlinarith [hsc]
  have hsec : (1 / ce) ^ 2 = 1 + t ^ 2 := by
    rw [ht]; field_simp; linarith
  have hsect : t ≤ 1 / ce := by
    rw [ht, div_le_div_iff_of_pos_right hce]; nlinarith
  have hR2 : t ^ 2 + z ^ 2 ≤ ((1 - z) * t + z / ce) ^ 2 := by
    have e : ((1 - z) * t + z / ce) ^ 2 - (t ^ 2 + z ^ 2) =
        2 * z * (1 - z) * t * (1 / ce - t) := by
      have : z / ce = z * (1 / ce) := by ring
      rw [this]
      linear_combination z ^ 2 * hsec
    have : 0 ≤ 2 * z * (1 - z) * t * (1 / ce - t) := by
      have h1z : 0 ≤ 1 - z := by linarith
      have := sub_nonneg.2 hsect
      positivity
    linarith
  have hR0 : 0 ≤ (1 - z) * t + z / ce := by
    have : 0 ≤ 1 - z := by linarith
    positivity
  rw [← hsq] at hR2
  have hts : 0 ≤ t / s := by positivity
  nlinarith

/-- The identity `1 + z − (1 − z) t − z sec ε = (1 − 3x)/(1 − x²) + x(1 + 2z)/(1 + x)` of the
proof of Lemma 19.7.5, with `t = 2x/(1 − x²)`, `sec ε = (1 + x²)/(1 − x²)`. -/
theorem chord_identity {x z : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 + z - (1 - z) * ((2 * x / (1 + x ^ 2)) / ((1 - x ^ 2) / (1 + x ^ 2))) -
        z / ((1 - x ^ 2) / (1 + x ^ 2)) =
      (1 - 3 * x) / (1 - x ^ 2) + x * (1 + 2 * z) / (1 + x) := by
  have h1 : (1 + x) ≠ 0 := by linarith
  have h2 : (1 - x) ≠ 0 := by linarith
  have h3 : (1 - x ^ 2) ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; exact mul_ne_zero h2 h1
  have h4 : (1 + x ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- **Lemma 19.7.5**, first part: on `Ω` both inequalities of (19.20) hold, the second
strictly. -/
theorem lem1975_range {θ ε : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hΩ : InOmega θ ε) :
    θ + ε ≤ π ∧ zeta0 θ ε + sin ε / sin (θ - ε) < 1 := by
  have hpi := pi_pos
  have hΩ1 : sin ε ≤ 3 / 5 := hΩ.trans (min_le_left _ _)
  have hΩ2 : sin ε ≤ sin θ := hΩ.trans (min_le_right _ _)
  have hθε : θ + ε ≤ π := by
    by_contra hc
    have : sin (π - θ) < sin ε :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [sin_pi_sub] at this
    linarith
  refine ⟨hθε, ?_⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) h1
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hsc : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hsce : sin ε ^ 2 + cos ε ^ 2 = 1 := sin_sq_add_cos_sq ε
  have hx0 : 0 < tan (ε / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hxrel : tan (ε / 2) * (1 + cos ε) = sin ε := tan_half_mul hε0 (by linarith)
  have hθε' : 0 ≤ sin θ * cos ε + cos θ * sin ε := by
    rw [← sin_add]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) hθε
  have hsω : sin (θ - ε) = sin θ * cos ε - cos θ * sin ε := sin_sub θ ε
  have hΔ : Delta ε < tan (ε / 2) ^ 3 / 3 := by
    have := arctan_gt hx0
    unfold Delta; linarith
  unfold zeta0
  rw [hsω]
  generalize Delta ε = D at hΔ
  generalize tan (ε / 2) = x at hx0 hxrel hΔ
  generalize sin θ = s at hs hsc hθε' hΩ2 ⊢
  generalize cos θ = c at hc hsc hθε' ⊢
  generalize sin ε = se at hse hsce hxrel hθε' hΩ1 hΩ2 ⊢
  generalize cos ε = ce at hce hsce hxrel hθε' ⊢
  -- elementary consequences
  have hce45 : 4 / 5 ≤ ce := by nlinarith
  have hx13 : x ≤ 1 / 3 := by
    have : x * (1 + ce) ≤ 1 / 3 * (1 + ce) := by rw [hxrel]; nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  have hcex : ce * (1 + x ^ 2) = 1 - x ^ 2 := by
    have h1' : x ^ 2 * (1 + ce) ^ 2 = (1 - ce) * (1 + ce) := by
      rw [← mul_pow, hxrel]; nlinarith
    have h2' : x ^ 2 * (1 + ce) = 1 - ce :=
      mul_right_cancel₀ (by linarith : (1 + ce) ≠ 0) (by nlinarith)
    linarith
  have hce' : ce = (1 - x ^ 2) / (1 + x ^ 2) := by
    rw [eq_div_iff (by positivity)]; exact hcex
  have hse' : se = 2 * x / (1 + x ^ 2) := by
    rw [← hxrel, hce']; field_simp; ring
  set z := -c * se / (s * ce) with hz_def
  have hz0 : 0 ≤ z := div_nonneg (by nlinarith) (by positivity)
  have hz1 : z ≤ 1 := by
    rw [hz_def, div_le_one (by positivity)]
    linarith
  have hsω' : s * ce - c * se = s * ce * (1 + z) := by
    rw [hz_def]; field_simp; ring
  rw [hsω']
  set B := x * (1 + 2 * z) / (1 + x) with hB
  -- (i) `ζ₀ (1 + z) < B`
  have hi : √(2 * D * (s * ce * (1 + z)) / (s * se)) * (1 + z) < B := by
    rw [← lt_div_iff₀ (by linarith), sqrt_lt' (by positivity)]
    have e1 : 2 * D * (s * ce * (1 + z)) / (s * se) = D * (1 + z) * (1 - x ^ 2) / x := by
      rw [hce', hse']; field_simp
    rw [e1, hB, div_div]
    exact fillet_alg hx0 hx13 hz0 hz1 hΔ
  -- (ii) `w (1 + z) ≤ 1 + z − B`
  have hii : se / (s * ce * (1 + z)) * (1 + z) ≤ 1 + z - B := by
    have hw : se / (s * ce * (1 + z)) * (1 + z) = se / ce / s := by
      field_simp
    rw [hw]
    have hch := chord_alg hs hsc hse hce hsce hz0 hz1
    rw [← hz_def] at hch
    have hid := chord_identity (z := z) hx0 (by linarith)
    rw [← hse', ← hce'] at hid
    have h13 : 0 ≤ (1 - 3 * x) / (1 - x ^ 2) := div_nonneg (by linarith) (by nlinarith)
    linarith
  have hsum : (√(2 * D * (s * ce * (1 + z)) / (s * se)) + se / (s * ce * (1 + z))) * (1 + z) <
      1 * (1 + z) := by
    rw [add_mul, one_mul]; linarith
  exact lt_of_mul_lt_mul_right hsum (by linarith)

/-- `M_lb(θ) ≥ T(θc)` on `(π/2, π)` (the minimum `M₀ = T(θc)` of `M_lb`, Theorem 13.6.5 and
Lemma 14.3.2). -/
theorem tear_θc_le_Mlb (po : ObtuseParameters) (hl : ObtuseLower) {θ : ℝ} (h0 : π / 2 < θ)
    (h1 : θ < π) : ENNReal.ofReal (Tarea θc) ≤ Mlb θ := by
  have hc0 := pi_div_two_lt_θc po
  have hc1 := θc_lt_pi po
  rcases le_or_gt θ θc with h | h
  · rw [Mlb_of_le h, ← Teardrop.obtuseBounds_tearArea' θc hc0.le hc1, ← hl.crossing]
    rcases h.lt_or_eq with h' | h'
    · exact (hl.strictAnti ⟨h0, h⟩ ⟨hc0, le_rfl⟩ h').le
    · rw [h']
  · rw [Mlb_of_lt h, Teardrop.obtuseBounds_tearArea' θ (by linarith) h1]
    exact ENNReal.ofReal_le_ofReal
      (Monotonicity.Tarea_strictMonoOn ⟨hc0.le, hc1⟩ ⟨by linarith, h1⟩ h).le

/-- **Lemma 19.7.5**, second part: outside `Ω`, `1/sin ε < M_lb(θ)`. The input `5/3 < T(θc)`
follows from (15.27) (`five_thirds_lt_of_bounds`). -/
theorem lem1975_outside (po : ObtuseParameters) (hl : ObtuseLower) (hM : 5 / 3 < Tarea θc)
    {θ ε : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hΩ : ¬ InOmega θ ε) : ENNReal.ofReal (1 / sin ε) < Mlb θ := by
  have hpi := pi_pos
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) h1
  unfold InOmega at hΩ
  rw [le_min_iff, not_and_or, not_le, not_le] at hΩ
  rcases hΩ with h | h
  · refine lt_of_lt_of_le ?_ (tear_θc_le_Mlb po hl h0 h1)
    have hT := Monotonicity.Tarea_pos (pi_div_two_lt_θc po).le (θc_lt_pi po)
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    calc 1 / sin ε < 1 / (3 / 5) := one_div_lt_one_div_of_lt (by norm_num) h
      _ = 5 / 3 := by norm_num
      _ < Tarea θc := hM
  · refine lt_of_lt_of_le ?_ (tear_le_Mlb po hl h0 h1)
    rw [ENNReal.ofReal_lt_ofReal_iff (Monotonicity.Tarea_pos h0.le h1)]
    exact (one_div_lt_one_div_of_lt hs h).trans (one_div_sin_lt_Tarea h0 h1)

/-- `5/3 < T(θc)` from (15.27) (`√(2√3) < T(θc)`). -/
theorem five_thirds_lt_of_bounds (hb : Bounds1527) : 5 / 3 < Tarea θc := by
  have h := hb.2.2.1
  have h3 : (25 / 18 : ℝ) < √3 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have h4 : (5 / 3 : ℝ) < √(2 * √3) := by
    rw [lt_sqrt (by norm_num)]; nlinarith
  linarith

/-! ## Corollary 19.7.6 -/

theorem sin_le_sin_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    sin a ≤ sin b :=
  sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hb hab

/-- **Corollary 19.7.6** (partial rotations next to pattern I), from Lemma 19.7.1, Theorem
19.7.4, Proposition 3.3.4(b) (proved, `prop334b`) and Lemma 19.7.5 (proved). The inputs
`ObtuseParameters`, `ObtuseLower` and `5/3 < T(θc)` give `M_lb(θ) > 5/3` and
`M_lb(θ) ≥ T(θ) > 1/sin θ`. -/
theorem cor1976_of (h1971 : Lem1971) (h1974 : Thm1974) (po : ObtuseParameters)
    (hl : ObtuseLower) (hM : 5 / 3 < Tarea θc) : Cor1976 := by
  intro θ h0 h1 ε hε0 hε1 S hS
  have hpi := pi_pos
  by_cases hΩ : InOmega θ ε
  swap
  · -- outside `Ω`: the exit bound
    left
    have hb := prop334b θ (θ - ε) (by linarith) h1 (by linarith) (by linarith) S hS
    rw [sub_sub_cancel] at hb
    exact hb.trans_lt (lem1975_outside po hl hM h0 h1 hε0 hε1 hΩ)
  right
  rcases S.eq_empty_or_nonempty with hSe | hne
  · subst hSe
    refine ⟨by simp, fun _ => ⟨translateE2 0, ?_⟩⟩
    rw [image_empty]
    exact ⟨isCompact_empty, empty_subset _, fun t _ => ⟨0, empty_subset _⟩⟩
  rcases h1971 θ h0 h1 ε hε0 hε1 S hS hne with ⟨g, hg⟩ | ⟨ε', hε', g, hg, hfull⟩
  · refine ⟨?_, fun _ => ⟨g, hg⟩⟩
    rw [← volume_image_E2 g]
    exact volume_le_muI hg
  · have hΩ' : InOmega θ ε' :=
      (sin_le_sin_of_le hε'.1.le hε'.2 hε1.le).trans hΩ
    obtain ⟨hr1, hr2⟩ := lem1975_range h0 h1 hε'.1 (hε'.2.trans_lt hε1) hΩ'
    obtain ⟨hle, heq⟩ := h1974 θ h0 h1 ε' hε'.1 (hε'.2.trans_lt hε1) hr1 hr2.le _ hg hfull
    rw [volume_image_E2] at hle heq
    refine ⟨hle, fun he => ?_⟩
    obtain ⟨g', hg'⟩ := heq hr2 he
    refine ⟨g.trans g', ?_⟩
    rw [AffineIsometryEquiv.coe_trans, image_comp]
    exact hg'

/-- **Corollary 19.7.6** with `5/3 < T(θc)` taken from (15.27). -/
theorem cor1976_of' (h1971 : Lem1971) (h1974 : Thm1974) (po : ObtuseParameters)
    (hl : ObtuseLower) (hb : Bounds1527) : Cor1976 :=
  cor1976_of h1971 h1974 po hl (five_thirds_lt_of_bounds hb)

end AngledSofa.Obtuse.PatternI
