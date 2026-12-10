import SofaProof.Obtuse.PatternI.Thm1974Back

/-!
# Theorem 19.7.4 (full sets)

`thm1974_of (hA : CutArea) (h72 : Lem1972) : Thm1974`. The proof follows the paper.

* A full set is translated horizontally into the rhombus (`exists_frame`).
* If `U = ∅`, the chosen hallways already put `S` in `S_I` (`diff_mem_classI`).
* Otherwise Lemma 19.7.3 gives `r_ω > r_min`, and the height `h = r_ω sin ε` covers `ζ₀`
  (`zeta0_lt`).
* *Room along the slanted floor.* If `ζ_β > ζ₀`, then `ζ ≥ ζ₀` (strictly in the strict case),
  and the gain of Lemma 19.7.2 covers the loss `|U| ≤ |R_ε| ≤ ∆(ε)` (Proposition 3.3.4(c)).
* *Locating the obstructing wall.* Otherwise `ω > π/2` (Lemma 19.7.3(b) gives `ζ_β ≥ h` when
  `ω ≤ π/2`), and some `t₁` has `1 − o(t₁) < ζ' sin(t₁ + ε)` for a `ζ'` between `ζ₀` and
  `min(h, r_ω − x)`. Lemma 19.7.3(b) then forces `0 < t₁ < 2ω − π`.
* *Extending backward* (`back_classI`) gives a congruent copy of `S` in `S_I`.

## Main statements

* `zeta0_lt`: `h > ζ₀` when `r_ω s > (1 − x) sin ω`.
* `frame_main`: Theorem 19.7.4 for a full set in the rhombus.
* `exists_frame`: the normalizing translation.
* `thm1974_of`: **Theorem 19.7.4** from `CutArea` (Proposition 3.3.4(c), the area of the
  corner cut) and `Lem1972` (Lemma 19.7.2).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.T1974

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace ENNReal

theorem Delta_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) : 0 ≤ Delta ε := by
  rw [Delta, arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]
  linarith [le_tan (x := ε / 2) (by linarith) (by linarith [pi_pos])]

theorem Delta_lt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) : Delta ε < tan (ε / 2) ^ 3 / 3 := by
  have := arctan_gt (tan_half_pos h0 h1)
  rw [Delta]; linarith

theorem zeta0_sq {θ ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) (hθ0 : π / 2 < θ) (hθ1 : θ < π) :
    zeta0 θ ε ^ 2 = 2 * Delta ε * sin (θ - ε) / (sin θ * sin ε) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hsω : 0 < sin (θ - ε) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [zeta0, sq_sqrt]
  have := Delta_nonneg h0 h1
  positivity

/-- The first comparison in the proof of Theorem 19.7.4 (`ε ≤ π/4`):
`ζ₀² = 2∆y/sin ε < x²y(1 + x²)/3 ≤ x²y²`, so `ζ₀ ≤ xy ≤ (1 − x) y sin ε`. -/
theorem zeta_case1 {x y se ce D z : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hse : 0 < se)
    (hce : 0 < ce) (hsc : se ^ 2 + ce ^ 2 = 1) (hxc : x * (1 + ce) = se) (hyc : ce ≤ y)
    (hcase : se ≤ ce) (hD : D < x ^ 3 / 3) (hz2 : z ^ 2 = 2 * D * y / se) :
    z ≤ (1 - x) * y * se := by
  have hce2 : 1 / 2 ≤ ce := by nlinarith
  have h3 : 2 ≤ 3 * y * (1 + ce) := by
    have : (1 / 2) * (1 + 1 / 2) ≤ y * (1 + ce) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) hy0.le
    linarith
  have h4 : 2 * D ≤ x ^ 2 * y * se := by
    rw [← hxc]
    have h5 : x ^ 3 * 2 ≤ x ^ 3 * (3 * y * (1 + ce)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have : x ^ 2 * y * (x * (1 + ce)) = x ^ 3 * (3 * y * (1 + ce)) / 3 := by ring
    rw [this]
    linarith
  have hsq : z ^ 2 ≤ (x * y) ^ 2 := by
    rw [hz2, div_le_iff₀ hse]
    have := mul_le_mul_of_nonneg_right h4 hy0.le
    have e : (x * y) ^ 2 * se = x ^ 2 * y * se * y := by ring
    rw [e]
    linarith
  have hxy : 0 ≤ x * y := (mul_pos hx0 hy0).le
  have hzle : z ≤ x * y := by nlinarith
  have e : (1 - x) * y * se - x * y = x * y * (ce - se) := by
    linear_combination (-y) * hxc
  have : 0 ≤ x * y * (ce - se) := mul_nonneg hxy (sub_nonneg.2 hcase)
  linarith

/-- The second comparison in the proof of Theorem 19.7.4 (`ε > π/4`):
`(1 − x) y sin ε − (1 − sin ε) ≥ cos ε (sin ε − cos ε) > 0`. -/
theorem zeta_case2 {x y se ce : ℝ} (hx1 : x < 1) (hse : 0 < se) (hce : 0 < ce)
    (hsc : se ^ 2 + ce ^ 2 = 1) (hxs : x * se = 1 - ce) (hys : se ≤ y) (hcase : ce < se) :
    1 - se < (1 - x) * y * se := by
  have h0 : 0 ≤ (1 - x) * se := mul_nonneg (by linarith) hse.le
  have h1 : (1 - x) * se * se ≤ (1 - x) * se * y := mul_le_mul_of_nonneg_left hys h0
  have h2 : (1 - x) * se * se - (1 - se) = ce * (se - ce) := by
    linear_combination (-se) * hxs + hsc
  have h3 : 0 < ce * (se - ce) := mul_pos hce (sub_pos.2 hcase)
  have e : (1 - x) * y * se = (1 - x) * se * y := by ring
  rw [e]
  linarith

/-- The height covers the fillet: if `r s > (1 − x) sin ω` then `h = r sin ε > ζ₀`. -/
theorem zeta0_lt {θ ε : ℝ} (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hroom : zeta0 θ ε + sin ε / sin (θ - ε) ≤ 1) {r : ℝ}
    (hr : (1 - tan (ε / 2)) * sin (θ - ε) < r * sin θ) : zeta0 θ ε < r * sin ε := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hε1⟩
  have hsω : 0 < sin (θ - ε) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsω1 : sin (θ - ε) ≤ 1 := sin_le_one _
  have hcθ : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ0 (by linarith)
  have hz0 : 0 ≤ zeta0 θ ε := sqrt_nonneg _
  have hy0 : 0 < sin (θ - ε) / sin θ := div_pos hsω hs
  have hyc : cos ε ≤ sin (θ - ε) / sin θ := by
    rw [le_div_iff₀ hs, sin_sub]
    have := mul_neg_of_neg_of_pos hcθ hse
    nlinarith [mul_le_mul_of_nonneg_left hs1 hce.le]
  have hsεω : sin ε ≤ sin (θ - ε) := by
    have : sin ε / sin (θ - ε) ≤ 1 := by linarith
    rwa [div_le_one hsω] at this
  have hys : sin ε ≤ sin (θ - ε) / sin θ := by
    rw [le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hs1 hse.le]
  have hry : (1 - tan (ε / 2)) * (sin (θ - ε) / sin θ) < r := by
    rw [mul_div_assoc', div_lt_iff₀ hs]; exact hr
  have hh : (1 - tan (ε / 2)) * (sin (θ - ε) / sin θ) * sin ε < r * sin ε :=
    mul_lt_mul_of_pos_right hry hse
  have hz2 : zeta0 θ ε ^ 2 = 2 * Delta ε * (sin (θ - ε) / sin θ) / sin ε := by
    rw [zeta0_sq hε0 hε1 hθ0 hθ1]; field_simp
  rcases le_or_gt (sin ε) (cos ε) with hcase | hcase
  · have := zeta_case1 (tan_half_pos hε0 hε1) hy0 hse hce (sin_sq_add_cos_sq ε)
      (tan_half_mul hε0 (by linarith [pi_pos])) hyc hcase (Delta_lt hε0 hε1) hz2
    linarith
  · have h2 := zeta_case2 (tan_half_lt_one hε0 hε1) hse hce (sin_sq_add_cos_sq ε)
      (tan_half_mul_sin hε0 hε1) hys hcase
    have hzle : zeta0 θ ε ≤ 1 - sin ε := by
      have : sin ε ≤ sin ε / sin (θ - ε) := by
        rw [le_div_iff₀ hsω]; nlinarith [mul_le_mul_of_nonneg_left hsω1 hse.le]
      linarith
    linarith

/-! ## The case analysis -/

section Main

variable {θ ε : ℝ} {S : Set ℝ²}

/-- The case analysis of the proof of Theorem 19.7.4: either a congruent copy of `S` lies in
`S_I` (`U = ∅`, or extending backward), or `ζ ≥ ζ₀`, strictly if the second inequality of
(19.20) is strict. -/
theorem frame_alt (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hθε : θ + ε ≤ π) (hroom : zeta0 θ ε + sin ε / sin (θ - ε) ≤ 1) (hF : Frame θ ε S) :
    (∃ g : E(2), g '' S ∈ classI θ) ∨
      (zeta0 θ ε ≤ zetaG θ ε S ∧
        (zeta0 θ ε + sin ε / sin (θ - ε) < 1 → zeta0 θ ε < zetaG θ ε S)) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hε1⟩
  have hω0 : 0 < θ - ε := by linarith
  have hsω : 0 < sin (θ - ε) := sin_pos_of_pos_of_lt_pi hω0 (by linarith)
  have hsω1 : sin (θ - ε) ≤ 1 := sin_le_one _
  have hx0 := tan_half_pos hε0 hε1
  have hx1 := tan_half_lt_one hε0 hε1
  rcases (Uset θ ε S).eq_empty_or_nonempty with hU | hU
  · -- `U = ∅`: the chosen hallways put `S` in `S_I`
    left
    refine ⟨AffineIsometryEquiv.refl ℝ ℝ², ?_⟩
    rw [AffineIsometryEquiv.coe_refl, image_id]
    have := diff_mem_classI hθ0 hθ1 hε0 hε1 hF
    rwa [hU, sdiff_empty] at this
  obtain ⟨tst, htst, hlt⟩ := lem1973a hθ0 hθ1 hε0 hε1 hF hU
  have hbω : bS S (θ - ε) = rOm θ ε S * sin θ := by rw [rOm]; field_simp
  rw [hbω] at hlt
  have hsint : 0 < sin tst :=
    sin_pos_of_pos_of_lt_pi (by linarith [htst.1]) (by linarith [htst.2])
  have hsint1 : sin tst ≤ 1 := sin_le_one _
  have hpos1 : 0 < (1 - tan (ε / 2)) * sin (θ - ε) := mul_pos (by linarith) hsω
  have hr : (1 - tan (ε / 2)) * sin (θ - ε) < rOm θ ε S * sin θ := by
    by_cases hb0 : 0 ≤ rOm θ ε S * sin θ
    · nlinarith [mul_le_mul_of_nonneg_left hsint1 hb0]
    · push Not at hb0
      nlinarith [mul_neg_of_neg_of_pos hb0 hsint]
  have hrpos : 0 < rOm θ ε S := by
    have : 0 < rOm θ ε S * sin θ := lt_trans hpos1 hr
    exact (pos_iff_pos_of_mul_pos this).2 hs
  -- the height covers the fillet
  have hh := zeta0_lt hθ0 hθ1 hε0 hε1 hroom hr
  have hh1 := h_le_one hθ0 hθ1 hε0 hε1 hF
  have hrh : rOm θ ε S * sin ε ≤ rOm θ ε S := mul_le_of_le_one_right hrpos.le (sin_le_one ε)
  have hne : ((fun t => (1 - oS θ ε S t) / sin (t + ε)) '' Icc 0 (θ - ε)).Nonempty :=
    (nonempty_Icc.2 hω0.le).image _
  by_cases hzB : zeta0 θ ε < zetaB θ ε S
  · -- room along the slanted floor
    right
    have hzr : zeta0 θ ε < rOm θ ε S := lt_of_lt_of_le hh hrh
    exact ⟨le_min (le_min hzB.le hzr.le) (by linarith),
      fun hstr => lt_min (lt_min hzB hzr) (by linarith)⟩
  push Not at hzB
  left
  by_cases hωπ : θ - ε ≤ π / 2
  · -- for `ω ≤ π/2` Lemma 19.7.3(b) gives `ζ_β ≥ h > ζ₀`
    exfalso
    have : rOm θ ε S * sin ε ≤ zetaB θ ε S := by
      refine le_csInf hne ?_
      rintro _ ⟨t, ht, rfl⟩
      have hst : 0 < sin (t + ε) :=
        sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      have hb := lem1973b hθ0 hθ1 hε0 hε1 hF ht
      have hsle : sin (θ - ε - t) ≤ sin (θ - ε) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.2, pi_pos]) hωπ (by linarith [ht.1])
      have h1 : oS θ ε S t ≤ 1 - rOm θ ε S * sin ε := by
        have : (1 - rOm θ ε S * sin ε) * sin (θ - ε - t) / sin (θ - ε) ≤
            1 - rOm θ ε S * sin ε := by
          rw [div_le_iff₀ hsω]; exact mul_le_mul_of_nonneg_left hsle (by linarith)
        linarith
      rw [le_div_iff₀ hst]
      have := mul_le_of_le_one_right (mul_nonneg hrpos.le hse.le) (sin_le_one (t + ε))
      linarith
    linarith
  push Not at hωπ
  -- locating the obstructing wall: first `r_ω − x > ζ₀`
  have hsinω : sin tst ≤ sin (θ - ε) := by
    rw [← sin_pi_sub tst, ← sin_pi_sub (θ - ε)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [htst.2]) (by linarith)
      (by linarith [htst.1])
  have hr2 : 1 - tan (ε / 2) < rOm θ ε S * sin θ := by
    have h1 : (1 - tan (ε / 2)) * sin tst ≤ (1 - tan (ε / 2)) * sin (θ - ε) :=
      mul_le_mul_of_nonneg_left hsinω (by linarith)
    have : (1 - tan (ε / 2)) * sin tst < rOm θ ε S * sin θ * sin tst := by linarith
    exact lt_of_mul_lt_mul_right this hsint.le
  have hsce : sin θ < cos ε := by
    have e : sin θ = sin (θ - ε) * cos ε + cos (θ - ε) * sin ε := by
      rw [← sin_add, sub_add_cancel]
    have hcω : cos (θ - ε) < 0 := cos_neg_of_pi_div_two_lt_of_lt hωπ (by linarith)
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hsω1 hce.le, mul_neg_of_neg_of_pos hcω hse]
  have hzle : zeta0 θ ε ≤ 1 - sin ε := by
    have : sin ε ≤ sin ε / sin (θ - ε) := by
      rw [le_div_iff₀ hsω]; nlinarith [mul_le_mul_of_nonneg_left hsω1 hse.le]
    linarith
  have hzx : zeta0 θ ε < rOm θ ε S - tan (ε / 2) := by
    have h1 : 1 - tan (ε / 2) < rOm θ ε S * cos ε := by
      nlinarith [mul_lt_mul_of_pos_left hsce hrpos]
    have hxc := tan_half_mul hε0 (by linarith [pi_pos])
    have h2 : 1 - sin ε < (rOm θ ε S - tan (ε / 2)) * cos ε := by nlinarith
    have h3 : 1 - sin ε < rOm θ ε S - tan (ε / 2) := by
      by_contra hc
      push Not at hc
      have : (rOm θ ε S - tan (ε / 2)) * cos ε ≤ (1 - sin ε) * 1 :=
        mul_le_mul hc (cos_le_one ε) hce.le (by linarith [sin_le_one ε])
      linarith
    linarith
  set ζ' := (zeta0 θ ε + min (rOm θ ε S * sin ε) (rOm θ ε S - tan (ε / 2))) / 2 with hζ'
  have hm1 := min_le_left (rOm θ ε S * sin ε) (rOm θ ε S - tan (ε / 2))
  have hm2 := min_le_right (rOm θ ε S * sin ε) (rOm θ ε S - tan (ε / 2))
  have hm3 : zeta0 θ ε < min (rOm θ ε S * sin ε) (rOm θ ε S - tan (ε / 2)) := lt_min hh hzx
  have hz1 : zeta0 θ ε < ζ' := by rw [hζ']; linarith
  have hz2 : ζ' < rOm θ ε S * sin ε := by rw [hζ']; linarith
  have hz3 : ζ' < rOm θ ε S - tan (ε / 2) := by rw [hζ']; linarith
  have hz0 : 0 ≤ zeta0 θ ε := sqrt_nonneg _
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt1⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt hzB hz1)
  have hst : 0 < sin (t₁ + ε) :=
    sin_pos_of_pos_of_lt_pi (by linarith [ht₁.1]) (by linarith [ht₁.2])
  rw [div_lt_iff₀ hst] at hlt1
  have ho : 1 - rOm θ ε S * sin ε < oS θ ε S t₁ := by
    have := mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ ζ') (sin_le_one (t₁ + ε))
    linarith
  have hb := lem1973b hθ0 hθ1 hε0 hε1 hF ht₁
  have hsin : sin (θ - ε) < sin (θ - ε - t₁) := by
    by_contra hc
    push Not at hc
    have : (1 - rOm θ ε S * sin ε) * sin (θ - ε - t₁) / sin (θ - ε) ≤
        1 - rOm θ ε S * sin ε := by
      rw [div_le_iff₀ hsω]; exact mul_le_mul_of_nonneg_left hc (by linarith)
    linarith
  have ht₁0 : 0 < t₁ := by
    rcases ht₁.1.lt_or_eq with h | h
    · exact h
    · rw [← h, sub_zero] at hsin; exact absurd hsin (lt_irrefl _)
  have ht₁1 : t₁ < 2 * (θ - ε) - π := by
    by_contra hc
    push Not at hc
    have : sin (θ - ε - t₁) ≤ sin (π - (θ - ε)) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht₁.2, pi_pos]) (by linarith)
        (by linarith)
    rw [sin_pi_sub] at this
    linarith
  -- extending backward
  have hb1 : tan (ε / 2) * sin (t₁ + ε) < bS S t₁ - 1 := by
    have e : bS S t₁ = oS θ ε S t₁ + rOm θ ε S * sin (t₁ + ε) := by rw [oS]; ring
    have : tan (ε / 2) * sin (t₁ + ε) ≤ (rOm θ ε S - ζ') * sin (t₁ + ε) :=
      mul_le_mul_of_nonneg_right (by linarith) hst.le
    rw [e]
    linarith
  exact back_classI hθ0 hθ1 hε0 hε1 hθε hF ht₁0 ht₁1 hb1

/-- Theorem 19.7.4 for a full set in the rhombus. -/
theorem frame_main (hA : CutArea) (h72 : Lem1972) (hθ0 : π / 2 < θ) (hθ1 : θ < π)
    (hε0 : 0 < ε) (hε1 : ε < π / 2) (hθε : θ + ε ≤ π)
    (hroom : zeta0 θ ε + sin ε / sin (θ - ε) ≤ 1) (hF : Frame θ ε S) :
    volume S ≤ muI θ ∧
      (zeta0 θ ε + sin ε / sin (θ - ε) < 1 → volume S = muI θ →
        ∃ g : E(2), g '' S ∈ classI θ) := by
  rcases frame_alt hθ0 hθ1 hε0 hε1 hθε hroom hF with ⟨g, hg⟩ | ⟨hz, hzs⟩
  · refine ⟨?_, fun _ _ => ⟨g, hg⟩⟩
    rw [← volume_image_E2 g S]
    exact volume_le_muI hg
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hsω : 0 < sin (θ - ε) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set K := sin θ * sin ε / (2 * sin (θ - ε)) with hKd
  have hK : 0 < K := by positivity
  have hz0 : 0 ≤ zeta0 θ ε := sqrt_nonneg _
  have hΔ : Delta ε = zeta0 θ ε ^ 2 * K := by
    rw [zeta0_sq hε0 hε1 hθ0 hθ1, hKd]; field_simp
  have h72' := h72 θ hθ0 hθ1 ε hε0 hε1 hθε S hF (hz0.trans hz)
  rw [show zetaG θ ε S ^ 2 * sin θ * sin ε / (2 * sin (θ - ε)) = zetaG θ ε S ^ 2 * K by
    rw [hKd]; ring] at h72'
  have hU : volume (Uset θ ε S) ≤ ENNReal.ofReal (Delta ε) :=
    (measure_mono (Uset_subset_Rcut hF)).trans (hA ε hε0 hε1)
  have hsplit : volume S ≤ volume (S \ Uset θ ε S) + ENNReal.ofReal (Delta ε) := by
    calc volume S ≤ volume (S \ Uset θ ε S ∪ Uset θ ε S) := by
          refine measure_mono fun p hp => ?_
          by_cases h : p ∈ Uset θ ε S
          · exact Or.inr h
          · exact Or.inl ⟨hp, h⟩
      _ ≤ volume (S \ Uset θ ε S) + volume (Uset θ ε S) := measure_union_le _ _
      _ ≤ volume (S \ Uset θ ε S) + ENNReal.ofReal (Delta ε) := by gcongr
  have hle : Delta ε ≤ zetaG θ ε S ^ 2 * K := by
    rw [hΔ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz0 hz 2) hK.le
  refine ⟨hsplit.trans (le_trans (by gcongr) h72'), fun hstr heq => ?_⟩
  exfalso
  have hlt : Delta ε < zetaG θ ε S ^ 2 * K := by
    rw [hΔ]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hzs hstr) hz0 two_ne_zero) hK
  have hfin : volume (S \ Uset θ ε S) ≠ ⊤ :=
    (isCompact_diff_Uset hF.compact).measure_lt_top.ne
  have : volume S < muI θ :=
    hsplit.trans_lt ((ENNReal.add_lt_add_left hfin
      ((ENNReal.ofReal_lt_ofReal_iff ((Delta_nonneg hε0 hε1).trans_lt hlt)).2 hlt)).trans_le h72')
  exact this.ne heq

/-- A horizontal translation puts a full set of `S_ω` into the rhombus. -/
theorem exists_frame (hε0 : 0 < ε) (hε1 : ε < π / 2) (hS : S ∈ classOmega θ (θ - ε))
    (hfull : IsFullOmega θ (θ - ε) S) : ∃ v : ℝ², Frame θ ε ((· + v) '' S) := by
  obtain ⟨⟨hSc, hSP, hfit⟩, -⟩ := hS
  obtain ⟨⟨p0, hp0, hp0'⟩, ⟨p1, hp1, hp1'⟩, h, hsub, ⟨q1, hq1, hq1'⟩, ⟨q0, hq0, hq0'⟩⟩ := hfull
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  set v : ℝ² := !₂[(1 - h) / sin ε, 0] with hv
  have hvu : ⟪v, u (al θ (θ - ε))⟫ = 1 - h := by
    rw [u_al_eq_nv, sub_sub_cancel, inner_nv]; simp [hv]; field_simp
  have hpu : ∀ q, ⟪q + v, u (al θ (θ - ε))⟫ = ⟪q, u (al θ (θ - ε))⟫ + (1 - h) := fun q => by
    rw [inner_add_left, hvu]
  have h1 : ∀ q : ℝ², (q + v) 1 = q 1 := fun q => by simp [hv]
  have hsub' : (· + v) '' S ⊆ exitStrip θ (θ - ε) 1 := by
    rintro _ ⟨q, hq, rfl⟩
    have := hsub hq
    simp only [exitStrip, mem_ofPred_eq] at this ⊢
    rw [hpu]
    constructor <;> linarith [this.1, this.2]
  refine ⟨v, ⟨⟨hSc.image (continuous_add_const v), ?_, ?_⟩, 1, hsub'⟩,
    ⟨⟨p0 + v, ⟨p0, hp0, rfl⟩, by rw [h1, hp0']⟩, ⟨p1 + v, ⟨p1, hp1, rfl⟩, by rw [h1, hp1']⟩,
      1, hsub', ⟨q1 + v, ⟨q1, hq1, rfl⟩, by rw [hpu, hq1']; ring⟩,
      ⟨q0 + v, ⟨q0, hq0, rfl⟩, by rw [hpu, hq0']; ring⟩⟩, hsub'⟩
  · rintro _ ⟨q, hq, rfl⟩
    have := hSP hq
    simp only [Hstrip, mem_ofPred_eq] at this ⊢
    rw [h1]
    exact this
  · intro t ht
    obtain ⟨y, hy⟩ := hfit t ht
    exact ⟨y + v, translate_mem_hallAt hy v⟩

end Main

/-- **Theorem 19.7.4** (full sets), from Proposition 3.3.4(c) (the area of the corner cut,
`CutArea`) and Lemma 19.7.2 (gain against loss, `Lem1972`). -/
theorem thm1974_of (hA : CutArea) (h72 : Lem1972) : Thm1974 := by
  intro θ hθ0 hθ1 ε hε0 hε1 hθε hroom S hS hfull
  obtain ⟨v, hF⟩ := exists_frame hε0 hε1 hS hfull
  rw [← image_translateE2] at hF
  obtain ⟨h1, h2⟩ := frame_main hA h72 hθ0 hθ1 hε0 hε1 hθε hroom hF
  rw [volume_image_E2] at h1 h2
  refine ⟨h1, fun hstr heq => ?_⟩
  obtain ⟨g, hg⟩ := h2 hstr heq
  refine ⟨(translateE2 v).trans g, ?_⟩
  rw [AffineIsometryEquiv.coe_trans, image_comp]
  exact hg

end AngledSofa.Obtuse.PatternI.T1974
