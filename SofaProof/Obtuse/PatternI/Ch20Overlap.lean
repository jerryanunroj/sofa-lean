import SofaProof.Obtuse.PatternI.Ch20Lem2065
import SofaProof.Obtuse.PatternI.Ch20Lem2012a
import SofaProof.Obtuse.Interfaces

/-!
# Lemma 20.6.4 (horizontal overlap): `max_L z₁ − min_R z₁ < τ⁻¹`

We prove `Lem2064overlap` following the printed proof of Lemma 20.6.4. The only numerical input
is `sin θ > 2/3` on `(π/2, θc]`, that is, `2/3 < sin θc` (part of (15.27)).

* `R` lies below the height `q₂`, and points of `L` above `q₂` lie to the left of `q₁`.
* The separating time `w` is interior (a horizontal wall would force `q₂ ≤ 0`).
* If neither `a = θ − w` nor `w` exceeds `π/2`, the inner walls separate the projections at `q₁`.
* Otherwise the overlap is at most `q₂ (−cot m)` with `m = max(a, w)`. The outer walls at the
  midpoint `θ/2` bound `q₂` (`wall_sum`, the projection argument of Lemma 20.1.2(a)), and the
  final comparison (`overlap_core`) reduces to `3s² + s − 2 > 0`, i.e. `s > 2/3`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

/-! ## The outer walls at the midpoint -/

/-- The projection argument of **Lemma 20.1.2(a)**: if `S ∈ S_I` projects onto an interval, the
outer supports at the midpoint `t = θ/2` satisfy `a + b ≤ 2 (1 + cos(θ/2))`, i.e. the floor
intercepts of the two outer walls are at distance at most `dθ`. -/
theorem wall_sum {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) {S : Set ℝ²} (hS : S ∈ classI θ)
    (hne : S.Nonempty) {a b : ℝ} (hab : projX S = Icc a b) :
    supportFn S (al θ (θ / 2)) + supportFn S (be (θ / 2)) ≤ 2 * (1 + cos (θ / 2)) := by
  have hσ : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hκ : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ2).ne'
  obtain ⟨y, hy⟩ := hS.2.2 (θ / 2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsupp := subset_suppHall hS.1 hy
  rw [suppHall_eq_hallAt hsθ] at hsupp
  have hA := inner_outerC_u_al hsθ S (θ / 2)
  have hB := inner_outerC_u_be hsθ S (θ / 2)
  set A := supportFn S (al θ (θ / 2))
  set B := supportFn S (be (θ / 2))
  have hα : ∀ z : ℝ², ⟪z, u (al θ (θ / 2))⟫ = z 0 * sin (θ / 2) + z 1 * cos (θ / 2) := by
    intro z; rw [u_al_eq_nv, inner_nv, show θ - θ / 2 = θ / 2 by ring]
  have hβ : ∀ z : ℝ², ⟪z, u (be (θ / 2))⟫ = -(z 0 * sin (θ / 2)) + z 1 * cos (θ / 2) := by
    intro z; rw [u_be_eq_nv, inner_nv, sin_neg, cos_neg]; ring
  set I₁ := Icc ((A - 1 - cos (θ / 2)) / sin (θ / 2)) (A / sin (θ / 2))
  set I₂ := Icc (-B / sin (θ / 2)) ((cos (θ / 2) + 1 - B) / sin (θ / 2))
  have hsub : Icc a b ⊆ I₁ ∪ I₂ := by
    rw [← hab]
    rintro _ ⟨z, hzS, rfl⟩
    have := mem_arm_intervals hσ hκ (hsupp hzS) (hS.2.1 hzS)
    simp only [hA, hB] at this
    exact this
  obtain ⟨cα, hcαS, hcα⟩ := exists_supportFn_eq hS.1 hne (al θ (θ / 2))
  obtain ⟨cβ, hcβS, hcβ⟩ := exists_supportFn_eq hS.1 hne (be (θ / 2))
  rw [hα] at hcα
  rw [hβ] at hcβ
  obtain ⟨hα0, hα1⟩ : 0 ≤ cα 1 ∧ cα 1 ≤ 1 := hS.2.1 hcαS
  obtain ⟨hβ0, hβ1⟩ : 0 ≤ cβ 1 ∧ cβ 1 ≤ 1 := hS.2.1 hcβS
  have hk1 := mul_nonneg hα0 hκ.le
  have hk2 := mul_le_mul_of_nonneg_right hα1 hκ.le
  have hk3 := mul_nonneg hβ0 hκ.le
  have hk4 := mul_le_mul_of_nonneg_right hβ1 hκ.le
  have hcαJ : cα 0 ∈ Icc a b := hab ▸ ⟨cα, hcαS, rfl⟩
  have hcβJ : cβ 0 ∈ Icc a b := hab ▸ ⟨cβ, hcβS, rfl⟩
  have hcα1 : cα 0 ∈ I₁ := by
    constructor
    · rw [div_le_iff₀ hσ]; linarith
    · rw [le_div_iff₀ hσ]; linarith
  have hcβ2 : cβ 0 ∈ I₂ := by
    constructor
    · rw [div_le_iff₀ hσ]; linarith
    · rw [le_div_iff₀ hσ]; linarith
  obtain ⟨t, -, ht1, ht2⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc I₁ I₂ isClosed_Icc
    isClosed_Icc hsub ⟨_, hcαJ, hcα1⟩ ⟨_, hcβJ, hcβ2⟩
  have h1 := ht1.1
  have h2 := ht2.2
  rw [div_le_iff₀ hσ] at h1
  rw [le_div_iff₀ hσ] at h2
  have := mul_le_mul_of_nonneg_right (h1.trans h2) hσ.le
  nlinarith

/-! ## The final comparison -/

/-- `(2 + c − s₂)(1 − s) < 2 s c` for `s = sin θ > 2/3`, with `s₂ = sin(θ/2)`, `c = cos(θ/2)`:
the comparison `((1 − s)/2)(2e + x − 1) < s x` of the printed proof, multiplied by `s₂`. -/
theorem final_comparison {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hs : 2 / 3 < sin θ) :
    (2 + cos (θ / 2) - sin (θ / 2)) * (1 - sin θ) < 2 * sin θ * cos (θ / 2) := by
  have hσ : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hκ : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hpy := sin_sq_add_cos_sq (θ / 2)
  set s := sin θ
  set s2 := sin (θ / 2)
  set c2 := cos (θ / 2)
  have hs1 : s ≤ 1 := sin_le_one _
  have k1 : (2 + c2 - s2) * s2 ≤ 1 + s / 2 := by nlinarith [sq_nonneg (1 - s2)]
  have k2 : (2 + c2 - s2) * s2 * (1 - s) ≤ (1 + s / 2) * (1 - s) :=
    mul_le_mul_of_nonneg_right k1 (by linarith)
  have k3 : (1 + s / 2) * (1 - s) < s ^ 2 := by nlinarith
  have k4 : s ^ 2 = 2 * s * c2 * s2 := by rw [h2]; ring
  by_contra hcon
  push Not at hcon
  nlinarith [mul_le_mul_of_nonneg_right hcon hσ.le]

/-- The bound on the overlap at the larger angle `m = w`: with the contact equations
`P_a sin a = 1 + (Q − h_a) cos a`, `P_w sin w = 1 + (Q − h_w) cos w` (contacts `A = 1`,
`B = 1` at heights `h_a`, `h_w`) and the midpoint wall bound, `Q (−cos w) < τ⁻¹ sin w`
(multiplied by `sin(θ/2)`). -/
theorem overlap_core {θ a w Q ha hw Pa Pw : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
    (hs : 2 / 3 < sin θ) (ha0 : 0 < a) (hw0 : 0 < w) (haw : a + w = θ) (hcw : cos w < 0)
    (hha1 : ha ≤ 1) (hhw0 : 0 ≤ hw)
    (hPa : Pa * sin a = 1 + (Q - ha) * cos a) (hPw : Pw * sin w = 1 + (Q - hw) * cos w)
    (hwall : (Pa + Pw) * sin (θ / 2) + (ha + hw) * cos (θ / 2) ≤ 2 + 2 * cos (θ / 2)) :
    Q * (-cos w) * sin (θ / 2) < cos (θ / 2) * sin w := by
  have hσ : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hκ : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsθ : 0 < sin θ := by linarith
  have hSa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hSw : 0 < sin w := sin_pos_of_pos_of_lt_pi hw0 (by linarith)
  -- `w > π/2`, so `a < θ/2`
  have hwπ : π / 2 < w := by
    by_contra h
    push Not at h
    exact absurd hcw (not_lt.2 (cos_nonneg_of_mem_Icc ⟨by linarith, h⟩))
  have hTa : 0 < cos a * sin (θ / 2) - sin a * cos (θ / 2) := by
    have h := sin_pos_of_pos_of_lt_pi (x := θ / 2 - a) (by linarith) (by linarith)
    rw [sin_sub] at h
    linarith
  have hsum : cos a * sin w + cos w * sin a = sin θ := by rw [← haw, sin_add]; ring
  have hprod : sin a * (-cos w) ≤ (1 - sin θ) / 2 := by
    have e1 := sin_add a w
    have e2 := sin_sub a w
    rw [haw] at e1
    linarith [neg_one_le_sin (a - w)]
  set Sa := sin a
  set Sw := sin w
  set Ca := cos a
  set Cw := cos w
  set s2 := sin (θ / 2)
  set c2 := cos (θ / 2)
  set s := sin θ
  -- the wall bound multiplied by `sin a sin w`
  have hSaw : 0 < Sa * Sw := mul_pos hSa hSw
  have k0 := mul_le_mul_of_nonneg_right hwall hSaw.le
  have e : ((Pa + Pw) * s2 + (ha + hw) * c2) * (Sa * Sw) =
      s2 * (Sw + Sa) + Q * s2 * (Ca * Sw + Cw * Sa) + ha * Sw * (c2 * Sa - s2 * Ca) +
        hw * Sa * (c2 * Sw - s2 * Cw) := by
    linear_combination (s2 * Sw) * hPa + (s2 * Sa) * hPw
  rw [e, hsum] at k0
  have k1 : 0 ≤ hw * Sa * (c2 * Sw - s2 * Cw) :=
    mul_nonneg (mul_nonneg hhw0 hSa.le) (by nlinarith [mul_pos hκ hSw, mul_pos hσ (neg_pos.2 hcw)])
  have k2 : Sw * (c2 * Sa - s2 * Ca) ≤ ha * Sw * (c2 * Sa - s2 * Ca) := by
    have hneg : Sw * (c2 * Sa - s2 * Ca) ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨hSw.le, by linarith⟩)
    nlinarith [mul_le_mul_of_nonneg_right (sub_nonneg.2 hha1) (neg_nonneg.2 hneg)]
  have hCa1 : Ca ≤ 1 := cos_le_one _
  have hSw1 : Sw ≤ 1 := sin_le_one _
  -- `Q s₂ s ≤ (2 + c₂ − s₂) sin a sin w`
  have k3 : Q * s2 * s ≤ (2 + c2 - s2) * (Sa * Sw) := by
    nlinarith [mul_nonneg (mul_nonneg hσ.le hSa.le) (sub_nonneg.2 hSw1),
      mul_nonneg (mul_nonneg hσ.le hSw.le) (sub_nonneg.2 hCa1)]
  have hpos : 0 < 2 + c2 - s2 := by linarith [sin_le_one (θ / 2)]
  have k4 := mul_le_mul_of_nonneg_right k3 (neg_nonneg.2 hcw.le)
  have k5 : (2 + c2 - s2) * (Sa * Sw) * (-Cw) ≤ (2 + c2 - s2) * Sw * ((1 - s) / 2) := by
    have := mul_le_mul_of_nonneg_left hprod (mul_nonneg hpos.le hSw.le)
    linarith
  have k6 := final_comparison hθ1 hθ2 hs
  have k7 : (2 + c2 - s2) * Sw * ((1 - s) / 2) < s * c2 * Sw := by
    have := mul_lt_mul_of_pos_right k6 hSw
    linarith
  -- divide by `s`
  by_contra hcon
  push Not at hcon
  have := mul_le_mul_of_nonneg_left hcon hsθ.le
  nlinarith

/-! ## Lemma 20.6.4 -/

/-- `sin θ > 2/3` on `(π/2, θc]` from `sin θc > 2/3`. -/
theorem two_thirds_lt_sin {θ : ℝ} (hsc : 2 / 3 < sin θc) (h0 : π / 2 < θ) (hθc : θ ≤ θc) :
    2 / 3 < sin θ := by
  have hπ : θc < π := θc_lt_pi' ThreePhaseMatch.g3StrictAnti
  refine hsc.trans_le ?_
  rw [← sin_pi_sub θc, ← sin_pi_sub θ]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- **Lemma 20.6.4** (horizontal overlap) from `sin θc > 2/3` (part of (15.27)). -/
theorem lem2064overlap_of (hsc : 2 / 3 < sin θc) : Lem2064overlap := by
  intro θ h0 hθc S hS hint w hw ν hsep l hl r hr
  have hθπ : θ < π := hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hs := two_thirds_lt_sin hsc h0 hθc
  have hsθ : sin θ ≠ 0 := by linarith
  have hc1 : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ
    rw [cos_pi] at this; linarith
  obtain ⟨-, -, hν0, hνπ, hαν, hνβ, -, -, hsupp⟩ := hsep
  have hal : al θ w = w + (π / 2 - θ) := rfl
  have hbe : be w = w + π / 2 := rfl
  have hwθ : w < θ := by linarith
  set q := innerC θ S w with hq
  have hqα := inner_innerC_u_al hsθ hc1 S w
  have hqβ := inner_innerC_u_be hsθ hc1 S w
  rw [← hq] at hqα hqβ
  have hP : ∀ z ∈ S, 0 ≤ z 1 ∧ z 1 ≤ 1 := fun z hz => hS.2.1 hz
  have hrS : r ∈ S := hr.1
  have hlS : l ∈ S := hl.1
  have hne : S.Nonempty := ⟨r, hrS⟩
  -- coordinates
  have hA : ∀ z : ℝ², ⟪z - q, u (al θ w)⟫ =
      (z 0 - q 0) * sin (θ - w) + (z 1 - q 1) * cos (θ - w) := by
    intro z; rw [u_al_eq_nv, inner_nv]; simp only [PiLp.sub_apply]
  have hB : ∀ z : ℝ², ⟪z - q, u (be w)⟫ = -((z 0 - q 0) * sin w) + (z 1 - q 1) * cos w := by
    intro z; rw [u_be_eq_nv, inner_nv, sin_neg, cos_neg]; simp only [PiLp.sub_apply]; ring
  have hν : ∀ z : ℝ², ⟪z - q, u ν⟫ = (z 0 - q 0) * cos ν + (z 1 - q 1) * sin ν := by
    intro z; rw [inner_u_decomp]; simp only [PiLp.sub_apply]
  have hneg : ∀ z ∈ S, ⟪z - q, u ν⟫ < 0 := by
    intro z hz; rw [inner_sub_left]; linarith [le_supportFn hS.1 hz ν]
  have hcν : 0 < cos ν := cos_pos_of_mem_Ioo ⟨by linarith, hνπ⟩
  have hsν : 0 < sin ν := sin_pos_of_pos_of_lt_pi hν0 (by linarith)
  -- `R` lies below `q₂`
  have hbelow : ∀ z ∈ pieceR θ S w, z 1 < q 1 := by
    intro z hz
    have h := AngledSofa.Obtuse.PatternI.sin_mul_inner_u (z - q) (al θ w) (π / 2) ν
    rw [inner_u_decomp (z - q) (π / 2), cos_pi_div_two, sin_pi_div_two, sin_pi_div_two_sub,
      sin_pi_div_two_sub] at h
    simp only [PiLp.sub_apply, mul_zero, mul_one, zero_add] at h
    have hAz : 0 ≤ ⟪z - q, u (al θ w)⟫ := hz.2
    have hcα : 0 < cos (al θ w) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hal, hw.1], by linarith⟩
    have hsνα : 0 < sin (ν - al θ w) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hal])
    have h1 := mul_neg_of_pos_of_neg hcα (hneg z hz.1)
    have h2 := mul_nonneg hcν.le hAz
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hsνα.le (sub_nonneg.2 hc)]
  -- points of `L` above `q₂` lie to the left of `q₁`
  have habove : q 1 ≤ l 1 → l 0 < q 0 := by
    intro h
    have := hneg l hlS
    rw [hν] at this
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (sub_nonneg.2 hc) hcν.le, mul_nonneg (sub_nonneg.2 h) hsν.le]
  have hr1 := hbelow r hr
  have hq1 : 0 < q 1 := by linarith [(hP r hrS).1]
  -- `w > 0`: at `w = 0` the horizontal wall gives `q₂ ≤ 0`
  have hw0 : 0 < w := by
    rcases hw.1.lt_or_eq with h | h
    · exact h
    exfalso
    have hb0 : be w = π / 2 := by rw [hbe, ← h]; ring
    rw [hb0, inner_u_decomp, cos_pi_div_two, sin_pi_div_two] at hqβ
    have hsup : supportFn S (π / 2) ≤ 1 := by
      rw [supportFn_le_iff hS.1 hne]
      intro p hp
      rw [inner_u_decomp, cos_pi_div_two, sin_pi_div_two]
      linarith [(hP p hp).2]
    linarith
  -- abbreviations
  set a := θ - w with ha
  have ha0 : 0 < a := by linarith
  have hSa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hSw : 0 < sin w := sin_pos_of_pos_of_lt_pi hw0 (by linarith)
  have hAr : 0 ≤ (r 0 - q 0) * sin a + (r 1 - q 1) * cos a := by rw [← hA]; exact hr.2
  have hBl : 0 ≤ -((l 0 - q 0) * sin w) + (l 1 - q 1) * cos w := by rw [← hB]; exact hl.2
  -- the target, multiplied out
  have hσ : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hκ : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [cot_eq_cos_div_sin, lt_div_iff₀ hσ]
  -- the contacts at time `w` and the midpoint wall bound
  obtain ⟨zα, hzαS, hzα⟩ := exists_supportFn_eq hS.1 hne (al θ w)
  obtain ⟨zβ, hzβS, hzβ⟩ := exists_supportFn_eq hS.1 hne (be w)
  have hAzα : (zα 0 - q 0) * sin a + (zα 1 - q 1) * cos a = 1 := by
    rw [← hA, inner_sub_left]; linarith
  have hBzβ : -((zβ 0 - q 0) * sin w) + (zβ 1 - q 1) * cos w = 1 := by
    rw [← hB, inner_sub_left]; linarith
  have hwall : ((zα 0 - q 0) + (q 0 - zβ 0)) * sin (θ / 2) + (zα 1 + zβ 1) * cos (θ / 2) ≤
      2 + 2 * cos (θ / 2) := by
    obtain ⟨a', b', hab'⟩ := hint
    have hws := wall_sum h0 hθπ hS hne hab'
    have h1 := le_supportFn hS.1 hzαS (al θ (θ / 2))
    have h2 := le_supportFn hS.1 hzβS (be (θ / 2))
    rw [u_al_eq_nv, inner_nv, show θ - θ / 2 = θ / 2 by ring] at h1
    rw [u_be_eq_nv, inner_nv, sin_neg, cos_neg] at h2
    linarith
  have hzα1 := hP zα hzαS
  have hzβ1 := hP zβ hzβS
  have hPa : (zα 0 - q 0) * sin a = 1 + (q 1 - zα 1) * cos a := by linarith
  have hPw : (q 0 - zβ 0) * sin w = 1 + (q 1 - zβ 1) * cos w := by linarith
  have hl1 := hP l hlS
  have hr1' := hP r hrS
  rcases lt_or_ge (cos w) 0 with hcw | hcw
  · -- `w > π/2`
    have hwπ : π / 2 < w := by
      by_contra h
      push Not at h
      exact absurd hcw (not_lt.2 (cos_nonneg_of_mem_Icc ⟨by linarith, h⟩))
    have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hrq : q 0 ≤ r 0 := by
      by_contra h
      push Not at h
      linarith [mul_le_mul_of_nonneg_right hr1.le hca.le, mul_lt_mul_of_pos_right h hSa]
    have hlq : (l 0 - q 0) * sin w ≤ q 1 * (-cos w) := by
      rcases le_or_gt (q 1) (l 1) with h | h
      · have := habove h
        linarith [mul_lt_mul_of_pos_right this hSw, mul_pos hq1 (neg_pos.2 hcw)]
      · linarith [mul_le_mul_of_nonneg_right hl1.1 (neg_nonneg.2 hcw.le)]
    have hcore := overlap_core h0 hθπ hs ha0 hw0 (by ring) hcw hzα1.2 hzβ1.1
      hPa hPw hwall
    by_contra hcon
    push Not at hcon
    have k1 := mul_le_mul_of_nonneg_right hcon hSw.le
    have k2 := mul_le_mul_of_nonneg_right hlq hσ.le
    have k3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hrq) hσ.le) hSw.le
    linarith
  rcases lt_or_ge (cos a) 0 with hca | hca
  · -- `a > π/2`
    have hlq : l 0 ≤ q 0 := by
      rcases le_or_gt (q 1) (l 1) with h | h
      · exact (habove h).le
      · by_contra hc
        push Not at hc
        linarith [mul_le_mul_of_nonneg_right h.le hcw, mul_lt_mul_of_pos_right hc hSw]
    have hrq : (q 0 - r 0) * sin a ≤ q 1 * (-cos a) := by
      linarith [mul_le_mul_of_nonneg_right hr1'.1 (neg_nonneg.2 hca.le)]
    have hcore := overlap_core h0 hθπ hs hw0 ha0 (by ring) hca hzβ1.2 hzα1.1
      hPw hPa (by linarith)
    by_contra hcon
    push Not at hcon
    have k1 := mul_le_mul_of_nonneg_right hcon hSa.le
    have k2 := mul_le_mul_of_nonneg_right hrq hσ.le
    have k3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hlq) hσ.le) hSa.le
    linarith
  · -- both angles at most `π/2`: the projections are separated at `q₁`
    have hrq : q 0 ≤ r 0 := by
      by_contra h
      push Not at h
      linarith [mul_le_mul_of_nonneg_right hr1.le hca, mul_lt_mul_of_pos_right h hSa]
    have hlq : l 0 ≤ q 0 := by
      rcases le_or_gt (q 1) (l 1) with h | h
      · exact (habove h).le
      · by_contra hc
        push Not at hc
        linarith [mul_le_mul_of_nonneg_right h.le hcw, mul_lt_mul_of_pos_right hc hSw]
    have hd : l 0 - r 0 ≤ 0 := by linarith
    linarith [mul_le_mul_of_nonneg_right hd hσ.le]

/-- **Lemma 20.6.4** (horizontal overlap) from the bounds (15.27). -/
theorem lem2064overlap_of_bounds (hb : Bounds1527) : Lem2064overlap :=
  lem2064overlap_of (by
    obtain ⟨-, -, -, -, h1, h2, h3⟩ := hb
    rw [h2] at h1
    exact h3.trans h1)

/-- `Lem2065` (Lemmas 20.6.4 and 20.6.5) from `sin θc > 2/3`. -/
theorem lem2065_of_sin (hsc : 2 / 3 < sin θc) : Lem2065 :=
  lem2065_of_overlap (lem2064overlap_of hsc)

end AngledSofa.Obtuse.PatternI
