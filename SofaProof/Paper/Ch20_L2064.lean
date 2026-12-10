import SofaProof.Obtuse.PatternI.Ch20SinThetaC

/-!
# Lemma 20.6.4 (Horizontal overlap), as printed

Setting of Section 20.6.1: let `θ/2 ∈ Θ ⊆ [0, θ]` and let `S ∈ S(Θ)` be nonempty with interval
projection. At `u ∈ Θ` put `q = q_S(u)`, `A(z) = (z − q)·u_α(u)`, `B(z) = (z − q)·u_β(u)`,
`R = S ∩ {A ≥ 0}`, `L = S ∩ {B ≥ 0}`. The separation (20.8) at `u` with normal `ν` is
`SepAt θ S u ν`: the pieces are nonempty, `h_R(ν) = h_L(ν) = h_S(ν)`, `0 < ν < π/2`,
`α(u) < ν < β(u)` and `h_S(ν) < q·u_ν`.

**Lemma 20.6.4.** Let `π/2 < θ ≤ θc`. Under (20.8), `R` and `L` are disjoint, `S = R ∪ L`,
`B < 0` on `R`, `A < 0` on `L`, `R` lies below the height `q₂`, and
`max_L z₁ − min_R z₁ < τ⁻¹ = cot(θ/2)`.

Here `S(Θ)` is `relaxed θ Θ` (Definition 3.1.2), `q_S(u)` is `innerC θ S u`, and the pieces are
`pieceR θ S u`, `pieceL θ S u`. The existing development (`pieces_disjoint`, `pieces_cover`,
`lem2064overlap`) is for `Θ = [0, θ]`; the proofs below are the same printed arguments for a
general `Θ`. They use the hallway at the separating time `u ∈ Θ` and, for the overlap bound, the
hallway at the midpoint `θ/2 ∈ Θ`, together with `sin θc > 2/3` (`two_thirds_lt_sin_θc`).

## Main results

* `AngledSofa.Obtuse.PatternI.Ch20L2064.lem2064`: **Lemma 20.6.4**, all clauses.
* `AngledSofa.Obtuse.PatternI.Ch20L2064.lem2064_overlap`: the overlap bound, pointwise.
* `AngledSofa.Obtuse.PatternI.Ch20L2064.lem2064_classI`: the instance `Θ = [0, θ]`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch20L2064

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open scoped RealInnerProductSpace

variable {θ : ℝ} {S : Set ℝ²} {w ν : ℝ}

/-- The outer walls at the midpoint (the projection argument of **Lemma 20.1.2(a)**), for
`S ∈ S(Θ)` with `θ/2 ∈ Θ` and interval projection: the floor intercepts of the two outer walls
are at distance at most `dθ`, i.e. `a + b ≤ 2 (1 + cos(θ/2))`. -/
theorem wall_sum_rel {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) {Θ : Set ℝ} (hmid : θ / 2 ∈ Θ)
    {S : Set ℝ²} (hS : S ∈ relaxed θ Θ)
    (hne : S.Nonempty) {a b : ℝ} (hab : projX S = Icc a b) :
    supportFn S (al θ (θ / 2)) + supportFn S (be (θ / 2)) ≤ 2 * (1 + cos (θ / 2)) := by
  have hσ : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hκ : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ2).ne'
  obtain ⟨y, hy⟩ := hS.2.2 (θ / 2) hmid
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

/-- **Lemma 20.6.4**: the pieces `R` and `L` cover `S`, since `S` avoids the wedge `W_S(u)`
(for `S ∈ S(Θ)` and `u ∈ Θ`). -/
theorem pieces_cover_rel (hθ0 : 0 < θ) (hθπ : θ < π) {Θ : Set ℝ} (hS : S ∈ relaxed θ Θ)
    (hw : w ∈ Θ) :
    S ⊆ pieceR θ S w ∪ pieceL θ S w := by
  intro z hz
  by_contra hnot
  simp only [pieceR, pieceL, mem_union, mem_inter_iff, mem_ofPred_eq, not_or, not_and,
    not_le] at hnot
  obtain ⟨hA, hB⟩ := hnot
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ
    rw [cos_pi] at this; linarith
  obtain ⟨y, hy⟩ := hS.2.2 w hw
  have hmem := subset_suppHall hS.1 hy hz
  apply hmem.2
  constructor
  · show ⟪z, u (al θ w)⟫ < supportFn S (al θ w) - 1
    have := hA hz
    rw [inner_sub_left, inner_innerC_u_al hs hc] at this
    linarith
  · show ⟪z, u (be w)⟫ < supportFn S (be w) - 1
    have := hB hz
    rw [inner_sub_left, inner_innerC_u_be hs hc] at this
    linarith

/-- **Lemma 20.6.4** (horizontal overlap): under (20.8) at `u ∈ Θ`, with `θ/2 ∈ Θ ⊆ [0, θ]`,
`π/2 < θ ≤ θc` and `S ∈ S(Θ)` with interval projection, every `l ∈ L` and `r ∈ R` satisfy
`l₁ − r₁ < τ⁻¹ = cot(θ/2)`. -/
theorem lem2064_overlap (h0 : π / 2 < θ) (hθc : θ ≤ θc) {Θ : Set ℝ} (hΘ : Θ ⊆ Icc 0 θ)
    (hmid : θ / 2 ∈ Θ) (hS : S ∈ relaxed θ Θ) (hint : ∃ a b : ℝ, projX S = Icc a b)
    (hw : w ∈ Θ) (hsep : SepAt θ S w ν) :
    ∀ l ∈ pieceL θ S w, ∀ r ∈ pieceR θ S w, l 0 - r 0 < cot (θ / 2) := by
  intro l hl r hr
  have hθπ : θ < π := hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hs := two_thirds_lt_sin two_thirds_lt_sin_θc h0 hθc
  have hw' : w ∈ Icc 0 θ := hΘ hw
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
      cos_pos_of_mem_Ioo ⟨by linarith [hal, hw'.1], by linarith⟩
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
    rcases hw'.1.lt_or_eq with h | h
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
    have hws := wall_sum_rel h0 hθπ hmid hS hne hab'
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


/-- **Lemma 20.6.4**: `B < 0` on `R` and `A < 0` on `L` (the strict inequalities on each
piece). -/
theorem pieces_strict (hθ0 : 0 < θ) (hθπ : θ < π) (hS : IsCompact S) (hsep : SepAt θ S w ν) :
    (∀ z ∈ pieceR θ S w, ⟪z - innerC θ S w, u (be w)⟫ < 0) ∧
      (∀ z ∈ pieceL θ S w, ⟪z - innerC θ S w, u (al θ w)⟫ < 0) := by
  have hdisj := pieces_disjoint hθ0 hθπ hS hsep
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · by_contra h
    push Not at h
    exact Set.disjoint_left.1 hdisj hz ⟨hz.1, h⟩
  · by_contra h
    push Not at h
    exact Set.disjoint_left.1 hdisj ⟨hz.1, h⟩ hz

/-- **Lemma 20.6.4**: `R` lies below the height `q₂` (the separating normal is a positive
combination of `u_α(u)` and the upward vertical). -/
theorem pieceR_below (hθπ : θ < π) (hS : IsCompact S) (hw0 : 0 ≤ w) (hsep : SepAt θ S w ν) :
    ∀ z ∈ pieceR θ S w, z 1 < (innerC θ S w) 1 := by
  obtain ⟨-, -, hν0, hνπ, hαν, hνβ, -, -, hsupp⟩ := hsep
  have hal : al θ w = w + (π / 2 - θ) := rfl
  set q := innerC θ S w with hq
  have hneg : ∀ z ∈ S, ⟪z - q, u ν⟫ < 0 := by
    intro z hz; rw [inner_sub_left]; linarith [le_supportFn hS hz ν]
  have hcν : 0 < cos ν := cos_pos_of_mem_Ioo ⟨by linarith, hνπ⟩
  intro z hz
  have h := AngledSofa.Obtuse.PatternI.sin_mul_inner_u (z - q) (al θ w) (π / 2) ν
  rw [inner_u_decomp (z - q) (π / 2), cos_pi_div_two, sin_pi_div_two, sin_pi_div_two_sub,
    sin_pi_div_two_sub] at h
  simp only [PiLp.sub_apply, mul_zero, mul_one, zero_add] at h
  have hAz : 0 ≤ ⟪z - q, u (al θ w)⟫ := hz.2
  have hcα : 0 < cos (al θ w) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hal, hw0], by linarith⟩
  have hsνα : 0 < sin (ν - al θ w) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hal])
  have h1 := mul_neg_of_pos_of_neg hcα (hneg z hz.1)
  have h2 := mul_nonneg hcν.le hAz
  by_contra hc
  push Not at hc
  linarith [mul_nonneg hsνα.le (sub_nonneg.2 hc)]

/-- **Lemma 20.6.4 (Horizontal overlap).** Let `π/2 < θ ≤ θc`, `θ/2 ∈ Θ ⊆ [0, θ]`, let
`S ∈ S(Θ)` be nonempty with interval projection, and let `u ∈ Θ`. Under (20.8) at `u`, `R` and
`L` are disjoint, `S = R ∪ L`, `B < 0` on `R`, `A < 0` on `L`, `R` lies below the height `q₂`,
and `max_L z₁ − min_R z₁ < τ⁻¹ = cot(θ/2)`. -/
theorem lem2064 (h0 : π / 2 < θ) (hθc : θ ≤ θc) {Θ : Set ℝ} (hΘ : Θ ⊆ Icc 0 θ)
    (hmid : θ / 2 ∈ Θ) (hS : S ∈ relaxed θ Θ) (_hne : S.Nonempty)
    (hint : ∃ a b : ℝ, projX S = Icc a b) (hw : w ∈ Θ) (hsep : SepAt θ S w ν) :
    Disjoint (pieceR θ S w) (pieceL θ S w) ∧ S = pieceR θ S w ∪ pieceL θ S w ∧
      (∀ z ∈ pieceR θ S w, ⟪z - innerC θ S w, u (be w)⟫ < 0) ∧
      (∀ z ∈ pieceL θ S w, ⟪z - innerC θ S w, u (al θ w)⟫ < 0) ∧
      (∀ z ∈ pieceR θ S w, z 1 < (innerC θ S w) 1) ∧
      sSup ((fun z : ℝ² => z 0) '' pieceL θ S w) - sInf ((fun z : ℝ² => z 0) '' pieceR θ S w) <
        cot (θ / 2) := by
  have hθπ : θ < π := hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hSc : IsCompact S := hS.1
  have hcl : ∀ γ, IsClosed {z : ℝ² | 0 ≤ ⟪z - innerC θ S w, u γ⟫} := fun γ =>
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have hRc : IsCompact (pieceR θ S w) := hSc.inter_right (hcl _)
  have hLc : IsCompact (pieceL θ S w) := hSc.inter_right (hcl _)
  have hov := lem2064_overlap h0 hθc hΘ hmid hS hint hw hsep
  obtain ⟨hstrR, hstrL⟩ := pieces_strict hθ0 hθπ hSc hsep
  refine ⟨pieces_disjoint hθ0 hθπ hSc hsep, Subset.antisymm (pieces_cover_rel hθ0 hθπ hS hw)
    (union_subset inter_subset_left inter_subset_left), hstrR, hstrL,
    pieceR_below hθπ hSc (hΘ hw).1 hsep, ?_⟩
  have hc0 : Continuous fun z : ℝ² => z 0 := by fun_prop
  obtain ⟨l, hl, hle⟩ := (hLc.image hc0).sSup_mem (hsep.2.1.image _)
  obtain ⟨r, hr, hre⟩ := (hRc.image hc0).sInf_mem (hsep.1.image _)
  rw [← hle, ← hre]
  exact hov l hl r hr

/-- **Lemma 20.6.4** for `Θ = [0, θ]` (`S ∈ S_I`). -/
theorem lem2064_classI (h0 : π / 2 < θ) (hθc : θ ≤ θc) (hS : S ∈ classI θ)
    (hne : S.Nonempty) (hint : ∃ a b : ℝ, projX S = Icc a b) (hw : w ∈ Icc 0 θ)
    (hsep : SepAt θ S w ν) :
    Disjoint (pieceR θ S w) (pieceL θ S w) ∧ S = pieceR θ S w ∪ pieceL θ S w ∧
      (∀ z ∈ pieceR θ S w, ⟪z - innerC θ S w, u (be w)⟫ < 0) ∧
      (∀ z ∈ pieceL θ S w, ⟪z - innerC θ S w, u (al θ w)⟫ < 0) ∧
      (∀ z ∈ pieceR θ S w, z 1 < (innerC θ S w) 1) ∧
      sSup ((fun z : ℝ² => z 0) '' pieceL θ S w) - sInf ((fun z : ℝ² => z 0) '' pieceR θ S w) <
        cot (θ / 2) :=
  lem2064 h0 hθc subset_rfl ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hS hne hint hw hsep

end AngledSofa.Obtuse.PatternI.Ch20L2064
