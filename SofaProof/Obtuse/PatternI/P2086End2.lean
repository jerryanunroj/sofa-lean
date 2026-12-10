import SofaProof.Obtuse.PatternI.P2086Core1
import SofaProof.Obtuse.PatternI.P2086End1

/-!
# Section 20.8: Proposition 20.8.6, the descent before the core

For the abstract system with the conclusions of Proposition 20.8.5 (zeros `φ_F < χ_G`):

* `descent_pos`: where `G ≥ 0` before `φ_F`, `e^{(h/s)t}(1 + hU)` is nonincreasing;
* `descent_neg`: below the height line, `e^{(h/s)t}(1 + h(U − 1))` is nonincreasing;
* `energy_le`: the energy `E(F, G) = (F² + G²)/2 + F/2 + G − hFG` does not increase between the
  last zero of `G` and `φ_F`;
* `leftEnd`: either `G > 0` on `[0, φ_F]` and `e^{(h/s)φ_F} ≤ 1 + hc̄`, or there is a last zero of
  `G` with remaining height `x ∈ (1, c̄]`, `g♭(g♭ + 2) ≤ x(x − 1)`, and
  `e^{(h/s)φ_F} ≤ Eb h c̄ x` ("Energy up to the core" and "Time of descent" in the proof of
  Proposition 20.8.6).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace ArmSys

variable {θ : ℝ} {F G ra rb q : ℝ → ℝ} (S : ArmSys θ F G ra rb q)
include S

lemma k_mul_s : -cos θ / sin θ * sin θ = -cos θ := by
  field_simp [S.s_pos.ne']

/-- `ρ_α = 0` a.e. before `φ_F` wherever `G ≥ 0`. -/
lemma ra_zero_left {φ : ℝ} (hφθ : φ < θ) (hneg : ∀ t ∈ Ico 0 φ, F t < 0) :
    ∀ᵐ t, t ∈ Ioo 0 φ → 0 ≤ G t → ra t = 0 := by
  filter_upwards [S.lawA] with t h1 ht hG
  have hF : F t < 0 := hneg t ⟨ht.1.le, ht.2⟩
  have := (h1 ⟨ht.1.le, by linarith [ht.2]⟩).1 hF
  rw [max_eq_right (by linarith)] at this
  exact le_antisymm this (S.ra_nn t)

/-- **Descent with a nonnegative opposite arm**: `e^{(h/s)t}(1 − hF)` is nonincreasing. -/
lemma descent_pos {φ a b : ℝ} (hφθ : φ < θ) (hneg : ∀ t ∈ Ico 0 φ, F t < 0) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ φ) (hG : ∀ t ∈ Ioo a b, 0 ≤ G t) :
    exp (-cos θ / sin θ * b) * (1 - -cos θ * F b) ≤
      exp (-cos θ / sin θ * a) * (1 - -cos θ * F a) := by
  set k := -cos θ / sin θ with hk
  set h := -cos θ with hh
  have hks := S.k_mul_s
  rw [← hk, ← hh] at hks
  have hsp := S.s_pos
  have hh0 : 0 < h := by linarith [S.c_neg]
  have hsub : uIcc a b ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hab, uIcc_of_le S.θ_pos.le]; exact Icc_subset_Icc ha (by linarith)
  have hW : AbsolutelyContinuousOnInterval (fun t => exp (k * t) * (1 - h * F t)) a b :=
    ac_exp_mul (((ac_of_contDiff contDiff_const).fun_sub (S.acF.const_mul h)).mono hsub) k
  refine ac_le_of_deriv_nonpos hW hab ?_
  filter_upwards [S.hasDerivF, S.s_derivF, S.ra_zero_left hφθ hneg] with t h1 h2 h3 ht
  have htI : t ∈ Ioo 0 θ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htφ : t ∈ Ioo 0 φ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hD : HasDerivAt (fun t => exp (k * t) * (1 - h * F t))
      (exp (k * t) * (k * (1 - h * F t) + (0 - h * deriv F t))) t :=
    hasDerivAt_exp_mul ((hasDerivAt_const t 1).sub ((h1 htI).const_mul h)) k
  rw [hD.deriv]
  have hGt := hG t ht
  have e := h2 htI
  rw [h3 htφ hGt] at e
  have key : sin θ * (k * (1 - h * F t) + (0 - h * deriv F t)) = -(h * G t) := by
    have : sin θ * (k * (1 - h * F t) + (0 - h * deriv F t)) =
        k * sin θ * (1 - h * F t) - h * (sin θ * deriv F t) := by ring
    rw [this, hks, e, hh]; ring
  have : k * (1 - h * F t) + (0 - h * deriv F t) ≤ 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos hsp hc, mul_nonneg hh0.le hGt]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le this

/-- **Descent below the height line**: `e^{(h/s)t}(1 − h − hF)` is nonincreasing on `[0, b]`
for `b < φ_F`, `b ≤ shH`. -/
lemma descent_neg {φ b : ℝ} (hφ2 : φ < θ / 2) (hneg : ∀ t ∈ Ico 0 φ, F t < 0) (hb0 : 0 ≤ b)
    (hbφ : b < φ) (hbH : b ≤ sin θ * Hc θ * -cos θ) :
    exp (-cos θ / sin θ * b) * (1 - -cos θ - -cos θ * F b) ≤ 1 - -cos θ - -cos θ * F 0 := by
  have N := S.num
  set k := -cos θ / sin θ with hk
  set h := -cos θ with hh
  have hks := S.k_mul_s
  rw [← hk, ← hh] at hks
  have hsp := S.s_pos
  have hh0 : 0 < h := N.h_pos
  have hsub : uIcc 0 b ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hb0, uIcc_of_le S.θ_pos.le]; exact Icc_subset_Icc le_rfl (by linarith)
  have hW : AbsolutelyContinuousOnInterval (fun t => exp (k * t) * (1 - h - h * F t)) 0 b :=
    ac_exp_mul (((ac_of_contDiff contDiff_const).fun_sub (S.acF.const_mul h)).mono hsub) k
  have := ac_le_of_deriv_nonpos hW hb0 ?_
  · simpa using this
  have hH1 : Hc θ = 1 / (2 - h) := rfl
  filter_upwards [S.hasDerivF, S.s_derivF, S.negG_add_ra_le_left] with t h1 h2 h3 ht
  have htI : t ∈ Ioo 0 θ := ⟨ht.1, by linarith [ht.2]⟩
  have hFt : F t < 0 := hneg t ⟨ht.1.le, by linarith [ht.2]⟩
  have hD : HasDerivAt (fun t => exp (k * t) * (1 - h - h * F t))
      (exp (k * t) * (k * (1 - h - h * F t) + (0 - h * deriv F t))) t :=
    hasDerivAt_exp_mul ((hasDerivAt_const t (1 - h)).sub ((h1 htI).const_mul h)) k
  rw [hD.deriv]
  have e := h2 htI
  have hb3 := h3 ⟨ht.1, by linarith [ht.2]⟩ hFt
  -- the height bound `max(-G, 0) + ρ_α ≤ h`
  have hHpos : 0 < Hc θ := by have := S.Hc_gt; linarith
  have htH : t ≤ sin θ * Hc θ := by
    have : sin θ * Hc θ * h ≤ sin θ * Hc θ := by
      have : h ≤ 1 := by linarith [N.h_lt]
      nlinarith [mul_pos hsp hHpos]
    linarith [ht.2]
  have hl := N.height_line ht.1.le (by rw [← hH1]; exact htH)
  rw [← hH1] at hl
  have hl2 : t / (sin θ * Hc θ) ≤ h := by
    rw [div_le_iff₀ (mul_pos hsp hHpos)]; linarith [ht.2]
  have hC : max (1 - sin θ) (2 * tan (t / 2) / sin θ) ≤ h :=
    max_le N.one_sub_s_le (hl.trans hl2)
  have hGr : ra t - G t ≤ h := by
    have := le_max_left (-G t) 0
    linarith
  have key : sin θ * (k * (1 - h - h * F t) + (0 - h * deriv F t)) =
      h * (ra t - G t - h) := by
    have : sin θ * (k * (1 - h - h * F t) + (0 - h * deriv F t)) =
        k * sin θ * (1 - h - h * F t) - h * (sin θ * deriv F t) := by ring
    rw [this, hks, e, hh]; ring
  have : k * (1 - h - h * F t) + (0 - h * deriv F t) ≤ 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos hsp hc, mul_nonneg hh0.le (by linarith : 0 ≤ h - (ra t - G t))]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le this

/-- The energy `E(F, G) = (F² + G²)/2 + F/2 + G − hFG`. -/
def En (h : ℝ) (F G : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * (F t * F t) + 1 / 2 * (G t * G t) + 1 / 2 * F t + G t - h * (F t * G t)

/-- **Energy up to the core**: on `(r, φ_F)`, where `F < 0 < G`, the energy does not increase. -/
lemma energy_le {φ r : ℝ} (hφθ : φ < θ) (hneg : ∀ t ∈ Ico 0 φ, F t < 0) (hr0 : 0 ≤ r)
    (hrφ : r ≤ φ) (hG : ∀ t ∈ Ioc r φ, 0 < G t) :
    En (-cos θ) F G φ ≤ En (-cos θ) F G r := by
  set h := -cos θ with hh
  have hsp := S.s_pos
  have hh0 : 0 < h := by linarith [S.c_neg]
  have hsub : uIcc r φ ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hrφ, uIcc_of_le S.θ_pos.le]; exact Icc_subset_Icc hr0 (by linarith)
  have aF := S.acF.mono hsub
  have aG := S.acG.mono hsub
  have hW : AbsolutelyContinuousOnInterval (En h F G) r φ :=
    (((((aF.fun_mul aF).const_mul (1 / 2)).fun_add ((aG.fun_mul aG).const_mul (1 / 2))).fun_add
      (aF.const_mul (1 / 2))).fun_add aG).fun_sub ((aF.fun_mul aG).const_mul h)
  refine ac_le_of_deriv_nonpos hW hrφ ?_
  filter_upwards [S.hasDerivF, S.hasDerivG, S.s_derivF, S.s_derivG,
    S.ra_zero_left hφθ hneg, S.lawB] with t h1 h2 e1 e2 h3 h4 ht
  have htI : t ∈ Ioo 0 θ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htφ : t ∈ Ioo 0 φ := ⟨by linarith [ht.1], ht.2⟩
  have hGt : 0 < G t := hG t ⟨ht.1, ht.2.le⟩
  have hFt : F t < 0 := hneg t ⟨htφ.1.le, htφ.2⟩
  have dF := h1 htI
  have dG := h2 htI
  have hD : HasDerivAt (En h F G)
      (1 / 2 * (deriv F t * F t + F t * deriv F t) + 1 / 2 * (deriv G t * G t + G t * deriv G t)
        + 1 / 2 * deriv F t + deriv G t - h * (deriv F t * G t + F t * deriv G t)) t :=
    (((((dF.mul dF).const_mul (1 / 2)).add ((dG.mul dG).const_mul (1 / 2))).add
      (dF.const_mul (1 / 2))).add dG).sub ((dF.mul dG).const_mul h)
  rw [hD.deriv]
  have eF := e1 htI
  have eG := e2 htI
  rw [h3 htφ hGt.le] at eF
  have hrb : rb t ≤ 1 / 2 := by
    have := (h4 (Ioo_subset_Icc_self htI)).2.1 hGt
    rw [lawPlus, max_eq_right hFt.le] at this
    norm_num at this; linarith
  set X := 1 / 2 * (deriv F t * F t + F t * deriv F t) + 1 / 2 * (deriv G t * G t +
    G t * deriv G t) + 1 / 2 * deriv F t + deriv G t - h * (deriv F t * G t + F t * deriv G t)
    with hX
  have key : sin θ * X = (G t + 1 - h * F t) * (rb t - 1 / 2) := by
    have : sin θ * X = (F t + 1 / 2 - h * G t) * (sin θ * deriv F t) +
        (G t + 1 - h * F t) * (sin θ * deriv G t) := by rw [hX]; ring
    rw [this, eF, eG, hh]; ring
  have hpos : 0 ≤ G t + 1 - h * F t := by nlinarith
  by_contra hc; push Not at hc
  nlinarith [mul_pos hsp hc, mul_nonneg hpos (by linarith : (0 : ℝ) ≤ 1 / 2 - rb t)]

/-- **The left end** (proof of Proposition 20.8.6). -/
theorem leftEnd {φ χ : ℝ} (hC : Concl2085 θ F G φ χ) :
    ((∀ t ∈ Icc 0 φ, 0 < G t) ∧ exp (-cos θ / sin θ * φ) ≤ 1 + -cos θ * cbar θ) ∨
    (∃ x, 1 < x ∧ x ≤ cbar θ ∧ G φ * (G φ + 2) ≤ x * (x - 1) ∧
      exp (-cos θ / sin θ * φ) ≤ Eb (-cos θ) (cbar θ) x) := by
  obtain ⟨hφ0, hφ2, hχ2, hχθ, hmono, hneg, hFφ, -, -, -, -, -, hGpos, -, -⟩ := hC
  have N := S.num
  have hφθ : φ < θ := by linarith
  have hsp := S.s_pos
  have hh0 : 0 < -cos θ := N.h_pos
  have hF0 : -F 0 = cbar θ := S.F0'
  have hGφ : 0 < G φ := hGpos φ ⟨le_rfl, by linarith⟩
  by_cases hall : ∀ t ∈ Icc 0 φ, 0 < G t
  · left
    refine ⟨hall, ?_⟩
    have := S.descent_pos hφθ hneg le_rfl hφ0.le le_rfl
      (fun t ht => (hall t ⟨ht.1.le, ht.2.le⟩).le)
    rw [hFφ, mul_zero, sub_zero, mul_one, mul_zero, exp_zero, one_mul] at this
    rw [← hF0]; linarith
  right
  push Not at hall
  obtain ⟨t1, ht1, hGt1⟩ := hall
  obtain ⟨r, hrI, hGr, hGpos'⟩ := exists_last_nonpos ht1.2
    (S.Gc.mono (Icc_subset_Icc ht1.1 (by linarith))) hGt1
  have hr0 : 0 ≤ r := ht1.1.trans hrI.1
  have hrφ : r < φ := by
    rcases eq_or_lt_of_le hrI.2 with h | h
    · rw [h] at hGr; linarith
    · exact h
  -- `G(r) = 0` by continuity from the right
  have hGr0 : G r = 0 := by
    have hK : Icc r φ ⊆ Icc 0 θ := Icc_subset_Icc hr0 (by linarith)
    have hC : IsClosed (Icc r φ ∩ G ⁻¹' Ici 0) :=
      (S.Gc.mono hK).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hsub : Ioc r φ ⊆ Icc r φ ∩ G ⁻¹' Ici 0 :=
      fun t ht => ⟨Ioc_subset_Icc_self ht, (hGpos' t ht).le⟩
    have := closure_minimal hsub hC
    rw [closure_Ioc hrφ.ne] at this
    have := (this ⟨le_rfl, hrφ.le⟩).2
    simp only [mem_preimage, mem_Ici] at this
    linarith
  set x := -F r with hx
  have hFr : F r < 0 := hneg r ⟨hr0, hrφ⟩
  have hx0 : 0 < x := by linarith
  -- the energy inequality
  have hE := S.energy_le hφθ hneg hr0 hrφ.le hGpos'
  simp only [En, hFφ, hGr0] at hE
  have hE' : G φ * (G φ + 2) ≤ x * (x - 1) := by rw [hx]; nlinarith
  have hx1 : 1 < x := by
    have : 0 < x * (x - 1) := lt_of_lt_of_le (by positivity) hE'
    by_contra hc; push Not at hc
    nlinarith
  have hxc : x ≤ cbar θ := by
    rw [← hF0, hx]
    rcases eq_or_lt_of_le hr0 with h | h
    · rw [← h]
    · have := hmono ⟨le_rfl, hφ0.le⟩ ⟨hr0, hrφ.le⟩ h; linarith
  have hc1 : 1 < cbar θ := by linarith
  refine ⟨x, hx1, hxc, hE', ?_⟩
  -- the time of descent: first `r ≤ s(c̄ − 1)`
  have hHH : cbar θ - 1 < Hc θ * -cos θ := by
    have h1 : cbar θ < 2 * Hc θ := N.cb_lt
    have h2 : 1 + -cos θ * Hc θ = 2 * Hc θ := N.one_add_hH
    linarith
  have hbd : sin θ * (cbar θ - 1) ≤ sin θ * Hc θ * -cos θ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hHH.le hsp.le
  have hk : -cos θ / sin θ * (sin θ * (cbar θ - 1)) = -cos θ * (cbar θ - 1) := by
    field_simp
  have hr_le : r ≤ sin θ * (cbar θ - 1) := by
    by_contra hc; push Not at hc
    have hb0 : 0 ≤ sin θ * (cbar θ - 1) := mul_nonneg hsp.le (by linarith)
    have := S.descent_neg hφ2 hneg hb0 (by linarith) hbd
    rw [hk] at this
    have hFb : F (sin θ * (cbar θ - 1)) ≤ F r := by
      rcases eq_or_lt_of_le hb0 with h | h
      · rw [← h]
        rcases eq_or_lt_of_le hr0 with h' | h'
        · rw [← h']
        · exact (hmono ⟨le_rfl, hφ0.le⟩ ⟨hr0, hrφ.le⟩ h').le
      · exact (hmono ⟨hb0, by linarith⟩ ⟨hr0, hrφ.le⟩ hc).le
    have hexp := add_one_le_exp (-cos θ * (cbar θ - 1))
    have hgt : 1 < 1 - -cos θ - -cos θ * F (sin θ * (cbar θ - 1)) := by nlinarith
    have e0 : 1 - -cos θ - -cos θ * F 0 = 1 + -cos θ * (cbar θ - 1) := by rw [← hF0]; ring
    rw [e0] at this
    have hA : 0 < 1 + -cos θ * (cbar θ - 1) := by nlinarith
    have t1 := mul_le_mul_of_nonneg_right hexp (by linarith : (0 : ℝ) ≤
      1 - -cos θ - -cos θ * F (sin θ * (cbar θ - 1)))
    have t2 := mul_lt_mul_of_pos_left hgt hA
    linarith
  have h1 := S.descent_neg hφ2 hneg hr0 hrφ (hr_le.trans hbd)
  have h2 := S.descent_pos hφθ hneg hr0 hrφ.le le_rfl (fun t ht => (hGpos' t ⟨ht.1, ht.2.le⟩).le)
  rw [hFφ, mul_zero, sub_zero, mul_one] at h2
  rw [← hF0]
  rw [Eb, le_div_iff₀ (by nlinarith)]
  -- combine
  have ex := exp_pos (-cos θ / sin θ * r)
  have e1 : 1 - -cos θ - -cos θ * F r = 1 + -cos θ * (x - 1) := by rw [hx]; ring
  have e2 : 1 - -cos θ * F r = 1 + -cos θ * x := by rw [hx]; ring
  have e3 : 1 - -cos θ - -cos θ * F 0 = 1 + -cos θ * (-F 0 - 1) := by ring
  rw [e1, e3] at h1
  rw [e2] at h2
  have hA : 0 < 1 + -cos θ * x := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hA.le, mul_le_mul_of_nonneg_right h2
    (by nlinarith : (0 : ℝ) ≤ 1 + -cos θ * (x - 1))]

end ArmSys

end AngledSofa.Obtuse.PatternI.P2086
