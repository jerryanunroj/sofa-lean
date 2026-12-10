import SofaProof.PhiStar

/-!
# Lemma 8.6.1 (the critical angle), with its printed numerical value

"`ζ(θ) = θ cot θ − ln(1 + 2 cos θ − cos² θ)` has exactly one zero `φ*` in `(0, π/2)`, with
`ζ > 0` on `(0, φ*)` and `ζ < 0` on `(φ*, π/2)`. Numerically `φ* = 68.90829…°` (by
bisection)."

The zero, its uniqueness and the signs are `AngledSofa.phiStar_existsUnique`,
`zeta_pos_of_lt` and `zeta_neg_of_gt` (`SofaProof/PhiStar.lean`). This file proves the printed
digits: `68.90829 < φ* · 180/π < 68.90830`, so `φ* = 68.90829…°`
(`phiStar_deg_bounds`). In radians, `1.20267655 < φ* < 1.20267671`.

The proof is interval arithmetic by hand. `D(θ) = cos θ + (e^{θ cot θ} − 1)/cos θ` decreases
strictly on `(0, π/2)` with `D(φ*) = 2` (`PhiStar.D_strictAntiOn`, `PhiStar.D_φStar`), so it
suffices to show `D(1.20267655) > 2` and `D(1.20267671) < 2`. The cosine and sine at these
points are bounded by their Taylor polynomials of degree 19 with the remainder of
`Complex.exp_bound'` (`cos_sin_taylor`), and the exponential by `Real.exp_bound` (degree 13);
`π` is bounded by `Real.pi_gt_d20`, `Real.pi_lt_d20`. All
evaluations are `norm_num` on rationals.

## Main results

* `Ch08L861V.cos_sin_taylor`: Taylor bounds for `cos` and `sin` of every order.
* `Ch08L861V.lt_phiStar`, `Ch08L861V.phiStar_lt`: `1.20267655 < φ* < 1.20267671`.
* `Ch08L861V.phiStar_deg_bounds`: `68.90829 < φ* · 180/π < 68.90830`.
* `Ch08L861V.lemma_8_6_1`: **Lemma 8.6.1**, all of it, with the printed digits.
-/

noncomputable section

namespace AngledSofa.Paper.Ch08L861V

open Real Finset

/-! ## Taylor bounds for `cos` and `sin` -/

/-- The partial sum of the exponential series at `v i` splits into the Taylor polynomials of
`cos v` and `sin v`. -/
theorem sum_mul_I_eq (v : ℝ) (N : ℕ) :
    ∑ m ∈ range (2 * N), ((v : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ((∑ k ∈ range N, (-1) ^ k * v ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) +
      ((∑ k ∈ range N, (-1) ^ k * v ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) *
        Complex.I := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    rw [mul_pow, mul_pow, pow_succ Complex.I (2 * N),
      show Complex.I ^ (2 * N) = (-1) ^ N by rw [pow_mul, Complex.I_sq]]
    push_cast
    ring

/-- Taylor bounds for `cos v` and `sin v` with `N` terms each, for `|v|/(2N + 1) ≤ 1/2`:
the error is at most `2|v|^{2N}/(2N)!`. -/
theorem cos_sin_taylor (v : ℝ) (N : ℕ) (hv : |v| / (2 * N + 1) ≤ 1 / 2) :
    |Real.cos v - ∑ k ∈ range N, (-1) ^ k * v ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
        |v| ^ (2 * N) / ((2 * N).factorial : ℝ) * 2 ∧
    |Real.sin v - ∑ k ∈ range N, (-1) ^ k * v ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
        |v| ^ (2 * N) / ((2 * N).factorial : ℝ) * 2 := by
  have hn : ‖(v : ℂ) * Complex.I‖ = |v| := by simp
  have hb := Complex.exp_bound' (x := (v : ℂ) * Complex.I) (n := 2 * N)
    (by rw [hn]; push_cast; exact hv)
  rw [hn, sum_mul_I_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hb
  constructor
  · refine le_trans ?_ hb
    refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring_nf
  · refine le_trans ?_ hb
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring_nf

/-! ## The lower point `y_a = 1.20267655` -/

set_option maxRecDepth 10000 in
theorem cos_ya : (0.35986181028951 : ℝ) ≤ Real.cos 1.20267655 ∧
    Real.cos 1.20267655 ≤ 0.35986181028953 := by
  have h := (cos_sin_taylor 1.20267655 10 (by rw [abs_of_pos (by norm_num)]; norm_num)).1
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 1.20267655)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
theorem sin_ya : (0.93300561493227 : ℝ) ≤ Real.sin 1.20267655 ∧
    Real.sin 1.20267655 ≤ 0.93300561493229 := by
  have h := (cos_sin_taylor 1.20267655 10 (by rw [abs_of_pos (by norm_num)]; norm_num)).2
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 1.20267655)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
theorem exp_wa : (1.59022312470657 : ℝ) ≤ Real.exp 0.46387433639094 := by
  have h := Real.exp_bound (x := 0.46387433639094)
    (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 14) (by norm_num)
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 0.46387433639094)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith [h.1]

/-- `D(1.20267655) > 2`. -/
theorem two_lt_D_ya : 2 < PhiStar.D 1.20267655 := by
  obtain ⟨hcL, hcH⟩ := cos_ya
  obtain ⟨hsL, hsH⟩ := sin_ya
  have hq : (0.35986181028951 : ℝ) / 0.93300561493229 ≤
      Real.cos 1.20267655 / Real.sin 1.20267655 :=
    div_le_div₀ (by linarith) hcL (by linarith) hsH
  have hw : (0.46387433639094 : ℝ) ≤ PhiStar.w 1.20267655 := by
    unfold PhiStar.w
    have h1 : (0.46387433639094 : ℝ) ≤ 1.20267655 * ((0.35986181028951 : ℝ) / 0.93300561493229) := by
      norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left hq (by norm_num))
  have hE : (1.59022312470657 : ℝ) ≤ Real.exp (PhiStar.w 1.20267655) :=
    exp_wa.trans (Real.exp_le_exp.2 hw)
  have hd : ((1.59022312470657 : ℝ) - 1) / 0.35986181028953 ≤
      (Real.exp (PhiStar.w 1.20267655) - 1) / Real.cos 1.20267655 :=
    div_le_div₀ (by linarith) (by linarith) (by linarith) hcH
  have h2 : (2 : ℝ) < 0.35986181028951 + ((1.59022312470657 : ℝ) - 1) / 0.35986181028953 := by
    norm_num
  unfold PhiStar.D
  linarith

/-! ## The upper point `y_b = 1.20267671` -/

set_option maxRecDepth 10000 in
theorem cos_yb : (0.35986166100861 : ℝ) ≤ Real.cos 1.20267671 ∧
    Real.cos 1.20267671 ≤ 0.35986166100863 := by
  have h := (cos_sin_taylor 1.20267671 10 (by rw [abs_of_pos (by norm_num)]; norm_num)).1
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 1.20267671)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
theorem sin_yb : (0.93300567251015 : ℝ) ≤ Real.sin 1.20267671 ∧
    Real.sin 1.20267671 ≤ 0.93300567251017 := by
  have h := (cos_sin_taylor 1.20267671 10 (by rw [abs_of_pos (by norm_num)]; norm_num)).2
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 1.20267671)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
theorem exp_wb : Real.exp 0.46387417704825 ≤ (1.59022287131617 : ℝ) := by
  have h := Real.exp_bound (x := 0.46387417704825)
    (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 14) (by norm_num)
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 0.46387417704825)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith [h.2]

/-- `D(1.20267671) < 2`. -/
theorem D_yb_lt_two : PhiStar.D 1.20267671 < 2 := by
  obtain ⟨hcL, hcH⟩ := cos_yb
  obtain ⟨hsL, hsH⟩ := sin_yb
  have hq : Real.cos 1.20267671 / Real.sin 1.20267671 ≤
      (0.35986166100863 : ℝ) / 0.93300567251015 :=
    div_le_div₀ (by norm_num) hcH (by linarith) hsL
  have hw : PhiStar.w 1.20267671 ≤ (0.46387417704825 : ℝ) := by
    unfold PhiStar.w
    have h1 : 1.20267671 * ((0.35986166100863 : ℝ) / 0.93300567251015) ≤ (0.46387417704825 : ℝ) := by
      norm_num
    exact (mul_le_mul_of_nonneg_left hq (by norm_num)).trans h1
  have hE : Real.exp (PhiStar.w 1.20267671) ≤ (1.59022287131617 : ℝ) :=
    (Real.exp_le_exp.2 hw).trans exp_wb
  have hE1 : 0 ≤ Real.exp (PhiStar.w 1.20267671) - 1 := by
    have : 0 ≤ PhiStar.w 1.20267671 := by
      unfold PhiStar.w
      exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
    linarith [Real.add_one_le_exp (PhiStar.w 1.20267671)]
  have hd : (Real.exp (PhiStar.w 1.20267671) - 1) / Real.cos 1.20267671 ≤
      ((1.59022287131617 : ℝ) - 1) / 0.35986166100861 :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num) hcL
  have h2 : 0.35986166100863 + ((1.59022287131617 : ℝ) - 1) / 0.35986166100861 < 2 := by
    norm_num
  unfold PhiStar.D
  linarith

/-! ## The value of `φ*` -/

theorem ya_mem : (1.20267655 : ℝ) ∈ Set.Ioo 0 (π / 2) :=
  ⟨by norm_num, by linarith [Real.pi_gt_d20]⟩

theorem yb_mem : (1.20267671 : ℝ) ∈ Set.Ioo 0 (π / 2) :=
  ⟨by norm_num, by linarith [Real.pi_gt_d20]⟩

theorem phiStar_mem : φStar ∈ Set.Ioo 0 (π / 2) := ⟨φStar_pos', φStar_lt_pi_div_two'⟩

/-- `1.20267655 < φ*`. -/
theorem lt_phiStar : (1.20267655 : ℝ) < φStar := by
  have h : PhiStar.D φStar < PhiStar.D 1.20267655 := by rw [D_φStar]; exact two_lt_D_ya
  exact (PhiStar.D_strictAntiOn.lt_iff_gt phiStar_mem ya_mem).1 h

/-- `φ* < 1.20267671`. -/
theorem phiStar_lt : φStar < (1.20267671 : ℝ) := by
  have h : PhiStar.D 1.20267671 < PhiStar.D φStar := by rw [D_φStar]; exact D_yb_lt_two
  exact (PhiStar.D_strictAntiOn.lt_iff_gt yb_mem phiStar_mem).1 h

/-- **The printed value** `φ* = 68.90829…°`: `68.90829 < φ* · 180/π < 68.90830`. -/
theorem phiStar_deg_bounds : (68.90829 : ℝ) < φStar * 180 / π ∧ φStar * 180 / π < 68.90830 := by
  have hp := Real.pi_pos
  have h1 := lt_phiStar
  have h2 := phiStar_lt
  have hlo := Real.pi_lt_d20
  have hhi := Real.pi_gt_d20
  constructor
  · rw [lt_div_iff₀ hp]
    nlinarith
  · rw [div_lt_iff₀ hp]
    nlinarith

/-- **Lemma 8.6.1**, as printed: `ζ(θ) = θ cot θ − ln(1 + 2 cos θ − cos² θ)` has exactly one
zero `φ*` in `(0, π/2)`, with `ζ > 0` on `(0, φ*)` and `ζ < 0` on `(φ*, π/2)`; numerically
`φ* = 68.90829…°`, i.e. `68.90829 < φ* · 180/π < 68.90830`. -/
theorem lemma_8_6_1 :
    (∃! x : ℝ, x ∈ Set.Ioo 0 (π / 2) ∧ PhiStar.zeta x = 0) ∧
    φStar ∈ Set.Ioo 0 (π / 2) ∧ PhiStar.zeta φStar = 0 ∧
    (∀ x ∈ Set.Ioo 0 φStar, 0 < PhiStar.zeta x) ∧
    (∀ x ∈ Set.Ioo φStar (π / 2), PhiStar.zeta x < 0) ∧
    (68.90829 : ℝ) < φStar * 180 / π ∧ φStar * 180 / π < 68.90830 := by
  have hspec := phiStarSpec_φStar_unconditional
  refine ⟨⟨φStar, ⟨⟨hspec.1, hspec.2.1⟩, hspec.2.2⟩, ?_⟩, phiStar_mem, hspec.2.2,
    fun x hx => zeta_pos_of_lt x hx.1 hx.2, fun x hx => zeta_neg_of_gt x hx.1 hx.2,
    phiStar_deg_bounds⟩
  rintro x ⟨hx, hz⟩
  exact eq_φStar_of_phiStarSpec ⟨hx.1, hx.2, hz⟩

end AngledSofa.Paper.Ch08L861V
