import SofaProof.ObtuseFive.FiveUniqueRed
import SofaProof.ObtuseFive.SignsRelaxed
import SofaProof.ObtuseFive.RightPoly

/-!
# No obtuse-type root at the right angle (Section 16.4.3)

Section 16.4.3, "The length at the right angle": at `π/2` the interface is excluded by
`Δ_*(0) < 0`, and by Lemma 16.4.1 the obtuse excess `S` increases with the length and has the
sign of `Δ_*` at `M`, so there is no obtuse-type match.

At the right angle everything is explicit (`k = 0`, `τ = s = 1`). With `x = t - φ`, phase II
has `f = a + x` and `g = b - (a x + x² / 2) / 2`, where `a = f(φ)` and `b = g(φ)`. The two
moments are integrals of polynomials against `sin` and `cos`. Solving them with
`y = L / 2` and `t = tan y` gives
`a = (1 + y) t / y - y` and `b = 3/2 + (1 + y) / (2y) + (1 + y) t / 2 - 1 / (2t)`.
The junction (J_O) reads `(f₂ - g₂) cos ξ + (f₂ + g₂) sin ξ = 0` with
`ξ = (ψ - π/4) / 2 ≥ 0`, and the phase relation `b sin φ = (a - 1/2) cos φ - 1/2` bounds
`φ`, hence `ξ` from below. The final inequality is the polynomial bound `rp_pos`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology

theorem half_pi_div_two : π / 2 / 2 = π / 4 := by ring

/-- At the right angle the phase-II arm `f` grows at unit speed. -/
theorem fMid_right (φ lam t : ℝ) : fMid (π / 2) φ lam t = fI (π / 2) lam φ + (t - φ) := by
  unfold fMid linODE
  simp [cos_pi_div_two, sin_pi_div_two, half_pi_div_two, tan_pi_div_four]

/-- At the right angle the phase-II arm `g` is a quadratic polynomial. -/
theorem gII_right (φ lam t : ℝ) : gII (π / 2) φ lam t =
    gI (π / 2) lam φ - (fI (π / 2) lam φ * (t - φ) + (t - φ) ^ 2 / 2) / 2 := by
  unfold gII linODE
  simp only [cos_pi_div_two, sin_pi_div_two, half_pi_div_two, tan_pi_div_four, zero_div,
    neg_zero, zero_mul, exp_zero, one_mul, fMid_right]
  have hF : ∀ x ∈ uIcc φ t, HasDerivAt
      (fun x => -(fI (π / 2) lam φ * (x - φ) + (x - φ) ^ 2 / 2) / 2)
      (1 / 2 - 1 / (2 * 1) - (fI (π / 2) lam φ + (x - φ)) / (2 * 1)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => x - φ) 1 x := (hasDerivAt_id x).sub_const φ
    have := ((h1.const_mul (fI (π / 2) lam φ)).fun_add ((h1.pow 2).div_const 2)).neg.div_const 2
    exact this.congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
    apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- The drop of `g` over phase II at the right angle. -/
theorem hasDerivAt_wq (a b x : ℝ) :
    HasDerivAt (fun x => b - 2 - (a * x + x ^ 2 / 2) / 2) (-(a + x) / 2) x := by
  have := ((((hasDerivAt_id x).const_mul a).fun_add ((hasDerivAt_pow 2 x).div_const 2)).div_const
    2).const_sub (b - 2)
  exact this.congr_deriv (by simp; ring)

/-- The sine moment at the right angle, in closed form. -/
theorem moment_sin_right (a b L : ℝ) :
    ∫ x in (0 : ℝ)..L, (b - (a * x + x ^ 2 / 2) / 2 - 1 - 1) * sin x =
      -(b - 2 - (a * L + L ^ 2 / 2) / 2) * cos L - (a + L) / 2 * sin L - cos L / 2 +
        (b - 2) + 1 / 2 := by
  have hF : ∀ x ∈ uIcc 0 L, HasDerivAt
      (fun x => -(b - 2 - (a * x + x ^ 2 / 2) / 2) * cos x - (a + x) / 2 * sin x - cos x / 2)
      ((b - (a * x + x ^ 2 / 2) / 2 - 1 - 1) * sin x) x := by
    intro x _
    have h2 : HasDerivAt (fun x => (a + x) / 2) (1 / 2) x :=
      (((hasDerivAt_id x).const_add a).div_const 2).congr_deriv (by simp)
    have := ((((hasDerivAt_wq a b x).fun_neg).fun_mul (hasDerivAt_cos x)).fun_sub
      (h2.fun_mul (hasDerivAt_sin x))).fun_sub ((hasDerivAt_cos x).div_const 2)
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

/-- The cosine moment at the right angle, in closed form. -/
theorem moment_cos_right (a b L : ℝ) :
    ∫ x in (0 : ℝ)..L, (b - (a * x + x ^ 2 / 2) / 2 - 1 - 1) * cos x =
      (b - 2 - (a * L + L ^ 2 / 2) / 2) * sin L - (a + L) / 2 * cos L + sin L / 2 + a / 2 := by
  have hF : ∀ x ∈ uIcc 0 L, HasDerivAt
      (fun x => (b - 2 - (a * x + x ^ 2 / 2) / 2) * sin x - (a + x) / 2 * cos x + sin x / 2)
      ((b - (a * x + x ^ 2 / 2) / 2 - 1 - 1) * cos x) x := by
    intro x _
    have h2 : HasDerivAt (fun x => (a + x) / 2) (1 / 2) x :=
      (((hasDerivAt_id x).const_add a).div_const 2).congr_deriv (by simp)
    have := (((hasDerivAt_wq a b x).fun_mul (hasDerivAt_sin x)).fun_sub
      (h2.fun_mul (hasDerivAt_cos x))).fun_add ((hasDerivAt_sin x).div_const 2)
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp

/-- Solving the two moment equations at the right angle (`L = 2y`, `s = sin y`, `c = cos y`). -/
theorem ab_of_moments {a b y s c : ℝ} (hs : 0 < s) (hc : 0 < c) (hy : 0 < y)
    (hsc : s ^ 2 + c ^ 2 = 1)
    (hI : -(b - 2 - (a * (2 * y) + (2 * y) ^ 2 / 2) / 2) * (c ^ 2 - s ^ 2) -
      (a + 2 * y) / 2 * (2 * s * c) - (c ^ 2 - s ^ 2) / 2 + (b - 2) + 1 / 2 = 0)
    (hR : (b - 2 - (a * (2 * y) + (2 * y) ^ 2 / 2) / 2) * (2 * s * c) -
      (a + 2 * y) / 2 * (c ^ 2 - s ^ 2) + 2 * s * c / 2 + a / 2 = a - 1) :
    a = (1 + y) * (s / c) / y - y ∧
      b = 3 / 2 + (1 + y) / (2 * y) + (1 + y) * (s / c) / 2 - 1 / (2 * (s / c)) := by
  have h1 : 2 * s * (a * c * y - (1 + y) * s + y ^ 2 * c) = 0 := by
    linear_combination (2 * c * s) * hI - (-c ^ 2 + s ^ 2 + 1) * hR +
      (a * c ^ 2 + a * s ^ 2 + a + 2 * c ^ 2 * y + 2 * s ^ 2 * y - 2) / 2 * hsc
  have h2 : 2 * s * c * y * b - (3 * s * c * y + (1 + y) * s * c + (1 + y) * s ^ 2 * y - y * c ^ 2)
      = 0 := by
    linear_combination (c ^ 2 / 2 + 2 * c * s * y - s ^ 2 / 2 + 1 / 2) * hI +
      (c ^ 2 * y - c * s - s ^ 2 * y) * hR +
      (2 * b * c ^ 2 + 2 * b * s ^ 2 + 2 * b + 2 * c ^ 2 * y ^ 2 - 3 * c ^ 2 + 2 * s ^ 2 * y ^ 2 -
        3 * s ^ 2 - 3) / 4 * hsc
  have h1' : a * c * y - (1 + y) * s + y ^ 2 * c = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · nlinarith
    · exact h
  constructor
  · field_simp
    linear_combination h1'
  · field_simp
    linear_combination h2

/-- Bounds for `tan y` on `(0, 0.3927]`. -/
theorem tan_bounds_right {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 3927 / 10000) :
    y + y ^ 3 / 3 + 2 * y ^ 5 / 15 ≤ sin y / cos y ∧
      sin y / cos y ≤ y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + 6 / 100 * y ^ 7 := by
  have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  have s7 := sin_ge_seven hy0.le
  have s5 := sin_le_five hy0.le
  have c4 := cos_le_four hy0.le
  have c6 := cos_ge_six hy0.le
  have hT : 0 ≤ y + y ^ 3 / 3 + 2 * y ^ 5 / 15 := by positivity
  have hy2 : y ^ 2 ≤ 1543 / 10000 := by nlinarith
  have hy7 : 0 ≤ y ^ 7 := by positivity
  constructor
  · rw [le_div_iff₀ hc]
    have e1 : (y + y ^ 3 / 3 + 2 * y ^ 5 / 15) * (1 - y ^ 2 / 2 + y ^ 4 / 24) ≤
        y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 := by
      have : y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 -
          (y + y ^ 3 / 3 + 2 * y ^ 5 / 15) * (1 - y ^ 2 / 2 + y ^ 4 / 24) =
          y ^ 7 * (265 - 28 * y ^ 2) / 5040 := by ring
      have : 0 ≤ y ^ 7 * (265 - 28 * y ^ 2) / 5040 := by
        apply div_nonneg (mul_nonneg hy7 (by nlinarith)) (by norm_num)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left c4 hT]
  · rw [div_le_iff₀ hc]
    have e1 : y - y ^ 3 / 6 + y ^ 5 / 120 ≤ (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + 6 / 100 * y ^ 7) *
        (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) := by
      have : (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + 6 / 100 * y ^ 7) *
          (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) - (y - y ^ 3 / 6 + y ^ 5 / 120) =
          y ^ 7 * (630 - 2690 * y ^ 2 + 250 * y ^ 4 - 9 * y ^ 6) / 108000 := by ring
      have h4 : 0 ≤ y ^ 4 := by positivity
      have h6 : y ^ 6 ≤ 1 := by nlinarith [pow_le_one₀ (n := 3) (sq_nonneg y) (by nlinarith : y ^ 2 ≤ 1)]
      have : 0 ≤ y ^ 7 * (630 - 2690 * y ^ 2 + 250 * y ^ 4 - 9 * y ^ 6) / 108000 := by
        apply div_nonneg (mul_nonneg hy7 (by nlinarith)) (by norm_num)
      linarith
    have hpos : 0 ≤ y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + 6 / 100 * y ^ 7 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left c6 hpos]

/-- **The margin at the right angle** is positive (from `rp_pos`). -/
theorem rpN_pos {y t p : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 3927 / 10000)
    (ht0 : y + y ^ 3 / 3 + 2 * y ^ 5 / 15 ≤ t)
    (ht1 : t ≤ y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + 6 / 100 * y ^ 7)
    (hp0 : 3141592 / 1000000 ≤ p) (hp1 : p ≤ 3141593 / 1000000) :
    0 < 97 / 100 * ((3 / 2 + (1 + y) / (2 * y) + (1 + y) * t / 2 - 1 / (2 * t) - (1 + y) * t) +
        ((1 + y) * t / y - y + 2 * y)) *
        ((p / 4 - 2 * y - 56 / 100 * ((1 + y) * t / y - y - 1)) / 2) -
      ((3 / 2 + (1 + y) / (2 * y) + (1 + y) * t / 2 - 1 / (2 * t) - (1 + y) * t) -
        ((1 + y) * t / y - y + 2 * y)) := by
  have hy7 : 0 < y ^ 7 := by positivity
  obtain ⟨e, rfl, he0, he1⟩ : ∃ e, t = y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7 ∧ 0 ≤ e ∧
      e ≤ 6 / 100 := by
    refine ⟨(t - (y + y ^ 3 / 3 + 2 * y ^ 5 / 15)) / y ^ 7, by field_simp; ring, ?_, ?_⟩
    · exact div_nonneg (by linarith) hy7.le
    · rw [div_le_iff₀ hy7]; linarith
  have ht : 0 < y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7 := by positivity
  have hP := rp_pos hy0.le hy1 he0 he1 hp0 hp1
  have key : 97 / 100 * ((3 / 2 + (1 + y) / (2 * y) +
      (1 + y) * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7) / 2 -
      1 / (2 * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7)) -
      (1 + y) * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7)) +
        ((1 + y) * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7) / y - y + 2 * y)) *
        ((p / 4 - 2 * y - 56 / 100 * ((1 + y) * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7) / y -
          y - 1)) / 2) -
      ((3 / 2 + (1 + y) / (2 * y) + (1 + y) * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7) / 2 -
        1 / (2 * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7)) -
        (1 + y) * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7)) -
        ((1 + y) * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7) / y - y + 2 * y)) =
      y ^ 3 * (rpPos y e p - rpNeg y e p) /
        (40000 * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15 + e * y ^ 7) * y ^ 2) := by
    unfold rpPos rpNeg
    field_simp
    ring
  rw [key]
  positivity

/-- **No obtuse-type root at the right angle** (Section 16.4.3, "The length at the right
angle", with Lemma 16.4.1). -/
theorem noObtuseAtRightAngle : NoObtuseAtRightAngle := by
  rintro φ ψ lam ⟨hφ, h1, h2, hM⟩
  have hθ₁ : π / 2 < 2 * π / 3 := by linarith [pi_pos]
  have hπ : π / 2 < π := by linarith [pi_pos]
  have hpi0 := pi_gt_d6
  have hpi1 := pi_lt_d6
  have h3 : φ < π / 2 / 2 := by linarith
  obtain ⟨hJ, hI, hR⟩ := (obtuseTypeMatch_iff le_rfl hπ hφ.le h3 h1 (by linarith)).mp hM
  obtain ⟨hU, hV, -, -⟩ := obtuse_relaxed le_rfl hθ₁ hφ.le h1 h2 hI hR
  simp only [sin_pi_div_two, div_one, half_pi_div_two, tan_pi_div_four] at hU hV
  set a := fI (π / 2) lam φ with ha
  set b := gI (π / 2) lam φ with hb
  set y := (π / 2 - ψ - φ) / 2 with hy
  clear_value a b y
  have hL : π / 2 - ψ - φ = 2 * y := by rw [hy]; ring
  have hy0 : 0 < y := by rw [hy]; linarith
  have hy1 : y ≤ 3927 / 10000 := by rw [hy]; linarith
  -- the two moments in closed form
  have hmI : momentIO (π / 2) φ ψ lam =
      ∫ x in (0 : ℝ)..2 * y, (b - (a * x + x ^ 2 / 2) / 2 - 1 - 1) * sin x := by
    unfold momentIO
    simp only [sin_pi_div_two, div_one, half_pi_div_two, tan_pi_div_four, gII_right, ← ha, ← hb]
    have := intervalIntegral.integral_comp_sub_right
      (fun x => (b - (a * x + x ^ 2 / 2) / 2 - 1 - 1) * sin x) (a := φ) (b := π / 2 - ψ) φ
    simp only [sub_self] at this
    rw [← hL]
    exact this
  have hmR : momentRO (π / 2) φ ψ lam =
      (∫ x in (0 : ℝ)..2 * y, (b - (a * x + x ^ 2 / 2) / 2 - 1 - 1) * cos x) - (a - 1) := by
    unfold momentRO
    simp only [sin_pi_div_two, div_one, half_pi_div_two, tan_pi_div_four, gII_right, ← ha, ← hb]
    have := intervalIntegral.integral_comp_sub_right
      (fun x => (b - (a * x + x ^ 2 / 2) / 2 - 1 - 1) * cos x) (a := φ) (b := π / 2 - ψ) φ
    simp only [sub_self] at this
    rw [← hL]
    rw [this]
  have eI := moment_sin_right a b (2 * y)
  have eR := moment_cos_right a b (2 * y)
  rw [← hmI, hI, sin_two_mul, cos_two_mul'] at eI
  rw [hmR] at hR
  rw [sin_two_mul, cos_two_mul'] at eR
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith)
  have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc : sin y ^ 2 + cos y ^ 2 = 1 := sin_sq_add_cos_sq y
  obtain ⟨hA, hB⟩ := ab_of_moments (a := a) (b := b) hs hc hy0 hsc (by linear_combination -eI)
    (by linear_combination hR - eR)
  set t := sin y / cos y with ht
  clear_value t
  obtain ⟨ht0, ht1⟩ := tan_bounds_right hy0 hy1
  rw [← ht] at ht0 ht1
  have htpos : 0 < t := by rw [ht]; positivity
  -- the phase relation bounds `φ`
  have hphase : b * sin φ = (a - 1 / 2) * cos φ - 1 / 2 := by
    rw [ha, hb]
    simp only [fI, gI, sin_pi_div_two, cos_pi_div_two, sin_pi_div_two_sub]
    linear_combination (-1 / 2 : ℝ) * sin_sq_add_cos_sq φ
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hcφ : cos φ ≤ 1 := cos_le_one φ
  have hsφ1 : 2 * sin φ < a - 1 := by
    have e1 : (a - 1 / 2) * cos φ ≤ a - 1 / 2 := mul_le_of_le_one_right (by linarith) hcφ
    have e2 : 2 * sin φ < b * sin φ := mul_lt_mul_of_pos_right (by linarith) hsφ
    linarith
  have hφs : φ ≤ 112 / 100 * sin φ := by
    have := sin_ge_sub_cube hφ.le
    have hφ1 : φ < 7854 / 10000 := by linarith
    have hφ2 : φ ^ 2 ≤ 62 / 100 := by nlinarith only [hφ, hφ1]
    have hφ3 : φ ^ 3 ≤ 62 / 100 * φ := by
      calc φ ^ 3 = φ * φ ^ 2 := by ring
        _ ≤ φ * (62 / 100) := mul_le_mul_of_nonneg_left hφ2 hφ.le
        _ = 62 / 100 * φ := by ring
    linarith only [this, hφ3, hφ]
  have hφa : φ < 56 / 100 * (a - 1) := by linarith
  -- the junction
  have hk : sqrt (-kappa3Sq (π / 2)) = 1 / 2 := by
    unfold kappa3Sq
    simp only [cos_pi_div_two, sin_pi_div_two]
    rw [show -((4 * (0 : ℝ) ^ 2 - 1) / (4 * 1 ^ 2)) = (1 / 2) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  have hS : (π / 2 : ℝ) ∈ AngStrip := ⟨le_rfl, hθ₁⟩
  unfold junctionO at hJ
  simp only [fMid_right, gII_right, cos_pi_div_two, sin_pi_div_two, half_pi_div_two,
    tan_pi_div_four, C₀_strip hS, S₁_strip hS, hk, ← ha, ← hb] at hJ
  rw [hL] at hJ
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / 2 * (ψ - π / 4) := ⟨_, rfl⟩
  rw [← hX] at hJ
  have hX0 : 0 ≤ X := by linarith only [hX, h1]
  have hX1 : X ≤ 4 / 10 := by linarith only [hX, h2, hφ, hpi1]
  have hXl : (π / 4 - 2 * y - 56 / 100 * (a - 1)) / 2 ≤ X := by
    linarith only [hX, hL, hφa]
  have hcX : 0 < cos X := cos_pos_of_mem_Ioo ⟨by linarith only [hX0, hpi0],
    by linarith only [hX1, hpi0]⟩
  have hcX1 : cos X ≤ 1 := cos_le_one X
  have hsX : 97 / 100 * X ≤ sin X := by
    have := sin_ge_sub_cube hX0
    have hX2 : X ^ 2 ≤ 16 / 100 := by nlinarith only [hX0, hX1]
    have hX3 : X ^ 3 ≤ 16 / 100 * X := by
      calc X ^ 3 = X * X ^ 2 := by ring
        _ ≤ X * (16 / 100) := mul_le_mul_of_nonneg_left hX2 hX0
        _ = 16 / 100 * X := by ring
    linarith only [this, hX3, hX0]
  set F := a + 2 * y with hF
  set G := b - (a * (2 * y) + (2 * y) ^ 2 / 2) / 2 with hG
  clear_value F G
  have hJ' : (F - G) * cos X + (F + G) * sin X = 0 := by
    rw [← hJ]; ring
  have hG' : G = 3 / 2 + (1 + y) / (2 * y) + (1 + y) * t / 2 - 1 / (2 * t) - (1 + y) * t := by
    rw [hG, ← hB, hA]; field_simp; ring
  have hF' : F = (1 + y) * t / y - y + 2 * y := by rw [hF, hA]
  have hty : t ≤ 42 / 100 := by
    have p3 : y ^ 3 ≤ (3927 / 10000) ^ 3 := pow_le_pow_left₀ hy0.le hy1 3
    have p5 : y ^ 5 ≤ (3927 / 10000) ^ 5 := pow_le_pow_left₀ hy0.le hy1 5
    have p7 : y ^ 7 ≤ (3927 / 10000) ^ 7 := pow_le_pow_left₀ hy0.le hy1 7
    norm_num at p3 p5 p7
    linarith only [ht1, p3, p5, p7, hy1]
  have hSig : 0 < F + G := by
    have e1 : G = b - (1 + y) * t := by rw [hG, hA]; field_simp; ring
    have e2 : (1 + y) * t ≤ (1 + 3927 / 10000) * (42 / 100) :=
      mul_le_mul (by linarith only [hy1]) hty htpos.le (by norm_num)
    linarith only [e1, e2, hF, hU, hV, hy0]
  have hN := rpN_pos (p := π) hy0 hy1 ht0 ht1 (by norm_num at hpi0 ⊢; linarith) (by norm_num at hpi1 ⊢; linarith)
  rw [← hG', ← hF', ← hA] at hN
  rcases lt_or_ge 0 (F - G) with hD | hD
  · have : 0 < (F - G) * cos X := mul_pos hD hcX
    have : 0 ≤ (F + G) * sin X := mul_nonneg hSig.le (by linarith)
    linarith
  · have e1 : F - G ≤ (F - G) * cos X := by
      have := mul_nonneg_of_nonpos_of_nonpos (show F - G ≤ 0 by linarith only [hD])
        (sub_nonpos.mpr hcX1)
      linarith only [this]
    have e2 : (F + G) * (97 / 100 * ((π / 4 - 2 * y - 56 / 100 * (a - 1)) / 2)) ≤
        (F + G) * sin X := by
      apply mul_le_mul_of_nonneg_left _ hSig.le
      linarith only [hsX, hXl]
    linarith only [hJ', e1, e2, hN]

end AngledSofa.ObtuseFive
