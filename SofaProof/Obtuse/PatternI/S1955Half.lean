import SofaProof.FiveSofa.MomentsKernelBounds

/-!
# The phase at half the excess angle: (16.19)

Section 16.3.1 compares the phase angle `Φ = φ` of a five-phase root with the half-angle
`t = η/2`, `η = θ − π/2`. Write `s = sin θ`, `𝖺 = −cos θ`, `𝗽 = s u` and, as in (16.4),
`A = ½ + 𝖺 + s 𝗽`, `B = s (1 + v) − 𝖺 𝗽`, `P(x) = A cos x − B sin x − ½`. The phase-I equations
give `A = s λ sin φ + ½ cos φ` and `B = s λ cos φ − ½ sin φ`, so
`P(x) = s λ sin (φ − x) − (1 − cos (φ − x))/2`.

At the half-angle, `y = sin t`, the residual is
`P(t) = ½ (cos t − 1) + 2 y³ + cos t · 𝗽 − s y (v − 1)`, and with `𝗽 ≥ 3 (v − 1)²/8` ((16.18))
one gets `P(t) ≥ −y²`. If `t > φ` then `P(t) ≤ −s λ sin (t − φ) ≤ −2 s sin (t − φ)` (from
`λ ≥ 2`), so `sin (t − φ) ≤ y²/(2s)`, and therefore (16.19): `η − 2φ ≤ k²/4` with
`k = 𝖺/s`. The paper argues by the concavity of `P`; we use the closed form above instead.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set

/-- The lower bound `P(t) ≥ −y²` for the residual at the half-angle (proof of (16.19)), in
the variables `y = sin t`, `c = cos t`, `s = 1 − 2y²`. -/
theorem resid_lower1619 {y c s p v : ℝ} (hy0 : 0 < y) (hy2 : y ^ 2 < 1 / 12)
    (hpy : y ^ 2 + c ^ 2 = 1) (hc0 : 0 < c) (hc1 : c ≤ 1) (hc2 : 1 / 2 ≤ c)
    (hs : s = 1 - 2 * y ^ 2) (hp0 : 0 < p) (hp : 1 ≤ v → 3 / 8 * (v - 1) ^ 2 ≤ p) :
    -y ^ 2 ≤ -(1 - c) / 2 + 2 * y ^ 3 + p * c - s * y * (v - 1) := by
  have hcc : 1 - c ≤ 2 / 3 * y ^ 2 := by
    have h1 : (1 - c) * (3 / 2) ≤ (1 - c) * (1 + c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (1 - c) * (1 + c) = y ^ 2 := by linear_combination -hpy
    linarith
  have hy3 : 0 ≤ 2 * y ^ 3 := by positivity
  have hs0 : 0 < s := by rw [hs]; linarith
  have hss : s ^ 2 ≤ c := by
    have h1 : c ^ 2 ≤ c := by
      have := mul_le_mul_of_nonneg_left hc1 hc0.le
      linarith [sq c]
    have h2 : (1 - 2 * y ^ 2) ^ 2 ≤ 1 - y ^ 2 := by
      have : 0 ≤ y ^ 2 * (3 - 4 * y ^ 2) := mul_nonneg (sq_nonneg y) (by linarith)
      linear_combination this
    rw [hs]; linarith
  have hpc : 0 ≤ p * c := (mul_pos hp0 hc0).le
  rcases le_or_gt v 1 with hv | hv
  · have : 0 ≤ s * y * (1 - v) := mul_nonneg (mul_pos hs0 hy0).le (by linarith)
    have e : s * y * (v - 1) = -(s * y * (1 - v)) := by ring
    rw [e]
    linarith
  · have hpv := hp hv.le
    have hq : 0 ≤ c * (3 / 8 * c * (v - 1) ^ 2 - s * y * (v - 1) + 2 / 3 * y ^ 2) := by
      have e : c * (3 / 8 * c * (v - 1) ^ 2 - s * y * (v - 1) + 2 / 3 * y ^ 2) =
          3 / 8 * (c * (v - 1) - 4 / 3 * s * y) ^ 2 + 2 / 3 * y ^ 2 * (c - s ^ 2) := by ring
      rw [e]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    have hq' : 0 ≤ 3 / 8 * c * (v - 1) ^ 2 - s * y * (v - 1) + 2 / 3 * y ^ 2 :=
      (mul_nonneg_iff_of_pos_left hc0).mp hq
    have : 3 / 8 * c * (v - 1) ^ 2 ≤ p * c := by
      have := mul_le_mul_of_nonneg_right hpv hc0.le
      linarith
    linarith

/-- The last step of (16.19), in the variables `y = sin t`, `c = cos t`, `s = 1 − 2y²`,
`m = sin w`, `C = cos w`: from `2 s m ≤ y²` and `w C ≤ m`, `2 w s² ≤ y² c²`. -/
theorem tail1619 {y c s w m C : ℝ} (hy2 : y ^ 2 < 1 / 12)
    (hpy : y ^ 2 + c ^ 2 = 1) (hs : s = 1 - 2 * y ^ 2) (hw0 : 0 < w) (hm0 : 0 < m)
    (hC0 : 0 ≤ C) (hmC : m ^ 2 + C ^ 2 = 1) (hm1 : 2 * s * m ≤ y ^ 2) (hwc : w * C ≤ m) :
    2 * w * s ^ 2 ≤ y ^ 2 * c ^ 2 := by
  have hs12 : 1 / 2 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hcw' : 1 - m ≤ C := by
    have h1 : 1 ≤ (C + m) ^ 2 := by nlinarith [mul_nonneg hC0 hm0.le]
    nlinarith
  have hmy : m ≤ y ^ 2 := by nlinarith
  have hm1' : 0 < 1 - m := by nlinarith
  have hw2 : w * (1 - m) ≤ m := le_trans (mul_le_mul_of_nonneg_left hcw' hw0.le) hwc
  have h1 : 2 * s ^ 2 * w * (1 - m) ≤ s * y ^ 2 := by
    have := mul_le_mul_of_nonneg_left hw2 (show 0 ≤ 2 * s ^ 2 by positivity)
    have h2 : 2 * s ^ 2 * m ≤ s * y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hm1 hs0.le
      linarith
    linarith
  have h2 : s * y ^ 2 ≤ y ^ 2 * (1 - y ^ 2) * (1 - m) := by
    have : m * (1 - y ^ 2) ≤ y ^ 2 := by nlinarith
    rw [hs]; nlinarith
  have hc2 : c ^ 2 = 1 - y ^ 2 := by linarith
  rw [hc2]
  by_contra hn; push Not at hn
  have := mul_lt_mul_of_pos_right hn hm1'
  linarith

/-- **(16.19)**, the half-angle comparison, from the phase-I relations at `φ` and
the moment bound (16.18). -/
theorem halfAngle1619 {θ φ lam u v : ℝ} (hθ1 : π / 2 < θ) (hθ6 : θ < 2 * π / 3)
    (hφ : 0 < φ) (hlam : 2 ≤ lam) (hu : 0 < u)
    (hp : 1 ≤ v → 3 / 8 * (v - 1) ^ 2 ≤ sin θ * u)
    (E1 : 1 / 2 + -cos θ + sin θ * (sin θ * u) = sin θ * lam * sin φ + cos φ / 2)
    (E2 : sin θ * (1 + v) - -cos θ * (sin θ * u) = sin θ * lam * cos φ - sin φ / 2) :
    θ - π / 2 - 2 * φ ≤ (|cos θ| / sin θ) ^ 2 / 4 := by
  have hpi := pi_gt_three
  set t := (θ - π / 2) / 2 with ht
  have hRHS : 0 ≤ (|cos θ| / sin θ) ^ 2 / 4 := by positivity
  by_cases htφ : t ≤ φ
  · rw [ht] at htφ; linarith
  push Not at htφ
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht1 : t < π / 12 := by rw [ht]; linarith
  -- trigonometry at `θ = 2t + π/2`
  have hθt : θ = 2 * t + π / 2 := by rw [ht]; ring
  set y := sin t with hy
  set c := cos t with hc
  have hsθ : sin θ = 1 - 2 * y ^ 2 := by
    rw [hθt, sin_add_pi_div_two, cos_two_mul]; have := sin_sq_add_cos_sq t; linarith
  have hcθ : -cos θ = 2 * y * c := by
    rw [hθt, cos_add_pi_div_two, sin_two_mul]; ring
  have hpy : y ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq t
  have hy0 : 0 < y := sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hyt : y < t := sin_lt ht0
  have hc0 : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc1 : c ≤ 1 := cos_le_one t
  have hy2 : y ^ 2 < 1 / 12 := by
    have := pi_lt_d2
    nlinarith [mul_self_lt_mul_self hy0.le (hyt.trans ht1)]
  have hc2 : 1 / 2 ≤ c := by nlinarith
  set s := sin θ with hs
  set a := -cos θ with ha
  set p := s * u with hpdef
  have hs0 : 0 < s := by rw [hsθ]; linarith
  have hp0 : 0 < p := mul_pos hs0 hu
  -- the residual at the half-angle, two ways
  set P := (1 / 2 + a + s * p) * c - (s * (1 + v) - a * p) * y - 1 / 2 with hP
  set w := t - φ with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  have hw1 : w < π / 2 := by rw [hw]; linarith
  have hP1 : P = -(s * lam * sin w) - (1 - cos w) / 2 := by
    have e1 : sin w = sin t * cos φ - cos t * sin φ := by rw [hw, sin_sub]
    have e2 : cos w = cos t * cos φ + sin t * sin φ := by rw [hw, cos_sub]
    rw [hP, E1, E2, e1, e2, ← hy, ← hc]
    ring
  have hP2 : P = -(1 - c) / 2 + 2 * y ^ 3 + p * c - s * y * (v - 1) := by
    rw [hP, hcθ, hsθ]
    linear_combination (2 * y) * hpy
  -- the lower bound `P(t) ≥ −y²`
  have hlow : -y ^ 2 ≤ P := by
    rw [hP2]
    exact resid_lower1619 hy0 hy2 hpy hc0 hc1 hc2 hsθ hp0 hp
  -- the upper bound `P(t) ≤ −2 s sin w`
  have hsw : 0 < sin w := sin_pos_of_pos_of_lt_pi hw0 (by linarith)
  have hcw : cos w ≤ 1 := cos_le_one w
  have hup : P ≤ -(2 * s * sin w) := by
    rw [hP1]
    have : 2 * s * sin w ≤ s * lam * sin w := by
      have := mul_le_mul_of_nonneg_right hlam (mul_pos hs0 hsw).le
      linarith
    linarith
  have hm1 : 2 * s * sin w ≤ y ^ 2 := by linarith
  have hwc : w * cos w ≤ sin w := FiveSofa.Moments.mul_cos_le_sin hw0.le hw1.le
  have hcw0 : 0 ≤ cos w := cos_nonneg_of_mem_Icc ⟨by linarith, hw1.le⟩
  have hgoal : θ - π / 2 - 2 * φ = 2 * w := by rw [hw, ht]; ring
  have e : (|cos θ| / s) ^ 2 / 4 = y ^ 2 * c ^ 2 / s ^ 2 := by
    rw [div_pow, sq_abs, ← neg_sq, ← ha, hcθ]; ring
  rw [hgoal, e, le_div_iff₀ (pow_pos hs0 2)]
  exact tail1619 hy2 hpy hsθ hw0 hsw hcw0 (sin_sq_add_cos_sq w) hm1 hwc

end AngledSofa.Obtuse.PatternI
