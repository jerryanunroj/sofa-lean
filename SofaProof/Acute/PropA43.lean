import SofaProof.Acute.Interfaces2
import SofaProof.Acute.RotationReduction
import SofaProof.PhiStar

/-!
# Proposition A.4.3, the (W-bal) half

At a five-phase root with `φ* < θ ≤ π/2`, `H(θ) > (2 + cos χ)/sin χ`, `χ = θ − φ`
(Proposition A.4.3, width condition (W-bal)).

The proof follows the paper. With `s = sin θ`, `c = cos θ`, `z = θ − sc` and
`D = sH(θ) − 2 − c`, the margin before moving the switch, the goal is
`s(Ξ₂(χ) − Ξ₂(θ)) < D`, where `Ξ₂(t) = (2 + cos t)/sin t`.

* The cost of moving the switch is at most `B(1 + 2γ)/(1 − γ²)`, where `B = (1 − c)³/12` bounds
  `sφ` (the cubic bound (A.3) of Theorem 10.5.1) and `γ = c + B` bounds `cos χ`.
* By the unit-niche identity (5.6.1) of Lemma 5.6.1, `D = c(1 − 2c − c²) + s(z − s)²/z`.
* `c < 0.366` since `π/3 + 3/20 < φ*` (`x₀_lt_φStar`).
* The resulting inequality in `c` is checked on `[0.11, 0.366]` from the polynomial part alone,
  and on `[0, 0.11]` with the niche term `s(z − s)²/z`.

This replaces the concavity argument of Lemma A.4.2 by direct estimates, with the sharper cost
bound above.

## Main statements

* `propA43_of`: `PropA43` from uniqueness of the root (Proposition 10.5.2) and the cubic bound
  `PhaseCubicBound` of Theorem 10.5.1.
* `propA43_of_thm1051`: the same from `Thm1051Bounds`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set

/-! ## The critical angle: `cos φ* < 0.366` -/

/-- `π/3 + 3/20 < φ*`: `ζ(π/3 + 3/20) > 0` (numerically `ζ ≈ 0.00135`). -/
theorem x₀_lt_φStar : π / 3 + 3 / 20 < φStar := by
  have hpi := pi_gt_d6
  have hpi' := pi_lt_d6
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3l : (1.7320508 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3u : √3 < (1.7320509 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcb := Real.cos_bound (x := 3 / 20) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hsb := Real.sin_bound (x := 3 / 20) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20), abs_le] at hcb hsb
  have hc0 : cos (π / 3 + 3 / 20) = cos (3 / 20) / 2 - √3 / 2 * sin (3 / 20) := by
    rw [cos_add, cos_pi_div_three, sin_pi_div_three]; ring
  have hs0 : sin (π / 3 + 3 / 20) = √3 / 2 * cos (3 / 20) + sin (3 / 20) / 2 := by
    rw [sin_add, cos_pi_div_three, sin_pi_div_three]; ring
  set x₀ : ℝ := π / 3 + 3 / 20 with hx₀
  have cl : 0.364922 ≤ cos x₀ := by rw [hc0]; nlinarith
  have cu : cos x₀ ≤ 0.364995 := by rw [hc0]; nlinarith
  have su : sin x₀ ≤ 0.931038 := by rw [hs0]; nlinarith
  have sl : 0 < sin x₀ := by rw [hs0]; nlinarith
  have xl : 1.1971973 ≤ x₀ := by rw [hx₀]; linarith
  have hw : 0.469244 ≤ x₀ * (cos x₀ / sin x₀) := by
    rw [← mul_div_assoc, le_div_iff₀ sl]
    nlinarith [mul_le_mul xl cl (by norm_num) (by linarith)]
  set w := x₀ * (cos x₀ / sin x₀) with hwdef
  have hR : 1 + 2 * cos x₀ - cos x₀ ^ 2 < exp w := by
    have h2 := Real.sum_le_exp_of_nonneg (x := w) (by linarith) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
    norm_num at h2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w - 0.469244) (by linarith : (0 : ℝ) ≤ w)]
  have hpos : 0 < 1 + 2 * cos x₀ - cos x₀ ^ 2 := by nlinarith
  have hz : 0 < w - log (1 + 2 * cos x₀ - cos x₀ ^ 2) := by
    have := (log_lt_iff_lt_exp hpos).mpr hR
    linarith
  have hx1 : x₀ < π / 2 := by rw [hx₀]; linarith
  by_contra h
  push Not at h
  rcases h.lt_or_eq with h | h
  · linarith [zeta_neg_of_gt x₀ h hx1]
  · have := phiStarSpec_φStar_unconditional.2.2
    rw [h] at this
    linarith

/-- `cos θ < 0.366` for `θ > φ*`. -/
theorem cos_lt_of_φStar_lt {θ : ℝ} (hθ : φStar < θ) (hθ1 : θ ≤ π / 2) : cos θ < 0.366 := by
  have hpi := pi_gt_d6
  have hpi' := pi_lt_d6
  have h3l : (1.7320508 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcb := Real.cos_bound (x := 3 / 20) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hsb := Real.sin_bound (x := 3 / 20) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20), abs_le] at hcb hsb
  have hc0 : cos (π / 3 + 3 / 20) = cos (3 / 20) / 2 - √3 / 2 * sin (3 / 20) := by
    rw [cos_add, cos_pi_div_three, sin_pi_div_three]; ring
  have cu : cos (π / 3 + 3 / 20) ≤ 0.365 := by rw [hc0]; nlinarith
  have hlt : cos θ < cos (π / 3 + 3 / 20) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (x₀_lt_φStar.trans hθ)
  linarith

/-! ## The width margin `D = sH − 2 − c` -/

/-- **(5.6.1)** of Lemma 5.6.1: `sH(θ) = 2 + c(2 − 2c − c²) + s(z − s)²/z`, i.e.
`D = sH − 2 − c = c(1 − 2c − c²) + s(z − s)²/z`. -/
theorem sin_mul_hammersleyH {θ : ℝ} (hs : sin θ ≠ 0) (hz : θ - sin θ * cos θ ≠ 0) :
    sin θ * hammersleyH θ - 2 - cos θ = cos θ * (1 - 2 * cos θ - cos θ ^ 2) +
      sin θ * (θ - sin θ * cos θ - sin θ) ^ 2 / (θ - sin θ * cos θ) := by
  have hsc := sin_sq_add_cos_sq θ
  rw [hammersleyH]
  field_simp
  linear_combination (2 * (θ - sin θ * cos θ) +
    (θ - sin θ * cos θ) * cos θ) * hsc

/-- The niche term near the right angle: for `c ≤ 0.11`,
`s(z − s)²/z ≥ (1 − c²)(0.57 − 2.575c)² · 0.6349`. -/
theorem niche_term_lo {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hc : cos θ ≤ 0.11) :
    (1 - cos θ ^ 2) * (0.57 - 2.575 * cos θ) ^ 2 * 0.6349 ≤
      sin θ * (θ - sin θ * cos θ - sin θ) ^ 2 / (θ - sin θ * cos θ) := by
  have hpi := pi_gt_d2
  have hpi' := pi_lt_d2
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hs1 := sin_le_one θ
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hsc := sin_sq_add_cos_sq θ
  have hz : 0 < θ - sin θ * cos θ := by linarith [sin_mul_cos_lt hθ0]
  set s := sin θ
  set c := cos θ
  -- `π/2 − θ ≤ πc/2` (Jordan's inequality)
  have hJ := mul_le_sin (x := π / 2 - θ) (by linarith) (by linarith)
  rw [sin_pi_div_two_sub] at hJ
  have hθl : π / 2 - θ ≤ π * c / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at hJ; nlinarith
  have hsl : 1 - c ^ 2 ≤ s := by nlinarith
  have ha0 : 0 ≤ 0.57 - 2.575 * c := by linarith
  have hzs : 0.57 - 2.575 * c ≤ θ - s * c - s := by nlinarith [mul_le_mul_of_nonneg_right hs1 hc0]
  have hsq : (0.57 - 2.575 * c) ^ 2 ≤ (θ - s * c - s) ^ 2 := pow_le_pow_left₀ ha0 hzs 2
  have hz1 : θ - s * c ≤ π / 2 := by nlinarith [mul_nonneg hs0.le hc0]
  have hinv : 0.6349 ≤ 1 / (θ - s * c) := by
    rw [le_div_iff₀ hz]; nlinarith
  rw [mul_div_assoc, ← mul_one_div ((θ - s * c - s) ^ 2)]
  have h1 : (1 - c ^ 2) * (0.57 - 2.575 * c) ^ 2 ≤ s * (θ - s * c - s) ^ 2 :=
    mul_le_mul hsl hsq (sq_nonneg _) hs0.le
  calc (1 - c ^ 2) * (0.57 - 2.575 * c) ^ 2 * 0.6349
      ≤ s * (θ - s * c - s) ^ 2 * (1 / (θ - s * c)) :=
        mul_le_mul h1 hinv (by norm_num) (by positivity)
    _ = s * ((θ - s * c - s) ^ 2 * (1 / (θ - s * c))) := by ring

/-- The inequality in `c` behind Proposition A.4.3: with `B = (1 − c)³/12` and `γ = c + B`,
`B(1 + 2γ) < (c(1 − 2c − c²) + T)(1 − γ²)`, where `T ≥ 0` is the niche term, bounded below for
`c ≤ 0.11` by `niche_term_lo`. -/
theorem margin_ineq {c T : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 0.366) (hT : 0 ≤ T)
    (hTlo : c ≤ 0.11 → (1 - c ^ 2) * (0.57 - 2.575 * c) ^ 2 * 0.6349 ≤ T) :
    (1 - c) ^ 3 / 12 * (1 + 2 * (c + (1 - c) ^ 3 / 12)) <
      (c * (1 - 2 * c - c ^ 2) + T) * (1 - (c + (1 - c) ^ 3 / 12) ^ 2) := by
  set B := (1 - c) ^ 3 / 12 with hB
  have hB0 : 0 ≤ B := by rw [hB]; exact div_nonneg (pow_nonneg (by linarith) 3) (by norm_num)
  have hB1 : B ≤ 1 / 12 := by
    rw [hB, div_le_div_iff_of_pos_right (by norm_num)]
    have h1 : 0 ≤ 1 - c := by linarith
    have h2 : 1 - c ≤ 1 := by linarith
    calc (1 - c) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h1 h2 3
      _ = 1 := by norm_num
  set γ := c + B with hγ
  have hγ1 : γ < 1 := by rw [hγ]; linarith
  have hγ0 : 0 ≤ γ := by rw [hγ]; linarith
  have hg : 0 < 1 - γ ^ 2 := by nlinarith
  rcases le_or_gt c 0.11 with hc | hc
  · have hT' := hTlo hc
    have hγ' : γ ≤ c + 1 / 12 := by rw [hγ]; linarith
    have hpoly : (1 - c) ^ 3 * (1 + 2 * c + 1 / 6) / 12 <
        (c * (1 - 2 * c - c ^ 2) + (1 - c ^ 2) * (0.57 - 2.575 * c) ^ 2 * 0.6349) *
          (1 - (c + 1 / 12) ^ 2) := by
      nlinarith [mul_nonneg hc0 (sub_nonneg.2 hc),
        mul_nonneg (mul_nonneg hc0 (sub_nonneg.2 hc)) (sub_nonneg.2 hc),
        mul_nonneg (mul_nonneg hc0 (sub_nonneg.2 hc)) hc0]
    have hj : 0 ≤ c * (1 - 2 * c - c ^ 2) := mul_nonneg hc0 (by nlinarith)
    have hL : B * (1 + 2 * γ) ≤ (1 - c) ^ 3 * (1 + 2 * c + 1 / 6) / 12 := by
      rw [hB, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) 3)
    have hR1 : 1 - (c + 1 / 12) ^ 2 ≤ 1 - γ ^ 2 := by nlinarith
    have hR0 : 0 ≤ 1 - (c + 1 / 12) ^ 2 := by nlinarith
    have hR : (c * (1 - 2 * c - c ^ 2) + (1 - c ^ 2) * (0.57 - 2.575 * c) ^ 2 * 0.6349) *
          (1 - (c + 1 / 12) ^ 2) ≤ (c * (1 - 2 * c - c ^ 2) + T) * (1 - γ ^ 2) :=
      mul_le_mul (by linarith) hR1 hR0 (by linarith)
    linarith
  · have hB2 : B ≤ 0.06 := by
      rw [hB, div_le_iff₀ (by norm_num)]
      have h1 : 0 ≤ 1 - c := by linarith
      have h2 : 1 - c ≤ 0.89 := by linarith
      have := pow_le_pow_left₀ h1 h2 3
      linarith
    have hpoly : (1 - c) ^ 3 * (1.12 + 2 * c) <
        12 * c * (1 - 2 * c - c ^ 2) * (1 - (c + 0.06) ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hc.le) (sub_nonneg.2 hc1.le),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hc.le) (sub_nonneg.2 hc1.le)) (sub_nonneg.2 hc1.le),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hc.le) (sub_nonneg.2 hc1.le)) (sub_nonneg.2 hc.le)]
    have hj : 0 ≤ c * (1 - 2 * c - c ^ 2) := mul_nonneg hc0 (by nlinarith)
    have hL : B * (1 + 2 * γ) ≤ (1 - c) ^ 3 * (1.12 + 2 * c) / 12 := by
      rw [hB, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) 3)
    have hR1 : 1 - (c + 0.06) ^ 2 ≤ 1 - γ ^ 2 := by nlinarith
    have hR : c * (1 - 2 * c - c ^ 2) * (1 - (c + 0.06) ^ 2) ≤
        (c * (1 - 2 * c - c ^ 2) + T) * (1 - γ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hR1 hj
      nlinarith [mul_nonneg hT hg.le]
    linarith

/-! ## Proposition A.4.3 -/

/-- The last step of Proposition A.4.3: `sφ(1 + 2 cos χ) ≤ B(1 + 2γ) < D(1 − γ²) ≤ D sin²χ`
and `s(2 + cos χ) − (2 + c) sin χ ≤ φ(1 + 2 cos χ)` give `Ξ₂(χ) < H`. -/
lemma final_step {s c sχ cχ φ B γ D H : ℝ} (hs0 : 0 < s) (hsχ : 0 < sχ) (hsχs : sχ ≤ s)
    (hcχ : 0 ≤ cχ) (hcχγ : cχ ≤ γ) (hsq : sχ ^ 2 + cχ ^ 2 = 1)
    (hN : s * (2 + cχ) - (2 + c) * sχ ≤ φ * (1 + 2 * cχ)) (hb : s * φ ≤ B) (hB0 : 0 ≤ B)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hkey : B * (1 + 2 * γ) < D * (1 - γ ^ 2))
    (hH : s * H = 2 + c + D) : (2 + cχ) / sχ < H := by
  have hg : 0 < 1 - γ ^ 2 := by
    have h := mul_pos (sub_pos.2 hγ1) (show (0 : ℝ) < 1 + γ by linarith)
    linarith [show (1 - γ) * (1 + γ) = 1 - γ ^ 2 by ring]
  have hB2 : 0 ≤ B * (1 + 2 * γ) := mul_nonneg hB0 (by linarith)
  have hD0 : 0 < D := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hg.le
    linarith
  have h1 : s * φ * (1 + 2 * cχ) ≤ B * (1 + 2 * γ) :=
    mul_le_mul hb (by linarith) (by linarith) hB0
  have hsq' : 1 - γ ^ 2 ≤ sχ ^ 2 := by
    have := mul_le_mul hcχγ hcχγ hcχ hγ0
    nlinarith
  have hss : sχ ^ 2 ≤ s * sχ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hsχs hsχ.le
  have h2 : D * (1 - γ ^ 2) ≤ D * (s * sχ) :=
    mul_le_mul_of_nonneg_left (hsq'.trans hss) hD0.le
  have h3 : s * (s * (2 + cχ) - (2 + c) * sχ) ≤ s * φ * (1 + 2 * cχ) := by
    have := mul_le_mul_of_nonneg_left hN hs0.le
    linarith [show s * (φ * (1 + 2 * cχ)) = s * φ * (1 + 2 * cχ) by ring]
  have h4 : s * (s * (2 + cχ) - (2 + c) * sχ) < s * (D * sχ) := by
    have e : D * (s * sχ) = s * (D * sχ) := by ring
    linarith
  have h5 : s * (2 + cχ) - (2 + c) * sχ < D * sχ := lt_of_mul_lt_mul_left h4 hs0.le
  rw [div_lt_iff₀ hsχ]
  have h6 : s * (2 + cχ) < s * (H * sχ) := by
    have e : s * (H * sχ) = (2 + c + D) * sχ := by rw [← hH]; ring
    rw [e]; linarith
  exact lt_of_mul_lt_mul_left h6 hs0.le

/-- **Proposition A.4.3**, (W-bal) half, at a single root: if `φ* < θ ≤ π/2`, `0 < φ < θ/2` and
`sφ ≤ (1 − c)³/12` (the cubic bound (A.3) of Theorem 10.5.1), then
`(2 + cos χ)/sin χ < H(θ)` with `χ = θ − φ`. -/
theorem wbal_of_bound {θ φ : ℝ} (hθ : φStar < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ)
    (hφθ : φ < θ / 2) (hb : sin θ * φ ≤ (1 - cos θ) ^ 3 / 12) :
    (2 + cos (θ - φ)) / sin (θ - φ) < hammersleyH θ := by
  have hpi := pi_gt_three
  have hθ0 : 0 < θ := φStar_pos'.trans hθ
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hc1 := cos_lt_of_φStar_lt hθ hθ1
  have hz : 0 < θ - sin θ * cos θ := by linarith [sin_mul_cos_lt hθ0]
  have hD := sin_mul_hammersleyH hs0.ne' hz.ne'
  set s := sin θ with hsdef
  set c := cos θ with hcdef
  set T := s * (θ - s * c - s) ^ 2 / (θ - s * c) with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  set χ := θ - φ with hχ
  have hχ0 : 0 < χ := by rw [hχ]; linarith
  have hχθ : χ ≤ θ := by rw [hχ]; linarith
  have hsχ : 0 < sin χ := sin_pos_of_pos_of_lt_pi hχ0 (by linarith)
  have hcχ : 0 ≤ cos χ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsχs : sin χ ≤ s := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ1 hχθ
  have hsqχ := sin_sq_add_cos_sq χ
  -- `cos χ ≤ c + sφ ≤ γ`
  have hsφ : sin φ ≤ φ := sin_le hφ0.le
  have hsφ0 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ0.le (by linarith)
  have hcχγ : cos χ ≤ c + s * φ := by
    rw [hχ, cos_sub]
    nlinarith [cos_le_one φ, mul_le_mul_of_nonneg_left hsφ hs0.le]
  -- the numerator `N = s(2 + cos χ) − (2 + c) sin χ ≤ φ(1 + 2 cos χ)`
  have e1 : s * cos χ - c * sin χ = sin φ := by
    rw [hsdef, hcdef, ← sin_sub, hχ, sub_sub_cancel]
  have e2 : s - sin χ = 2 * sin (φ / 2) * cos (θ - φ / 2) := by
    rw [hsdef, sin_sub_sin, hχ]; ring_nf
  have hh0 : 0 ≤ sin (φ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hh1 : sin (φ / 2) ≤ φ / 2 := sin_le (by linarith)
  have hk0 : 0 ≤ cos (θ - φ / 2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hk1 : cos (θ - φ / 2) ≤ cos χ :=
    cos_le_cos_of_nonneg_of_le_pi hχ0.le (by linarith) (by rw [hχ]; linarith)
  have hsub : s - sin χ ≤ φ * cos χ := by
    rw [e2]
    have := mul_le_mul_of_nonneg_right hh1 hk0
    have := mul_le_mul_of_nonneg_left hk1 hφ0.le
    nlinarith
  have hN : s * (2 + cos χ) - (2 + c) * sin χ ≤ φ * (1 + 2 * cos χ) := by nlinarith
  -- the margin inequality
  have hkey := margin_ineq hc0 hc1 hT0 fun h => by
    rw [hT]; exact niche_term_lo hθ0 hθ1 h
  have hB0 : 0 ≤ (1 - c) ^ 3 / 12 := div_nonneg (pow_nonneg (by linarith) 3) (by norm_num)
  have hB1 : (1 - c) ^ 3 / 12 ≤ 1 / 12 := by
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    calc (1 - c) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ = 1 := by norm_num
  exact final_step hs0 hsχ hsχs hcχ (by linarith) hsqχ hN hb hB0 (by linarith) (by linarith)
    hkey (by rw [hT]; linarith)

/-- The cubic bound (A.3) of **Theorem 10.5.1** at the root: for `φ* < θ ≤ π/2` some root of the
matching equations has `sφ ≤ (1 − c)³/12`. It is part of `Thm1051Bounds`. -/
def PhaseCubicBound : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∃ φ ψ lam, GerverTypeRoot θ φ ψ lam ∧
    sin θ * φ ≤ (1 - cos θ) ^ 3 / 12

theorem Thm1051Bounds.phaseCubicBound (h : Thm1051Bounds) : PhaseCubicBound := by
  intro θ h0 h1
  obtain ⟨φ, ψ, lam, hr, hb1, hb2, -, -⟩ := h θ h0 h1
  exact ⟨φ, ψ, lam, hr, hb1.trans hb2⟩

/-- **Proposition A.4.3**, (W-bal) half, from uniqueness of the root (Proposition 10.5.2, the
`fiveUnique` field of `AcuteParameters`) and the cubic bound of Theorem 10.5.1. -/
theorem propA43_of (hu : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → ∃! c, acuteTriple θ c)
    (hb : PhaseCubicBound) : PropA43 := by
  intro θ h0 h1 φ ψ lam hs
  obtain ⟨φ', ψ', lam', hr, hφ'⟩ := hb θ h0 h1
  obtain ⟨c, -, hc⟩ := hu θ h0 h1
  have e₁ : (φ, ψ, lam) = c := hc (φ, ψ, lam) hs.root
  have e₂ : (φ', ψ', lam') = c := hc (φ', ψ', lam') hr
  have e : φ = φ' := congrArg Prod.fst (e₁.trans e₂.symm)
  subst e
  exact wbal_of_bound h0 h1 hs.1 (hs.2.1.trans hs.2.2.1) hφ'

/-- **Proposition A.4.3**, (W-bal) half, from `Thm1051Bounds`. -/
theorem propA43_of_thm1051 (hu : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → ∃! c, acuteTriple θ c)
    (h : Thm1051Bounds) : PropA43 :=
  propA43_of hu h.phaseCubicBound

end AngledSofa.Acute
