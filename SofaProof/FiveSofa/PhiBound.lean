import SofaProof.FivePhase.Crossing
import SofaProof.FivePhase.Reduce
import SofaProof.FiveSofa.Height

/-!
# A bound on the first cut of the acute five-phase sofa

For `φ* < θ < π / 2` every root of the five-phase equations has `2 φ + π ≤ 3 θ`
(`two_mul_add_pi_le_of_root`).  This is the hypothesis of `FiveSofa.fiveHeight`
(Proposition A.5.1).  It is much weaker than the bound `s φ < (1 - c) / 16` of
Theorem 10.5.1, and it follows from the rotated residual alone.

At a root, `T = 0` and the closed form of `T` (`Tres_eq_TC`) read

  `d s / 2 = m S₁ + C_T`,  `m = s F(ψ)`, `S₁ = sin (θ - φ - ψ) - ½ sin (θ + φ - ψ)`,

with `d = f(φ) - τ` and `C_T ≤ 0` (`CT_nonpos`).  The contact sign `0 < m < s`
(`FivePhase.contact_h`) gives `d < 2 S₁`.  Since `S₁` increases in `θ - φ - ψ < θ - 2 φ`, we get
`S₁ ≤ sin (θ - 2 φ) - s / 2`.  The continuity equation (P) gives `d sin (θ - φ) ≥ cos (θ - φ)`.
If `3 θ < 2 φ + π`, then `θ - 2 φ < π - 2 θ` and `θ - φ + θ / 2 < π / 2`, and these combine to
`1 < (1 + c)(4 c - 1)`.  That fails for `c < 0.4215`, i.e. for `θ > π / 3 + 1 / 11`, and
`π / 3 + 1 / 11 < φ*` (`lt_φStar'`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set FivePhase

/-- `π / 3 + 1 / 11 < φ*` (numerically `φ* ≈ 1.2027`): `ζ(π / 3 + 1 / 11) > 0`. -/
theorem lt_φStar' : π / 3 + 1 / 11 < φStar := by
  have hpi := pi_gt_d4
  have hpi' := pi_lt_d2
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3l : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3u : √3 < (1.73206 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hce : 1 - (1 / 11 : ℝ) ^ 2 / 2 ≤ cos (1 / 11) := one_sub_sq_div_two_le_cos
  have hce' : cos (1 / 11 : ℝ) ≤ 1 := cos_le_one _
  have hse : (1 / 11 : ℝ) - (1 / 11) ^ 3 / 6 < sin (1 / 11) := sin_gt_sub_cube (by norm_num)
  have hse' : sin (1 / 11 : ℝ) < 1 / 11 := sin_lt (by norm_num)
  have hc0 : cos (π / 3 + 1 / 11) = cos (1 / 11) / 2 - √3 / 2 * sin (1 / 11) := by
    rw [cos_add, cos_pi_div_three, sin_pi_div_three]; ring
  have hs0 : sin (π / 3 + 1 / 11) = √3 / 2 * cos (1 / 11) + sin (1 / 11) / 2 := by
    rw [sin_add, cos_pi_div_three, sin_pi_div_three]; ring
  set x₀ : ℝ := π / 3 + 1 / 11 with hx₀
  have cl : 0.4191 ≤ cos x₀ := by rw [hc0]; nlinarith
  have cu : cos x₀ ≤ 0.4215 := by rw [hc0]; nlinarith
  have su : sin x₀ ≤ 0.91151 := by rw [hs0]; nlinarith
  have sl : 0 < sin x₀ := by rw [hs0]; nlinarith
  have xl : 1.138 ≤ x₀ := by rw [hx₀]; linarith
  have hw : 0.522 ≤ x₀ * (cos x₀ / sin x₀) := by
    rw [← mul_div_assoc, le_div_iff₀ sl]
    nlinarith [mul_le_mul xl cl (by norm_num) (by linarith)]
  set w := x₀ * (cos x₀ / sin x₀) with hwdef
  have hR : 1 + 2 * cos x₀ - cos x₀ ^ 2 < exp w := by
    have h2 := quadratic_le_exp_of_nonneg (x := w / 2) (by linarith)
    have e : exp w = exp (w / 2) ^ 2 := by rw [sq, ← exp_add]; ring_nf
    have hq : (1.295 : ℝ) ≤ 1 + w / 2 + (w / 2) ^ 2 / 2 := by nlinarith
    have : (1.295 : ℝ) ^ 2 ≤ exp (w / 2) ^ 2 := by
      have := hq.trans h2
      exact pow_le_pow_left₀ (by norm_num) this 2
    nlinarith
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

/-- The trigonometric part `C_T` of the closed form of `T` is nonpositive on the triangle. -/
theorem CT_nonpos {θ φ ψ : ℝ} (hθ : θ ≤ π / 2) (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ) (hψ : 2 * ψ ≤ θ) :
    cos (ψ - φ) / 2 - cos (θ - φ - ψ) - cos (ψ + φ) + 1 / 2 + cos θ / 2 +
      cos (θ + φ - ψ) / 2 ≤ 0 := by
  have hpi := pi_pos
  have e : cos (ψ - φ) / 2 - cos (θ - φ - ψ) - cos (ψ + φ) + 1 / 2 + cos θ / 2 +
      cos (θ + φ - ψ) / 2 = sin φ * (sin ψ - sin (θ - ψ)) +
        (1 + cos ((ψ + φ) + (θ - φ - ψ)) - cos (ψ + φ) - cos (θ - φ - ψ)) / 2 := by
    rw [show (ψ + φ) + (θ - φ - ψ) = θ by ring, show θ + φ - ψ = (θ - ψ) + φ by ring,
      show θ - φ - ψ = (θ - ψ) - φ by ring]
    simp only [cos_add, cos_sub]; ring
  rw [e]
  set a := ψ + φ
  set b := θ - φ - ψ
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha1 : a ≤ π / 2 := by linarith
  have hb1 : b ≤ π / 2 := by linarith
  have hsa : 1 - cos a ≤ sin a := by
    nlinarith [sin_sq_add_cos_sq a, sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith),
      cos_nonneg_of_mem_Icc ⟨by linarith, ha1⟩, sin_le_one a, cos_le_one a]
  have hsb : 1 - cos b ≤ sin b := by
    nlinarith [sin_sq_add_cos_sq b, sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith),
      cos_nonneg_of_mem_Icc ⟨by linarith, hb1⟩, sin_le_one b, cos_le_one b]
  have h1 : 1 + cos (a + b) - cos a - cos b ≤ 0 := by
    rw [cos_add]
    have := mul_le_mul hsa hsb (by linarith [cos_le_one b])
      (sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith))
    nlinarith
  have h2 : sin ψ ≤ sin (θ - ψ) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h3 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ (by linarith)
  nlinarith [mul_nonneg h3 (sub_nonneg.mpr h2)]

/-- `β ↦ sin β - ½ sin (β + 2 φ)` increases on `[0, π / 2 - 2 φ]`. -/
theorem S1_le {β β' φ : ℝ} (hφ : 0 ≤ φ) (h0 : 0 ≤ β) (hββ : β ≤ β') (h1 : β' + 2 * φ ≤ π / 2) :
    sin β - sin (β + 2 * φ) / 2 ≤ sin β' - sin (β' + 2 * φ) / 2 := by
  have hpi := pi_pos
  have e1 := sin_sub_sin β' β
  have e2 := sin_sub_sin (β' + 2 * φ) (β + 2 * φ)
  rw [show (β' + 2 * φ - (β + 2 * φ)) / 2 = (β' - β) / 2 by ring,
    show (β' + 2 * φ + (β + 2 * φ)) / 2 = (β' + β) / 2 + 2 * φ by ring] at e2
  have hd : 0 ≤ sin ((β' - β) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc1 : cos ((β' + β) / 2 + 2 * φ) ≤ cos ((β' + β) / 2) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hc2 : 0 ≤ cos ((β' + β) / 2 + 2 * φ) :=
    cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hc1), mul_nonneg hd hc2]

theorem quad_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 0.4215) : (1 + c) * (4 * c - 1) ≤ 1 := by
  nlinarith

/-- At a common zero of `N` and `T` in the open triangle with `θ > π / 3 + 1 / 11`,
`2 φ + π ≤ 3 θ`. -/
theorem two_mul_add_pi_le_of_zero {θ φ ψ : ℝ} (h : Tri θ φ ψ) (hθ : π / 3 + 1 / 11 < θ)
    (hT : Tres θ φ ψ = 0) (hN : Nres θ φ ψ = 0) : 2 * φ + π ≤ 3 * θ := by
  have hpi := pi_pos
  have hθ0 := h.θpos
  have hθ1 := h.θle
  have hφ0 := h.φpos
  have hφψ := h.φψ
  have hψ := h.ψlt
  have hs := h.hs
  have hd := h.hd
  have hb := h.hb
  have hsl := h.hslope
  have hm := contact_h h hT hN
  set d := dOf θ φ ψ with hd_def
  set m := midArm θ φ d ψ with hm_def
  -- `m > 0`
  have hm0 : 0 < m := by
    rw [hm_def, midArm]
    have := F0_nonneg (θ := θ) hφψ.le (φ := φ) (t := ψ)
    have := mul_pos (exp_pos (cos θ / sin θ * (ψ - φ))) hd
    linarith
  -- the closed form at the root
  have hTC := Tres_eq_TC hs.ne' hφψ.le (by linarith)
  rw [hT] at hTC
  have hTC' : 0 = m * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) - d * sin θ / 2 +
      (cos (ψ - φ) / 2 - cos (θ - φ - ψ) - cos (ψ + φ) + 1 / 2 + cos θ / 2 +
        cos (θ + φ - ψ) / 2) := hTC
  have hCT := CT_nonpos hθ1 hφ0.le hφψ.le (by linarith)
  -- the continuity equation `d sin χ ≥ cos χ`
  have hP : cos (θ - φ) ≤ d * sin (θ - φ) := by
    have e : d * (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ) =
        Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2 := by
      rw [hd_def, dOf, div_mul_cancel₀ _ hsl.ne']
    have h1 := mul_pos hb h.hsφ
    have h2 := cos_le_one φ
    nlinarith
  by_contra hcon
  push Not at hcon
  -- `S₁ ≤ sin (θ - 2 φ) - s / 2 < s (4 c - 1) / 2`
  have hS : sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2 ≤ sin (θ - 2 * φ) - sin θ / 2 := by
    have := S1_le hφ0.le (β := θ - φ - ψ) (β' := θ - 2 * φ) (by linarith) (by linarith)
      (by linarith)
    rw [show θ - φ - ψ + 2 * φ = θ + φ - ψ by ring, show θ - 2 * φ + 2 * φ = θ by ring] at this
    exact this
  have h2θ : sin (θ - 2 * φ) < sin (2 * θ) := by
    rw [show 2 * θ = π - (π - 2 * θ) by ring, sin_pi_sub]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hS2 : sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2 < sin θ * (4 * cos θ - 1) / 2 := by
    rw [sin_two_mul] at h2θ; linarith
  -- `d < s (4 c - 1)`
  have hdS : d < sin θ * (4 * cos θ - 1) := by
    rcases le_or_gt (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) 0 with h0 | h0
    · nlinarith [mul_pos hd hs, mul_nonpos_of_nonneg_of_nonpos hm0.le h0]
    · have := mul_lt_mul_of_pos_right hm h0
      nlinarith
  -- `θ - φ + θ / 2 < π / 2`
  have hχ : 0 < cos (θ - φ + θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [cos_add] at hχ
  have hsχ := h.hsχ
  have hsh : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hch : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- `sin (θ/2) < d cos (θ/2)`
  have h1 : sin (θ / 2) < d * cos (θ / 2) := by
    have : sin (θ - φ) * sin (θ / 2) < sin (θ - φ) * (d * cos (θ / 2)) := by
      nlinarith [mul_le_mul_of_nonneg_right hP hch.le]
    exact lt_of_mul_lt_mul_left this hsχ.le
  have es : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have ec : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  -- `c < 0.4215`
  have hc : cos θ < 0.4215 := by
    have hx : cos θ < cos (π / 3 + 1 / 11) :=
      cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hθ
    have hce : 1 - (1 / 11 : ℝ) ^ 2 / 2 ≤ cos (1 / 11) := one_sub_sq_div_two_le_cos
    have hse : (1 / 11 : ℝ) - (1 / 11) ^ 3 / 6 < sin (1 / 11) := sin_gt_sub_cube (by norm_num)
    have h3l : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hc0 : cos (π / 3 + 1 / 11) = cos (1 / 11) / 2 - √3 / 2 * sin (1 / 11) := by
      rw [cos_add, cos_pi_div_three, sin_pi_div_three]; ring
    have := cos_le_one (1 / 11 : ℝ)
    rw [hc0] at hx
    have hm3 : (1.732 : ℝ) / 2 * ((1 / 11 : ℝ) - (1 / 11) ^ 3 / 6) ≤ √3 / 2 * sin (1 / 11) :=
      mul_le_mul (by linarith) hse.le (by norm_num) (by positivity)
    norm_num at hm3 ⊢
    linarith
  have hc0 : 0 ≤ cos θ := h.hc
  -- `1 < (1 + c)(4 c - 1)`, a contradiction
  have h2 : sin (θ / 2) < sin θ * (4 * cos θ - 1) * cos (θ / 2) :=
    h1.trans (mul_lt_mul_of_pos_right hdS hch)
  rw [es] at h2
  have h3 : 1 < 2 * cos (θ / 2) ^ 2 * (4 * cos θ - 1) := by
    have : sin (θ / 2) * 1 < sin (θ / 2) * (2 * cos (θ / 2) ^ 2 * (4 * cos θ - 1)) :=
      calc sin (θ / 2) * 1 = sin (θ / 2) := by ring
        _ < 2 * sin (θ / 2) * cos (θ / 2) * (4 * cos θ - 1) * cos (θ / 2) := h2
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left this hsh.le
  rw [show 2 * cos (θ / 2) ^ 2 = 1 + cos θ by rw [ec]; ring] at h3
  exact absurd h3 (not_lt.mpr (quad_le hc0 hc.le))

/-- **The first cut of an acute five-phase root**: for `φ* < θ ≤ π / 2`, every root of the
five-phase equations has `2 φ + π ≤ 3 θ`. -/
theorem two_mul_add_pi_le_of_root {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (h : GerverTypeRoot θ φ ψ lam) : 2 * φ + π ≤ 3 * θ := by
  obtain ⟨hφ, hφψ, hψ, hM⟩ := h
  have h0 : 0 < θ := φStar_pos'.trans hθ
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  obtain ⟨hl, hI, hR⟩ := (gerverTypeMatch_iff h0 h1 hφ hφψ hψ).mp hM
  have hsφ : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos])).ne'
  obtain ⟨hN, hT⟩ := Nres_Tres_eq hs hφψ (by linarith) hsφ
  rw [hl] at hI hR
  rw [hI, hR] at hN hT
  simp only [mul_zero, add_zero, sub_zero] at hN hT
  exact two_mul_add_pi_le_of_zero ⟨h0, h1, hφ, hφψ, hψ⟩ (lt_φStar'.trans hθ) hT hN

/-- **Proposition A.5.1, unconditionally**: the field `AcuteBoundsBelow.fiveHeight`. -/
theorem fiveHeight_of_spec : ∀ θ : ℝ, φStar < θ → θ < π / 2 → ∀ φ ψ lam,
    FivePhaseSpec θ φ ψ lam → FiveHeight θ φ ψ lam :=
  fun _ h0 h1 _ _ _ hs => fiveHeight (φStar_pos'.trans h0) h1 hs
    (two_mul_add_pi_le_of_root h0 h1.le hs.root)

end FiveSofa

end AngledSofa
