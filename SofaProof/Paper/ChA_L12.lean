import SofaProof.Paper.ChAL_A41
import SofaProof.Acute.PropA43

/-!
# Lemma A.1.2: the one-phase endpoint, on the closed range `φ* ≤ θ ≤ π/2`

Lemma A.1.2 states, for the acute range `φ* ≤ θ ≤ π/2` of Section A.1.1, that
`c < c◦ = (√3 − 1)/2` and `s² F₁(θ) = c + Y = 2 + s N₁ ≤ 2` with `Y = E_k(θ)/s`; in particular
`N₁` vanishes simply at `φ*` and is negative thereafter, and `e^{kθ} ≤ 1 + 2c − c²`. The proof
identifies `c + Y` with the decreasing function `D` of Lemma 8.6.1 and records
`e^{kθ} = 1 + cY`.

`AngledSofa.Paper.LA41.lemmaA12` proves the inequalities for `φ* < θ ≤ π/2`. Here we prove the
whole printed statement on the closed range `φ* ≤ θ ≤ π/2`, including the endpoint `θ = φ*`,
the identification with `D`, the identity `e^{kθ} = 1 + cY`, and the simplicity of the zero of
`N₁` at `φ*`: `N₁` has derivative `D'(φ*)/sin φ* < 0` there.

Here `N₁(θ) = Nres θ 0 0`, `F₁ = F1A`, and `E_k(θ) = ∫_0^θ e^{kx} dx = F0 θ 0 θ`
(`F0_zero_eq_integral`). The identification `c + Y = D(θ)` is stated for `θ < π/2`, where
`D(θ) = c + (e^{θ cot θ} − 1)/c` is defined by the printed formula. (At `θ = π/2` the paper
reads it by continuity.)
-/

noncomputable section

namespace AngledSofa.Paper.LA12

open Real Set Filter Topology FivePhase AngledSofa.Paper.LA41 PhiStar

/-- `Y = E_k(θ)/s = (e^{θ cot θ} − 1)/c` for `0 < θ < π/2`. -/
theorem F0_div_sin_eq_exp {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    F0 θ 0 θ / sin θ = (exp (w θ) - 1) / cos θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hk := mul_F0 θ 0 θ
  rw [sub_zero] at hk
  rw [w, mul_comm θ, ← hk]
  field_simp

/-- `c + Y = D(θ)` (the function of Lemma 8.6.1), for `0 < θ < π/2`. -/
theorem c_add_Y_eq_D {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    cos θ + F0 θ 0 θ / sin θ = D θ := by
  rw [F0_div_sin_eq_exp h0 h1, D]

/-- `N₁(θ) = (D(θ) − 2)/s` for `0 < θ < π/2`. -/
theorem Nres_origin_eq_D {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    Nres θ 0 0 = (D θ - 2) / sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  rw [Nres_origin hs.ne' h0.le, ← c_add_Y_eq_D h0 h1]

/-- `N₁(φ*) = 0`. -/
theorem Nres_origin_φStar : Nres φStar 0 0 = 0 := by
  rw [Nres_origin_eq_D φStar_pos' φStar_lt_pi_div_two', D_φStar, sub_self, zero_div]

/-- `N₁` is differentiable at `φ*` with derivative `D'(φ*)/sin φ*`. -/
theorem hasDerivAt_Nres_origin_φStar :
    HasDerivAt (fun θ => Nres θ 0 0) (D' φStar / sin φStar) φStar := by
  have h0 := φStar_pos'
  have h1 := φStar_lt_pi_div_two'
  have hs : 0 < sin φStar := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos φStar := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hD := ((hasDerivAt_D hs.ne' hc.ne').sub_const 2).div (hasDerivAt_sin φStar) hs.ne'
  have hev : (fun θ => Nres θ 0 0) =ᶠ[𝓝 φStar] fun θ => (D θ - 2) / sin θ := by
    filter_upwards [Ioo_mem_nhds h0 h1] with θ hθ
    exact Nres_origin_eq_D hθ.1 hθ.2
  refine (hD.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [D_φStar, sub_self, zero_mul, sub_zero, pow_two, ← div_div, mul_div_cancel_right₀ _ hs.ne']

/-- The derivative of `N₁` at `φ*` is negative, so the zero of `N₁` at `φ*` is simple. -/
theorem deriv_Nres_origin_φStar_neg : D' φStar / sin φStar < 0 := by
  have h0 := φStar_pos'
  have h1 := φStar_lt_pi_div_two'
  have hs : 0 < sin φStar := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  exact div_neg_of_neg_of_pos (D'_neg h0 h1) hs

/-- `c < c◦ = (√3 − 1)/2` on the closed range `φ* ≤ θ ≤ π/2`, the endpoint included. -/
theorem cos_lt_cCirc {θ : ℝ} (hθ : φStar ≤ θ) (h1 : θ ≤ π / 2) : cos θ < (√3 - 1) / 2 := by
  have hpi := pi_gt_d6
  have h3l : (1.7320508 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcb := Real.cos_bound (x := 3 / 20) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hsb := Real.sin_bound (x := 3 / 20) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20), abs_le] at hcb hsb
  have hc0 : cos (π / 3 + 3 / 20) = cos (3 / 20) / 2 - √3 / 2 * sin (3 / 20) := by
    rw [cos_add, cos_pi_div_three, sin_pi_div_three]; ring
  have cu : cos (π / 3 + 3 / 20) ≤ 0.365 := by rw [hc0]; nlinarith
  have hlt : cos θ < cos (π / 3 + 3 / 20) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
      (Acute.x₀_lt_φStar.trans_le hθ)
  linarith

/-- **Lemma A.1.2** (the one-phase endpoint), the identities and inequalities on the closed
range `φ* ≤ θ ≤ π/2`: `c < c◦ = (√3 − 1)/2`, `s² F₁(θ) = c + Y`, `c + Y = 2 + s N₁(θ)`,
`s² F₁(θ) ≤ 2`, `e^{kθ} = 1 + cY` and `e^{kθ} ≤ 1 + 2c − c²`, with `Y = E_k(θ)/s` and
`E_k(θ) = F0 θ 0 θ = ∫_0^θ e^{kx} dx`. -/
theorem lemmaA12_closed {θ : ℝ} (hθ : φStar ≤ θ) (h1 : θ ≤ π / 2) :
    cos θ < (√3 - 1) / 2 ∧
      sin θ ^ 2 * F1A θ θ = cos θ + F0 θ 0 θ / sin θ ∧
      cos θ + F0 θ 0 θ / sin θ = 2 + sin θ * Nres θ 0 0 ∧
      sin θ ^ 2 * F1A θ θ ≤ 2 ∧
      exp (cos θ / sin θ * θ) = 1 + cos θ * (F0 θ 0 θ / sin θ) ∧
      exp (cos θ / sin θ * θ) ≤ 1 + 2 * cos θ - cos θ ^ 2 := by
  have hθ₀ : 0 < θ := φStar_pos'.trans_le hθ
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  have hY : sin θ ^ 2 * F1A θ θ = cos θ + F0 θ 0 θ / sin θ := by
    rw [F1A_eq hs.ne', F1, mul_div_assoc', pow_two, mul_assoc, mul_div_cancel_left₀ _ hs.ne',
      sin_mul_G1 hs.ne']
  have hN : cos θ + F0 θ 0 θ / sin θ = 2 + sin θ * Nres θ 0 0 := by
    rw [Nres_origin hs.ne' hθ₀.le, mul_div_cancel₀ _ hs.ne']
    ring
  have hk := mul_F0 θ 0 θ
  rw [sub_zero] at hk
  have hE : exp (cos θ / sin θ * θ) = 1 + cos θ * (F0 θ 0 θ / sin θ) := by
    have : cos θ / sin θ * F0 θ 0 θ = cos θ * (F0 θ 0 θ / sin θ) := by ring
    linarith
  rcases hθ.lt_or_eq with hlt | heq
  · obtain ⟨hc, -, hle, hexp⟩ := lemmaA12 hlt h1
    exact ⟨hc, hY, hN, hle, hE, hexp⟩
  · subst heq
    refine ⟨cos_lt_cCirc le_rfl h1, hY, hN, ?_, hE, ?_⟩
    · rw [hY, hN, Nres_origin_φStar]; simp
    · have hspec := phiStarSpec_φStar_unconditional.2.2
      have hc : 0 < cos φStar := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],
        φStar_lt_pi_div_two'⟩
      have hpos : 0 < 1 + 2 * cos φStar - cos φStar ^ 2 := by nlinarith [cos_le_one φStar]
      rw [← exp_log hpos]
      exact exp_le_exp.2 (by linarith [mul_comm φStar (cos φStar / sin φStar)])

/-- **Lemma A.1.2**, the sign of `N₁`: `N₁` vanishes at `φ*`, simply (it has the negative
derivative `D'(φ*)/sin φ*` there), and is negative on `φ* < θ ≤ π/2`. -/
theorem lemmaA12_N1 :
    Nres φStar 0 0 = 0 ∧
      HasDerivAt (fun θ => Nres θ 0 0) (D' φStar / sin φStar) φStar ∧
      D' φStar / sin φStar < 0 ∧
      ∀ θ, φStar < θ → θ ≤ π / 2 → Nres θ 0 0 < 0 :=
  ⟨Nres_origin_φStar, hasDerivAt_Nres_origin_φStar, deriv_Nres_origin_φStar_neg,
    fun θ hθ h1 => Nres_origin_neg (φStar_pos'.trans hθ) h1 (fun h => zeta_neg_of_gt θ hθ h)⟩

/-- **Lemma A.1.2**, the whole printed statement on `φ* ≤ θ ≤ π/2`. For `θ < π/2` the
quantity `c + Y` is the function `D` of Lemma 8.6.1. -/
theorem lemmaA12_full {θ : ℝ} (hθ : φStar ≤ θ) (h1 : θ ≤ π / 2) :
    (cos θ < (√3 - 1) / 2 ∧
      sin θ ^ 2 * F1A θ θ = cos θ + F0 θ 0 θ / sin θ ∧
      cos θ + F0 θ 0 θ / sin θ = 2 + sin θ * Nres θ 0 0 ∧
      sin θ ^ 2 * F1A θ θ ≤ 2 ∧
      exp (cos θ / sin θ * θ) = 1 + cos θ * (F0 θ 0 θ / sin θ) ∧
      exp (cos θ / sin θ * θ) ≤ 1 + 2 * cos θ - cos θ ^ 2) ∧
    (θ < π / 2 → cos θ + F0 θ 0 θ / sin θ = D θ) ∧
    (Nres φStar 0 0 = 0 ∧
      HasDerivAt (fun θ => Nres θ 0 0) (D' φStar / sin φStar) φStar ∧
      D' φStar / sin φStar < 0 ∧
      ∀ θ, φStar < θ → θ ≤ π / 2 → Nres θ 0 0 < 0) :=
  ⟨lemmaA12_closed hθ h1, fun h => c_add_Y_eq_D (φStar_pos'.trans_le hθ) h, lemmaA12_N1⟩

end AngledSofa.Paper.LA12
