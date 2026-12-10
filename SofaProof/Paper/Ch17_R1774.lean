import SofaProof.Obtuse.PatternII.Concavity
import SofaProof.Paper.Ch14_L1422

/-!
# Remark 17.7.4(i): the tip term is essential

Remark 17.7.4(i) states: the tip term `−s λ²/(4|c|)` is essential in (17.22). Without it the
coefficient of `λ²` in `Ψ(y)` would be `3 s G₊/(4D) > 0`, since
`tan X > tan(√3/2) > 1 ≥ χ`.

Here, for a full turn (`π/2 < θ < π`, `κ = γ`, so `X_κ = X`), `G₊ = −cos X + sin X/χ`, `D` is
`Obtuse.Concavity.Dc` and `Ψ` is `Obtuse.Concavity.Psi` of (17.16), which contains the tip term.
We write `PsiNoTip` for `Ψ` without the tip term. Along the stationary mode `y_e`
(`Ye1`, `Ye2`, which vanishes at `0` and has `y₂ = 0` at both ends) the displacement is
`λ = y₁(γ) − y₁(0)`, and we prove:

* `sqrt_three_div_two_lt_X`, `one_lt_tan_sqrt_three_div_two`, `chi_le_one`,
  `tan_X_gt`: `tan X > tan(√3/2) > 1 ≥ χ`;
* `Gplus_pos`: `G₊ > 0`;
* `psiNoTip_Ye`: `Ψ_no tip(μ y_e) = (3 s G₊/(4D)) λ²` with `λ = μ (y_e)₁(γ)`, for every `μ`;
* `remark1774`: hence for `μ ≠ 0`, `Ψ_no tip(μ y_e) > 0`, while `Ψ(μ y_e) ≤ 0`
  (Theorem 17.7.3, `Concavity.psi_nonpos`): without the tip term the quadratic form would not be
  negative semidefinite on the curves with `y₂(0) = y₂(γ) = 0`.

Part (i) also says that the cost in a full turn is proportional to the length of the horizontal
edge, which is the second form of (17.22) in Theorem 17.7.3, and that Lemma 18.6.2 identifies
`N₁/(χ N₂)` with `s ϱ_A(0)` (`Obtuse.PartialQ.N1K_eq`).
-/

noncomputable section

namespace AngledSofa.Paper.R1774

open Real Set Teardrop Obtuse.Concavity

variable {θ : ℝ}

/-- `G₊ = −cos X + sin X/χ` at `κ = γ` (Section 17.7). -/
def Gplus (θ : ℝ) : ℝ := -cos (X θ) + sin (X θ) / χ θ

/-- `Ψ` of (17.16) without the tip term `−(s/(4|c|)) (y₁(γ) − y₁(0))²`. -/
def PsiNoTip (θ : ℝ) (y1 y2 : ℝ → ℝ) : ℝ :=
  (3 / 2) * (∫ t in (0 : ℝ)..(π - θ), (y1 t * deriv y2 t - y2 t * deriv y1 t)) -
    (1 / 2) * (∫ t in (0 : ℝ)..(π - θ), ((deriv y1 t * sin (θ + t) - deriv y2 t * cos (θ + t)) ^ 2 +
      (deriv y1 t * sin t - deriv y2 t * cos t) ^ 2))

theorem psiNoTip_eq (θ : ℝ) (y1 y2 : ℝ → ℝ) :
    PsiNoTip θ y1 y2 = Psi θ y1 y2 + sin θ / (4 * |cos θ|) * (y1 (π - θ) - y1 0) ^ 2 := by
  rw [PsiNoTip, Psi]; ring

/-- `X > √3/2` for `π/2 < θ < π`. -/
theorem sqrt_three_div_two_lt_X (h0 : π / 2 < θ) (h1 : θ < π) : √3 / 2 < X θ := by
  have hA : Angle θ := ⟨h0.le, h1⟩
  have hγ : 0 < π - θ := by linarith
  have hsθ : 0 < sin θ := hA.sin_pos
  have hlt : sin θ < π - θ := by
    have := sin_lt hγ; rwa [sin_pi_sub] at this
  have hσ : sigmaHat θ = √(3 + sin θ ^ 2) := by
    rw [sigmaHat]
    congr 1
    nlinarith [sin_sq_add_cos_sq θ]
  rw [X, hσ, lt_div_iff₀ (by positivity)]
  -- `√3 · sin θ < (π − θ) √(3 + sin² θ)`, since `√3 sin θ < √3 (π − θ) ≤ (π − θ) √(3 + sin² θ)`
  have h3 : √3 ≤ √(3 + sin θ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h30 : 0 < √3 := by positivity
  nlinarith [mul_lt_mul_of_pos_left hlt h30, mul_le_mul_of_nonneg_left h3 hγ.le]

/-- `tan(√3/2) > 1`, since `√3/2 > π/4`. -/
theorem one_lt_tan_sqrt_three_div_two : 1 < tan (√3 / 2) := by
  have h3 : (1.732 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi := pi_lt_d2
  have hpi' := pi_gt_three
  have h3' : √3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [← tan_pi_div_four]
  exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith)
    (by linarith)

/-- `χ ≤ 1` for `π/2 ≤ θ`. -/
theorem chi_le_one (h0 : π / 2 ≤ θ) (h1 : θ < π) : χ θ ≤ 1 := by
  have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h0 (by linarith [pi_pos])
  have h2 := two_sub_cos_pos θ
  rw [χ, Real.sqrt_le_one, div_le_one h2]
  linarith

/-- `tan X > tan(√3/2)`. -/
theorem tan_X_gt (h0 : π / 2 < θ) (h1 : θ < π) : tan (√3 / 2) < tan (X θ) :=
  tan_lt_tan_of_lt_of_lt_pi_div_two
    (by have : (0 : ℝ) < √3 := by positivity
        linarith [pi_pos])
    (Ch14.X_lt_pi_div_two h0 h1) (sqrt_three_div_two_lt_X h0 h1)

/-- **Remark 17.7.4(i)**: `G₊ > 0`, since `tan X > tan(√3/2) > 1 ≥ χ`. -/
theorem Gplus_pos (h0 : π / 2 < θ) (h1 : θ < π) : 0 < Gplus θ := by
  have hA : Angle θ := ⟨h0.le, h1⟩
  have hχ := hA.χ_pos
  have hX0 := hA.X_pos
  have hXπ := Ch14.X_lt_pi_div_two h0 h1
  have hcX : 0 < cos (X θ) := cos_pos_of_mem_Ioo ⟨by linarith, hXπ⟩
  have htan : χ θ < tan (X θ) :=
    ((chi_le_one h0.le h1).trans_lt one_lt_tan_sqrt_three_div_two).trans (tan_X_gt h0 h1)
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hcX] at htan
  rw [Gplus, lt_neg_add_iff_add_lt, add_zero, lt_div_iff₀ hχ]
  linarith

/-- `D − N = −3c G₊`. -/
theorem Dc_sub_Nc (θ : ℝ) : Dc θ - Nc θ = -3 * cos θ * Gplus θ := by
  rw [Dc, Nc, Gplus]; ring

theorem integral_const_mul_sub {a b μ : ℝ} {F G : ℝ → ℝ} :
    ∫ t in a..b, (μ * F t * (μ * G t) - μ * G t * (μ * F t)) =
      μ ^ 2 * ∫ t in a..b, (F t * G t - G t * F t) := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext t; ring

/-- Scaling: `Ψ_no tip(μ y) = μ² Ψ_no tip(y)`. -/
theorem psiNoTip_smul (θ μ : ℝ) (y1 y2 : ℝ → ℝ) :
    PsiNoTip θ (fun t => μ * y1 t) (fun t => μ * y2 t) = μ ^ 2 * PsiNoTip θ y1 y2 := by
  simp only [PsiNoTip, deriv_const_mul_field']
  have e1 : ∀ t, μ * y1 t * (μ * deriv y2 t) - μ * y2 t * (μ * deriv y1 t) =
      μ ^ 2 * (y1 t * deriv y2 t - y2 t * deriv y1 t) := fun t => by ring
  have e2 : ∀ t, (μ * deriv y1 t * sin (θ + t) - μ * deriv y2 t * cos (θ + t)) ^ 2 +
      (μ * deriv y1 t * sin t - μ * deriv y2 t * cos t) ^ 2 =
      μ ^ 2 * ((deriv y1 t * sin (θ + t) - deriv y2 t * cos (θ + t)) ^ 2 +
      (deriv y1 t * sin t - deriv y2 t * cos t) ^ 2) := fun t => by ring
  simp only [e1, e2, intervalIntegral.integral_const_mul]
  ring

/-- **Remark 17.7.4(i)** (the coefficient): along the stationary mode, without the tip term,
`Ψ(μ y_e) = (3 s G₊/(4D)) λ²` with `λ = (μ y_e)₁(γ) − (μ y_e)₁(0)`. -/
theorem psiNoTip_Ye (h0 : π / 2 < θ) (h1 : θ < π) (μ : ℝ) :
    PsiNoTip θ (fun t => μ * Ye1 θ t) (fun t => μ * Ye2 θ t) =
      3 * sin θ * Gplus θ / (4 * Dc θ) * (μ * Ye1 θ (π - θ) - μ * Ye1 θ 0) ^ 2 := by
  have hA : Angle θ := ⟨h0.le, h1⟩
  have hD := (Dc_pos hA).ne'
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [pi_pos])
  rw [psiNoTip_smul, psiNoTip_eq, psi_Ye hA h0, Ye1_gamma hA, Ye1_zero, abs_of_neg hc]
  have e := Dc_sub_Nc θ
  have hc' := hc.ne
  field_simp
  have hN : Nc θ = Dc θ + 3 * cos θ * Gplus θ := by linarith
  rw [hN]
  ring

/-- **Remark 17.7.4(i)**: `G₊ > 0` and `D > 0`, so without the tip term the coefficient
`3 s G₊/(4D)` of `λ²` is positive: for `μ ≠ 0` the stationary mode `μ y_e` (with
`y₂(0) = y₂(γ) = 0`) has `Ψ_no tip(μ y_e) > 0`, whereas `Ψ(μ y_e) ≤ 0` (Theorem 17.7.3). -/
theorem remark1774 (h0 : π / 2 < θ) (h1 : θ < π) :
    0 < Gplus θ ∧ 0 < Dc θ ∧ 0 < 3 * sin θ * Gplus θ / (4 * Dc θ) ∧
      ∀ μ : ℝ, μ ≠ 0 →
        0 < PsiNoTip θ (fun t => μ * Ye1 θ t) (fun t => μ * Ye2 θ t) ∧
        Psi θ (fun t => μ * Ye1 θ t) (fun t => μ * Ye2 θ t) ≤ 0 := by
  have hA : Angle θ := ⟨h0.le, h1⟩
  have hG := Gplus_pos h0 h1
  have hD := Dc_pos hA
  have hs := hA.sin_pos
  have hcoef : 0 < 3 * sin θ * Gplus θ / (4 * Dc θ) := by positivity
  refine ⟨hG, hD, hcoef, fun μ hμ => ⟨?_, ?_⟩⟩
  · rw [psiNoTip_Ye h0 h1, Ye1_gamma hA, Ye1_zero]
    have : μ * (2 * Dc θ / 3) - μ * 0 ≠ 0 := by
      rw [mul_zero, sub_zero]; exact mul_ne_zero hμ (by positivity)
    positivity
  · have l1 : LipI (π - θ) (fun t => μ * Ye1 θ t) :=
      (LipI.of_contDiff (contDiff_Ye1 hA)).const_mul μ
    have l2 : LipI (π - θ) (fun t => μ * Ye2 θ t) :=
      (LipI.of_contDiff (contDiff_Ye2 hA)).const_mul μ
    exact (psi_nonpos hA h0 l1 l2 (by simp [Ye2_zero]) (by simp [Ye2_gamma hA])).1

end AngledSofa.Paper.R1774
