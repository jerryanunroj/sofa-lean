import SofaStatement.TestsObtuse

/-!
# The teardrop: constants and radii (Lemmas 14.1.4, 14.2.2, 14.2.3)

Throughout, `π / 2 ≤ θ < π`, `γ = π - θ`, `c = cos θ ≤ 0`, `a = -c`, `s = sin θ > 0`.
We prove the facts about the constants of Definition 14.1.2 that the rest of the
formalization needs:

* `X ≤ α` with `α = arccos (a / 2)`, hence `0 < X ≤ π / 2` (Lemma 14.1.4 and the first step of
  the proof of Lemma 14.2.2), and `σ̂ cos X ≥ a sin X` (that is, `Q_γ > a` in Lemma 14.2.2);
* `Φ₊ > 0` and `m ≥ 0` (Lemma 14.2.3);
* the minimum radius is `ρA(0) > 0`, attained at the end of the interval, and
  `ρA + ρC ≥ 2 / (2 + c)` (Lemma 14.2.3 and the proof of Lemma 14.2.5).
-/

noncomputable section

namespace AngledSofa.Teardrop

open Real

set_option linter.unusedSectionVars false

/-- The standing hypotheses on the angle: `π / 2 ≤ θ < π`. -/
structure Angle (θ : ℝ) : Prop where
  ge : π / 2 ≤ θ
  lt : θ < π

namespace Angle

variable {θ : ℝ} (h : Angle θ)
include h

theorem sin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, h.ge]) h.lt

theorem sin_ne : sin θ ≠ 0 := h.sin_pos.ne'

theorem cos_nonpos : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h.ge (by linarith [h.lt, pi_pos])

theorem neg_one_lt_cos : -1 < cos θ := by
  have : cos θ ≠ -1 := by
    intro hc
    have := h.sin_pos
    have h2 := sin_sq_add_cos_sq θ
    rw [hc] at h2
    nlinarith
  exact lt_of_le_of_ne (neg_one_le_cos θ) (Ne.symm this)

theorem gamma_pos : 0 < π - θ := by linarith [h.lt]

theorem gamma_le : π - θ ≤ π / 2 := by linarith [h.ge]

theorem sin_gamma : sin (π - θ) = sin θ := sin_pi_sub θ

theorem cos_gamma : cos (π - θ) = -cos θ := cos_pi_sub θ

theorem sigmaHat_pos : 0 < sigmaHat θ := by
  have := neg_one_le_cos θ
  have := cos_le_one θ
  unfold sigmaHat
  apply Real.sqrt_pos.2
  nlinarith

theorem sigmaHat_sq : sigmaHat θ ^ 2 = 4 - cos θ ^ 2 := by
  have := neg_one_le_cos θ
  have := cos_le_one θ
  unfold sigmaHat
  rw [sq_sqrt (by nlinarith)]

theorem χ_pos : 0 < χ θ := by
  have h1 := two_sub_cos_pos θ
  have h2 := two_add_cos_pos θ
  unfold χ
  exact Real.sqrt_pos.2 (div_pos h2 h1)

theorem ν_pos : 0 < ν θ := div_pos h.sigmaHat_pos h.sin_pos

theorem X_pos : 0 < X θ := by
  unfold X
  have := h.gamma_pos
  have := h.sigmaHat_pos
  have := h.sin_pos
  positivity

/-- `X = ν γ / 2`. -/
theorem ν_mul_half_gamma : ν θ * ((π - θ) / 2) = X θ := by
  unfold ν X
  field_simp

/-- The angle `α = arccos (a / 2)` of Lemma 14.2.2. -/
def α (θ : ℝ) : ℝ := arccos (-cos θ / 2)

theorem cos_α : cos (α θ) = -cos θ / 2 := by
  unfold α
  rw [cos_arccos] <;> linarith [neg_one_le_cos θ, cos_le_one θ]

theorem sin_α : sin (α θ) = sigmaHat θ / 2 := by
  unfold α
  rw [sin_arccos, sigmaHat]
  rw [show (4 : ℝ) - cos θ ^ 2 = 2 ^ 2 * (1 - (-cos θ / 2) ^ 2) by ring,
    sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  ring

theorem α_le : α θ ≤ π / 2 := by
  unfold α
  rw [arccos_le_pi_div_two]
  linarith [h.cos_nonpos]

theorem gamma_le_α : π - θ ≤ α θ := by
  have hγ : arccos (cos (π - θ)) = π - θ := arccos_cos h.gamma_pos.le (by linarith [pi_pos, h.ge])
  rw [← hγ, h.cos_gamma]
  unfold α
  exact arccos_le_arccos (by linarith [h.cos_nonpos])

theorem α_pos : 0 < α θ := lt_of_lt_of_le h.gamma_pos h.gamma_le_α

/-- `X ≤ α` (proof of Lemma 14.2.2): by concavity of `sin`, `sin γ ≥ (γ / α) sin α`. -/
theorem X_le_α : X θ ≤ α θ := by
  have hα := h.α_pos
  have hγα := h.gamma_le_α
  have hconc := (strictConcaveOn_sin_Icc.concaveOn).2
    (⟨hα.le, by linarith [h.α_le, pi_pos]⟩ : α θ ∈ Set.Icc 0 π)
    (⟨le_rfl, pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 π) (div_nonneg h.gamma_pos.le hα.le)
    (by rw [sub_nonneg, div_le_one hα]; exact hγα : (0 : ℝ) ≤ 1 - (π - θ) / α θ)
    (by ring : (π - θ) / α θ + (1 - (π - θ) / α θ) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero] at hconc
  rw [div_mul_cancel₀ _ hα.ne'] at hconc
  rw [sin_pi_sub, h.sin_α, div_mul_eq_mul_div, div_le_iff₀ hα] at hconc
  unfold X
  rw [div_le_iff₀ (by linarith [h.sin_pos])]
  nlinarith [h.sin_pos]

theorem X_le_pi_div_two : X θ ≤ π / 2 := h.X_le_α.trans h.α_le

/-- `σ̂ cos X ≥ a sin X`, i.e. `Q_γ ≥ a` in Lemma 14.2.2. -/
theorem sigmaHat_cos_X_ge : -cos θ * sin (X θ) ≤ sigmaHat θ * cos (X θ) := by
  have h1 : 0 ≤ sin (α θ - X θ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [h.X_le_α]) (by linarith [h.α_le, h.X_pos, pi_pos])
  rw [sin_sub, h.sin_α, h.cos_α] at h1
  linarith

theorem sin_X_pos : 0 < sin (X θ) :=
  sin_pos_of_pos_of_lt_pi h.X_pos (by linarith [h.X_le_pi_div_two, pi_pos])

theorem cos_X_nonneg : 0 ≤ cos (X θ) :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.X_pos, pi_pos]) h.X_le_pi_div_two

/-- `Φ₊ = cos X + χ sin X > 0`. -/
theorem Φ_pos : 0 < cos (X θ) + χ θ * sin (X θ) := by
  have := mul_pos h.χ_pos h.sin_X_pos
  linarith [h.cos_X_nonneg]

/-- `m ≥ 0` (Lemma 14.2.3). -/
theorem m_nonneg : 0 ≤ m θ := by
  unfold m
  have := h.Φ_pos
  have := two_add_cos_pos θ
  have := h.sin_pos
  have : 0 ≤ -3 * cos θ := by linarith [h.cos_nonpos]
  positivity

/-- The phase `ν (t - γ / 2)` lies in `[-X, X]` for `t ∈ [0, γ]`. -/
theorem phase_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π - θ) :
    -X θ ≤ ν θ * (t - (π - θ) / 2) ∧ ν θ * (t - (π - θ) / 2) ≤ X θ := by
  rw [← h.ν_mul_half_gamma]
  have := h.ν_pos
  constructor <;> nlinarith

/-- `ρA(0) = r₀ + m Φ₋`. -/
theorem ρA_zero_eq : ρA θ 0 = 1 / (2 + cos θ) + m θ * (cos (X θ) - χ θ * sin (X θ)) := by
  rw [ρA, show ν θ * (0 - (π - θ) / 2) = -X θ by rw [← h.ν_mul_half_gamma]; ring, cos_neg,
    sin_neg]
  ring

/-- **The minimum radius is positive** (Lemma 14.2.3): `ρA(0) > 0`. -/
theorem ρA_zero_pos : 0 < ρA θ 0 := by
  rw [h.ρA_zero_eq, m]
  have hΦ := h.Φ_pos
  have h2 := two_add_cos_pos θ
  have hs := h.sin_pos
  have hσ := h.sigmaHat_pos
  have hχ := sigmaHat_mul_χ θ
  have hX := h.sigmaHat_cos_X_ge
  have hsX := h.sin_X_pos
  have hcX := h.cos_X_nonneg
  have hc := h.cos_nonpos
  have hc1 := h.neg_one_lt_cos
  have hsc := sin_sq_add_cos_sq θ
  -- Clear denominators: the claim is `(2 s² + 3a) cos X + χ (2 s² - 3a) sin X > 0`.
  have key : 0 < (2 * sin θ ^ 2 - 3 * cos θ) * cos (X θ) +
      χ θ * (2 * sin θ ^ 2 + 3 * cos θ) * sin (X θ) := by
    have e : sigmaHat θ * ((2 * sin θ ^ 2 - 3 * cos θ) * cos (X θ) +
        χ θ * (2 * sin θ ^ 2 + 3 * cos θ) * sin (X θ)) =
        (2 * sin θ ^ 2 - 3 * cos θ) * (sigmaHat θ * cos (X θ)) +
        (2 + cos θ) * (2 * sin θ ^ 2 + 3 * cos θ) * sin (X θ) := by
      rw [← hχ]; ring
    have h3 : 0 ≤ 2 * sin θ ^ 2 - 3 * cos θ := by nlinarith
    have h4 : (2 * sin θ ^ 2 - 3 * cos θ) * (-cos θ * sin (X θ)) ≤
        (2 * sin θ ^ 2 - 3 * cos θ) * (sigmaHat θ * cos (X θ)) :=
      mul_le_mul_of_nonneg_left hX h3
    have h5 : 0 < sigmaHat θ * ((2 * sin θ ^ 2 - 3 * cos θ) * cos (X θ) +
        χ θ * (2 * sin θ ^ 2 + 3 * cos θ) * sin (X θ)) := by
      rw [e]
      have : (2 * sin θ ^ 2 - 3 * cos θ) * (-cos θ * sin (X θ)) +
          (2 + cos θ) * (2 * sin θ ^ 2 + 3 * cos θ) * sin (X θ) =
          2 * (1 + cos θ) * (2 + cos θ) * sin (X θ) := by
        have : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith
        rw [this]; ring
      have : 0 < 2 * (1 + cos θ) * (2 + cos θ) * sin (X θ) := by
        have : 0 < 1 + cos θ := by linarith
        positivity
      linarith
    exact pos_of_mul_pos_right h5 hσ.le
  have hden : 0 < 2 * (2 + cos θ) * sin θ ^ 2 * (cos (X θ) + χ θ * sin (X θ)) := by positivity
  have e : 1 / (2 + cos θ) + -3 * cos θ / (2 * (2 + cos θ) * sin θ ^ 2 *
      (cos (X θ) + χ θ * sin (X θ))) * (cos (X θ) - χ θ * sin (X θ)) =
      ((2 * sin θ ^ 2 - 3 * cos θ) * cos (X θ) +
        χ θ * (2 * sin θ ^ 2 + 3 * cos θ) * sin (X θ)) /
      (2 * (2 + cos θ) * sin θ ^ 2 * (cos (X θ) + χ θ * sin (X θ))) := by
    field_simp
    ring
  rw [e]
  exact div_pos key hden

/-- `ρA(t) ≥ ρA(0)` on `[0, γ]`: the oscillating part `cos y + χ sin y` is smallest at
`y = -X` on `[-X, X]` (proof of Lemma 14.2.3). -/
theorem ρA_ge_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π - θ) : ρA θ 0 ≤ ρA θ t := by
  rw [h.ρA_zero_eq, ρA]
  obtain ⟨hy0, hy1⟩ := h.phase_mem ht0 ht1
  set y := ν θ * (t - (π - θ) / 2)
  have hX := h.X_le_pi_div_two
  have hc : cos (X θ) ≤ cos y := by
    rw [← cos_abs y]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [pi_pos])
      (abs_le.2 ⟨hy0, hy1⟩)
  have hs : sin (-X θ) ≤ sin y :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hy0
  rw [sin_neg] at hs
  have hm := h.m_nonneg
  have : 0 ≤ m θ * ((cos y - cos (X θ)) + χ θ * (sin y + sin (X θ))) := by
    apply mul_nonneg hm
    have : 0 ≤ χ θ * (sin y + sin (X θ)) := mul_nonneg h.χ_pos.le (by linarith)
    linarith
  nlinarith

theorem ρA_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π - θ) : 0 < ρA θ t :=
  h.ρA_zero_pos.trans_le (h.ρA_ge_zero ht0 ht1)

theorem ρC_ge_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π - θ) : ρA θ 0 ≤ ρC θ t :=
  h.ρA_ge_zero (by linarith) (by linarith)

theorem ρC_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π - θ) : 0 < ρC θ t :=
  h.ρA_zero_pos.trans_le (h.ρC_ge_zero ht0 ht1)

/-- `ρA + ρC ≥ 2 / (2 + c)` on `[0, γ]` (proof of Lemma 14.2.5). -/
theorem ρA_add_ρC_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π - θ) :
    2 / (2 + cos θ) ≤ ρA θ t + ρC θ t := by
  obtain ⟨hy0, hy1⟩ := h.phase_mem ht0 ht1
  have hX := h.X_le_pi_div_two
  have e : ν θ * (π - θ - t - (π - θ) / 2) = -(ν θ * (t - (π - θ) / 2)) := by ring
  rw [ρC, ρA, ρA, e, cos_neg, sin_neg]
  set y := ν θ * (t - (π - θ) / 2)
  have hcy : 0 ≤ cos y := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have := mul_nonneg h.m_nonneg hcy
  have e2 : 2 / (2 + cos θ) = 1 / (2 + cos θ) + 1 / (2 + cos θ) := by ring
  nlinarith

/-- `ρA(γ) = ρC(0) = (1 - 2c) / (2 s²)` (Lemma 14.1.6). -/
theorem ρA_end : ρA θ (π - θ) = (1 - 2 * cos θ) / (2 * sin θ ^ 2) :=
  Teardrop.ρA_end h.sin_ne h.Φ_pos.ne'

theorem ρC_zero : ρC θ 0 = (1 - 2 * cos θ) / (2 * sin θ ^ 2) := by
  rw [ρC, sub_zero, h.ρA_end]

end Angle

theorem ρC_end (θ : ℝ) : ρC θ (π - θ) = ρA θ 0 := by
  rw [ρC, sub_self]

theorem continuous_ρA (θ : ℝ) : Continuous (ρA θ) := by
  unfold ρA; fun_prop

theorem continuous_ρC (θ : ℝ) : Continuous (ρC θ) := by
  unfold ρC; exact (continuous_ρA θ).comp (by fun_prop)

end AngledSofa.Teardrop
