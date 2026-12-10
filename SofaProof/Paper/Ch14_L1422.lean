import SofaProof.Paper.Ch14_L1421
import SofaProof.Teardrop.Basic

/-!
# Lemma 14.2.2 (Phase comparison)

Let `π/2 < θ < π`, `γ = π - θ`, `s = sin θ`, `a = |c| = -cos θ`, and `0 < κ ≤ γ`.  With the
teardrop constants `σ̂ = √(4 - c²)`, `ν = σ̂/s`, `χ` of Definition 14.1.2 (`Teardrop.sigmaHat`,
`Teardrop.ν`, `Teardrop.χ`) write `X_κ = ν κ/2`, `Q_κ = σ̂ cot X_κ`,
`Φ₊(κ) = cos X_κ + χ sin X_κ`.  Then `Φ₊(κ) ≥ 1` and `0 < 2 s cot κ - Q_κ ≤ 2a - Q_γ < a`.
For `p = γ/s` and `D = 2a - Q_γ`, `3a²(p - a)/(4s²) ≤ D ≤ 3a² p/(4 + a)` (14.5).  Moreover
`X_κ ≤ X_γ < π/2`, `(1 + a) p ≤ 2` and `D ≤ a(1 + 2a)/(3 + 2a)`.

We also record the Wronskian identity (14.6) of the proof,
`2 s cot κ - Q_κ = (3a²κ/(2s)) ∫_0^1 f_κ f_{X_κ}`, with the normalized sines of Lemma 14.2.1.
-/

noncomputable section

namespace AngledSofa

namespace Ch14

open Real Set MeasureTheory Teardrop

/-- The phase `X_κ = ν κ / 2`. -/
def phaseX (θ κ : ℝ) : ℝ := ν θ * κ / 2

/-- `Q_κ = σ̂ cot X_κ`. -/
def phaseQ (θ κ : ℝ) : ℝ := sigmaHat θ * cot (phaseX θ κ)

/-- `Φ₊(κ) = cos X_κ + χ sin X_κ`. -/
def phiPlus (θ κ : ℝ) : ℝ := cos (phaseX θ κ) + χ θ * sin (phaseX θ κ)

/-- The mixed integral `∫_0^1 f_κ f_{X_κ}`. -/
def mixedInt (θ κ : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, normSine κ t * normSine (phaseX θ κ) t

theorem normSine_nonneg {y t : ℝ} (hy0 : 0 < y) (hy1 : y ≤ π / 2) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ normSine y t := ht.1.trans (normSine_ge hy0 hy1 ht)

/-- `f_y(t)` is monotone in `y ∈ (0, π/2]` for every `t ∈ [0, 1]`. -/
theorem normSine_mono {r y t : ℝ} (hr0 : 0 < r) (hry : r ≤ y) (hy1 : y ≤ π / 2)
    (ht : t ∈ Icc (0 : ℝ) 1) : normSine r t ≤ normSine y t := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0; simp [normSine]
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst h1
    have hr : sin r ≠ 0 := (sin_pos_of_pos_of_lt_pi hr0 (by linarith [pi_pos])).ne'
    have hy : sin y ≠ 0 := (sin_pos_of_pos_of_lt_pi (hr0.trans_le hry) (by linarith [pi_pos])).ne'
    simp [normSine, hr, hy]
  exact (normSine_strictMonoOn ⟨h0, h1⟩).monotoneOn ⟨hr0, hry.trans hy1⟩
    ⟨hr0.trans_le hry, hy1⟩ hry

section

variable {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π)
include h0 h1

theorem angle : Angle θ := ⟨h0.le, h1⟩

theorem a_pos : 0 < -cos θ := by
  have := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [pi_pos]); linarith

theorem gamma_lt_alpha : π - θ < Angle.α θ := by
  have hA := angle h0 h1
  have ha := a_pos h0 h1
  have hγ : arccos (cos (π - θ)) = π - θ :=
    arccos_cos hA.gamma_pos.le (by linarith [pi_pos])
  rw [← hγ, hA.cos_gamma]
  unfold Angle.α
  have hc1 := neg_one_le_cos θ
  exact arccos_lt_arccos (by linarith) (by linarith) (by linarith)

theorem X_lt_alpha : X θ < Angle.α θ := by
  have hA := angle h0 h1
  have hα := hA.α_pos
  have hγα := gamma_lt_alpha h0 h1
  have hγ := hA.gamma_pos
  have hconc := strictConcaveOn_sin_Icc.2
    (⟨hα.le, by linarith [hA.α_le, pi_pos]⟩ : Angle.α θ ∈ Set.Icc 0 π)
    (⟨le_rfl, pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 π) hα.ne' (div_pos hγ hα)
    (by rw [sub_pos, div_lt_one hα]; exact hγα : (0 : ℝ) < 1 - (π - θ) / Angle.α θ)
    (by ring : (π - θ) / Angle.α θ + (1 - (π - θ) / Angle.α θ) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero] at hconc
  rw [div_mul_cancel₀ _ hα.ne', sin_pi_sub, hA.sin_α] at hconc
  have hs := hA.sin_pos
  unfold X
  rw [div_lt_iff₀ (by linarith)]
  have : (π - θ) * (sigmaHat θ / 2) < Angle.α θ * sin θ := by
    have := mul_lt_mul_of_pos_left hconc hα
    rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hα.ne'] at this
    linarith
  linarith

theorem X_lt_pi_div_two : X θ < π / 2 :=
  (X_lt_alpha h0 h1).trans_le (angle h0 h1).α_le

theorem phaseX_gamma : phaseX θ (π - θ) = X θ := by
  rw [phaseX, ← (angle h0 h1).ν_mul_half_gamma]; ring

theorem phaseX_le {κ : ℝ} (hκ : κ ≤ π - θ) : phaseX θ κ ≤ X θ := by
  rw [← phaseX_gamma h0 h1, phaseX, phaseX]
  have := (angle h0 h1).ν_pos
  nlinarith

theorem phaseX_pos {κ : ℝ} (hκ : 0 < κ) : 0 < phaseX θ κ := by
  have := (angle h0 h1).ν_pos
  unfold phaseX; positivity

/-- `κ < X_κ`, since `ν/2 > 1`. -/
theorem lt_phaseX {κ : ℝ} (hκ : 0 < κ) : κ < phaseX θ κ := by
  have hA := angle h0 h1
  have ha := a_pos h0 h1
  have hs := hA.sin_pos
  have hσ := hA.sigmaHat_pos
  have hsq := hA.sigmaHat_sq
  have hsc := sin_sq_add_cos_sq θ
  have : 2 * sin θ < sigmaHat θ := by nlinarith
  unfold phaseX ν
  rw [div_mul_eq_mul_div, div_div, lt_div_iff₀ (by positivity)]
  nlinarith

/-- `y² - r² = 3a²κ²/(4s²)` for `r = κ`, `y = X_κ`. -/
theorem phaseX_sq_sub {κ : ℝ} :
    phaseX θ κ ^ 2 - κ ^ 2 = 3 * cos θ ^ 2 * κ ^ 2 / (4 * sin θ ^ 2) := by
  have hA := angle h0 h1
  have hs := hA.sin_pos
  have hsq := hA.sigmaHat_sq
  unfold phaseX ν
  field_simp
  rw [hsq]
  nlinarith [sin_sq_add_cos_sq θ]

/-- **The Wronskian identity (14.6)**: `2 s cot κ - Q_κ = (3a²κ/(2s)) ∫_0^1 f_κ f_{X_κ}`. -/
theorem wronskian_phase {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ π - θ) :
    2 * sin θ * cot κ - phaseQ θ κ = 3 * cos θ ^ 2 * κ / (2 * sin θ) * mixedInt θ κ := by
  have hA := angle h0 h1
  have hs := hA.sin_pos
  have hy0 := phaseX_pos h0 h1 hκ0
  have hy1 := (phaseX_le h0 h1 hκ).trans (X_lt_pi_div_two h0 h1).le
  set y := phaseX θ κ with hy
  have hsr : 0 < sin κ := sin_pos_of_pos_of_lt_pi hκ0 (by linarith [pi_pos])
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  have hw := Obtuse.LossRescale.wronskian κ y
  have hd := phaseX_sq_sub h0 h1 (κ := κ)
  rw [← hy] at hd
  rw [hd] at hw
  have hM : mixedInt θ κ = (∫ t in (0 : ℝ)..1, sin (κ * t) * sin (y * t)) / (sin κ * sin y) := by
    rw [mixedInt, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [normSine, ← hy]
    field_simp
  have hyv : y * (2 * sin θ) = sigmaHat θ * κ := by
    rw [hy, phaseX, ν]; field_simp
  rw [hM, phaseQ, ← hy, cot_eq_cos_div_sin, cot_eq_cos_div_sin]
  set J := ∫ t in (0 : ℝ)..1, sin (κ * t) * sin (y * t)
  have ha := a_pos h0 h1
  have hc0 : cos θ ≠ 0 := by linarith
  have hJ : J = (κ * cos κ * sin y - y * sin κ * cos y) * (4 * sin θ ^ 2) /
      (3 * cos θ ^ 2 * κ ^ 2) := by
    rw [eq_div_iff (by positivity), ← hw]
    field_simp
  have hσv : sigmaHat θ = y * (2 * sin θ) / κ := by rw [hyv]; field_simp
  rw [hJ, hσv]
  field_simp
  ring

theorem mixedInt_pos {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ π - θ) : 0 < mixedInt θ κ := by
  have hy0 := phaseX_pos h0 h1 hκ0
  have hy1 := (phaseX_le h0 h1 hκ).trans (X_lt_pi_div_two h0 h1).le
  have hκ1 : κ ≤ π / 2 := hκ.trans (angle h0 h1).gamma_le
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by unfold normSine; fun_prop) _ _) (fun t ht => ?_) zero_lt_one
  exact mul_pos (ht.1.trans_le (normSine_ge hκ0 hκ1 ⟨ht.1.le, ht.2.le⟩))
    (ht.1.trans_le (normSine_ge hy0 hy1 ⟨ht.1.le, ht.2.le⟩))

/-- The mixed integral increases with `κ` (Lemma 14.2.1). -/
theorem mixedInt_mono {κ κ' : ℝ} (hκ0 : 0 < κ) (hκκ' : κ ≤ κ') (hκ' : κ' ≤ π - θ) :
    mixedInt θ κ ≤ mixedInt θ κ' := by
  have hγ := (angle h0 h1).gamma_le
  have hX := X_lt_pi_div_two h0 h1
  have hy0 := phaseX_pos h0 h1 hκ0
  have hy1 := (phaseX_le h0 h1 (hκκ'.trans hκ')).trans hX.le
  have hy1' := (phaseX_le h0 h1 hκ').trans hX.le
  have hyy : phaseX θ κ ≤ phaseX θ κ' := by
    have := (angle h0 h1).ν_pos
    unfold phaseX; nlinarith
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by unfold normSine; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold normSine; fun_prop) _ _) fun t ht => ?_
  exact mul_le_mul (normSine_mono hκ0 hκκ' (hκ'.trans hγ) ht)
    (normSine_mono hy0 hyy hy1' ht) (normSine_nonneg hy0 hy1 ht)
    (normSine_nonneg (hκ0.trans_le hκκ') (hκ'.trans hγ) ht)

/-- **Lemma 14.2.2 (Phase comparison)**.  Here `a = |c| = -cos θ`, `γ = π - θ`,
`p = γ/s` and `D = 2a - Q_γ`. -/
theorem lemma_14_2_2 {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ π - θ) :
    1 ≤ phiPlus θ κ ∧
    0 < 2 * sin θ * cot κ - phaseQ θ κ ∧
    2 * sin θ * cot κ - phaseQ θ κ ≤ 2 * -cos θ - phaseQ θ (π - θ) ∧
    2 * -cos θ - phaseQ θ (π - θ) < -cos θ ∧
    3 * (-cos θ) ^ 2 * ((π - θ) / sin θ - -cos θ) / (4 * sin θ ^ 2) ≤
      2 * -cos θ - phaseQ θ (π - θ) ∧
    2 * -cos θ - phaseQ θ (π - θ) ≤ 3 * (-cos θ) ^ 2 * ((π - θ) / sin θ) / (4 + -cos θ) ∧
    phaseX θ κ ≤ phaseX θ (π - θ) ∧ phaseX θ (π - θ) < π / 2 ∧
    (1 + -cos θ) * ((π - θ) / sin θ) ≤ 2 ∧
    2 * -cos θ - phaseQ θ (π - θ) ≤ -cos θ * (1 + 2 * -cos θ) / (3 + 2 * -cos θ) := by
  have hA := angle h0 h1
  have hs := hA.sin_pos
  have ha := a_pos h0 h1
  have hc1 := hA.neg_one_lt_cos
  have hσ := hA.sigmaHat_pos
  have hsq := hA.sigmaHat_sq
  have hsc := sin_sq_add_cos_sq θ
  have hγ0 := hA.gamma_pos
  have hγ1 := hA.gamma_le
  have hXα := X_lt_alpha h0 h1
  have hXπ := X_lt_pi_div_two h0 h1
  have hXγ := phaseX_gamma h0 h1
  have hX0 := hA.X_pos
  have hsX := hA.sin_X_pos
  -- `2 s cot γ = 2a`
  have hcotγ : 2 * sin θ * cot (π - θ) = 2 * -cos θ := by
    rw [cot_eq_cos_div_sin, hA.sin_gamma, hA.cos_gamma]; field_simp
  have hW := wronskian_phase h0 h1 hκ0 hκ
  have hWγ := wronskian_phase h0 h1 hγ0 le_rfl
  rw [hcotγ] at hWγ
  have hMpos := mixedInt_pos h0 h1 hκ0 hκ
  have hMmono := mixedInt_mono h0 h1 hκ0 hκ le_rfl
  have hc2 : 0 < cos θ ^ 2 := by nlinarith
  -- `D = 2a - Q_γ = (3a²γ/(2s)) I(γ)`
  set D := 2 * -cos θ - phaseQ θ (π - θ) with hD
  -- `Q_γ > a`
  have hQγ : -cos θ < phaseQ θ (π - θ) := by
    rw [phaseQ, hXγ, cot_eq_cos_div_sin, mul_div_assoc', lt_div_iff₀ hsX]
    have h1' : 0 < sin (Angle.α θ - X θ) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hA.α_le, pi_pos])
    rw [sin_sub, hA.sin_α, hA.cos_α] at h1'
    linarith
  -- bounds on `I(γ)`
  have hγX : π - θ ≤ X θ := by rw [← hXγ]; exact (lt_phaseX h0 h1 hγ0).le
  have hIlow : (π - θ - sin θ * -cos θ) / (2 * (π - θ) * sin θ ^ 2) ≤ mixedInt θ (π - θ) := by
    have e := integral_normSine_sq hγ0 hγ1
    rw [hA.sin_gamma, hA.cos_gamma] at e
    rw [← e, mixedInt, hXγ]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by unfold normSine; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold normSine; fun_prop) _ _) fun t ht => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (normSine_mono hγ0 hγX hXπ.le ht)
      (normSine_nonneg hγ0 hγ1 ht)
  have hIup : mixedInt θ (π - θ) ≤ 2 / (4 + -cos θ) := by
    have hb := (lemma_14_2_1 hX0 hXπ.le).2.2.2.2.2.2
    have hcX : -cos θ / 2 ≤ cos (X θ) := by
      have := cos_le_cos_of_nonneg_of_le_pi hX0.le (by linarith [hA.α_le, pi_pos]) hXα.le
      rwa [hA.cos_α] at this
    have h2 : 1 / (2 + cos (X θ)) ≤ 2 / (4 + -cos θ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    refine le_trans ?_ (hb.trans h2)
    rw [mixedInt, hXγ]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by unfold normSine; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold normSine; fun_prop) _ _) fun t ht => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (normSine_mono hγ0 hγX hXπ.le ht)
      (normSine_nonneg hX0 hXπ.le ht)
  have hP : (1 + -cos θ) * (π - θ) ≤ 2 * sin θ := by
    have k := Obtuse.mul_cos_le_sin (x := (π - θ) / 2) (by linarith) (by linarith [pi_pos])
    have e1 : 1 + -cos θ = 2 * cos ((π - θ) / 2) ^ 2 := by
      rw [← hA.cos_gamma, show π - θ = 2 * ((π - θ) / 2) by ring, cos_two_mul]; ring_nf
    have e2 : sin θ = 2 * sin ((π - θ) / 2) * cos ((π - θ) / 2) := by
      rw [← hA.sin_gamma, show π - θ = 2 * ((π - θ) / 2) by ring, sin_two_mul]; ring_nf
    have hc2' : 0 ≤ cos ((π - θ) / 2) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left k hc2']
  have hDup : D ≤ 3 * (-cos θ) ^ 2 * ((π - θ) / sin θ) / (4 + -cos θ) := by
    rw [hWγ]
    calc 3 * cos θ ^ 2 * (π - θ) / (2 * sin θ) * mixedInt θ (π - θ)
        ≤ 3 * cos θ ^ 2 * (π - θ) / (2 * sin θ) * (2 / (4 + -cos θ)) :=
          mul_le_mul_of_nonneg_left hIup (by positivity)
      _ = _ := by field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, hDup, ?_, by rw [hXγ]; exact hXπ, ?_, ?_⟩
  · -- `Φ₊ ≥ 1` by concavity of `cos + χ sin` on `[0, π/2]`
    have hconc : ConcaveOn ℝ (Icc 0 (π / 2)) (fun x => cos x + χ θ * sin x) := by
      have hc := strictConcaveOn_cos_Icc.concaveOn.subset
        (Icc_subset_Icc (by linarith [pi_pos]) le_rfl) (convex_Icc 0 (π / 2))
      have hsn := (strictConcaveOn_sin_Icc.concaveOn.subset
        (Icc_subset_Icc le_rfl (by linarith [pi_pos])) (convex_Icc 0 (π / 2))).smul
        hA.χ_pos.le
      exact hc.add hsn
    have hα := hA.α_le
    have hmem : phaseX θ κ ∈ segment ℝ 0 (Angle.α θ) := by
      rw [segment_eq_Icc hA.α_pos.le]
      exact ⟨(phaseX_pos h0 h1 hκ0).le, (phaseX_le h0 h1 hκ).trans hXα.le⟩
    have := hconc.ge_on_segment ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hA.α_pos.le, hα⟩ hmem
    have hend : cos (Angle.α θ) + χ θ * sin (Angle.α θ) = 1 := by
      rw [hA.cos_α, hA.sin_α]
      have := sigmaHat_mul_χ θ
      linarith
    simp only [cos_zero, sin_zero, mul_zero, add_zero, hend, min_self] at this
    exact this
  · rw [hW]; positivity
  · rw [hW, hWγ]
    have : 3 * cos θ ^ 2 * κ / (2 * sin θ) ≤ 3 * cos θ ^ 2 * (π - θ) / (2 * sin θ) := by
      gcongr
    exact mul_le_mul this hMmono hMpos.le (by positivity)
  · linarith
  · rw [hWγ]
    calc 3 * (-cos θ) ^ 2 * ((π - θ) / sin θ - -cos θ) / (4 * sin θ ^ 2)
        = 3 * cos θ ^ 2 * (π - θ) / (2 * sin θ) *
            ((π - θ - sin θ * -cos θ) / (2 * (π - θ) * sin θ ^ 2)) := by
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hIlow (by positivity)
  · exact phaseX_le h0 h1 hκ |>.trans_eq (phaseX_gamma h0 h1).symm
  · rw [mul_div_assoc', div_le_iff₀ hs]; linarith
  · have hp : (π - θ) / sin θ ≤ 2 / (1 + -cos θ) := by
      rw [div_le_div_iff₀ hs (by linarith)]; linarith
    have hpoly : 0 ≤ (1 - -cos θ) * (4 - -cos θ - 2 * (-cos θ) ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    refine hDup.trans ?_
    have h6 : 3 * (-cos θ) ^ 2 * ((π - θ) / sin θ) / (4 + -cos θ) ≤
        3 * (-cos θ) ^ 2 * (2 / (1 + -cos θ)) / (4 + -cos θ) := by
      gcongr
    refine h6.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    field_simp
    nlinarith [mul_nonneg ha.le hpoly]

end

end Ch14

end AngledSofa
