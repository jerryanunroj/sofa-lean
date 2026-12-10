import SofaProof.Paper.Ch13_L1332
import SofaProof.FivePhase.Reduce
import SofaProof.ObtuseFive.Reduce
import SofaProof.FiveSofa.OInstance

/-!
# Lemma 13.5.2: five-phase data are balanced

Definition 13.5.1 (five-phase datum). Let `λ ∈ ℝ`, `0 < φ < ψ < θ - φ`, `L = θ - ψ - φ > 0`,
with `f_I = fI θ λ`, `g_I = gI θ λ` (phase I), `f_II = fMid θ φ λ` and `g_II = gII θ φ λ`
(phase II, here written in absolute time: the paper's `f_II(x)`, `g_II(x)` are
`fMid θ φ λ (φ + x)`, `gII θ φ λ (φ + x)`).

* Gerver type (`ψ ≤ θ/2`): `f = f_I` on `[0, φ]`, `f_II` on `[φ, θ - ψ]`, `g_II(θ - t)` on
  `[θ - ψ, θ - φ]`, `g_I(θ - t)` on `[θ - φ, θ]` (`gerverArmO`), with the junction
  (J_G) `g_II(ψ - φ) = f_2`, i.e. `gII θ φ λ ψ = fMid θ φ λ (θ - ψ)`.
* Obtuse type (`ψ ≥ θ/2`): the specification's `obtuseTypeArm`, with the junction (J_O)
  (`ObtuseFive.junctionO`).

In both types the matching equations are
`(R) ∫_φ^{θ-ψ} (G - 1) cos (t - φ) dt = s F(φ)` and `(I) ∫_φ^{θ-ψ} (G - 1) sin (t - φ) dt = 0`.

**Lemma 13.5.2.** If the junction equation and (R, I) hold, then `(f; φ, ψ)` is a balanced
datum. Moreover `s F' = c F + 1` on `[φ, θ - ψ)` and `s F' = (1 + G)/2 + c F` on
`[θ - ψ, θ - φ]`.

The balanced datum is `Ch13.BalancedDatum θ f f' φ ψ (breaks θ φ ψ)`, where `f'` is the arm
equation's right-hand side `(g + c f)/s - ρ_α` with the density table `FiveSofa.rhoT`; the
derivative identities (13.16) are stated off the three breaks, where the paper reads them
one-sidedly. The obtuse type is taken for `π/2 < θ < π` (the setting of Section 13.5), the Gerver
type for `0 < θ < π`. The matching equations also give `E_B(θ - ψ) = q(φ)`, which is part of the
conclusion.
-/

noncomputable section

namespace AngledSofa

namespace Ch13

open Real Set MeasureTheory FiveSofa ObtuseMono Filter Topology FivePhase ObtuseFive

/-! ### The matching equations give the geometric matching -/

/-- The displacement calculation of Proposition 10.2.4 (13.5.2, "Matching") for any continuous
arm with `ρ_α = G` on `(φ, θ - ψ)`: (R) and (I) give `q(φ) = E_B(θ - ψ)`. -/
theorem matching_of_moments {θ φ ψ : ℝ} (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f)
    (hφψ : φ ≤ θ - ψ)
    (hd : ∀ t ∈ Ioo φ (θ - ψ), HasDerivAt f (cos θ / sin θ * f t + tan (θ / 2) / sin θ) t)
    (hR : ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * cos (t - φ) = sin θ * Fa θ f φ)
    (hI : ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * sin (t - φ) = 0) :
    innerCorner θ f φ = tailB θ f (θ - ψ) := by
  have hG : Continuous (Ga θ f) := continuous_Ga hf
  have hc0 : Continuous fun t => tailB θ f t 0 := by
    have : Continuous fun t => outerCorner θ f t 0 :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_outerCorner_fst θ hf t).continuousAt
    simp only [tailB_fst]; fun_prop
  have hc1 : Continuous fun t => tailB θ f t 1 := by
    have : Continuous fun t => outerCorner θ f t 1 :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_outerCorner_snd θ hf t).continuousAt
    simp only [tailB_snd]; fun_prop
  have h0 : ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * -cos (θ - t) =
      tailB θ f (θ - ψ) 0 - tailB θ f φ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hφψ hc0.continuousOn
      (fun t ht => hasDerivAt_tailB_fst hs hf (hd t ht) rfl)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h1 : ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * sin (θ - t) =
      tailB θ f (θ - ψ) 1 - tailB θ f φ 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hφψ hc1.continuousOn
      (fun t ht => hasDerivAt_tailB_snd hs hf (hd t ht) rfl)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  set M1 := ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * -cos (θ - t)
  set M2 := ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * sin (θ - t)
  have hIe : ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * sin (t - φ) =
      -sin (θ - φ) * M1 - cos (θ - φ) * M2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e : sin (t - φ) = sin (θ - φ) * cos (θ - t) - cos (θ - φ) * sin (θ - t) := by
      rw [← sin_sub]; ring_nf
    simp only [e]
    ring
  have hRe : ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * cos (t - φ) =
      -cos (θ - φ) * M1 + sin (θ - φ) * M2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e : cos (t - φ) = cos (θ - φ) * cos (θ - t) + sin (θ - φ) * sin (θ - t) := by
      rw [← cos_sub]; ring_nf
    simp only [e]
    ring
  rw [hIe] at hI
  rw [hRe] at hR
  have q0 := innerCorner_sub_tailB_fst hs f φ
  have q1 := innerCorner_sub_tailB_snd hs f φ
  have hF : sin θ * Fa θ f φ = f φ - tan (θ / 2) := by unfold Fa; field_simp
  rw [hF] at hR
  have hsc := sin_sq_add_cos_sq (θ - φ)
  ext i
  fin_cases i
  · change innerCorner θ f φ 0 = tailB θ f (θ - ψ) 0
    linear_combination q0 + h0 + sin (θ - φ) * hI + cos (θ - φ) * hR + M1 * hsc
  · change innerCorner θ f φ 1 = tailB θ f (θ - ψ) 1
    linear_combination q1 + h1 + cos (θ - φ) * hI - sin (θ - φ) * hR + M2 * hsc

/-! ### The density table -/

/-- The arm equation's right-hand side `(g + c f)/s - ρ_α`, with the table `rhoT`. -/
def armRHS (θ φ ψ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f (θ - t) + cos θ * f t) / sin θ - rhoT θ φ ψ f t

theorem intervalIntegrable_rhoT' {θ φ ψ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (rhoT θ φ ψ f) volume a b := by
  have hG := continuous_Ga (θ := θ) hf
  have hm : Measurable (rhoT θ φ ψ f) := by
    unfold rhoT
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Iic hG.measurable ?_
    exact Measurable.ite measurableSet_Iic ((hG.measurable.const_add 1).div_const 2)
      measurable_const
  refine IntervalIntegrable.mono_fun (f := fun t => |Ga θ f t| + 1)
    (Continuous.intervalIntegrable (by fun_prop) a b) hm.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |Ga θ f t| + 1)]
  unfold rhoT
  have h0 := abs_nonneg (Ga θ f t)
  split_ifs
  · simp only [abs_zero]; positivity
  · linarith
  · rw [abs_div, abs_two]
    have := abs_add_le 1 (Ga θ f t)
    rw [abs_one] at this
    linarith
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith

/-- An arm satisfying the arm equation off the breaks, with `f(0) = 1/s`, the cuts in order,
and the junction `E_D(ψ) = q(θ - φ)`, is a balanced datum. -/
theorem balancedDatum_of_ode {θ φ ψ : ℝ} {f : ℝ → ℝ} (hθ : 0 < θ) (hθπ : θ < π)
    (hf : Continuous f) (hf0 : f 0 = 1 / sin θ) (hφ : 0 < φ) (hφθ : φ < θ / 2) (hφψ : φ < ψ)
    (hψ : ψ ≤ θ - φ)
    (hd : ∀ t, t ∉ breaks θ φ ψ → HasDerivAt f (armRHS θ φ ψ f t) t)
    (hJ : innerCorner θ f φ = tailB θ f (θ - ψ)) :
    BalancedDatum θ f (armRHS θ φ ψ f) φ ψ (breaks θ φ ψ) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ hθπ).ne'
  obtain ⟨j1, j2⟩ := junction_of_matching hs hf hJ
  refine ⟨hθ, hθπ, hf, breaks_countable θ φ ψ, fun r hr => hd r hr.2, ?_, hf0, hφ, hφθ, hφψ, hψ,
    ?_, j1, j2⟩
  · have hc : Continuous fun t => (f (θ - t) + cos θ * f t) / sin θ := by fun_prop
    exact (hc.intervalIntegrable 0 θ).sub (intervalIntegrable_rhoT' hf 0 θ)
  · rintro r ⟨hr, hB⟩
    have hB' : θ - r ∉ breaks θ φ ψ := fun h => hB (Or.inr ⟨θ - r, h, by ring⟩)
    simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or] at hB'
    obtain ⟨b1, b2, b3⟩ := hB'
    have e : rhoBeta θ f (armRHS θ φ ψ f) r = rhoT θ φ ψ f (θ - r) := by
      simp only [rhoBeta, armRHS, sub_sub_cancel]; ring
    rw [e]
    have hGF : Ga θ f (θ - r) = Fa θ f r := by rw [Ga_eq, sub_sub_cancel]
    unfold rhoT rhoB
    rw [hGF]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 <;>
      first
        | rfl
        | (exfalso; first
            | exact b1 (le_antisymm (by assumption) (by linarith))
            | exact b2 (le_antisymm (by assumption) (by linarith))
            | exact b3 (le_antisymm (by assumption) (by linarith))
            | linarith)

/-- `s F' = c F + 1` in phase II and `s F' = (1 + G)/2 + c F` in phase IV, from the arm
equation. -/
theorem Fprime_of_ode {θ φ ψ : ℝ} {f : ℝ → ℝ} (hθ : 0 < θ) (hθπ : θ < π) (hφψ : φ < θ - ψ)
    (hψ : θ - ψ < θ - φ)
    (hd : ∀ t, t ∉ breaks θ φ ψ → HasDerivAt f (armRHS θ φ ψ f t) t) :
    (∀ t ∈ Ioo φ (θ - ψ), HasDerivAt (Fa θ f) ((cos θ * Fa θ f t + 1) / sin θ) t) ∧
      ∀ t ∈ Ioo (θ - ψ) (θ - φ),
        HasDerivAt (Fa θ f) (((1 + Ga θ f t) / 2 + cos θ * Fa θ f t) / sin θ) t := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ hθπ).ne'
  have hτ := tau_one_add hs
  have hF : ∀ t, t ∉ breaks θ φ ψ →
      HasDerivAt (Fa θ f) (armRHS θ φ ψ f t / sin θ) t := fun t ht => by
    have := ((hd t ht).sub_const (tan (θ / 2))).div_const (sin θ)
    exact this
  have nb : ∀ t, φ < t → t ≠ θ - ψ → t < θ - φ → t ∉ breaks θ φ ψ := fun t h1 h2 h3 h => by
    simp only [breaks, mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h | h
    · linarith
    · exact h2 h
    · linarith
  constructor
  · intro t ht
    refine (hF t (nb t ht.1 ht.2.ne (by linarith [ht.2]))).congr_deriv ?_
    simp only [armRHS, rhoT, if_neg (not_le.2 ht.1), if_pos ht.2.le, Ga, Fa]
    field_simp
    linear_combination hτ
  · intro t ht
    refine (hF t (nb t (by linarith [ht.1]) ht.1.ne' ht.2)).congr_deriv ?_
    simp only [armRHS, rhoT, if_neg (not_le.2 (show φ < t by linarith [ht.1])),
      if_neg (not_le.2 ht.1), if_pos ht.2.le, Ga, Fa]
    field_simp
    linear_combination 2 * hτ


/-- `ρ_α = G` in phase II: the arm equation reads `f' = k f + τ/s` there. -/
theorem armRHS_mid {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (f : ℝ → ℝ) {t : ℝ} (h1 : φ < t)
    (h2 : t ≤ θ - ψ) :
    armRHS θ φ ψ f t = cos θ / sin θ * f t + tan (θ / 2) / sin θ := by
  simp only [armRHS, rhoT, if_neg (not_le.2 h1), if_pos h2, Ga]
  field_simp
  ring

theorem fI_zero (θ lam : ℝ) : fI θ lam 0 = 1 / sin θ := by
  simp only [fI, cos_zero, sin_zero, mul_zero, add_zero]
  ring

/-! ### The obtuse type -/

/-- **Lemma 13.5.2, obtuse type.** For `π/2 < θ < π`, `0 < φ`, `θ/2 ≤ ψ`, `L = θ - ψ - φ > 0`,
the junction (J_O) and the matching equations (R, I), the obtuse-type five-phase arm is a
balanced datum, `E_B(θ - ψ) = q(φ)`, and (13.16) holds. -/
theorem lemma_13_5_2_obtuse {θ φ ψ lam : ℝ} (hθ₀ : π / 2 < θ) (hθ₁ : θ < π) (hφ : 0 < φ)
    (h1 : θ / 2 ≤ ψ) (h2 : φ < θ - ψ) (hJ : junctionO θ φ ψ lam)
    (hR : ∫ t in φ..(θ - ψ), (Ga θ (obtuseTypeArm θ φ ψ lam) t - 1) * cos (t - φ) =
      sin θ * Fa θ (obtuseTypeArm θ φ ψ lam) φ)
    (hI : ∫ t in φ..(θ - ψ), (Ga θ (obtuseTypeArm θ φ ψ lam) t - 1) * sin (t - φ) = 0) :
    BalancedDatum θ (obtuseTypeArm θ φ ψ lam) (armRHS θ φ ψ (obtuseTypeArm θ φ ψ lam)) φ ψ
        (breaks θ φ ψ) ∧
      innerCorner θ (obtuseTypeArm θ φ ψ lam) φ =
        tailB θ (obtuseTypeArm θ φ ψ lam) (θ - ψ) ∧
      (∀ t ∈ Ioo φ (θ - ψ), HasDerivAt (Fa θ (obtuseTypeArm θ φ ψ lam))
        ((cos θ * Fa θ (obtuseTypeArm θ φ ψ lam) t + 1) / sin θ) t) ∧
      ∀ t ∈ Ioo (θ - ψ) (θ - φ), HasDerivAt (Fa θ (obtuseTypeArm θ φ ψ lam))
        (((1 + Ga θ (obtuseTypeArm θ φ ψ lam) t) / 2 +
          cos θ * Fa θ (obtuseTypeArm θ φ ψ lam) t) / sin θ) t := by
  have hθ : 0 < θ := by linarith [pi_pos]
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ hθ₁).ne'
  have hf := continuous_obtuseTypeArm hθ₀.le hθ₁ hφ.le h1 h2.le hJ
  have hd : ∀ t, t ∉ breaks θ φ ψ →
      HasDerivAt (obtuseTypeArm θ φ ψ lam) (armRHS θ φ ψ (obtuseTypeArm θ φ ψ lam) t) t :=
    fun t ht => hasDerivAt_obtuseTypeArm_ode hθ₀.le hθ₁ hφ h1 h2 hJ ht
  have hmatch : innerCorner θ (obtuseTypeArm θ φ ψ lam) φ =
      tailB θ (obtuseTypeArm θ φ ψ lam) (θ - ψ) := by
    refine matching_of_moments hs hf h2.le (fun t ht => ?_) hR hI
    have hnb : t ∉ breaks θ φ ψ := by
      simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨ht.1.ne', ht.2.ne, by linarith [ht.2]⟩
    rw [← armRHS_mid hs _ ht.1 ht.2.le]
    exact hd t hnb
  have hf0 : obtuseTypeArm θ φ ψ lam 0 = 1 / sin θ := by
    rw [obtuseTypeArm_I hφ.le, fI_zero]
  refine ⟨balancedDatum_of_ode hθ hθ₁ hf hf0 hφ (by linarith) (by linarith) (by linarith) hd
    hmatch, hmatch, Fprime_of_ode hθ hθ₁ h2 (by linarith) hd⟩

/-! ### The Gerver type -/

/-- The five-phase arm of Gerver type (Definition 13.5.1): `f_I`, `f_II`, `g_II(θ - t)`,
`g_I(θ - t)` on `[0, φ]`, `[φ, θ - ψ]`, `[θ - ψ, θ - φ]`, `[θ - φ, θ]`. -/
def gerverArmO (θ φ ψ lam t : ℝ) : ℝ :=
  if t ≤ φ then fI θ lam t
  else if t ≤ θ - ψ then fMid θ φ lam t
  else if t ≤ θ - φ then gII θ φ lam (θ - t)
  else gI θ lam (θ - t)

section Gerver

variable {θ φ ψ lam : ℝ}

theorem gerverArmO_I {t : ℝ} (h : t ≤ φ) : gerverArmO θ φ ψ lam t = fI θ lam t := by
  rw [gerverArmO, if_pos h]

theorem gerverArmO_II {t : ℝ} (h₁ : φ < t) (h₂ : t ≤ θ - ψ) :
    gerverArmO θ φ ψ lam t = fMid θ φ lam t := by
  rw [gerverArmO, if_neg (not_le.2 h₁), if_pos h₂]

theorem gerverArmO_IV {t : ℝ} (h₀ : φ ≤ θ - ψ) (h₁ : θ - ψ < t) (h₂ : t ≤ θ - φ) :
    gerverArmO θ φ ψ lam t = gII θ φ lam (θ - t) := by
  rw [gerverArmO, if_neg (by linarith), if_neg (not_le.2 h₁), if_pos h₂]

theorem gerverArmO_V {t : ℝ} (h₀ : φ ≤ θ - ψ) (h₀' : θ - ψ ≤ θ - φ) (h₁ : θ - φ < t) :
    gerverArmO θ φ ψ lam t = gI θ lam (θ - t) := by
  rw [gerverArmO, if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 h₁)]

/-- The Gerver-type arm is continuous under the junction (J_G). -/
theorem continuous_gerverArmO (h₀ : φ ≤ θ - ψ) (h₁ : θ - ψ ≤ θ - φ)
    (hJ : gII θ φ lam ψ = fMid θ φ lam (θ - ψ)) : Continuous (gerverArmO θ φ ψ lam) := by
  have hfI : Continuous (fI θ lam) := by unfold fI; fun_prop
  have hgI : Continuous fun t => gI θ lam (θ - t) := by unfold gI; fun_prop
  have hgII : Continuous fun t => gII θ φ lam (θ - t) :=
    (continuous_gII θ φ lam).comp (continuous_const.sub continuous_id)
  unfold gerverArmO
  refine Continuous.if_le hfI ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (continuous_fMid θ φ lam) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le hgII hgI continuous_id continuous_const ?_
      intro t ht
      have ht' : t = θ - φ := ht
      rw [ht', show θ - (θ - φ) = φ by ring, gII_self]
    · intro t ht
      have ht' : t = θ - ψ := ht
      rw [ht', if_pos h₁, sub_sub_cancel, hJ]
  · intro t ht
    have ht' : t = φ := ht
    rw [ht', if_pos h₀, fMid_self]

/-- The arm equation of the Gerver-type arm off the breaks. -/
theorem hasDerivAt_gerverArmO (hs : sin θ ≠ 0) (hφψ : φ < ψ) (hψ : ψ ≤ θ / 2) {t : ℝ}
    (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (gerverArmO θ φ ψ lam) (armRHS θ φ ψ (gerverArmO θ φ ψ lam) t) t := by
  have h₀ : φ < θ - ψ := by linarith
  have h₁ : θ - ψ < θ - φ := by linarith
  simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or] at ht
  obtain ⟨ht1, ht2, ht3⟩ := ht
  rcases lt_or_gt_of_ne ht1 with hA | hA
  · -- phase I
    have hev : fI θ lam =ᶠ[𝓝 t] gerverArmO θ φ ψ lam :=
      eventuallyEq_of_mem (Iio_mem_nhds hA) fun x hx => (gerverArmO_I (le_of_lt hx)).symm
    have h := (hasDerivAt_fI_ode hs lam t).congr_of_eventuallyEq hev.symm
    refine h.congr_deriv ?_
    rw [armRHS, rhoT, if_pos hA.le, gerverArmO_I hA.le,
      gerverArmO_V h₀.le h₁.le (by linarith), sub_sub_cancel]
  rcases lt_or_gt_of_ne ht2 with hB | hB
  · -- phase II
    have hev : fMid θ φ lam =ᶠ[𝓝 t] gerverArmO θ φ ψ lam :=
      eventuallyEq_of_mem (Ioo_mem_nhds hA hB) fun x hx => (gerverArmO_II hx.1 hx.2.le).symm
    have h := (hasDerivAt_fMid θ φ lam t).congr_of_eventuallyEq hev.symm
    refine h.congr_deriv ?_
    rw [armRHS_mid hs _ hA hB.le, gerverArmO_II hA hB.le]
  rcases lt_or_gt_of_ne ht3 with hC | hC
  · -- phase IV: `f = g_II(θ - t)` and `g = f_II(θ - t)`
    have hev : (fun x => gII θ φ lam (θ - x)) =ᶠ[𝓝 t] gerverArmO θ φ ψ lam :=
      eventuallyEq_of_mem (Ioo_mem_nhds hB hC) fun x hx =>
        (gerverArmO_IV h₀.le hx.1 hx.2.le).symm
    have h := ((hasDerivAt_gII θ φ lam (θ - t)).comp_const_sub θ t).congr_of_eventuallyEq
      hev.symm
    refine h.congr_deriv ?_
    have hm : gerverArmO θ φ ψ lam (θ - t) = fMid θ φ lam (θ - t) :=
      gerverArmO_II (by linarith) (by linarith)
    simp only [armRHS, rhoT, if_neg (not_le.2 hA), if_neg (not_le.2 hB), if_pos hC.le, Ga, hm,
      gerverArmO_IV h₀.le hB hC.le]
    field_simp
    ring
  · -- phase V
    have hev : (fun x => gI θ lam (θ - x)) =ᶠ[𝓝 t] gerverArmO θ φ ψ lam :=
      eventuallyEq_of_mem (Ioi_mem_nhds hC) fun x hx => (gerverArmO_V h₀.le h₁.le hx).symm
    have h := ((hasDerivAt_gI_ode hs lam (θ - t)).comp_const_sub θ t).congr_of_eventuallyEq
      hev.symm
    refine h.congr_deriv ?_
    rw [armRHS, rhoT, if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 hC),
      gerverArmO_V h₀.le h₁.le hC, gerverArmO_I (by linarith)]
    ring

/-- **Lemma 13.5.2, Gerver type.** For `0 < θ < π`, `0 < φ < ψ ≤ θ/2`, the junction (J_G)
`g_II(ψ - φ) = f_2` and the matching equations (R, I), the Gerver-type five-phase arm is a
balanced datum, `E_B(θ - ψ) = q(φ)`, and (13.16) holds. -/
theorem lemma_13_5_2_gerver (hθ : 0 < θ) (hθ₁ : θ < π) (hφ : 0 < φ) (hφψ : φ < ψ)
    (hψ : ψ ≤ θ / 2) (hJ : gII θ φ lam ψ = fMid θ φ lam (θ - ψ))
    (hR : ∫ t in φ..(θ - ψ), (Ga θ (gerverArmO θ φ ψ lam) t - 1) * cos (t - φ) =
      sin θ * Fa θ (gerverArmO θ φ ψ lam) φ)
    (hI : ∫ t in φ..(θ - ψ), (Ga θ (gerverArmO θ φ ψ lam) t - 1) * sin (t - φ) = 0) :
    BalancedDatum θ (gerverArmO θ φ ψ lam) (armRHS θ φ ψ (gerverArmO θ φ ψ lam)) φ ψ
        (breaks θ φ ψ) ∧
      innerCorner θ (gerverArmO θ φ ψ lam) φ = tailB θ (gerverArmO θ φ ψ lam) (θ - ψ) ∧
      (∀ t ∈ Ioo φ (θ - ψ), HasDerivAt (Fa θ (gerverArmO θ φ ψ lam))
        ((cos θ * Fa θ (gerverArmO θ φ ψ lam) t + 1) / sin θ) t) ∧
      ∀ t ∈ Ioo (θ - ψ) (θ - φ), HasDerivAt (Fa θ (gerverArmO θ φ ψ lam))
        (((1 + Ga θ (gerverArmO θ φ ψ lam) t) / 2 +
          cos θ * Fa θ (gerverArmO θ φ ψ lam) t) / sin θ) t := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ hθ₁).ne'
  have h2 : φ < θ - ψ := by linarith
  have hf := continuous_gerverArmO (θ := θ) (lam := lam) h2.le (by linarith) hJ
  have hd : ∀ t, t ∉ breaks θ φ ψ →
      HasDerivAt (gerverArmO θ φ ψ lam) (armRHS θ φ ψ (gerverArmO θ φ ψ lam) t) t :=
    fun t ht => hasDerivAt_gerverArmO hs hφψ hψ ht
  have hmatch : innerCorner θ (gerverArmO θ φ ψ lam) φ =
      tailB θ (gerverArmO θ φ ψ lam) (θ - ψ) := by
    refine matching_of_moments hs hf h2.le (fun t ht => ?_) hR hI
    have hnb : t ∉ breaks θ φ ψ := by
      simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨ht.1.ne', ht.2.ne, by linarith [ht.2]⟩
    rw [← armRHS_mid hs _ ht.1 ht.2.le]
    exact hd t hnb
  have hf0 : gerverArmO θ φ ψ lam 0 = 1 / sin θ := by
    rw [gerverArmO_I hφ.le, fI_zero]
  exact ⟨balancedDatum_of_ode hθ hθ₁ hf hf0 hφ (by linarith) hφψ (by linarith) hd hmatch,
    hmatch, Fprime_of_ode hθ hθ₁ h2 (by linarith) hd⟩

end Gerver

end Ch13

end AngledSofa
