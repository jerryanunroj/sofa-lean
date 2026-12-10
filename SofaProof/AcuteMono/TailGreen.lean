import SofaProof.AcuteMono.PieceFive

/-!
# Green's formula for the cap term and the `B`-tail term (`CapGreen`, `BGreen`)

The cap term `∫_φ^θ ρ_α sin (θ - t) c_{α,1} dt` is split at the breakpoints `θ - ψ` and `θ - φ`
of Theorem 10.4.1. `capPiece` gives the variation of each piece. Inner end terms cancel, and the
outer ones vanish because `c_{α,2}(θ, φ) = 0` and `c_{α,2}(θ, θ) = 1` for all `θ`. The `B`-tail term
`∫_{θ-ψ}^θ (1 - ρ_α) cos (θ - t) E_{B,2} dt` is split at `θ - φ`, and `bPiece` applies. The upper
end term vanishes because `E_{B,2}(θ, θ) = 0`.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa
open scoped NNReal Interval

section

variable (pa : AcuteParameters)
include pa

theorem hasDerivAt_phaseConsts {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) :
    HasDerivAt (fun θ => (fivePhaseConstants θ).1)
      (deriv (fun θ => (fivePhaseConstants θ).1) θ₀) θ₀ ∧
    HasDerivAt (fun θ => θ - (fivePhaseConstants θ).1)
      (1 - deriv (fun θ => (fivePhaseConstants θ).1) θ₀) θ₀ ∧
    HasDerivAt (fun θ => θ - (fivePhaseConstants θ).2.1)
      (1 - deriv (fun θ => (fivePhaseConstants θ).2.1) θ₀) θ₀ := by
  have hcd := differentiableAt_fivePhaseConstants pa h₀ h₁
  have h1 : HasDerivAt (fun θ => (fivePhaseConstants θ).1)
      (deriv (fun θ => (fivePhaseConstants θ).1) θ₀) θ₀ :=
    (differentiableAt_fst.comp θ₀ hcd).hasDerivAt
  have h2 : HasDerivAt (fun θ => (fivePhaseConstants θ).2.1)
      (deriv (fun θ => (fivePhaseConstants θ).2.1) θ₀) θ₀ :=
    (differentiableAt_fst.comp θ₀ (differentiableAt_snd.comp θ₀ hcd)).hasDerivAt
  exact ⟨h1, (hasDerivAt_id θ₀).sub h1, (hasDerivAt_id θ₀).sub h2⟩

/-- **Green's formula for the cap term.** -/
theorem capGreen : CapGreen := by
  intro θ₀ h₀ h₁ Y₁ Y₂ hY
  have S := setup_of pa h₀ h₁
  obtain ⟨hφ, hφ', hψ'⟩ := hasDerivAt_phaseConsts pa h₀ h₁
  have hIoo := Ioo_mem_nhds h₀ h₁
  -- the density on the three pieces
  have hρ1 : ∀ᶠ θ in 𝓝 θ₀, ∀ t ∈ Ioc (fivePhaseConstants θ).1 (θ - (fivePhaseConstants θ).2.1),
      rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 (fivePhaseConstants θ).2.2 t =
        0 + 1 * Ga θ (arm5 θ) t := by
    filter_upwards [hIoo] with θ hθ t ht
    rw [(setup_of pa hθ.1 hθ.2).rhoA_of_mid ht.1 ht.2]
    simp only [arm5]
    ring
  have hρ2 : ∀ᶠ θ in 𝓝 θ₀,
      ∀ t ∈ Ioc (θ - (fivePhaseConstants θ).2.1) (θ - (fivePhaseConstants θ).1),
      rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 (fivePhaseConstants θ).2.2 t =
        1 / 2 + 1 / 2 * Ga θ (arm5 θ) t := by
    filter_upwards [hIoo] with θ hθ t ht
    rw [(setup_of pa hθ.1 hθ.2).rhoA_of_IV ht.1 ht.2]
    simp only [arm5]
    ring
  have hρ3 : ∀ᶠ θ in 𝓝 θ₀, ∀ t ∈ Ioc (θ - (fivePhaseConstants θ).1) θ,
      rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 (fivePhaseConstants θ).2.2 t =
        1 / 2 + 0 * Ga θ (arm5 θ) t := by
    filter_upwards [hIoo] with θ hθ t ht
    rw [(setup_of pa hθ.1 hθ.2).rhoA_of_V ht.1]
    simp only [arm5]
    ring
  have P1 := capPiece pa h₀ h₁ hY hφ hψ' S.φ_lt_θψ S.φpos.le (by linarith [S.φpos, S.φψ, S.ψθ, S.h0])
    (hρ1.mono fun θ h t ht => h t (Ioo_subset_Ioc_self ht))
  have P2 := capPiece pa h₀ h₁ hY hψ' hφ' S.θψ_lt_θφ (by linarith [S.φψ, S.ψθ, S.h0, S.φpos])
    (by linarith [S.φpos]) (hρ2.mono fun θ h t ht => h t (Ioo_subset_Ioc_self ht))
  have P3 := capPiece pa h₀ h₁ hY hφ' (hasDerivAt_id' θ₀) (by linarith [S.φpos] : _ < θ₀)
    (by linarith [S.φψ, S.ψθ, S.h0, S.φpos]) le_rfl (hρ3.mono fun θ h t ht => h t (Ioo_subset_Ioc_self ht))
  -- the outer end terms vanish
  have hD1 : deriv (fun θ => Ca2 θ (arm5 θ) (fivePhaseConstants θ).1) θ₀ = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
    filter_upwards [hIoo] with θ hθ
    exact (setup_of pa hθ.1 hθ.2).Ca2_phi
  have hD3 : deriv (fun θ => Ca2 θ (arm5 θ) θ) θ₀ = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
    filter_upwards [hIoo] with θ hθ
    exact (setup_of pa hθ.1 hθ.2).Ca2_self
  refine (((P1.add P2).add P3).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hρ1, hρ2, hρ3, hIoo] with θ e1 e2 e3 hθ
    have S' := setup_of pa hθ.1 hθ.2
    have hfθ : Continuous (arm5 θ) := S'.continuous_arm
    have hgi : ∀ u v, IntervalIntegrable (fun t =>
        rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 (fivePhaseConstants θ).2.2 t *
          sin (θ - t) * Ca1 θ (arm5 θ) t) volume u v := fun u v => by
      have hc := continuous_Ca1 (θ := θ) hfθ
      simpa only [mul_assoc] using
        S'.intervalIntegrable_rhoA_mul (k := fun t => sin (θ - t) * Ca1 θ (arm5 θ) t)
          (by fun_prop) u v
    have l1 : (fivePhaseConstants θ).1 ≤ θ - (fivePhaseConstants θ).2.1 := S'.φ_lt_θψ.le
    have l2 : θ - (fivePhaseConstants θ).2.1 ≤ θ - (fivePhaseConstants θ).1 := S'.θψ_lt_θφ.le
    have l3 : θ - (fivePhaseConstants θ).1 ≤ θ := by linarith [S'.φpos]
    simp only [Pi.add_apply]
    unfold capTerm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgi _ (θ - (fivePhaseConstants θ).2.1))
      (hgi _ θ), ← intervalIntegral.integral_add_adjacent_intervals
      (hgi _ (θ - (fivePhaseConstants θ).1)) (hgi _ θ), add_assoc]
    congr 1
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le l1] at ht
      rw [e1 t ht]; ring
    congr 1
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le l2] at ht
      rw [e2 t ht]; ring
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le l3] at ht
      rw [e3 t ht]; ring
  · have hf0 : Continuous (arm5 θ₀) := S.continuous_arm
    have hki : ∀ u v, IntervalIntegrable (fun t =>
        rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1 (fivePhaseConstants θ₀).2.2 t *
          (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t)) volume u v := fun u v => by
      have h1 := hY.1
      have h2 := hY.2.1
      exact S.intervalIntegrable_rhoA_mul (k := fun t => dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t)
        (by unfold dotA; fun_prop) u v
    have l1 : (fivePhaseConstants θ₀).1 ≤ θ₀ - (fivePhaseConstants θ₀).2.1 := S.φ_lt_θψ.le
    have l2 : θ₀ - (fivePhaseConstants θ₀).2.1 ≤ θ₀ - (fivePhaseConstants θ₀).1 := S.θψ_lt_θφ.le
    have l3 : θ₀ - (fivePhaseConstants θ₀).1 ≤ θ₀ := by linarith [S.φpos]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hki _ (θ₀ - (fivePhaseConstants θ₀).2.1))
      (hki _ θ₀), ← intervalIntegral.integral_add_adjacent_intervals
      (hki _ (θ₀ - (fivePhaseConstants θ₀).1)) (hki _ θ₀)]
    have c1 := hρ1.self_of_nhds
    have c2 := hρ2.self_of_nhds
    have c3 := hρ3.self_of_nhds
    have q1 : ∫ t in (fivePhaseConstants θ₀).1..θ₀ - (fivePhaseConstants θ₀).2.1,
        rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1 (fivePhaseConstants θ₀).2.2 t *
          (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) = ∫ t in (fivePhaseConstants θ₀).1..θ₀ -
          (fivePhaseConstants θ₀).2.1, (0 + 1 * Ga θ₀ (arm5 θ₀) t) *
          (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le l1] at ht
      rw [c1 t ht]
    have q2 : ∫ t in θ₀ - (fivePhaseConstants θ₀).2.1..θ₀ - (fivePhaseConstants θ₀).1,
        rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1 (fivePhaseConstants θ₀).2.2 t *
          (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) = ∫ t in θ₀ - (fivePhaseConstants θ₀).2.1..θ₀ -
          (fivePhaseConstants θ₀).1, (1 / 2 + 1 / 2 * Ga θ₀ (arm5 θ₀) t) *
          (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le l2] at ht
      rw [c2 t ht]
    have q3 : ∫ t in θ₀ - (fivePhaseConstants θ₀).1..θ₀,
        rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1 (fivePhaseConstants θ₀).2.2 t *
          (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) = ∫ t in θ₀ - (fivePhaseConstants θ₀).1..θ₀,
          (1 / 2 + 0 * Ga θ₀ (arm5 θ₀) t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le l3] at ht
      rw [c3 t ht]
    rw [q1, q2, q3, hD1, hD3]
    ring

/-- **Green's formula for the `B`-tail term.** -/
theorem bGreen : BGreen := by
  intro θ₀ h₀ h₁ Y₁ Y₂ hY
  have S := setup_of pa h₀ h₁
  obtain ⟨-, hφ', hψ'⟩ := hasDerivAt_phaseConsts pa h₀ h₁
  have hIoo := Ioo_mem_nhds h₀ h₁
  have hρ1 : ∀ᶠ θ in 𝓝 θ₀,
      ∀ t ∈ Ioc (θ - (fivePhaseConstants θ).2.1) (θ - (fivePhaseConstants θ).1),
      1 - rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
        (fivePhaseConstants θ).2.2 t = 1 / 2 + -1 / 2 * Ga θ (arm5 θ) t := by
    filter_upwards [hIoo] with θ hθ t ht
    rw [(setup_of pa hθ.1 hθ.2).rhoA_of_IV ht.1 ht.2]
    simp only [arm5]
    ring
  have hρ2 : ∀ᶠ θ in 𝓝 θ₀, ∀ t ∈ Ioc (θ - (fivePhaseConstants θ).1) θ,
      1 - rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
        (fivePhaseConstants θ).2.2 t = 1 / 2 + 0 * Ga θ (arm5 θ) t := by
    filter_upwards [hIoo] with θ hθ t ht
    rw [(setup_of pa hθ.1 hθ.2).rhoA_of_V ht.1]
    ring
  have P1 := bPiece pa h₀ h₁ hY hψ' hφ' S.θψ_lt_θφ (by linarith [S.φψ, S.ψθ, S.h0, S.φpos])
    (by linarith [S.φpos]) (hρ1.mono fun θ h t ht => h t (Ioo_subset_Ioc_self ht))
  have P2 := bPiece pa h₀ h₁ hY hφ' (hasDerivAt_id' θ₀) (by linarith [S.φpos] : _ < θ₀)
    (by linarith [S.φψ, S.ψθ, S.h0, S.φpos]) le_rfl (hρ2.mono fun θ h t ht => h t (Ioo_subset_Ioc_self ht))
  refine ((P1.add P2).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hρ1, hρ2, hIoo] with θ e1 e2 hθ
    have S' := setup_of pa hθ.1 hθ.2
    have hfθ : Continuous (arm5 θ) := S'.continuous_arm
    have hgi : ∀ u v, IntervalIntegrable (fun t =>
        (1 - rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
          (fivePhaseConstants θ).2.2 t) * cos (θ - t) * EB2 θ (arm5 θ) t) volume u v :=
      fun u v => by
      have hc := continuous_EB2 (θ := θ) hfθ
      simpa only [mul_assoc] using
        S'.intervalIntegrable_one_sub_rhoA_mul (k := fun t => cos (θ - t) * EB2 θ (arm5 θ) t)
          (by fun_prop) u v
    have l1 : θ - (fivePhaseConstants θ).2.1 ≤ θ - (fivePhaseConstants θ).1 := S'.θψ_lt_θφ.le
    have l2 : θ - (fivePhaseConstants θ).1 ≤ θ := by linarith [S'.φpos]
    simp only [Pi.add_apply]
    unfold BTerm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgi _ (θ - (fivePhaseConstants θ).1))
      (hgi _ θ)]
    congr 1
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le l1] at ht
      rw [e1 t ht]; ring
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le l2] at ht
      rw [e2 t ht]; ring
  · have hki : ∀ u v, IntervalIntegrable (fun t =>
        (1 - rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1
          (fivePhaseConstants θ₀).2.2 t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t)) volume u v :=
      fun u v => by
      have hf0 : Continuous (arm5 θ₀) := S.continuous_arm
      have h1 := hY.1
      have h2 := hY.2.1
      exact S.intervalIntegrable_one_sub_rhoA_mul (k := fun t => dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t)
        (by unfold dotA; fun_prop) u v
    have l1 : θ₀ - (fivePhaseConstants θ₀).2.1 ≤ θ₀ - (fivePhaseConstants θ₀).1 := S.θψ_lt_θφ.le
    have l2 : θ₀ - (fivePhaseConstants θ₀).1 ≤ θ₀ := by linarith [S.φpos]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hki _ (θ₀ - (fivePhaseConstants θ₀).1)) (hki _ θ₀)]
    have c1 := hρ1.self_of_nhds
    have c2 := hρ2.self_of_nhds
    have q1 : ∫ t in θ₀ - (fivePhaseConstants θ₀).2.1..θ₀ - (fivePhaseConstants θ₀).1,
        (1 - rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1
          (fivePhaseConstants θ₀).2.2 t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) =
        ∫ t in θ₀ - (fivePhaseConstants θ₀).2.1..θ₀ - (fivePhaseConstants θ₀).1,
          (1 / 2 + -1 / 2 * Ga θ₀ (arm5 θ₀) t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le l1] at ht
      rw [c1 t ht]
    have q2 : ∫ t in θ₀ - (fivePhaseConstants θ₀).1..θ₀,
        (1 - rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1
          (fivePhaseConstants θ₀).2.2 t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) =
        ∫ t in θ₀ - (fivePhaseConstants θ₀).1..θ₀,
          (1 / 2 + 0 * Ga θ₀ (arm5 θ₀) t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le l2] at ht
      rw [c2 t ht]
    have hE0 : EB2 θ₀ (arm5 θ₀) θ₀ = 0 := S.EB2_self
    rw [q1, q2, hE0]
    ring

/-- **The Green form of the area variation** (`FiveGreenArea`), unconditionally. -/
theorem fiveGreenArea : FiveGreenArea :=
  fiveGreenArea_of_pieces pa (capGreen pa) (bGreen pa) (coreGreen pa)

end

end AngledSofa.AcuteMono
