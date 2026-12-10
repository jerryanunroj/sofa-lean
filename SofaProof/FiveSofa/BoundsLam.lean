import SofaProof.FiveSofa.OValidity

/-!
# The lower bound `λ ≥ 2` of Lemma 16.1.2

From the phase-I formulas for `u = F(φ)` and `v = G(φ)` one gets the identity (16.1.5)
("five-phase speed"),
`λ² = (1 + v)² + 𝖺/(1 - 𝖺) + (1 - 2𝖺v) u + u²`, with `𝖺 = -cos θ`.
With `v > 1` (Lemma 16.1.1, here `OSetup.one_lt_Ga_phi`), `0 < u < 1/6`, `v < 5/3` and
`𝖺 < 7/20`, this gives `λ > 2`.  So the field `FiveBounds.lam_ge` follows from the other fields.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set FivePhase ObtuseFive

/-- **The identity (16.1.5)** in elementary form: `S = sin θ`, `C = cos θ`, `P = sin φ`,
`Q = cos φ`. -/
theorem lam_sq_identity {S C P Q L u v : ℝ} (hS : S ≠ 0) (hC : 1 + C ≠ 0)
    (hθ : S ^ 2 + C ^ 2 = 1) (hφ : P ^ 2 + Q ^ 2 = 1)
    (hu : u = ((1 + Q) / (2 * S) + L * P - S / (1 + C)) / S)
    (hv : v = (-P / 2 - C * (1 + Q) / (2 * S) + L * (S * Q - C * P) - S / (1 + C)) / S) :
    L ^ 2 = (1 + v) ^ 2 - C / (1 + C) + (1 + 2 * C * v) * u + u ^ 2 := by
  have key : L ^ 2 - ((1 + v) ^ 2 - C / (1 + C) + (1 + 2 * C * v) * u + u ^ 2) =
      ((1 + C) ^ 2 * (4 * C ^ 2 * L ^ 2 * P ^ 2 + 4 * C ^ 2 * L ^ 2 * Q ^ 2 - 4 * C ^ 2 * L ^ 2 -
        4 * L ^ 2 * P ^ 2 - 4 * L ^ 2 * Q ^ 2 * S ^ 2 - 4 * L ^ 2 * Q ^ 2 + 4 * L ^ 2 * S ^ 2 +
        4 * L ^ 2 + 4 * L * P * Q * S + 4 * L * P * S - P ^ 2 + 2 * Q + 2) * (S ^ 2 + C ^ 2 - 1) +
      (-(C - 1) * (C + 1) ^ 3 * (4 * C ^ 2 * L ^ 2 - 4 * L ^ 2 - 1)) * (P ^ 2 + Q ^ 2 - 1)) /
        (4 * S ^ 4 * (C + 1) ^ 2) := by
    subst hu hv
    have hC' : C + 1 ≠ 0 := by rwa [add_comm]
    field_simp
    ring
  rw [show S ^ 2 + C ^ 2 - 1 = 0 by linarith, show P ^ 2 + Q ^ 2 - 1 = 0 by linarith] at key
  simp only [mul_zero, add_zero, zero_div] at key
  linarith

/-- The numerical step: (16.1.5) with `v > 1` gives `λ ≥ 2`. -/
theorem lam_ge_numeric {a u v L : ℝ} (ha0 : 0 < a) (ha : a < 7 / 20) (hu0 : 0 < u)
    (hu : u < 1 / 6) (hv1 : 1 < v) (hv : v < 5 / 3) (hL : 0 < L)
    (hid : L ^ 2 = (1 + v) ^ 2 + a / (1 - a) + (1 - 2 * a * v) * u + u ^ 2) : 2 ≤ L := by
  have h1 : a ≤ a / (1 - a) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have h2 : (10 / 3) * a * u ≤ (10 / 18) * a := by nlinarith
  have h3 : 2 * a * v * u ≤ (10 / 3) * a * u := by
    have := mul_pos ha0 hu0
    nlinarith
  have h4 : 4 < (1 + v) ^ 2 := by nlinarith
  have h5 : 4 < L ^ 2 := by
    rw [hid]
    nlinarith [sq_nonneg u]
  nlinarith

/-- **Lemma 16.1.2 without the lower bound on `λ`**: the fields of `FiveBounds` other than
`lam_ge`.  The lower bound is needed only at the right angle (`lam_ge_right`); elsewhere it
follows (`lam_ge_of_core`). -/
structure FiveBoundsCore (θ φ ψ lam : ℝ) : Prop where
  u_lt : Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ < 1 / 6
  v_lt : Ga θ (obtuseFivePhaseArm θ φ ψ lam) φ < 5 / 3
  V_gt : 2 / 3 < Fa θ (obtuseFivePhaseArm θ φ ψ lam) ψ
  lam_lt : lam < 11 / 4
  Y_anti : StrictAntiOn (Ga θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - ψ))
  L_le : ψ < θ / 2 → θ - ψ - φ ≤ θ₂ / 2
  middle : θ / 2 ≤ ψ → StrictMonoOn (Fa θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc (θ - ψ) ψ)
  lam_ge_right : θ = π / 2 → 2 ≤ lam

/-- `FiveBoundsCore` at every root on `[π/2, θ₂)`. -/
def FiveBoundsCoreAll : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c, obtuseTriple θ c → FiveBoundsCore θ c.1 c.2.1 c.2.2

section Lam

variable {θ φ ψ lam : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
  (hB : FiveBoundsCore θ φ ψ lam)
include hθ hc hB

/-- **`λ ≥ 2`** (Lemma 16.1.2) from the other bounds, by the identity (16.1.5) and `v > 1`. -/
theorem lam_ge_of_core : 2 ≤ lam := by
  set f := obtuseFivePhaseArm θ φ ψ lam with hf
  have h0 := hθ.1
  have hθ₁ : θ < 2 * π / 3 := lt_two_pi_div_three hθ
  have hθ₂' := θ₂_lt_two_pi_div_three
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hcos : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have ha : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ h0.le hθ.2.le
  have hsc := sin_sq_add_cos_sq θ
  obtain ⟨hφ0, hφψ, hψθ, hφm⟩ : 0 < φ ∧ φ < ψ ∧ ψ < θ - φ ∧ φ < θ / 2 := by
    rcases hc with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
    · exact ⟨h1, h2, by linarith, by linarith⟩
    · simp only at h1 h2 h3
      exact ⟨h1, by linarith, h3, by linarith⟩
  -- (P1) and (P0), as in `fiveConditions_of_bounds`
  have hX := Fa_strictMonoOn_II h0 hπ hc (by
    have : 2 < -1 / cos θ := by
      rw [lt_div_iff_of_neg hcos]; linarith
    linarith [hB.u_lt])
  have hY : StrictMonoOn (Fa θ f) (Icc ψ (θ - φ)) := fun x hx y hy hxy => by
    have := hB.Y_anti ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith : θ - y < θ - x)
    simpa only [Ga_eq, sub_sub_cancel] using this
  have P1 : StrictMonoOn (Fa θ f) (Icc φ (θ - φ)) := by
    rcases lt_or_ge ψ (θ / 2) with hψ | hψ
    · exact StrictMonoOn.Icc_glue (hX.mono (Icc_subset_Icc le_rfl (by linarith))) hY hφψ.le
        hψθ.le
    · exact StrictMonoOn.Icc_glue (StrictMonoOn.Icc_glue hX (hB.middle hψ) (by linarith)
        (by linarith)) hY (by linarith) hψθ.le
  have P0 : φ + 2 * (θ - ψ - φ) ≤ π := by
    rcases lt_or_ge ψ (θ / 2) with hψ | hψ
    · have := hB.L_le hψ
      nlinarith [pi_pos]
    · linarith
  have S := oSetup_of_root hθ hc P0 P1
  have hv1 : 1 < Ga θ f φ := S.one_lt_Ga_phi
  -- `u > 0`
  have hfφ : f φ = fI θ lam φ := (phaseI_of_root hc).1 φ ⟨hφ0.le, le_rfl⟩
  have hgφ : f (θ - φ) = gI θ lam φ := (phaseI_of_root hc).2 φ ⟨hφ0.le, le_rfl⟩
  have hu0 : 0 < Fa θ f φ := by
    rw [Fa, hfφ]
    have : tan (θ / 2) < fI θ lam φ := by
      rcases hc with hG' | hO
      · exact (gerver_signs h0.le hθ₁ hG').1
      · exact (obtuse_signs_bounds h0.le hθ₁ hO).1
    exact div_pos (by linarith) hs
  -- the identity (16.1.5)
  have hτ : tan (θ / 2) = sin θ / (1 + cos θ) := by
    rw [tan_half_eq hs.ne', div_eq_div_iff hs.ne' (by linarith)]
    nlinarith
  have hid := lam_sq_identity (S := sin θ) (C := cos θ) (P := sin φ) (Q := cos φ) (L := lam)
    (u := Fa θ f φ) (v := Ga θ f φ) hs.ne' (by linarith) hsc (sin_sq_add_cos_sq φ)
    (by rw [Fa, hfφ, fI, hτ]) (by rw [Ga, hgφ, gI, hτ, sin_sub])
  -- `λ > 0`
  have hlam0 : 0 < lam := by
    have hτ' : tan (θ / 2) * sin θ = 1 - cos θ := tau_eq hs.ne'
    have hlamsin : sin θ * lam * sin φ =
        sin θ ^ 2 * Fa θ f φ + (1 - cos φ) / 2 - cos θ := by
      rw [Fa, hfφ, fI]
      field_simp
      linear_combination 2 * hτ'
    have hsp : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
    have : 0 < sin θ * lam * sin φ := by
      rw [hlamsin]
      have := mul_pos (pow_pos hs 2) hu0
      linarith [cos_le_one φ]
    by_contra hn
    push Not at hn
    have : sin θ * lam * sin φ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.le hn) hsp.le
    linarith
  -- `λ² > 4`
  have hid' : lam ^ 2 = (1 + Ga θ f φ) ^ 2 + -cos θ / (1 - -cos θ) +
      (1 - 2 * -cos θ * Ga θ f φ) * Fa θ f φ + Fa θ f φ ^ 2 := by
    rw [hid]; ring
  exact lam_ge_numeric (by linarith) ha hu0 hB.u_lt hv1 hB.v_lt hlam0 hid'

end Lam

/-- **`FiveBoundsAll` from `FiveBoundsCoreAll`**: the lower bound `λ ≥ 2` is derived on
`(π/2, θ₂)`. -/
theorem fiveBoundsAll_of_core (h : FiveBoundsCoreAll) : FiveBoundsAll := by
  rintro θ hθ ⟨φ, ψ, lam⟩ hc
  have hB := h θ hθ _ hc
  have hlam : 2 ≤ lam := by
    rcases eq_or_lt_of_le hθ.1 with e | e
    · exact hB.lam_ge_right e.symm
    · exact lam_ge_of_core ⟨e, hθ.2⟩ hc hB
  exact ⟨hB.u_lt, hB.v_lt, hB.V_gt, hlam, hB.lam_lt, hB.Y_anti, hB.L_le, hB.middle⟩

end FiveSofa

end AngledSofa
