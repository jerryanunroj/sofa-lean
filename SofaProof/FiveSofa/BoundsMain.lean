import SofaProof.FiveSofa.BoundsRight

/-!
# Lemma 16.1.2: reduction of `FiveBoundsCore` to the bounds proved from the moments

We derive the remaining derived fields of `FiveBoundsCore`:

* `λ < 11/4` and `v < 5/3` from the sharper bound `v - 1 ≤ 2 L p₀ / 3`, with
  `p₀ = (1 - 𝖺)/s = (1 + cos θ)/sin θ`.  This is the step "with `p₀ = √((1-𝖺)/(1+𝖺))` and
  `v - 1 ≤ 2 L p₀/3`" in the proof of Lemma 16.1.2, followed by
  `(1 + v)² + 𝖺/(1 - 𝖺) ≤ (2 + 2p₀/3)² + (p₀⁻² - 1)/2 ≤ (8/3)²` and
  `λ² ≤ (8/3)² + u(1 + u) < (11/4)²`, via (16.1.5);
* `λ ≥ 2` at the right angle (`BoundsRight.lean`).

Here `L < H_max = θ₂/2 < 1`; the last inequality uses `θ₂ < arccos (-7/20) < 2`.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set FivePhase ObtuseFive

/-- `cos 2 < -7/20`. -/
theorem cos_two_lt : cos 2 < -(7 / 20) := by
  have h1 : cos 2 = 2 * cos 1 ^ 2 - 1 := by
    have := cos_two_mul (1 : ℝ)
    rwa [mul_one] at this
  have hb := (abs_le.1 (cos_bound (x := 1) (by norm_num))).2
  have h0 : 0 ≤ cos 1 := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  norm_num at hb
  nlinarith

/-- `θ* = arccos (-7/20) < 2`, so `H_max = θ₂/2 < 1`. -/
theorem θStar_lt_two : ThreePhaseMatch.θStar < 2 := by
  by_contra h
  push Not at h
  have := cos_le_cos_of_nonneg_of_le_pi (by linarith [ThreePhaseMatch.θStar_bounds.1, pi_pos])
    ThreePhaseMatch.θStar_bounds.2.le h
  rw [ThreePhaseMatch.cos_θStar] at this
  linarith [cos_two_lt]

theorem θ₂_lt_two : θ₂ < 2 := ThreePhaseMatch.θ₂_lt_θStar.trans θStar_lt_two

/-- The numerical step for `λ < 11/4`. -/
theorem lam_lt_numeric {p L u v a lam : ℝ} (hp0 : 0.69 ≤ p) (hp1 : p ≤ 1)
    (hL : L < 1) (hu0 : 0 < u) (hu : u < 1 / 6) (hv0 : 0 < v) (hv : v - 1 ≤ 2 / 3 * L * p)
    (ha0 : 0 ≤ a) (ha : a / (1 - a) = (1 - p ^ 2) / (2 * p ^ 2)) (hlam : 0 < lam)
    (hid : lam ^ 2 = (1 + v) ^ 2 + a / (1 - a) + (1 - 2 * a * v) * u + u ^ 2) :
    lam < 11 / 4 := by
  have h1 : 1 + v ≤ 2 + 2 / 3 * p := by nlinarith
  have h2 : (1 + v) ^ 2 ≤ (2 + 2 / 3 * p) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (1 - 2 * a * v) * u ≤ u := by
    have : 0 ≤ 2 * a * v * u := by positivity
    nlinarith
  have hp2 : 0 < p ^ 2 := by positivity
  have h4 : (1 - p ^ 2) / (2 * p ^ 2) ≤ 64 / 9 - (2 + 2 / 3 * p) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ (1 - p) * (8 * p ^ 3 + 56 * p ^ 2 - 9 * p - 9) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have h5 : lam ^ 2 < (11 / 4) ^ 2 := by
    rw [hid, ha]; nlinarith
  nlinarith

/-- **Lemma 16.1.2, the bounds proved from the moment equations**, at a five-phase root, for
`f = obtuseFivePhaseArm θ φ ψ λ`, `F = (f - τ)/s`, `G(t) = F(θ - t)`, `L = θ - ψ - φ`:

* `u = F(φ) < 1/6` and `2/3 < V = F(ψ)` ((16.1.2));
* `v - 1 ≤ 2 L p₀ / 3` with `p₀ = (1 - 𝖺)/s` (proof of Lemma 16.1.2, bound on `λ`);
* `Y' < 0`: `G` decreases strictly on `[φ, θ - ψ]` ((16.1.2));
* for the Gerver order, the hypothesis `L ≤ H_max = θ₂/2` of Lemma 16.1.2;
* for the obtuse order, `F' > 0` on the middle piece (Lemma 13.4.2 with `0 < U < V < 1`, used
  in Section 16.5 for (P1)). -/
structure FiveBoundsMain (θ φ ψ lam : ℝ) : Prop where
  u_lt : Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ < 1 / 6
  V_gt : 2 / 3 < Fa θ (obtuseFivePhaseArm θ φ ψ lam) ψ
  v_sharp : Ga θ (obtuseFivePhaseArm θ φ ψ lam) φ - 1 ≤
    2 / 3 * (θ - ψ - φ) * ((1 + cos θ) / sin θ)
  Y_anti : StrictAntiOn (Ga θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - ψ))
  L_le : ψ < θ / 2 → θ - ψ - φ ≤ θ₂ / 2
  middle : θ / 2 ≤ ψ → StrictMonoOn (Fa θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc (θ - ψ) ψ)

/-- `FiveBoundsMain` at every root on `[π/2, θ₂)`. -/
def FiveBoundsMainAll : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c, obtuseTriple θ c → FiveBoundsMain θ c.1 c.2.1 c.2.2

/-- **`FiveBoundsCore` from `FiveBoundsMain`** at a root. -/
theorem fiveBoundsCore_of_main {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hc : obtuseTriple θ (φ, ψ, lam)) (hB : FiveBoundsMain θ φ ψ lam) :
    FiveBoundsCore θ φ ψ lam := by
  set f := obtuseFivePhaseArm θ φ ψ lam with hf
  have h0 := hθ.1
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans θ₂_lt_two_pi_div_three
  have hθ2 : θ < 2 := hθ.2.trans θ₂_lt_two
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hcos : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h0 (by linarith [pi_pos])
  have ha : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ h0 hθ.2.le
  have hsc := sin_sq_add_cos_sq θ
  obtain ⟨hφ0, hψθ, hφm⟩ : 0 < φ ∧ ψ < θ - φ ∧ φ < θ / 2 := by
    rcases hc with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
    · exact ⟨h1, by linarith, by linarith⟩
    · simp only at h1 h2 h3
      exact ⟨h1, h3, by linarith⟩
  -- `0 < L < 1`
  have hL0 : 0 ≤ θ - ψ - φ := by linarith
  have hL1 : θ - ψ - φ < 1 := by
    rcases lt_or_ge ψ (θ / 2) with hψ | hψ
    · linarith [hB.L_le hψ, θ₂_lt_two]
    · linarith
  -- `p₀ = (1 + c)/s ∈ [0.69, 1]`
  set p := (1 + cos θ) / sin θ with hp
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hs]
    have : (1 + cos θ) ^ 2 ≤ sin θ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 + cos θ - sin θ)]
  have hpsq : p ^ 2 * (1 - cos θ) = 1 + cos θ := by
    rw [hp, div_pow]
    field_simp
    nlinarith
  have hp0 : 0.69 ≤ p := by
    have hp0' : 0 < p := div_pos (by linarith) hs
    nlinarith
  -- the phase-I values
  have hfφ : f φ = fI θ lam φ := (phaseI_of_root hc).1 φ ⟨hφ0.le, le_rfl⟩
  have hgφ : f (θ - φ) = gI θ lam φ := (phaseI_of_root hc).2 φ ⟨hφ0.le, le_rfl⟩
  obtain ⟨hfI, hgI⟩ : tan (θ / 2) < fI θ lam φ ∧ tan (θ / 2) < gI θ lam φ := by
    rcases hc with hG' | hO
    · exact gerver_signs h0 hθ₁ hG'
    · exact ⟨(obtuse_signs_bounds h0 hθ₁ hO).1, (obtuse_signs_bounds h0 hθ₁ hO).2.1⟩
  have hu0 : 0 < Fa θ f φ := by rw [Fa, hfφ]; exact div_pos (by linarith) hs
  have hv0 : 0 < Ga θ f φ := by rw [Ga, hgφ]; exact div_pos (by linarith) hs
  have hvs := hB.v_sharp
  have hv_lt : Ga θ f φ < 5 / 3 := by
    have : 2 / 3 * (θ - ψ - φ) * p < 2 / 3 := by
      have := mul_le_mul_of_nonneg_left hp1 hL0
      nlinarith
    linarith
  -- (16.1.5)
  have hτ : tan (θ / 2) = sin θ / (1 + cos θ) := by
    rw [tan_half_eq hs.ne', div_eq_div_iff hs.ne' (by linarith)]
    nlinarith
  have hid := lam_sq_identity (S := sin θ) (C := cos θ) (P := sin φ) (Q := cos φ) (L := lam)
    (u := Fa θ f φ) (v := Ga θ f φ) hs.ne' (by linarith) hsc (sin_sq_add_cos_sq φ)
    (by rw [Fa, hfφ, fI, hτ]) (by rw [Ga, hgφ, gI, hτ, sin_sub])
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
  have hid' : lam ^ 2 = (1 + Ga θ f φ) ^ 2 + -cos θ / (1 - -cos θ) +
      (1 - 2 * -cos θ * Ga θ f φ) * Fa θ f φ + Fa θ f φ ^ 2 := by
    rw [hid]; ring
  have hap : -cos θ / (1 - -cos θ) = (1 - p ^ 2) / (2 * p ^ 2) := by
    have hp2 : p ^ 2 = (1 + cos θ) / (1 - cos θ) := by
      rw [← hpsq]; field_simp [show (1 - cos θ) ≠ 0 by linarith]
    rw [hp2]
    field_simp [show (1 - cos θ) ≠ 0 by linarith, show (1 + cos θ) ≠ 0 by linarith]
    ring
  have hlam_lt := lam_lt_numeric hp0 hp1 hL1 hu0 hB.u_lt hv0 hvs (by linarith) hap hlam0
    hid'
  refine ⟨hB.u_lt, hv_lt, hB.V_gt, hlam_lt, hB.Y_anti, hB.L_le, hB.middle, fun e => ?_⟩
  subst e
  rcases hc with hG' | hO
  · exact lam_ge_right_gerver hG'
  · exact lam_ge_right_obtuse hO hB.Y_anti (hB.middle hO.2.1)

/-- **`FiveBoundsCoreAll` from `FiveBoundsMainAll`.** -/
theorem fiveBoundsCoreAll_of_main (h : FiveBoundsMainAll) : FiveBoundsCoreAll := by
  rintro θ hθ ⟨φ, ψ, lam⟩ hc
  exact fiveBoundsCore_of_main hθ hc (h θ hθ _ hc)

end FiveSofa

end AngledSofa
