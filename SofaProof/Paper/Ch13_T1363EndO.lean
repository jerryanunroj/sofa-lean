import SofaProof.Assembly

/-!
# Theorem 13.6.3(d): the pivots of the obtuse system and the regularity at the switch on the
closed interval `[π/2, θ₂]`

Copies, with `[π/2, θ₂)` replaced by `[π/2, θ₂]` (and `(π/2, θ₂)` by `(π/2, θ₂]`), of the proofs
of `ObtuseFive.obtuseSimple` (Section 16.4.1, Lemma 16.4.1) and of the regularity at the switch
(`ObtuseFive.interfaceTransversal'_of_gap` with Lemma 16.3.1 at the interface, the gain and loss
inequalities, Lemma 16.2.1). The original proofs use `θ < θ₂` only through `θ ≤ θ₂`. Each copied
declaration carries the suffix `_icc`.
-/

noncomputable section



-- copied from SofaProof/FiveSofa/OInstance.lean (AngledSofa.FiveSofa.lt_two_pi_div_three)
namespace AngledSofa.FiveSofa
section
open Real Set MeasureTheory Filter Topology FivePhase ObtuseFive

variable {θ φ ψ lam : ℝ} (hθ : θ ∈ Ioc (π / 2) θ₂)
include hθ

theorem lt_two_pi_div_three_icc : θ < 2 * π / 3 := hθ.2.trans_lt θ₂_lt_two_pi_div_three

end
end AngledSofa.FiveSofa

-- copied from SofaProof/FiveSofa/OInstance.lean (AngledSofa.FiveSofa.oSetup_of_root)
namespace AngledSofa.FiveSofa
section
open Real Set MeasureTheory Filter Topology FivePhase ObtuseFive

variable {θ φ ψ lam : ℝ} (hθ : θ ∈ Ioc (π / 2) θ₂)
include hθ

/-- **`OSetup` at a root** of either order, given (P0) and (P1). -/
theorem oSetup_of_root_icc (hc : obtuseTriple θ (φ, ψ, lam)) (hP0 : φ + 2 * (θ - ψ - φ) ≤ π)
    (hP1 : StrictMonoOn (Fa θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - φ))) :
    OSetup θ φ ψ (obtuseFivePhaseArm θ φ ψ lam) := by
  have hθ₀ := hθ.1
  have hθ₁ := lt_two_pi_div_three_icc hθ
  have hπ : θ < π := by linarith [pi_pos]
  have h0 : 0 < θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have hG : StrictAntiOn (Ga θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - φ)) :=
    fun x hx y hy hxy => hP1 ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hF : 0 < Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ := by
    have hI := (phaseI_of_root hc).1 φ ⟨by
      rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.le, le_rfl⟩
    rw [Fa, hI]
    have : tan (θ / 2) < fI θ lam φ := by
      rcases hc with hG' | hO
      · exact (gerver_signs hθ₀.le hθ₁ hG').1
      · exact (obtuse_signs_bounds hθ₀.le hθ₁ hO).1
    exact div_pos (by linarith) hs
  rcases hc with ⟨hφ, hφψ, hψ, hJ, hM⟩ | ⟨hφ, h1, h2, hM⟩
  · have hf_eq : obtuseFivePhaseArm θ φ ψ lam = fivePhaseArm θ φ ψ lam :=
      funext fun t => if_pos hψ
    rw [hf_eq] at hG hF ⊢
    exact
      { h0 := h0, hπ := hπ, hφ := hφ, hφψ := hφψ, hψχ := by linarith
        hf := continuous_fivePhaseArm hφψ.le (by linarith) hJ
        ode := fun t ht => hasDerivAt_fivePhaseArm_ode hs.ne' hφψ hψ ht
        matching := hM, G_anti := hG, F_pos := hF, P0 := hP0 }
  · simp only at h1 h2 hM
    have hf_eq : obtuseFivePhaseArm θ φ ψ lam = obtuseTypeArm θ φ ψ lam :=
      funext fun t => if_neg (not_lt.mpr h1)
    have hJ : junctionO θ φ ψ lam := hM.1
    rw [hf_eq] at hG hF ⊢
    exact
      { h0 := h0, hπ := hπ, hφ := hφ, hφψ := by linarith, hψχ := h2
        hf := continuous_obtuseTypeArm hθ₀.le hπ hφ.le h1 (by linarith) hJ
        ode := fun t ht => hasDerivAt_obtuseTypeArm_ode hθ₀.le hπ hφ h1 (by linarith) hJ ht
        matching := hM.2, G_anti := hG, F_pos := hF, P0 := hP0 }

end
end AngledSofa.FiveSofa

-- copied from SofaProof/FiveSofa/BoundsLam.lean (AngledSofa.FiveSofa.lam_ge_of_core)
namespace AngledSofa.FiveSofa
section
open Real Set FivePhase ObtuseFive

variable {θ φ ψ lam : ℝ} (hθ : θ ∈ Ioc (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
  (hB : FiveBoundsCore θ φ ψ lam)
include hθ hc hB

/-- **`λ ≥ 2`** (Lemma 16.1.2) from the other bounds, by the identity (16.1.5) and `v > 1`. -/
theorem lam_ge_of_core_icc : 2 ≤ lam := by
  set f := obtuseFivePhaseArm θ φ ψ lam with hf
  have h0 := hθ.1
  have hθ₁ : θ < 2 * π / 3 := lt_two_pi_div_three_icc hθ
  have hθ₂' := θ₂_lt_two_pi_div_three
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hcos : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have ha : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ h0.le hθ.2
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
  have S := oSetup_of_root_icc hθ hc P0 P1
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

end
end AngledSofa.FiveSofa

-- copied from SofaProof/FiveSofa/BoundsMain.lean (AngledSofa.FiveSofa.fiveBoundsCore_of_main)
namespace AngledSofa.FiveSofa
section
open Real Set FivePhase ObtuseFive



/-- **`FiveBoundsCore` from `FiveBoundsMain`** at a root. -/
theorem fiveBoundsCore_of_main_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hc : obtuseTriple θ (φ, ψ, lam)) (hB : FiveBoundsMain θ φ ψ lam) :
    FiveBoundsCore θ φ ψ lam := by
  set f := obtuseFivePhaseArm θ φ ψ lam with hf
  have h0 := hθ.1
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans_lt θ₂_lt_two_pi_div_three
  have hθ2 : θ < 2 := hθ.2.trans_lt θ₂_lt_two
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hcos : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h0 (by linarith [pi_pos])
  have ha : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ h0 hθ.2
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

end
end AngledSofa.FiveSofa

-- copied from SofaProof/FiveSofa/MomentsBridge.lean (AngledSofa.FiveSofa.trig_facts)
namespace AngledSofa.FiveSofa
section
open Real Set FivePhase ObtuseFive Moments

variable {θ : ℝ}

/-- The trigonometric facts on `[π/2, θ₂)`. -/
theorem trig_facts_icc (hθ : θ ∈ Icc (π / 2) θ₂) :
    0 < sin θ ∧ sin θ ^ 2 + (-cos θ) ^ 2 = 1 ∧ 0 ≤ -cos θ ∧ -cos θ < 7 / 20 ∧ θ < π ∧
      θ < 2 * π / 3 := by
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans_lt θ₂_lt_two_pi_div_three
  have hπ : θ < π := by linarith [pi_pos]
  refine ⟨sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) hπ, by rw [neg_sq]; exact sin_sq_add_cos_sq θ,
    neg_nonneg.mpr (cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_pos])),
    ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2, hπ, hθ₁⟩

end
end AngledSofa.FiveSofa

-- copied from SofaProof/FiveSofa/MomentsBridge.lean (AngledSofa.FiveSofa.momentSetup_gerver)
namespace AngledSofa.FiveSofa
section
open Real Set FivePhase ObtuseFive Moments

variable {θ : ℝ}
variable {φ ψ lam : ℝ}

/-- **`MomentSetup` at a Gerver-order root** (the bridge (16.1.3), Gerver order). -/
theorem momentSetup_gerver_icc (hθ : θ ∈ Icc (π / 2) θ₂) (h : GerverTypeRoot θ φ ψ lam)
    (hL : θ - ψ - φ ≤ θ₂ / 2) :
    MomentSetup (-cos θ) (sin θ) (θ - ψ - φ) (ψ - φ) ((fI θ lam φ - tan (θ / 2)) / sin θ)
        (Xa θ φ lam) (Y₁a θ φ lam) (Za θ φ lam) ∧
      ∀ x ∈ Icc 0 (θ - ψ - φ),
        Ga θ (obtuseFivePhaseArm θ φ ψ lam) (φ + x) = pw (ψ - φ) (Y₁a θ φ lam) (Za θ φ lam) x := by
  obtain ⟨hs, hsa, ha0, ha1, hπ, hθ₁⟩ := trig_facts_icc hθ
  have hroot := h
  obtain ⟨hφ, hφψ, hψ, hM⟩ := h
  have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := hM.1
  obtain ⟨-, hI, hR⟩ := (gerverTypeMatch_iff' hθ0 hπ hφ hφψ hψ).mp hM
  have hL0 : 0 < θ - ψ - φ := by linarith
  have hrefl : ∀ t, fIV θ φ ψ lam (θ - t) = gII θ φ lam t := fun t => by
    have := fIV_reflect_sub_gII θ φ ψ lam t
    rw [hJ, sub_self, mul_zero] at this
    linarith
  have hGa : ∀ t, Ga θ (obtuseFivePhaseArm θ φ ψ lam) t = armG θ φ ψ lam t := fun t => by
    simp only [Ga, armG, obtuseFivePhaseArm, if_pos hψ]
  have hpw : ∀ x ∈ Icc 0 (θ - ψ - φ),
      armG θ φ ψ lam (φ + x) = pw (ψ - φ) (Y₁a θ φ lam) (Za θ φ lam) x := by
    intro x hx
    simp only [armG, pw]
    by_cases hxd : x ≤ ψ - φ
    · rw [if_pos hxd, Y₁a]
      congr 1
      by_cases hx' : θ - (φ + x) ≤ θ - ψ
      · rw [fivePhaseArm_of_mid (by linarith) hx', show θ - (φ + x) = θ - ψ by linarith, ← fIV_self,
          ← hrefl, show φ + x = ψ by linarith]
      · rw [fivePhaseArm_of_IV (by linarith) (by linarith) (by linarith [hx.1]), hrefl]
    · rw [if_neg hxd, Za, fivePhaseArm_of_mid (by linarith [hx.2]) (by linarith)]
  have hshift : φ + (θ - ψ - φ) = θ - ψ := by ring
  refine ⟨⟨hs, hsa, ha0, ha1, hL0, le_966_of hL0 hL, by linarith, by linarith,
    div_pos (by linarith [(gerver_signs hθ.1 hθ₁ hroot).1]) hs, Xa_zero,
    fun x => hasDerivAt_Xarm hs.ne' φ lam x, fun x => hasDerivAt_Y₁arm hs.ne' φ lam x,
    fun x => hasDerivAt_Zarm hs.ne' φ lam x, ?_, ?_, ?_⟩, fun x hx => by rw [hGa, hpw x hx]⟩
  · simp only [Y₁a, Za, show φ + (ψ - φ) = ψ by ring, ← hrefl ψ, fIV_self]
  · refine (moment_shift (F := fun t => armG θ φ ψ lam t - 1)
      (P := fun x => pw (ψ - φ) (Y₁a θ φ lam) (Za θ φ lam) x - 1) (g := sin) hL0.le
      (fun x hx => by rw [hpw x hx])).trans ?_
    rw [hshift]
    exact hI
  · refine (moment_shift (F := fun t => armG θ φ ψ lam t - 1)
      (P := fun x => pw (ψ - φ) (Y₁a θ φ lam) (Za θ φ lam) x - 1) (g := cos) hL0.le
      (fun x hx => by rw [hpw x hx])).trans ?_
    rw [hshift]
    have : momentR θ φ ψ lam = 0 := hR
    rw [momentR, sub_eq_zero] at this
    rw [this]; field_simp

end
end AngledSofa.FiveSofa

-- copied from SofaProof/FiveSofa/MomentsBridge.lean (AngledSofa.FiveSofa.momentSetup_obtuse)
namespace AngledSofa.FiveSofa
section
open Real Set FivePhase ObtuseFive Moments

variable {θ : ℝ}
variable {φ ψ lam : ℝ}

/-- **`MomentSetup` at an obtuse-order root** (the bridge (16.1.3), `d = L`). -/
theorem momentSetup_obtuse_icc (hθ : θ ∈ Icc (π / 2) θ₂) (h : ObtuseTypeRoot θ φ ψ lam) :
    MomentSetup (-cos θ) (sin θ) (θ - ψ - φ) (θ - ψ - φ) ((fI θ lam φ - tan (θ / 2)) / sin θ)
        (Xa θ φ lam) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) ∧
      ∀ x ∈ Icc 0 (θ - ψ - φ), Ga θ (obtuseFivePhaseArm θ φ ψ lam) (φ + x) =
        pw (θ - ψ - φ) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) x := by
  obtain ⟨hs, hsa, ha0, ha1, hπ, hθ₁⟩ := trig_facts_icc hθ
  have hroot := h
  obtain ⟨hφ, h1, h2, hM⟩ := h
  obtain ⟨hJ, hI, hR⟩ :=
    (obtuseTypeMatch_iff hθ.1 hπ hφ.le (by linarith) h1 (by linarith)).mp hM
  have hL0 : 0 < θ - ψ - φ := by linarith
  have hL2 : θ - ψ - φ ≤ θ₂ / 2 := by linarith [hθ.2]
  have hpw : ∀ x ∈ Icc 0 (θ - ψ - φ), pw (θ - ψ - φ) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) x =
      Y₁a θ φ lam x := fun x hx => MomentSetup.pw_of_le hx.2
  have hGa : ∀ x ∈ Icc 0 (θ - ψ - φ), Ga θ (obtuseFivePhaseArm θ φ ψ lam) (φ + x) =
      Y₁a θ φ lam x := by
    intro x hx
    simp only [Ga, Y₁a, obtuseFivePhaseArm, if_neg (not_lt.mpr h1)]
    rw [obtuseTypeArm_reflect hθ.1 hπ hφ.le (by linarith) h1 hJ (by linarith [hx.1])
      (by linarith [hx.2])]
  have hshift : φ + (θ - ψ - φ) = θ - ψ := by ring
  have hF : ∀ x ∈ Icc 0 (θ - ψ - φ), (fun t => (gII θ φ lam t - tan (θ / 2)) / sin θ - 1) (φ + x) =
      pw (θ - ψ - φ) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) x - 1 := fun x hx => by
    rw [hpw x hx]; rfl
  refine ⟨⟨hs, hsa, ha0, ha1, hL0, le_966_of hL0 hL2, hL0.le, le_rfl,
    div_pos (by linarith [(obtuse_signs hθ.1 hθ₁ hroot).1]) hs, Xa_zero,
    fun x => hasDerivAt_Xarm hs.ne' φ lam x, fun x => hasDerivAt_Y₁arm hs.ne' φ lam x,
    fun x => ?_, ?_, ?_, ?_⟩, fun x hx => by rw [hGa x hx, hpw x hx]⟩
  · have he : HasDerivAt (fun x => exp (-cos θ / sin θ * (x - (θ - ψ - φ))))
        (exp (-cos θ / sin θ * (x - (θ - ψ - φ))) * (-cos θ / sin θ)) x := by
      simpa using (((hasDerivAt_id x).sub_const (θ - ψ - φ)).const_mul (-cos θ / sin θ)).exp
    refine ((hasDerivAt_Zarm hs.ne' φ lam x).add (he.const_mul
      (Y₁a θ φ lam (θ - ψ - φ) - Za θ φ lam (θ - ψ - φ)))).congr_deriv ?_
    simp only [Y₂o, Za]
    field_simp
    ring
  · simp [Y₂o]
  · refine (moment_shift (F := fun t => (gII θ φ lam t - tan (θ / 2)) / sin θ - 1) (φ := φ)
      (P := fun x => pw (θ - ψ - φ) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) x - 1)
      (g := sin) hL0.le hF).trans ?_
    rw [hshift]
    exact hI
  · refine (moment_shift (F := fun t => (gII θ φ lam t - tan (θ / 2)) / sin θ - 1) (φ := φ)
      (P := fun x => pw (θ - ψ - φ) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) x - 1)
      (g := cos) hL0.le hF).trans ?_
    rw [hshift]
    have : momentRO θ φ ψ lam = 0 := hR
    rw [momentRO, sub_eq_zero] at this
    rw [this]; field_simp

end
end AngledSofa.FiveSofa

-- copied from SofaProof/FiveSofa/MomentsBridge.lean (AngledSofa.FiveSofa.momentSetup_of_root)
namespace AngledSofa.FiveSofa
section
open Real Set FivePhase ObtuseFive Moments

variable {θ : ℝ}
variable {φ ψ lam : ℝ}

/-- **`MomentSetup` at a root of either order**, given `L ≤ H_max` for the Gerver order. -/
theorem momentSetup_of_root_icc (hθ : θ ∈ Icc (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
    (hL : ψ < θ / 2 → θ - ψ - φ ≤ θ₂ / 2) :
    ∃ d Y₂, MomentSetup (-cos θ) (sin θ) (θ - ψ - φ) d ((fI θ lam φ - tan (θ / 2)) / sin θ)
        (Xa θ φ lam) (Y₁a θ φ lam) Y₂ ∧
      ∀ x ∈ Icc 0 (θ - ψ - φ), Ga θ (obtuseFivePhaseArm θ φ ψ lam) (φ + x) =
        pw d (Y₁a θ φ lam) Y₂ x := by
  rcases hc with hG | hO
  · exact ⟨_, _, momentSetup_gerver_icc hθ hG (hL hG.2.2.1)⟩
  · exact ⟨_, _, momentSetup_obtuse_icc hθ hO⟩

end
end AngledSofa.FiveSofa

-- copied from SofaProof/FiveSofa/MomentsBridge.lean (AngledSofa.FiveSofa.moment_bounds_of_root)
namespace AngledSofa.FiveSofa
section
open Real Set FivePhase ObtuseFive Moments

variable {θ : ℝ}
variable {φ ψ lam : ℝ}

/-- **Lemma 16.1.2, the moment bounds** at a root of either order on `[π/2, θ₂)`, given
`L ≤ H_max` for the Gerver order: `u < 1/6`, `2/3 < V`, `v - 1 ≤ 2 L p₀/3` and `Y' < 0`. -/
theorem moment_bounds_of_root_icc (hθ : θ ∈ Icc (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
    (hL : ψ < θ / 2 → θ - ψ - φ ≤ θ₂ / 2) :
    Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ < 1 / 6 ∧
      2 / 3 < Fa θ (obtuseFivePhaseArm θ φ ψ lam) ψ ∧
      Ga θ (obtuseFivePhaseArm θ φ ψ lam) φ - 1 ≤
        2 / 3 * (θ - ψ - φ) * ((1 + cos θ) / sin θ) ∧
      StrictAntiOn (Ga θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - ψ)) := by
  obtain ⟨d, Y₂, hS, hpw⟩ := momentSetup_of_root_icc hθ hc hL
  have hφ0 : 0 ≤ φ := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.le
  have hFa : Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ = (fI θ lam φ - tan (θ / 2)) / sin θ := by
    rw [Fa, (phaseI_of_root hc).1 φ ⟨hφ0, le_rfl⟩]
  have hL0 := hS.L_pos
  have hv : Ga θ (obtuseFivePhaseArm θ φ ψ lam) φ = Y₁a θ φ lam 0 := by
    have := hpw 0 ⟨le_rfl, hL0.le⟩
    rwa [add_zero, MomentSetup.pw_of_le hS.d_nonneg] at this
  have hV : Fa θ (obtuseFivePhaseArm θ φ ψ lam) ψ = pw d (Y₁a θ φ lam) Y₂ (θ - ψ - φ) := by
    have := hpw (θ - ψ - φ) ⟨hL0.le, le_rfl⟩
    rw [show φ + (θ - ψ - φ) = θ - ψ by ring, Ga_eq, sub_sub_cancel] at this
    exact this
  refine ⟨by rw [hFa]; exact hS.u_lt, by rw [hV]; exact hS.V_gt, ?_, ?_⟩
  · rw [hv]
    convert hS.v_sharp using 3
    ring
  · intro x hx y hy hxy
    have ex := hpw (x - φ) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have ey := hpw (y - φ) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [add_sub_cancel] at ex ey
    rw [ex, ey]
    exact hS.Y_anti ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)

end
end AngledSofa.FiveSofa

-- copied from SofaProof/FiveSofa/MomentsBridge.lean (AngledSofa.FiveSofa.ObtuseMiddleMono)
namespace AngledSofa.FiveSofa
section
open Real Set FivePhase ObtuseFive Moments

variable {θ : ℝ}
variable {φ ψ lam : ℝ}

/-- **The middle piece of the obtuse order**: at an obtuse-order root on `[π/2, θ₂)`, `F`
increases strictly on `[θ - ψ, ψ]` (Lemma 13.4.2 with `0 < U < V < 1`, used in Section 16.5
for (P1)). -/
def ObtuseMiddleMono_icc : Prop :=
  ∀ θ ∈ Icc (π / 2) θ₂, ∀ φ ψ lam : ℝ, ObtuseTypeRoot θ φ ψ lam →
    StrictMonoOn (Fa θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc (θ - ψ) ψ)

end
end AngledSofa.FiveSofa

-- copied from SofaProof/FiveSofa/MomentsMiddle.lean (AngledSofa.FiveSofa.obtuseMiddleMono)
namespace AngledSofa.FiveSofa
section
open Real Set FivePhase ObtuseFive Moments



/-- **`ObtuseMiddleMono_icc`**: at an obtuse-order root on `[π/2, θ₂)`, `F` increases strictly on
the middle piece `[θ - ψ, ψ]` (Lemma 13.4.2 with `0 ≤ U` and `V < 1`, used in Section 16.5 for
(P1)). -/
theorem obtuseMiddleMono_icc : ObtuseMiddleMono_icc := by
  intro θ hθ φ ψ lam hO
  obtain ⟨hs, hsa, ha0, ha1, hπ, hθ₁⟩ := trig_facts_icc hθ
  obtain ⟨hS, -⟩ := momentSetup_obtuse_icc hθ hO
  obtain ⟨hφ, h1, h2, hM⟩ := hO
  obtain ⟨hJ, -, -⟩ :=
    (obtuseTypeMatch_iff hθ.1 hπ hφ.le (by linarith) h1 (by linarith)).mp hM
  have hL0 : 0 < θ - ψ - φ := by linarith
  have hU := hS.X_nonneg hL0.le
  have hV := hS.V_lt_one
  have hV' := hS.V_gt
  rw [MomentSetup.pw_of_le le_rfl] at hV hV'
  simp only [Xa, Y₁a, show φ + (θ - ψ - φ) = θ - ψ by ring] at hU hV hV'
  rw [le_div_iff₀ hs, zero_mul] at hU
  rw [div_lt_iff₀ hs, one_mul] at hV
  rw [lt_div_iff₀ hs] at hV'
  have hτ : 0 < tan (θ / 2) := by
    have := tau_eq (θ := θ) hs.ne'
    nlinarith
  have hmono := armMiddle_strictMonoOn (f₂ := fMid θ φ lam (θ - ψ)) (g₂ := gII θ φ lam (θ - ψ))
    hs (by linarith) (by linarith) hπ (by linarith) (by linarith) hJ (by nlinarith)
    (by linarith) (by linarith)
  have hC : C₀ θ (ψ - θ / 2) ≠ 0 :=
    (C₀_pos hπ (by rw [abs_le]; constructor <;> linarith)).ne'
  have hl := (armMiddle_of_junction hs.ne' (cos_ne_half_of hθ.1 hπ) hC hJ).1
  have heq : ∀ t ∈ Icc (θ - ψ) ψ, obtuseFivePhaseArm θ φ ψ lam t =
      armMiddle θ (ψ - θ / 2) ((fMid θ φ lam (θ - ψ) + gII θ φ lam (θ - ψ)) / 2)
        (t - θ / 2) := by
    intro t ht
    rw [obtuseFivePhaseArm, if_neg (not_lt.mpr h1)]
    rcases eq_or_lt_of_le ht.1 with e | e
    · rw [← e, obtuseTypeArm_II (by linarith) le_rfl,
        show θ - ψ - θ / 2 = -(ψ - θ / 2) by ring, hl]
    · exact obtuseTypeArm_M (by linarith) e ht.2
  intro x hx y hy hxy
  simp only [Fa]
  rw [heq x hx, heq y hy]
  apply (div_lt_div_iff_of_pos_right hs).mpr
  apply sub_lt_sub_right
  exact hmono ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    (by linarith)

end
end AngledSofa.FiveSofa

-- copied from SofaProof/ObtuseFive/LocalBranchRed.lean (AngledSofa.ObtuseFive.ObtuseSimple)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- **Section 16.4.1 (the pivots of the obtuse system, Lemma 16.4.1)**: at every obtuse-type
root over `[π/2, θ₂)` with `ψ > θ / 2` the partial Jacobian of the obtuse system in
`(φ, ψ, λ)` has nonzero determinant. -/
def ObtuseSimple_icc : Prop :=
  ∀ θ ∈ Icc (π / 2) θ₂, ∀ c : E3, ObtuseTypeRoot θ c.1 c.2.1 c.2.2 → θ / 2 < c.2.1 →
    LinearMap.det (partialC PhiO (θ, c) : E3 →ₗ[ℝ] E3) ≠ 0

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/LocalBranchRed.lean (AngledSofa.ObtuseFive.Ico_sub_W)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



theorem Ico_sub_W_icc {θ : ℝ} (h : θ ∈ Icc (π / 2) θ₂) : θ ∈ AngW :=
  ⟨by linarith [pi_pos, h.1], h.2.trans_lt θ₂_lt_two_pi_div_three⟩

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/InterfaceRed.lean (AngledSofa.ObtuseFive.phiO_of_root)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



theorem phiO_of_root_icc {θ : ℝ} {c : E3} (hθ : θ ∈ Icc (π / 2) θ₂)
    (h : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) : PhiO (θ, c) = 0 := by
  obtain ⟨φ, ψ, lam⟩ := c
  obtain ⟨hφ, hψ1, hψ2, hM⟩ := h
  have hπ : θ < π := hθ.2.trans_lt θ₂_lt_pi'
  obtain ⟨hJ, hI, hR⟩ := (obtuseTypeMatch_iff (φ := φ) (ψ := ψ) (lam := lam) hθ.1 hπ hφ.le
    (by simp only at *; linarith) hψ1 (by simp only at *; linarith)).mp hM
  exact phiO_eq_zero_iff.mpr ⟨junctionO_iff_JOf.mp hJ, hI, hR⟩

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/InterfaceRed2.lean (AngledSofa.ObtuseFive.phiG_of_interface)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- **Every root on the interface is a zero of the Gerver system** (Section 16.4.3: "Both
residuals restrict to `Δ_*` on `L = M`"). -/
theorem phiG_of_interface_icc {θ : ℝ} {c : E3} (hθ : θ ∈ Icc (π / 2) θ₂)
    (h : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) (he : c.2.1 = θ / 2) : PhiG (θ, c) = 0 := by
  have hO := phiO_of_root_icc hθ h
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at he
  subst he
  obtain ⟨hJ, hI, hR⟩ := phiO_eq_zero_iff.mp hO
  have e : θ - θ / 2 = θ / 2 := by ring
  have hs : sin θ ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) (hθ.2.trans_lt θ₂_lt_pi')).ne'
  simp only [JOf, sub_self, C₀_zero, S₁_zero, mul_one, zero_mul, add_zero, e] at hJ
  have hmid : fMid θ φ lam (θ / 2) = gII θ φ lam (θ / 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hJ).resolve_right hs)
  have hfun := fIV_refl_eq_gII hmid
  refine phiG_eq_zero_iff.mpr ⟨?_, ?_, ?_⟩
  · simp only [JG]
    rw [hfun, gII_self, sub_self]
  · simp only [momentIO, e] at hI
    simp only [MIG, yIV, hfun, e, intervalIntegral.integral_same, add_zero]
    exact hI
  · simp only [momentRO, e] at hR
    simp only [MRG, yIV, hfun, e, intervalIntegral.integral_same, add_zero]
    exact hR

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/InterfaceRed2.lean (AngledSofa.ObtuseFive.InterfaceTransversal')
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- **"Regularity at the switch"** (Section 16.4.3), without the agreement of the two
systems (proved as `phiG_of_interface_icc`): at every root on the interface `ψ = θ / 2` over
`[π/2, θ₂)`, both partial Jacobians are invertible, and the two implicit curves have the same
`ψ`-slope. That slope exceeds the slope `1/2` of the interface (`d(L - M)/dk < 0`). -/
def InterfaceTransversal'_icc : Prop :=
  ∀ θ₀ ∈ Icc (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    LinearMap.det (partialC PhiG (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    LinearMap.det (partialC PhiO (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    psiSlope PhiG (θ₀, c₀) = psiSlope PhiO (θ₀, c₀) ∧ 1 / 2 < psiSlope PhiO (θ₀, c₀)

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/JacobianO.lean (AngledSofa.ObtuseFive.PhasePivotO)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- The phase pivot: the change of coordinates `(φ, ψ, λ) ↦ (L, u, v)` is a local
diffeomorphism at every obtuse-type root with `ψ > θ/2`. -/
def PhasePivotO_icc : Prop :=
  ∀ θ ∈ Icc (π / 2) θ₂, ∀ c : E3, ObtuseTypeRoot θ c.1 c.2.1 c.2.2 → θ / 2 < c.2.1 →
    LinearMap.det (fderiv ℝ (sig θ) c : E3 →ₗ[ℝ] E3) ≠ 0

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/JacobianO.lean (AngledSofa.ObtuseFive.MomentPivotO)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- **The moment matrix** (Section 16.4.1, "two nonzero pivots"; Section 16.4.3, "the
moment matrix is invertible"): the `(u, v)` block of the two moments is invertible at every
obtuse-type root with `ψ > θ/2`. -/
def MomentPivotO_icc : Prop :=
  ∀ θ ∈ Icc (π / 2) θ₂, ∀ c : E3, ObtuseTypeRoot θ c.1 c.2.1 c.2.2 → θ / 2 < c.2.1 →
    momDet (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)) ≠ 0

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/JacobianO.lean (AngledSofa.ObtuseFive.CrossingO)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- **The crossing derivative** (Lemma 16.4.1, `S_L > 0`): the derivative of the obtuse
junction along the solutions of the linearized moment equations is nonzero at every
obtuse-type root with `ψ > θ/2`. The junction is a nonzero multiple of the excess `S`
(Section 16.4.1, "a nonsingular change of residual"), so this is `S_L ≠ 0` at the root. -/
def CrossingO_icc : Prop :=
  ∀ θ ∈ Icc (π / 2) θ₂, ∀ c : E3, ObtuseTypeRoot θ c.1 c.2.1 c.2.2 → θ / 2 < c.2.1 →
    crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
      (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)) ≠ 0

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/JacobianO.lean (AngledSofa.ObtuseFive.obtuseSimple_of)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- **`ObtuseSimple_icc` from the three pivots.** -/
theorem obtuseSimple_of_icc (hP : PhasePivotO_icc) (hM : MomentPivotO_icc) (hK : CrossingO_icc) :
    ObtuseSimple_icc := by
  intro θ hθ c hc hψ
  exact det_ne_zero_of_pivots (partialC_PhiO_apply (Ico_sub_W_icc hθ) c) (hP θ hθ c hc hψ)
    (hM θ hθ c hc hψ) (hK θ hθ c hc hψ)

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotMoment.lean (AngledSofa.ObtuseFive.trig_bounds_Ico)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- On `[π/2, θ₂)`: `t = -cot θ ∈ [0, 3/8]` and `sin² θ > 351/400`. -/
theorem trig_bounds_Ico_icc {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) :
    0 < sin θ ∧ 0 ≤ -(cos θ / sin θ) ∧ -(cos θ / sin θ) ≤ 3 / 8 ∧ 351 / 400 < sin θ ^ 2 := by
  have hs := sin_pos_W (Ico_sub_W_icc hθ)
  have hc0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1
    (by linarith [hθ.2, θ₂_lt_pi', pi_pos])
  have hc1 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
  have hsc := sin_sq_add_cos_sq θ
  have hs2 : 351 / 400 < sin θ ^ 2 := by nlinarith
  refine ⟨hs, ?_, ?_, hs2⟩
  · rw [neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg hc0 hs.le
  · rw [neg_div', div_le_iff₀ hs]
    nlinarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotMoment.lean (AngledSofa.ObtuseFive.momentPivotO)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "E3" => ℝ × ℝ × ℝ



/-- **The moment matrix is invertible** (Section 16.4.1, "two nonzero pivots"; Section 16.4.3,
"the moment matrix is invertible"), with no hypothesis. -/
theorem momentPivotO_icc : MomentPivotO_icc := by
  intro θ hθ c hc hψ
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_bounds_Ico_icc hθ
  have hL0 : 0 < (sig θ c).1 := by
    simp only [sig]; linarith [hc.2.2.1]
  have hL1 : (sig θ c).1 ≤ 1 := by
    simp only [sig]; linarith [hc.1, hθ.2, FiveSofa.θ₂_lt_two]
  exact (momDet_pos hs ht0 ht1 hs2 hL0 hL1).ne'

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotPhase.lean (AngledSofa.ObtuseFive.fiveBoundsMain_obtuse)
namespace AngledSofa.ObtuseFive
section
open Real Set AngledSofa.FivePhase AngledSofa.FiveSofa
local notation "E3" => ℝ × ℝ × ℝ



/-- **Lemma 16.1.2, the moment bounds, at an obtuse-type root**, with no hypothesis. -/
theorem fiveBoundsMain_obtuse_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hO : ObtuseTypeRoot θ φ ψ lam) : FiveBoundsMain θ φ ψ lam := by
  have hc : obtuseTriple θ (φ, ψ, lam) := Or.inr hO
  have hL' : ψ < θ / 2 → θ - ψ - φ ≤ θ₂ / 2 := fun hψ => absurd hO.2.1 (not_le.mpr hψ)
  obtain ⟨h1, h2, h3, h4⟩ := moment_bounds_of_root_icc hθ hc hL'
  exact ⟨h1, h2, h3, h4, hL', fun _ => obtuseMiddleMono_icc θ hθ φ ψ lam hO⟩

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotPhase.lean (AngledSofa.ObtuseFive.lamBounds_obtuse)
namespace AngledSofa.ObtuseFive
section
open Real Set AngledSofa.FivePhase AngledSofa.FiveSofa
local notation "E3" => ℝ × ℝ × ℝ



/-- **Lemma 16.1.2, `2 ≤ λ < 11/4`, at an obtuse-type root**, with no hypothesis. -/
theorem lamBounds_obtuse_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hO : ObtuseTypeRoot θ φ ψ lam) : 2 ≤ lam ∧ lam < 11 / 4 := by
  have hc : obtuseTriple θ (φ, ψ, lam) := Or.inr hO
  have hB := fiveBoundsCore_of_main_icc hθ hc (fiveBoundsMain_obtuse_icc hθ hO)
  refine ⟨?_, hB.lam_lt⟩
  rcases eq_or_lt_of_le hθ.1 with e | e
  · exact hB.lam_ge_right e.symm
  · exact lam_ge_of_core_icc ⟨e, hθ.2⟩ hc hB

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotPhase.lean (AngledSofa.ObtuseFive.phasePivotO)
namespace AngledSofa.ObtuseFive
section
open Real Set AngledSofa.FivePhase AngledSofa.FiveSofa
local notation "E3" => ℝ × ℝ × ℝ



/-- **The phase pivot at the obtuse roots**, with no hypothesis: the change of coordinates
`(φ, ψ, λ) ↦ (L, u, v)` is a local diffeomorphism at every obtuse-type root with `ψ > θ/2`. -/
theorem phasePivotO_icc : PhasePivotO_icc := by
  intro θ hθ c hc _
  have hW := Ico_sub_W_icc hθ
  have hs := (sin_pos_W hW).ne'
  have hl : c.2.2 ≠ 0 := by linarith [(lamBounds_obtuse_icc hθ hc).1]
  have hφ : sin c.1 ≠ 0 := by
    have h1 := hc.1
    have h2 : c.1 < π := by linarith [hc.2.1, hc.2.2.1, hθ.2.trans_lt θ₂_lt_pi']
    exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  exact det_ne_zero_of_injective (sig_injective hs hl hφ)

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotCrossing.lean (AngledSofa.ObtuseFive.crossingO)
namespace AngledSofa.ObtuseFive
section
open Real Set AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ



/-- **`CrossingO_icc`**: the crossing derivative is nonzero at every obtuse-type root with
`ψ > θ/2` on `[π/2, θ₂)` (Lemma 16.4.1). -/
theorem crossingO_icc : CrossingO_icc := by
  intro θ hθ c hc hψ
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at hc hψ
  have hW := Ico_sub_W_icc hθ
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_bounds_Ico_icc hθ
  have hsne : sin θ ≠ 0 := hs.ne'
  have hθ2 : θ < 2 := hθ.2.trans_lt FiveSofa.θ₂_lt_two
  have hcos0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_gt_three])
  have ha1 : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
  have hsc := sin_sq_add_cos_sq θ
  obtain ⟨hφ0, hψ1, hψ2, hmatch⟩ := hc
  set L := θ - ψ - φ with hLdef
  have hL0 : 0 < L := by rw [hLdef]; linarith
  have hL1 : L ≤ 1 := by rw [hLdef]; linarith
  set ξ := θ / 2 - φ - L with hξdef
  have hξ0 : 0 < ξ := by rw [hξdef, hLdef]; linarith
  have hξ1 : ξ ≤ 1 := by rw [hξdef]; linarith
  set u := uOf θ φ lam with hu
  set v := vOf θ φ lam with hv
  have hsig : sig θ (φ, ψ, lam) = (L, u, v) := rfl
  set f := fw θ u L with hf
  set g := gw θ u v L with hg
  set τ := tan (θ / 2) with hτdef
  have hτ : τ * sin θ = 1 - cos θ := FiveSofa.tau_eq hsne
  -- the root data
  obtain ⟨hM, -⟩ := FiveSofa.momentSetup_obtuse_icc hθ ⟨hφ0, hψ1, hψ2, hmatch⟩
  obtain ⟨hlam2, hlam3⟩ := lamBounds_obtuse_icc hθ ⟨hφ0, hψ1, hψ2, hmatch⟩
  have hXL : FiveSofa.Xa θ φ lam L = (f - τ) / sin θ := by
    simp only [FiveSofa.Xa, fMid_shift hsne]; rfl
  have hYL : FiveSofa.Moments.pw L (FiveSofa.Y₁a θ φ lam) (FiveSofa.Y₂o θ φ ψ lam) L =
      (g - τ) / sin θ := by
    rw [FiveSofa.Moments.MomentSetup.pw_of_le le_rfl]
    simp only [FiveSofa.Y₁a, gII_shift hsne]; rfl
  have hU0 : 0 ≤ (f - τ) / sin θ := hXL ▸ hM.X_nonneg hL0.le
  have hV1 : (g - τ) / sin θ < 1 := hYL ▸ hM.V_lt_one
  have hV0 : 2 / 3 < (g - τ) / sin θ := hYL ▸ hM.V_gt
  have hu0 : 0 < u := hM.u_pos
  -- the junction
  have hroot : (f - g) * sin θ * C₀ θ ξ +
      S₁ θ ξ * ((cos θ + 1 / 2) * (f + g) + τ - sin θ) = 0 := by
    have e1 : θ - ψ = φ + L := by rw [hLdef]; ring
    have e2 : ψ - θ / 2 = ξ := by rw [hξdef, hLdef]; ring
    have h := hmatch.1
    rw [e1, e2, fMid_shift hsne, gII_shift hsne] at h
    exact h
  obtain ⟨hC0, hC1, hCl, hS0, hS1⟩ := C₀_S₁_bounds hW hξ0.le hξ1
  have hP0 : 0 < 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) := by
    have : 0 ≤ (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hUV : (f - τ) / sin θ ≤ (g - τ) / sin θ :=
    U_le_V hs hC0 hS0 hP0 hτ (by linarith) (by
      have e1 : sin θ * ((f - τ) / sin θ) + τ = f := by field_simp; ring
      have e2 : sin θ * ((g - τ) / sin θ) + τ = g := by field_simp; ring
      rw [e1, e2]; exact hroot)
  -- the phase angle
  have hφ2 : φ < θ / 2 := by linarith
  have hsφ0 : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_gt_three])
  have hlamsin : sin θ * lam * sin φ = sin θ ^ 2 * u + (1 - cos φ) / 2 - cos θ := by
    rw [hu]
    unfold uOf fI
    have := FiveSofa.tau_eq hsne
    field_simp
    linear_combination 2 * this
  have hφa : 4 * -cos θ / (11 * sin θ) ≤ φ := by
    have h1 : -cos θ ≤ sin θ * lam * sin φ := by
      rw [hlamsin]
      have := mul_pos (pow_pos hs 2) hu0
      linarith [cos_le_one φ]
    have h2 : sin θ * lam * sin φ ≤ sin θ * (11 / 4) * sin φ := by
      have := mul_le_mul_of_nonneg_left hlam3.le hs.le
      exact mul_le_mul_of_nonneg_right this hsφ0.le
    have h3 : 4 * -cos θ / (11 * sin θ) ≤ sin φ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact h3.trans (sin_le hφ0.le)
  have hsA : 7 / 10 ≤ sin (θ - φ) := sin_ge_seven_tenths (by linarith [hθ.1]) (by linarith)
  have hgeo : φ + L + ξ ≤ TB (-cos θ / sin θ) := by
    have := sub_pi_div_two_le hθ.1 (by linarith [pi_gt_three])
    have e : φ + L + ξ = θ / 2 := by rw [hξdef]; ring
    rw [e, TB]
    linarith
  have hsa : sin θ ^ 2 = 1 - (-cos θ) ^ 2 := by linarith
  obtain ⟨-, -, hD, -⟩ := numeric_core (by linarith) ha1.le hL0.le hs hsa
    (by linarith)
  -- the linearized moment equations
  have hdet := momentPivotO_icc θ hθ (φ, ψ, lam) ⟨hφ0, hψ1, hψ2, hmatch⟩ hψ
  have hl : (φ, ψ, lam).2.2 ≠ 0 := by simp only; linarith
  have hφs : sin (φ, ψ, lam).1 ≠ 0 := hsφ0.ne'
  obtain ⟨e1, e2⟩ := momDir_eqs hdet
  rw [crossK_eq hW hl hφs]
  set DI := fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) with hDI
  set DR := fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) with hDR
  set uL := (momDir DI DR).2.1 with huL
  set vL := (momDir DI DR).2.2 with hvL
  have hI1 : DI (1, 0, 0) = Yw θ u v L * sin L := by rw [hDI, hsig]; exact fderiv_MIw_L θ _
  have hI2 : DI (0, 1, 0) = -(Iuw θ L / (2 * sin θ)) := by
    rw [hDI, hsig]; exact fderiv_MIw_u hsne _
  have hI3 : DI (0, 0, 1) = Ivw θ L := by rw [hDI, hsig]; exact fderiv_MIw_v hsne _
  have hR1 : DR (1, 0, 0) = Yw θ u v L * cos L := by rw [hDR, hsig]; exact fderiv_MRw_L θ _
  have hR2 : DR (0, 1, 0) = -(Juw θ L / (2 * sin θ)) - sin θ := by
    rw [hDR, hsig]; exact fderiv_MRw_u hsne _
  have hR3 : DR (0, 0, 1) = Jvw θ L := by rw [hDR, hsig]; exact fderiv_MRw_v hsne _
  have hYw : Yw θ u v L = (g - τ) / sin θ - 1 := rfl
  rw [hI1, hI2, hI3, hYw] at e1
  rw [hR1, hR2, hR3, hYw] at e2
  have h1 : vL * Ivw θ L - uL / (2 * sin θ) * Iuw θ L = (1 - (g - τ) / sin θ) * sin L := by
    linear_combination e1
  have h2 : vL * Jvw θ L - uL / (2 * sin θ) * Juw θ L =
      (1 - (g - τ) / sin θ) * cos L + sin θ * uL := by
    linear_combination e2
  obtain ⟨hgs0, huL0, hr1, hr2, hZ, hvL0, hvb⟩ := lin_bounds (k := cos θ / sin θ)
    (gs := vL * exp (-(cos θ / sin θ) * L) - uL * Ew θ L / (2 * sin θ)) hs rfl (by linarith)
    ht1 hL0 hL1 hD (by linarith) h1 h2 rfl
  -- the crossing derivative
  rw [fderiv_Jw_φ hW, fderiv_Jw_L hW, fderiv_Jw_u hW, fderiv_Jw_v hW]
  simp only [jder_eq_jdA]
  rw [hsig]
  dsimp only
  have hκ : kappa3Sq θ * (4 * sin θ ^ 2) = 4 * cos θ ^ 2 - 1 := by
    unfold kappa3Sq; field_simp
  rw [cross_identity (s := sin θ) (c := cos θ) (τ := tan (θ / 2)) (κ := kappa3Sq θ)
    (C := C₀ θ (θ / 2 - φ - L)) (S := S₁ θ (θ / 2 - φ - L)) (f := fw θ u L) (g := gw θ u v L)
    hsne hC0.ne' hτ (by linarith) hκ (ThreePhaseMatch.C₀_sq_sub θ _) hroot]
  refine mul_ne_zero (neg_ne_zero.mpr hsne) (ne_of_gt ?_)
  unfold WA
  -- the bounds in the form of `W_pos`
  have hgseq : rexp (-(cos θ / sin θ) * L) * vL - Ew θ L * uL / (2 * sin θ) =
      vL * rexp (-(cos θ / sin θ) * L) - uL * Ew θ L / (2 * sin θ) := by ring
  rw [← hgseq] at hgs0 hr1 hr2 hZ hvb
  have e3 : 1 + cos θ / sin θ * L = 1 - -cos θ / sin θ * L := by ring
  rw [e3] at hr1
  have hCl' : 1 - (1 - 4 * (-cos θ) ^ 2) / (4 * sin θ ^ 2) * ξ ^ 2 / 2 ≤ C₀ θ ξ := by
    have : -kappa3Sq θ = (1 - 4 * (-cos θ) ^ 2) / (4 * sin θ ^ 2) := by unfold kappa3Sq; ring
    rw [← this]; exact hCl
  have hΦ : phiResp θ (φ, ψ, lam) uL vL * lam = sin (θ - φ) * uL - sin φ * vL := by
    unfold phiResp
    simp only
    field_simp
  have he0 : 0 ≤ cos θ + 1 / 2 := by linarith
  have hP1 : 1 ≤ 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) := by
    have : 0 ≤ (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) :=
      mul_nonneg he0 (by linarith)
    linarith
  have hP2 : 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) ≤ 2 - 2 * -cos θ := by
    have : (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) ≤ (cos θ + 1 / 2) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    linarith
  have heL1 : rexp (cos θ / sin θ * L) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le)
  exact W_pos (a := -cos θ) (e := cos θ + 1 / 2) hs hsa (by linarith) ha1.le (by ring) hC0 hC1
    hCl' hS0 hS1 hξ0.le hP1 hP2 hΦ hlam2 hlam3.le hsA hsφ0.le (sin_le hφ0.le) hgs0 huL0 hr1
    hr2 (by linarith) hZ hvL0 (by rw [neg_div]; exact hvb) (exp_pos _).le heL1 hgeo hφa hL0.le hL1

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotCrossing.lean (AngledSofa.ObtuseFive.obtuseSimple)
namespace AngledSofa.ObtuseFive
section
open Real Set AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ



/-- **`ObtuseSimple_icc`, with no hypothesis**: the Jacobian of the obtuse system is invertible at
every obtuse-type root with `ψ > θ/2` on `[π/2, θ₂)` (Section 16.4). -/
theorem obtuseSimple_icc : ObtuseSimple_icc :=
  obtuseSimple_of_icc phasePivotO_icc momentPivotO_icc crossingO_icc

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotIfaceO.lean (AngledSofa.ObtuseFive.crossingO_root)
namespace AngledSofa.ObtuseFive
section
open Real Set AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ



/-- The crossing derivative is nonzero at every obtuse-type root on `[π/2, θ₂)`
(Lemma 16.4.1, on the closed range `ψ ≥ θ/2`). -/
theorem crossingO_root_icc {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {c : E3}
    (hc : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) :
    crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
      (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)) ≠ 0 := by
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at hc
  have hW := Ico_sub_W_icc hθ
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_bounds_Ico_icc hθ
  have hsne : sin θ ≠ 0 := hs.ne'
  have hθ2 : θ < 2 := hθ.2.trans_lt FiveSofa.θ₂_lt_two
  have hcos0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_gt_three])
  have ha1 : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
  have hsc := sin_sq_add_cos_sq θ
  obtain ⟨hφ0, hψ1, hψ2, hmatch⟩ := hc
  set L := θ - ψ - φ with hLdef
  have hL0 : 0 < L := by rw [hLdef]; linarith
  have hL1 : L ≤ 1 := by rw [hLdef]; linarith
  set ξ := θ / 2 - φ - L with hξdef
  have hξ0 : 0 ≤ ξ := by rw [hξdef, hLdef]; linarith
  have hξ1 : ξ ≤ 1 := by rw [hξdef]; linarith
  set u := uOf θ φ lam with hu
  set v := vOf θ φ lam with hv
  have hsig : sig θ (φ, ψ, lam) = (L, u, v) := rfl
  set f := fw θ u L with hf
  set g := gw θ u v L with hg
  set τ := tan (θ / 2) with hτdef
  have hτ : τ * sin θ = 1 - cos θ := FiveSofa.tau_eq hsne
  -- the root data
  obtain ⟨hM, -⟩ := FiveSofa.momentSetup_obtuse_icc hθ ⟨hφ0, hψ1, hψ2, hmatch⟩
  obtain ⟨hlam2, hlam3⟩ := lamBounds_obtuse_icc hθ ⟨hφ0, hψ1, hψ2, hmatch⟩
  have hXL : FiveSofa.Xa θ φ lam L = (f - τ) / sin θ := by
    simp only [FiveSofa.Xa, fMid_shift hsne]; rfl
  have hYL : FiveSofa.Moments.pw L (FiveSofa.Y₁a θ φ lam) (FiveSofa.Y₂o θ φ ψ lam) L =
      (g - τ) / sin θ := by
    rw [FiveSofa.Moments.MomentSetup.pw_of_le le_rfl]
    simp only [FiveSofa.Y₁a, gII_shift hsne]; rfl
  have hU0 : 0 ≤ (f - τ) / sin θ := hXL ▸ hM.X_nonneg hL0.le
  have hV1 : (g - τ) / sin θ < 1 := hYL ▸ hM.V_lt_one
  have hV0 : 2 / 3 < (g - τ) / sin θ := hYL ▸ hM.V_gt
  have hu0 : 0 < u := hM.u_pos
  -- the junction
  have hroot : (f - g) * sin θ * C₀ θ ξ +
      S₁ θ ξ * ((cos θ + 1 / 2) * (f + g) + τ - sin θ) = 0 := by
    have e1 : θ - ψ = φ + L := by rw [hLdef]; ring
    have e2 : ψ - θ / 2 = ξ := by rw [hξdef, hLdef]; ring
    have h := hmatch.1
    rw [e1, e2, fMid_shift hsne, gII_shift hsne] at h
    exact h
  obtain ⟨hC0, hC1, hCl, hS0, hS1⟩ := C₀_S₁_bounds hW hξ0 hξ1
  have hP0 : 0 < 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) := by
    have : 0 ≤ (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hUV : (f - τ) / sin θ ≤ (g - τ) / sin θ :=
    U_le_V hs hC0 hS0 hP0 hτ (by linarith) (by
      have e1 : sin θ * ((f - τ) / sin θ) + τ = f := by field_simp; ring
      have e2 : sin θ * ((g - τ) / sin θ) + τ = g := by field_simp; ring
      rw [e1, e2]; exact hroot)
  -- the phase angle
  have hφ2 : φ < θ / 2 := by linarith
  have hsφ0 : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_gt_three])
  have hlamsin : sin θ * lam * sin φ = sin θ ^ 2 * u + (1 - cos φ) / 2 - cos θ := by
    rw [hu]
    unfold uOf fI
    have := FiveSofa.tau_eq hsne
    field_simp
    linear_combination 2 * this
  have hφa : 4 * -cos θ / (11 * sin θ) ≤ φ := by
    have h1 : -cos θ ≤ sin θ * lam * sin φ := by
      rw [hlamsin]
      have := mul_pos (pow_pos hs 2) hu0
      linarith [cos_le_one φ]
    have h2 : sin θ * lam * sin φ ≤ sin θ * (11 / 4) * sin φ := by
      have := mul_le_mul_of_nonneg_left hlam3.le hs.le
      exact mul_le_mul_of_nonneg_right this hsφ0.le
    have h3 : 4 * -cos θ / (11 * sin θ) ≤ sin φ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact h3.trans (sin_le hφ0.le)
  have hsA : 7 / 10 ≤ sin (θ - φ) := sin_ge_seven_tenths (by linarith [hθ.1]) (by linarith)
  have hgeo : φ + L + ξ ≤ TB (-cos θ / sin θ) := by
    have := sub_pi_div_two_le hθ.1 (by linarith [pi_gt_three])
    have e : φ + L + ξ = θ / 2 := by rw [hξdef]; ring
    rw [e, TB]
    linarith
  have hsa : sin θ ^ 2 = 1 - (-cos θ) ^ 2 := by linarith
  obtain ⟨-, -, hD, -⟩ := numeric_core (by linarith) ha1.le hL0.le hs hsa
    (by linarith)
  -- the linearized moment equations
  have hdet : momDet (fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam))) (fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam))) ≠ 0 :=
    (momDet_pos hs ht0 ht1 hs2 hL0 hL1).ne'
  have hl : (φ, ψ, lam).2.2 ≠ 0 := by simp only; linarith
  have hφs : sin (φ, ψ, lam).1 ≠ 0 := hsφ0.ne'
  obtain ⟨e1, e2⟩ := momDir_eqs hdet
  rw [crossK_eq hW hl hφs]
  set DI := fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) with hDI
  set DR := fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) with hDR
  set uL := (momDir DI DR).2.1 with huL
  set vL := (momDir DI DR).2.2 with hvL
  have hI1 : DI (1, 0, 0) = Yw θ u v L * sin L := by rw [hDI, hsig]; exact fderiv_MIw_L θ _
  have hI2 : DI (0, 1, 0) = -(Iuw θ L / (2 * sin θ)) := by
    rw [hDI, hsig]; exact fderiv_MIw_u hsne _
  have hI3 : DI (0, 0, 1) = Ivw θ L := by rw [hDI, hsig]; exact fderiv_MIw_v hsne _
  have hR1 : DR (1, 0, 0) = Yw θ u v L * cos L := by rw [hDR, hsig]; exact fderiv_MRw_L θ _
  have hR2 : DR (0, 1, 0) = -(Juw θ L / (2 * sin θ)) - sin θ := by
    rw [hDR, hsig]; exact fderiv_MRw_u hsne _
  have hR3 : DR (0, 0, 1) = Jvw θ L := by rw [hDR, hsig]; exact fderiv_MRw_v hsne _
  have hYw : Yw θ u v L = (g - τ) / sin θ - 1 := rfl
  rw [hI1, hI2, hI3, hYw] at e1
  rw [hR1, hR2, hR3, hYw] at e2
  have h1 : vL * Ivw θ L - uL / (2 * sin θ) * Iuw θ L = (1 - (g - τ) / sin θ) * sin L := by
    linear_combination e1
  have h2 : vL * Jvw θ L - uL / (2 * sin θ) * Juw θ L =
      (1 - (g - τ) / sin θ) * cos L + sin θ * uL := by
    linear_combination e2
  obtain ⟨hgs0, huL0, hr1, hr2, hZ, hvL0, hvb⟩ := lin_bounds (k := cos θ / sin θ)
    (gs := vL * exp (-(cos θ / sin θ) * L) - uL * Ew θ L / (2 * sin θ)) hs rfl (by linarith)
    ht1 hL0 hL1 hD (by linarith) h1 h2 rfl
  -- the crossing derivative
  rw [fderiv_Jw_φ hW, fderiv_Jw_L hW, fderiv_Jw_u hW, fderiv_Jw_v hW]
  simp only [jder_eq_jdA]
  rw [hsig]
  dsimp only
  have hκ : kappa3Sq θ * (4 * sin θ ^ 2) = 4 * cos θ ^ 2 - 1 := by
    unfold kappa3Sq; field_simp
  rw [cross_identity (s := sin θ) (c := cos θ) (τ := tan (θ / 2)) (κ := kappa3Sq θ)
    (C := C₀ θ (θ / 2 - φ - L)) (S := S₁ θ (θ / 2 - φ - L)) (f := fw θ u L) (g := gw θ u v L)
    hsne hC0.ne' hτ (by linarith) hκ (ThreePhaseMatch.C₀_sq_sub θ _) hroot]
  refine mul_ne_zero (neg_ne_zero.mpr hsne) (ne_of_gt ?_)
  unfold WA
  -- the bounds in the form of `W_pos`
  have hgseq : rexp (-(cos θ / sin θ) * L) * vL - Ew θ L * uL / (2 * sin θ) =
      vL * rexp (-(cos θ / sin θ) * L) - uL * Ew θ L / (2 * sin θ) := by ring
  rw [← hgseq] at hgs0 hr1 hr2 hZ hvb
  have e3 : 1 + cos θ / sin θ * L = 1 - -cos θ / sin θ * L := by ring
  rw [e3] at hr1
  have hCl' : 1 - (1 - 4 * (-cos θ) ^ 2) / (4 * sin θ ^ 2) * ξ ^ 2 / 2 ≤ C₀ θ ξ := by
    have : -kappa3Sq θ = (1 - 4 * (-cos θ) ^ 2) / (4 * sin θ ^ 2) := by unfold kappa3Sq; ring
    rw [← this]; exact hCl
  have hΦ : phiResp θ (φ, ψ, lam) uL vL * lam = sin (θ - φ) * uL - sin φ * vL := by
    unfold phiResp
    simp only
    field_simp
  have he0 : 0 ≤ cos θ + 1 / 2 := by linarith
  have hP1 : 1 ≤ 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) := by
    have : 0 ≤ (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) :=
      mul_nonneg he0 (by linarith)
    linarith
  have hP2 : 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) ≤ 2 - 2 * -cos θ := by
    have : (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) ≤ (cos θ + 1 / 2) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    linarith
  have heL1 : rexp (cos θ / sin θ * L) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le)
  exact W_pos (a := -cos θ) (e := cos θ + 1 / 2) hs hsa (by linarith) ha1.le (by ring) hC0 hC1
    hCl' hS0 hS1 hξ0 hP1 hP2 hΦ hlam2 hlam3.le hsA hsφ0.le (sin_le hφ0.le) hgs0 huL0 hr1
    hr2 (by linarith) hZ hvL0 (by rw [neg_div]; exact hvb) (exp_pos _).le heL1 hgeo hφa hL0.le hL1

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotIfaceO.lean (AngledSofa.ObtuseFive.obtuseDet_root)
namespace AngledSofa.ObtuseFive
section
open Real Set AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ



/-- **The obtuse Jacobian is invertible at every obtuse-type root on `[π/2, θ₂)`**, including
`ψ = θ/2`. -/
theorem obtuseDet_root_icc {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {c : E3}
    (hc : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) :
    LinearMap.det (partialC PhiO (θ, c) : E3 →ₗ[ℝ] E3) ≠ 0 := by
  have hW := Ico_sub_W_icc hθ
  have hs := (sin_pos_W hW).ne'
  have hl : c.2.2 ≠ 0 := by linarith [(lamBounds_obtuse_icc hθ hc).1]
  have hφ : sin c.1 ≠ 0 := by
    have h1 := hc.1
    have h2 : c.1 < π := by
      linarith [hc.2.1, hc.2.2.1, hθ.2.trans_lt FiveSofa.θ₂_lt_two, pi_gt_three]
    exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  obtain ⟨hs0, ht0, ht1, hs2⟩ := trig_bounds_Ico_icc hθ
  have hL0 : 0 < (sig θ c).1 := by simp only [sig]; linarith [hc.2.2.1]
  have hL1 : (sig θ c).1 ≤ 1 := by
    simp only [sig]; linarith [hc.1, hc.2.1, hθ.2, FiveSofa.θ₂_lt_two]
  exact det_ne_zero_of_pivots (partialC_PhiO_apply hW c)
    (det_ne_zero_of_injective (sig_injective hs hl hφ)) (momDet_pos hs0 ht0 ht1 hs2 hL0 hL1).ne'
    (crossingO_root_icc hθ hc)

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotIface5.lean (AngledSofa.ObtuseFive.deltaI_of_interface)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "P" => ℝ × ℝ × ℝ × ℝ
local notation "E3" => ℝ × ℝ × ℝ



/-- At a root on the interface, `Δ(p₀) = 0`. -/
theorem deltaI_of_interface_icc {θ : ℝ} {c : E3} (hθ : θ ∈ Icc (π / 2) θ₂)
    (h : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) (he : c.2.1 = θ / 2) : DeltaI (θ, c) = 0 := by
  have hG := congrArg Prod.fst (phiG_of_interface_icc hθ h he)
  simp only [PhiG, Prod.fst_zero] at hG
  rw [JG_eq] at hG
  exact (mul_eq_zero.mp hG).resolve_left (exp_pos _).ne'

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotIface5.lean (AngledSofa.ObtuseFive.InterfaceSlopeO)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "P" => ℝ × ℝ × ℝ × ℝ
local notation "E3" => ℝ × ℝ × ℝ



/-- **Regularity at the switch, the inequality** (Section 16.4.3: "`d(L - M)/dk < 0`"): at every
root on the interface `ψ = θ/2` over `[π/2, θ₂)`, the `ψ`-slope of the implicit curve of the
obtuse system exceeds the slope `1/2` of the interface. This is the last conjunct of
`InterfaceTransversal'_icc`, kept open here. -/
def InterfaceSlopeO_icc : Prop :=
  ∀ θ₀ ∈ Icc (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    1 / 2 < psiSlope PhiO (θ₀, c₀)

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotIface5.lean (AngledSofa.ObtuseFive.interface_regular)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "P" => ℝ × ℝ × ℝ × ℝ
local notation "E3" => ℝ × ℝ × ℝ



/-- The first three conjuncts of `InterfaceTransversal'_icc`, proved. -/
theorem interface_regular_icc {θ₀ : ℝ} (hθ : θ₀ ∈ Icc (π / 2) θ₂) {c₀ : E3}
    (hr : ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2) (he : c₀.2.1 = θ₀ / 2) :
    LinearMap.det (partialC PhiG (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    LinearMap.det (partialC PhiO (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    psiSlope PhiG (θ₀, c₀) = psiSlope PhiO (θ₀, c₀) := by
  have hW := Ico_sub_W_icc hθ
  have h0 := deltaI_of_interface_icc hθ hr he
  have hO := obtuseDet_root_icc hθ hr
  have hOi := isInvertible_of_det_ne hO
  have key : ∀ v : P, fderiv ℝ PhiG (θ₀, c₀) v = Bif (θ₀, c₀) (fderiv ℝ PhiO (θ₀, c₀) v) :=
    fderiv_PhiG_apply (p0 := (θ₀, c₀)) hW he h0
  have keyC : ∀ y : E3, partialC PhiG (θ₀, c₀) y = Bif (θ₀, c₀) (partialC PhiO (θ₀, c₀) y) :=
    fun y => key _
  have hinj : Function.Injective (partialC PhiG (θ₀, c₀)) := by
    intro y1 y2 h
    rw [keyC, keyC] at h
    have h' := Bif_injective (p0 := (θ₀, c₀)) hW h
    rw [← hOi.inverse_apply_self y1, h', hOi.inverse_apply_self]
  have hGd := det_ne_zero_of_injective hinj
  have hGi := isInvertible_of_det_ne hGd
  refine ⟨hGd, hO, ?_⟩
  unfold psiSlope
  set w := (fderiv ℝ PhiO (θ₀, c₀) ∘L ContinuousLinearMap.inl ℝ ℝ E3) 1
  set y := (partialC PhiO (θ₀, c₀)).inverse w
  have hy : partialC PhiG (θ₀, c₀) y =
      (fderiv ℝ PhiG (θ₀, c₀) ∘L ContinuousLinearMap.inl ℝ ℝ E3) 1 := by
    rw [keyC, hOi.self_apply_inverse]
    exact (key _).symm
  rw [← hy, hGi.inverse_apply_self]

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotIface5.lean (AngledSofa.ObtuseFive.interfaceTransversal'_of_slope)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase
local notation "P" => ℝ × ℝ × ℝ × ℝ
local notation "E3" => ℝ × ℝ × ℝ



/-- **`InterfaceTransversal'_icc` from the slope inequality**: everything except
`1/2 < ψ'` is proved (`interface_regular_icc`). -/
theorem interfaceTransversal'_of_slope_icc (h : InterfaceSlopeO_icc) : InterfaceTransversal'_icc :=
  fun θ₀ hθ c₀ hr he =>
    let ⟨h1, h2, h3⟩ := interface_regular_icc hθ hr he
    ⟨h1, h2, h3, h θ₀ hθ c₀ hr he⟩

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotSlope1.lean (AngledSofa.ObtuseFive.slopeO_signs)
namespace AngledSofa.ObtuseFive
section
open Real Set AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ



/-- **Signs at an obtuse-type root**: `crossK < 0` (Lemma 16.4.1, `S_L > 0`, with the sign) and
`1 + Φ_L > 0` (Lemma 16.2.3). The proof of the first is that of `crossingO_root_icc`. For the second,
`v_L Iv = Z sin L + u_L Iu/(2s)` by the sine moment, with `Iv ≥ 1 - cos L`, `Iu ≤ M_L (1 - cos L)`,
`Z (1 - cos L) ≤ L - sin L` (`Z ≤ m_L`) and `λ ≥ 2`. -/
theorem slopeO_signs_icc {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {c : E3}
    (hc : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) :
    crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
      (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)) < 0 ∧
    0 < 1 + phiResp θ c (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.1
      (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.2 := by
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at hc
  have hW := Ico_sub_W_icc hθ
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_bounds_Ico_icc hθ
  have hsne : sin θ ≠ 0 := hs.ne'
  have hθ2 : θ < 2 := hθ.2.trans_lt FiveSofa.θ₂_lt_two
  have hcos0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_gt_three])
  have ha1 : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
  have hsc := sin_sq_add_cos_sq θ
  obtain ⟨hφ0, hψ1, hψ2, hmatch⟩ := hc
  set L := θ - ψ - φ with hLdef
  have hL0 : 0 < L := by rw [hLdef]; linarith
  have hL1 : L ≤ 1 := by rw [hLdef]; linarith
  set ξ := θ / 2 - φ - L with hξdef
  have hξ0 : 0 ≤ ξ := by rw [hξdef, hLdef]; linarith
  have hξ1 : ξ ≤ 1 := by rw [hξdef]; linarith
  set u := uOf θ φ lam with hu
  set v := vOf θ φ lam with hv
  have hsig : sig θ (φ, ψ, lam) = (L, u, v) := rfl
  set f := fw θ u L with hf
  set g := gw θ u v L with hg
  set τ := tan (θ / 2) with hτdef
  have hτ : τ * sin θ = 1 - cos θ := FiveSofa.tau_eq hsne
  -- the root data
  obtain ⟨hM, -⟩ := FiveSofa.momentSetup_obtuse_icc hθ ⟨hφ0, hψ1, hψ2, hmatch⟩
  obtain ⟨hlam2, hlam3⟩ := lamBounds_obtuse_icc hθ ⟨hφ0, hψ1, hψ2, hmatch⟩
  have hXL : FiveSofa.Xa θ φ lam L = (f - τ) / sin θ := by
    simp only [FiveSofa.Xa, fMid_shift hsne]; rfl
  have hYL : FiveSofa.Moments.pw L (FiveSofa.Y₁a θ φ lam) (FiveSofa.Y₂o θ φ ψ lam) L =
      (g - τ) / sin θ := by
    rw [FiveSofa.Moments.MomentSetup.pw_of_le le_rfl]
    simp only [FiveSofa.Y₁a, gII_shift hsne]; rfl
  have hU0 : 0 ≤ (f - τ) / sin θ := hXL ▸ hM.X_nonneg hL0.le
  have hV1 : (g - τ) / sin θ < 1 := hYL ▸ hM.V_lt_one
  have hV0 : 2 / 3 < (g - τ) / sin θ := hYL ▸ hM.V_gt
  have hu0 : 0 < u := hM.u_pos
  -- the junction
  have hroot : (f - g) * sin θ * C₀ θ ξ +
      S₁ θ ξ * ((cos θ + 1 / 2) * (f + g) + τ - sin θ) = 0 := by
    have e1 : θ - ψ = φ + L := by rw [hLdef]; ring
    have e2 : ψ - θ / 2 = ξ := by rw [hξdef, hLdef]; ring
    have h := hmatch.1
    rw [e1, e2, fMid_shift hsne, gII_shift hsne] at h
    exact h
  obtain ⟨hC0, hC1, hCl, hS0, hS1⟩ := C₀_S₁_bounds hW hξ0 hξ1
  have hP0 : 0 < 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) := by
    have : 0 ≤ (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hUV : (f - τ) / sin θ ≤ (g - τ) / sin θ :=
    U_le_V hs hC0 hS0 hP0 hτ (by linarith) (by
      have e1 : sin θ * ((f - τ) / sin θ) + τ = f := by field_simp; ring
      have e2 : sin θ * ((g - τ) / sin θ) + τ = g := by field_simp; ring
      rw [e1, e2]; exact hroot)
  -- the phase angle
  have hφ2 : φ < θ / 2 := by linarith
  have hsφ0 : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_gt_three])
  have hlamsin : sin θ * lam * sin φ = sin θ ^ 2 * u + (1 - cos φ) / 2 - cos θ := by
    rw [hu]
    unfold uOf fI
    have := FiveSofa.tau_eq hsne
    field_simp
    linear_combination 2 * this
  have hφa : 4 * -cos θ / (11 * sin θ) ≤ φ := by
    have h1 : -cos θ ≤ sin θ * lam * sin φ := by
      rw [hlamsin]
      have := mul_pos (pow_pos hs 2) hu0
      linarith [cos_le_one φ]
    have h2 : sin θ * lam * sin φ ≤ sin θ * (11 / 4) * sin φ := by
      have := mul_le_mul_of_nonneg_left hlam3.le hs.le
      exact mul_le_mul_of_nonneg_right this hsφ0.le
    have h3 : 4 * -cos θ / (11 * sin θ) ≤ sin φ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact h3.trans (sin_le hφ0.le)
  have hsA : 7 / 10 ≤ sin (θ - φ) := sin_ge_seven_tenths (by linarith [hθ.1]) (by linarith)
  have hgeo : φ + L + ξ ≤ TB (-cos θ / sin θ) := by
    have := sub_pi_div_two_le hθ.1 (by linarith [pi_gt_three])
    have e : φ + L + ξ = θ / 2 := by rw [hξdef]; ring
    rw [e, TB]
    linarith
  have hsa : sin θ ^ 2 = 1 - (-cos θ) ^ 2 := by linarith
  obtain ⟨-, -, hD, -⟩ := numeric_core (by linarith) ha1.le hL0.le hs hsa
    (by linarith)
  -- the linearized moment equations
  have hdet : momDet (fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam))) (fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam))) ≠ 0 :=
    (momDet_pos hs ht0 ht1 hs2 hL0 hL1).ne'
  have hl : (φ, ψ, lam).2.2 ≠ 0 := by simp only; linarith
  have hφs : sin (φ, ψ, lam).1 ≠ 0 := hsφ0.ne'
  obtain ⟨e1, e2⟩ := momDir_eqs hdet
  rw [crossK_eq hW hl hφs]
  set DI := fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) with hDI
  set DR := fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) with hDR
  set uL := (momDir DI DR).2.1 with huL
  set vL := (momDir DI DR).2.2 with hvL
  have hI1 : DI (1, 0, 0) = Yw θ u v L * sin L := by rw [hDI, hsig]; exact fderiv_MIw_L θ _
  have hI2 : DI (0, 1, 0) = -(Iuw θ L / (2 * sin θ)) := by
    rw [hDI, hsig]; exact fderiv_MIw_u hsne _
  have hI3 : DI (0, 0, 1) = Ivw θ L := by rw [hDI, hsig]; exact fderiv_MIw_v hsne _
  have hR1 : DR (1, 0, 0) = Yw θ u v L * cos L := by rw [hDR, hsig]; exact fderiv_MRw_L θ _
  have hR2 : DR (0, 1, 0) = -(Juw θ L / (2 * sin θ)) - sin θ := by
    rw [hDR, hsig]; exact fderiv_MRw_u hsne _
  have hR3 : DR (0, 0, 1) = Jvw θ L := by rw [hDR, hsig]; exact fderiv_MRw_v hsne _
  have hYw : Yw θ u v L = (g - τ) / sin θ - 1 := rfl
  rw [hI1, hI2, hI3, hYw] at e1
  rw [hR1, hR2, hR3, hYw] at e2
  have h1 : vL * Ivw θ L - uL / (2 * sin θ) * Iuw θ L = (1 - (g - τ) / sin θ) * sin L := by
    linear_combination e1
  have h2 : vL * Jvw θ L - uL / (2 * sin θ) * Juw θ L =
      (1 - (g - τ) / sin θ) * cos L + sin θ * uL := by
    linear_combination e2
  obtain ⟨hgs0, huL0, hr1, hr2, hZ, hvL0, hvb⟩ := lin_bounds (k := cos θ / sin θ)
    (gs := vL * exp (-(cos θ / sin θ) * L) - uL * Ew θ L / (2 * sin θ)) hs rfl (by linarith)
    ht1 hL0 hL1 hD (by linarith) h1 h2 rfl
  -- the phase response: `1 + Φ_L > 0`
  have hPhi : 0 < 1 + phiResp θ (φ, ψ, lam) uL vL := by
    have hCpos : 0 < 1 - cos L := by
      have := slopeO_cos_ge hL0 hL1
      have : 0 < L ^ 2 := by positivity
      linarith
    have hZm : 1 - (g - τ) / sin θ ≤ FiveSofa.Moments.mL L := hYL ▸ hM.one_sub_V_le
    have hmL : FiveSofa.Moments.mL L * (1 - cos L) = L - sin L := slopeO_mL_mul hCpos
    have hZC : (1 - (g - τ) / sin θ) * (1 - cos L) ≤ L ^ 3 / 6 := by
      have := mul_le_mul_of_nonneg_right hZm hCpos.le
      linarith [sin_ge_sub_cube hL0.le]
    have hIv := slopeO_Ivw_ge hs ht0 hL0 hL1
    have hIvpos : 0 < Ivw θ L := lt_of_lt_of_le hCpos hIv
    obtain ⟨hIu0, hIu⟩ := slopeO_Iuw_le hs ht0 ht1 hL0 hL1
    have hlam0 : 0 < lam := by linarith
    have key := slopeO_phi_alg (s := sin θ) (vL := vL) (lam := lam) (slopeO_s_gt hs hs2) hL0 hL1 (slopeO_cos_ge hL0 hL1)
      (sin_le hL0.le) hIv hIu0 hIu (slopeO_MB_le ht0 ht1 hL0 hL1) hZC (by linarith)
      hsφ0.le (sin_le_one φ) hsA hlam2 huL0 (by linear_combination h1)
    have e : 1 + phiResp θ (φ, ψ, lam) uL vL =
        (lam * Ivw θ L + sin (θ - φ) * uL * Ivw θ L - sin φ * (vL * Ivw θ L)) /
          (lam * Ivw θ L) := by
      unfold phiResp; simp only; field_simp; ring
    rw [e]
    exact div_pos key (mul_pos hlam0 hIvpos)
  refine ⟨?_, hPhi⟩
  -- the crossing derivative
  rw [fderiv_Jw_φ hW, fderiv_Jw_L hW, fderiv_Jw_u hW, fderiv_Jw_v hW]
  simp only [jder_eq_jdA]
  rw [hsig]
  dsimp only
  have hκ : kappa3Sq θ * (4 * sin θ ^ 2) = 4 * cos θ ^ 2 - 1 := by
    unfold kappa3Sq; field_simp
  rw [cross_identity (s := sin θ) (c := cos θ) (τ := tan (θ / 2)) (κ := kappa3Sq θ)
    (C := C₀ θ (θ / 2 - φ - L)) (S := S₁ θ (θ / 2 - φ - L)) (f := fw θ u L) (g := gw θ u v L)
    hsne hC0.ne' hτ (by linarith) hκ (ThreePhaseMatch.C₀_sq_sub θ _) hroot]
  refine mul_neg_of_neg_of_pos (neg_neg_of_pos hs) ?_
  unfold WA
  -- the bounds in the form of `W_pos`
  have hgseq : rexp (-(cos θ / sin θ) * L) * vL - Ew θ L * uL / (2 * sin θ) =
      vL * rexp (-(cos θ / sin θ) * L) - uL * Ew θ L / (2 * sin θ) := by ring
  rw [← hgseq] at hgs0 hr1 hr2 hZ hvb
  have e3 : 1 + cos θ / sin θ * L = 1 - -cos θ / sin θ * L := by ring
  rw [e3] at hr1
  have hCl' : 1 - (1 - 4 * (-cos θ) ^ 2) / (4 * sin θ ^ 2) * ξ ^ 2 / 2 ≤ C₀ θ ξ := by
    have : -kappa3Sq θ = (1 - 4 * (-cos θ) ^ 2) / (4 * sin θ ^ 2) := by unfold kappa3Sq; ring
    rw [← this]; exact hCl
  have hΦ : phiResp θ (φ, ψ, lam) uL vL * lam = sin (θ - φ) * uL - sin φ * vL := by
    unfold phiResp
    simp only
    field_simp
  have he0 : 0 ≤ cos θ + 1 / 2 := by linarith
  have hP1 : 1 ≤ 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) := by
    have : 0 ≤ (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) :=
      mul_nonneg he0 (by linarith)
    linarith
  have hP2 : 1 + (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) ≤ 2 - 2 * -cos θ := by
    have : (cos θ + 1 / 2) * ((f - τ) / sin θ + (g - τ) / sin θ) ≤ (cos θ + 1 / 2) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    linarith
  have heL1 : rexp (cos θ / sin θ * L) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le)
  exact W_pos (a := -cos θ) (e := cos θ + 1 / 2) hs hsa (by linarith) ha1.le (by ring) hC0 hC1
    hCl' hS0 hS1 hξ0 hP1 hP2 hΦ hlam2 hlam3.le hsA hsφ0.le (sin_le hφ0.le) hgs0 huL0 hr1
    hr2 (by linarith) hZ hvL0 (by rw [neg_div]; exact hvb) (exp_pos _).le heL1 hgeo hφa hL0.le hL1

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotSlope2.lean (AngledSofa.ObtuseFive.InterfaceGapCrossingO)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ



/-- **The crossing of the arm gap at the interface** (Lemma 16.3.1, first statement: "At every
zero of `Δ∗` its derivative with respect to `k` is positive"). At every root on the interface
`ψ = θ/2` over `[π/2, θ₂)`, the arm gap `Δ = f_mid(θ - ψ) - g_II(ψ)` (`DeltaI`) has negative
first variation along every direction `v = (1, δφ, 1/2, δλ)` tangent to the interface along which
both moments of the obtuse system vanish to first order. (`Δ∗ = -Δ/s`, `dk/dθ > 0`.) -/
def InterfaceGapCrossingO_icc : Prop :=
  ∀ θ₀ ∈ Icc (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    ∀ v : ℝ × E3, v.1 = 1 → v.2.2.1 = 1 / 2 →
      fderiv ℝ (fun p : ℝ × E3 => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2) (θ₀, c₀) v = 0 →
      fderiv ℝ (fun p : ℝ × E3 => momentRO p.1 p.2.1 p.2.2.1 p.2.2.2) (θ₀, c₀) v = 0 →
      fderiv ℝ DeltaI (θ₀, c₀) v < 0

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotSlope2.lean (AngledSofa.ObtuseFive.slopeO_dir)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ



/-- **The crossing direction**: at an obtuse-type root, the direction `δ` with
`dsig δ = (1, u_L, v_L)` has `∂_c Φ_O δ = (crossK, 0, 0)` and `δ_ψ = -1 - Φ_L`. -/
theorem slopeO_dir_icc {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {c : E3}
    (hc : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) :
    ∃ δ : E3, partialC PhiO (θ, c) δ =
        (crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
          (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)), 0, 0) ∧
      δ.2.1 = -1 - phiResp θ c
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.1
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.2 := by
  have hW := Ico_sub_W_icc hθ
  have hs := (sin_pos_W hW).ne'
  have hl : c.2.2 ≠ 0 := by linarith [(lamBounds_obtuse_icc hθ hc).1]
  have hφ : sin c.1 ≠ 0 := by
    have h1 := hc.1
    have h2 : c.1 < π := by
      linarith [hc.2.1, hc.2.2.1, hθ.2.trans_lt FiveSofa.θ₂_lt_two, pi_gt_three]
    exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  obtain ⟨hs0, ht0, ht1, hs2⟩ := trig_bounds_Ico_icc hθ
  have hL0 : 0 < (sig θ c).1 := by simp only [sig]; linarith [hc.2.2.1]
  have hL1 : (sig θ c).1 ≤ 1 := by
    simp only [sig]; linarith [hc.1, hc.2.1, hθ.2, FiveSofa.θ₂_lt_two]
  have hdet := (momDet_pos hs0 ht0 ht1 hs2 hL0 hL1).ne'
  have ha := isInvertible_of_det_ne (det_ne_zero_of_injective (sig_injective hs hl hφ))
  set DI := fderiv ℝ (MIw θ) (sig θ c) with hDI
  set DR := fderiv ℝ (MRw θ) (sig θ c) with hDR
  set m := momDir DI DR with hm
  have hm3 : m = (1, m.2.1, m.2.2) := rfl
  set δ := (fderiv ℝ (sig θ) c).inverse m with hδ
  have hsd : fderiv ℝ (sig θ) c δ = m := ha.self_apply_inverse m
  obtain ⟨e1, e2⟩ := momDir_eqs hdet
  refine ⟨δ, ?_, ?_⟩
  · rw [partialC_PhiO_apply hW c δ, hsd]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      rw [hm3, clm_apply3, one_mul]
      exact e1
    · simp only
      rw [hm3, clm_apply3, one_mul]
      exact e2
  · have h1 := congrArg Prod.fst hsd
    rw [fderiv_sig_apply] at h1
    have h2 : δ.1 = phiResp θ c m.2.1 m.2.2 := by
      rw [hδ, hm3]
      exact inverse_sig_apply_fst hs hl hφ _ _
    have h3 : m.1 = 1 := rfl
    rw [h3] at h1
    simp only at h1
    linarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotSlope2.lean (AngledSofa.ObtuseFive.interfaceSlopeO_of_gap)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ



/-- **`InterfaceSlopeO_icc` from the crossing of the arm gap** (Section 16.4.3,
`d(L - M)/dk = -(dΔ∗/dk)/∂_L R_O < 0`). -/
theorem interfaceSlopeO_of_gap_icc (h : InterfaceGapCrossingO_icc) : InterfaceSlopeO_icc := by
  intro θ₀ hθ c₀ hr he
  have hW := Ico_sub_W_icc hθ
  have hs := sin_pos_W hW
  have h0 := deltaI_of_interface_icc hθ hr he
  have hOi := isInvertible_of_det_ne (obtuseDet_root_icc hθ hr)
  obtain ⟨hK, hΦ⟩ := slopeO_signs_icc hθ hr
  obtain ⟨δ, hδA, hδψ⟩ := slopeO_dir_icc hθ hr
  set K := crossK (fderiv ℝ (sig θ₀) c₀) (fderiv ℝ (Jw θ₀) (c₀.1, sig θ₀ c₀))
    (fderiv ℝ (MIw θ₀) (sig θ₀ c₀)) (fderiv ℝ (MRw θ₀) (sig θ₀ c₀)) with hKdef
  set Φ := phiResp θ₀ c₀
    (momDir (fderiv ℝ (MIw θ₀) (sig θ₀ c₀)) (fderiv ℝ (MRw θ₀) (sig θ₀ c₀))).2.1
    (momDir (fderiv ℝ (MIw θ₀) (sig θ₀ c₀)) (fderiv ℝ (MRw θ₀) (sig θ₀ c₀))).2.2 with hΦdef
  -- the derivative of the obtuse system
  have hJ := hasFDerivAt_JOf (p0 := (θ₀, c₀)) hW he h0
  have hPO : HasFDerivAt PhiO _ (θ₀, c₀) := hJ.prodMk ((diffAt_of_SP contDiffOn_MIO hW).hasFDerivAt.prodMk
    (diffAt_of_SP contDiffOn_MRO hW).hasFDerivAt)
  set D := fderiv ℝ PhiO (θ₀, c₀) with hDdef
  have hD : ∀ v : ℝ × E3, D v = (sin θ₀ * fderiv ℝ DeltaI (θ₀, c₀) v,
      fderiv ℝ (fun p : ℝ × E3 => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2) (θ₀, c₀) v,
      fderiv ℝ (fun p : ℝ × E3 => momentRO p.1 p.2.1 p.2.2.1 p.2.2.2) (θ₀, c₀) v) := by
    intro v
    rw [hDdef, hPO.fderiv]
    simp only [ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul]
  have hA : ∀ z : E3, partialC PhiO (θ₀, c₀) z = D (0, z) := fun z => rfl
  unfold psiSlope
  set y := -((partialC PhiO (θ₀, c₀)).inverse
    ((fderiv ℝ PhiO (θ₀, c₀) ∘L ContinuousLinearMap.inl ℝ ℝ E3) 1)) with hy
  -- `(1, y)` is the implicit tangent
  have hDy : D (1, y) = 0 := by
    have e : ((1 : ℝ), y) = ((1 : ℝ), (0 : E3)) + ((0 : ℝ), y) := by simp
    rw [e, map_add, ← hA, hy, map_neg, hOi.self_apply_inverse]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hDdef]
    exact add_neg_cancel _
  -- the interface tangent
  have hΦ0 : (1 + Φ) ≠ 0 := hΦ.ne'
  set t := (y.2.1 - 1 / 2) / (1 + Φ) with ht
  set vI : ℝ × E3 := (1, y + t • δ) with hvI
  have hDv : D vI = t • ((K, 0, 0) : E3) := by
    have e : vI = ((1 : ℝ), y) + t • ((0 : ℝ), δ) := by
      rw [hvI]; ext <;> simp
    rw [e, map_add, map_smul, hDy, ← hA, hδA, zero_add]
  have hvψ : vI.2.2.1 = 1 / 2 := by
    rw [hvI]
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hδψ, ht]
    field_simp
    ring
  have hmI := congrArg (fun x : E3 => x.2.1) (hD vI)
  have hmR := congrArg (fun x : E3 => x.2.2) (hD vI)
  have hjJ := congrArg (fun x : E3 => x.1) (hD vI)
  rw [hDv] at hmI hmR hjJ
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero] at hmI hmR hjJ
  have hneg := h θ₀ hθ c₀ hr he vI rfl hvψ hmI.symm hmR.symm
  have htK : t * K < 0 := by rw [hjJ]; exact mul_neg_of_pos_of_neg hs hneg
  have ht0 : 0 < t := by
    by_contra hc
    have : 0 ≤ t * K := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hc) hK.le
    linarith
  have e : y.2.1 - 1 / 2 = t * (1 + Φ) := by rw [ht]; field_simp
  have := mul_pos ht0 hΦ
  linarith

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/ObtuseFive/PivotSlope2.lean (AngledSofa.ObtuseFive.interfaceTransversal'_of_gap)
namespace AngledSofa.ObtuseFive
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ



/-- **`InterfaceTransversal'_icc` from the crossing of the arm gap**: the single open input is
`InterfaceGapCrossingO_icc` (Lemma 16.3.1, first statement). -/
theorem interfaceTransversal'_of_gap_icc (h : InterfaceGapCrossingO_icc) : InterfaceTransversal'_icc :=
  interfaceTransversal'_of_slope_icc (interfaceSlopeO_of_gap_icc h)

end
end AngledSofa.ObtuseFive

-- copied from SofaProof/FiveSofa/L1621LemLen.lean (AngledSofa.FiveSofa.L1621.two_thirds_lt_L)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments AngledSofa.ObtuseFive
  AngledSofa.Obtuse.PatternI



/-- **`L > 2/3` at an interface root** (Section 16.3.2, `M > 2/3`). -/
theorem two_thirds_lt_L_icc {θ φ ψ lam : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂)
    (hr : ObtuseTypeRoot θ φ ψ lam) (he : ψ = θ / 2) : 2 / 3 < θ - ψ - φ := by
  obtain ⟨hs, hsa, ha0, ha1, hπ, hθ₁⟩ := trig_facts_icc hθ
  have hpi := pi_gt_d4
  have hM := (momentSetup_obtuse_icc hθ hr).1
  have hlam := (lamBounds_obtuse_icc hθ hr).1
  have hφ0 : 0 < φ := hr.1
  have hL0 := hM.L_pos
  set L := θ - ψ - φ with hL
  set u := (fI θ lam φ - tan (θ / 2)) / sin θ with hu
  set v := Y₁a θ φ lam 0 with hv
  have hv' : v = (gI θ lam φ - tan (θ / 2)) / sin θ := Y₁a_zero
  have hθ0 : 0 < θ := by linarith
  have hτ := tan_half_mul_sin_eq hθ0 hπ
  have E1 := phaseA1955 (lam := lam) (φ := φ) hs.ne' hτ
  have E2 := phaseB1955 (lam := lam) (φ := φ) hs.ne' hτ
  rw [← hu] at E1 E2
  rw [← hv'] at E2
  have hp := SetupO.p_le_sin hM
  rw [← hv] at hp
  have hu0 : 0 < u := hM.u_pos
  have hu6 : u < 1 / 6 := hM.u_lt
  have hsg : 0.93 ≤ sin θ := hM.s_ge
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  set s := sin θ with hsdef
  set a := -cos θ with hadef
  have hsL : 0 < sin L := sin_pos_of_pos_of_lt_pi hL0 (by linarith [hM.L_lt])
  have hsL1 : sin L ≤ 1 := sin_le_one L
  -- `v > 1` and `B ≥ 2s`
  have hsu : 0 < s * u := mul_pos hs hu0
  have hv1 : 0 < v - 1 := by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hsL.le
    linarith
  have hB : 2 * s ≤ s * (1 + v) - a * (s * u) := by
    have k1 : a * (s * u) ≤ a * ((v - 1) * sin L) := mul_le_mul_of_nonneg_left hp ha0
    have k2 : a * sin L ≤ s := by nlinarith
    have k3 : a * ((v - 1) * sin L) ≤ s * (v - 1) := by nlinarith
    nlinarith
  -- the half-angle relation `(a + s p) cos(Φ/2) = (B + sλ) sin(Φ/2)`
  have hφ2 : φ < θ / 2 := by rw [hL, he] at hL0; linarith
  set h := φ / 2 with hh
  have hh0 : 0 < h := by rw [hh]; linarith
  have hh1 : h < π / 4 := by rw [hh]; linarith
  have hsφ : sin φ = 2 * sin h * cos h := by rw [← sin_two_mul, hh]; ring_nf
  have hcφ : cos φ = 2 * cos h ^ 2 - 1 := by rw [← cos_two_mul, hh]; ring_nf
  have pyth := sin_sq_add_cos_sq h
  have hc0 : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsn0 : 0 < sin h := sin_pos_of_pos_of_lt_pi hh0 (by linarith)
  rw [hsφ, hcφ] at E1 E2
  have key : (a + s * (s * u)) * cos h = (s * (1 + v) - a * (s * u) + s * lam) * sin h := by
    linear_combination cos h * E1 - sin h * E2 + cos h * pyth
  -- `4 s Φ/2 ≤ a + s p`
  have k1 := half_bound_alg hs hsn0 hlam hB key
  have htan : h ≤ sin h / cos h := by rw [← tan_eq_sin_div_cos]; exact le_tan hh0.le (by linarith)
  have k2 : h * cos h ≤ sin h := by rwa [le_div_iff₀ hc0] at htan
  have k3 : 4 * s * h ≤ a + s * (s * u) := by
    have k4 : 4 * s * (h * cos h) ≤ 4 * s * sin h := mul_le_mul_of_nonneg_left k2 (by linarith)
    have : (4 * s * h) * cos h ≤ (a + s * (s * u)) * cos h := by linarith
    exact le_of_mul_le_mul_right this hc0
  -- `a ≤ θ - π/2`
  have hδa : a ≤ θ - π / 2 := by
    rw [hadef, ← sin_sub_pi_div_two]; exact sin_le (by linarith [hθ.1])
  have hφ : 2 * s * φ ≤ a + s * (s * u) := by
    have : φ = 2 * h := by rw [hh]; ring
    rw [this]; linarith
  rw [hL, he]
  exact len_final_alg hsg hs1 ha1 hu0 hu6 hδa hφ

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1631Red.lean (AngledSofa.FiveSofa.L1631.GainAtInterface)
namespace AngledSofa.FiveSofa.L1631
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The fixed-length gain at the interface** (proof of Lemma 16.3.1, first inequality of
(16.21), `Ḋ > rE max(0, ℓ̇∗)`). -/
def GainAtInterface_icc : Prop :=
  ∀ θ₀ ∈ Icc (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    ∀ v : P, v.1 = 1 → v.1 - v.2.2.1 - v.2.1 = 0 →
      fderiv ℝ momI (θ₀, c₀) v = 0 → fderiv ℝ momR (θ₀, c₀) v = 0 →
      rE (θ₀, c₀) * max 0 (1 - 2 * v.2.1) < fderiv ℝ gapD (θ₀, c₀) v

end
end AngledSofa.FiveSofa.L1631

-- copied from SofaProof/FiveSofa/L1631Red.lean (AngledSofa.FiveSofa.L1631.LossAtInterface)
namespace AngledSofa.FiveSofa.L1631
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The loss along the diagonal at the interface** (proof of Lemma 16.3.1, second inequality
of (16.21), `0 < -D_ν D ≤ rE D_ν 𝓛`, with `D_ν 𝓛 = 2(1 + Φ_L)`; only `D_ν D ≤ 0` is used). -/
def LossAtInterface_icc : Prop :=
  ∀ θ₀ ∈ Icc (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    ∀ w : P, w.1 = 0 → w.1 - w.2.2.1 - w.2.1 = 1 →
      fderiv ℝ momI (θ₀, c₀) w = 0 → fderiv ℝ momR (θ₀, c₀) w = 0 →
      fderiv ℝ gapD (θ₀, c₀) w ≤ 0 ∧ -fderiv ℝ gapD (θ₀, c₀) w ≤ rE (θ₀, c₀) * (2 * (1 + w.2.1))

end
end AngledSofa.FiveSofa.L1631

-- copied from SofaProof/FiveSofa/L1631Red.lean (AngledSofa.FiveSofa.L1631.l1631_dir)
namespace AngledSofa.FiveSofa.L1631
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- The crossing direction of `slopeO_dir_icc`, with both components of `δφ, δψ`. -/
theorem l1631_dir_icc {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {c : E3}
    (hc : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) :
    ∃ δ : E3, partialC PhiO (θ, c) δ =
        (crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
          (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)), 0, 0) ∧
      δ.1 = phiResp θ c
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.1
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.2 ∧
      -δ.2.1 - δ.1 = 1 := by
  have hW := Ico_sub_W_icc hθ
  have hs := (sin_pos_W hW).ne'
  have hl : c.2.2 ≠ 0 := by linarith [(lamBounds_obtuse_icc hθ hc).1]
  have hφ : sin c.1 ≠ 0 := by
    have h1 := hc.1
    have h2 : c.1 < π := by
      linarith [hc.2.1, hc.2.2.1, hθ.2.trans_lt FiveSofa.θ₂_lt_two, pi_gt_three]
    exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  obtain ⟨hs0, ht0, ht1, hs2⟩ := trig_bounds_Ico_icc hθ
  have hL0 : 0 < (sig θ c).1 := by simp only [sig]; linarith [hc.2.2.1]
  have hL1 : (sig θ c).1 ≤ 1 := by
    simp only [sig]; linarith [hc.1, hc.2.1, hθ.2, FiveSofa.θ₂_lt_two]
  have hdet := (momDet_pos hs0 ht0 ht1 hs2 hL0 hL1).ne'
  have ha := isInvertible_of_det_ne (det_ne_zero_of_injective (sig_injective hs hl hφ))
  set DI := fderiv ℝ (MIw θ) (sig θ c) with hDI
  set DR := fderiv ℝ (MRw θ) (sig θ c) with hDR
  set m := momDir DI DR with hm
  have hm3 : m = (1, m.2.1, m.2.2) := rfl
  set δ := (fderiv ℝ (sig θ) c).inverse m with hδ
  have hsd : fderiv ℝ (sig θ) c δ = m := ha.self_apply_inverse m
  obtain ⟨e1, e2⟩ := momDir_eqs hdet
  refine ⟨δ, ?_, ?_, ?_⟩
  · rw [partialC_PhiO_apply hW c δ, hsd]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      rw [hm3, clm_apply3, one_mul]
      exact e1
    · simp only
      rw [hm3, clm_apply3, one_mul]
      exact e2
  · rw [hδ, hm3]
    exact inverse_sig_apply_fst hs hl hφ _ _
  · have h1 := congrArg Prod.fst hsd
    rw [fderiv_sig_apply] at h1
    exact h1

end
end AngledSofa.FiveSofa.L1631

-- copied from SofaProof/FiveSofa/L1631Red.lean (AngledSofa.FiveSofa.L1631.interfaceGapCrossingO_of)
namespace AngledSofa.FiveSofa.L1631
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **Lemma 16.3.1, first statement, from (16.21) at the interface** (the chain rule
`dD/dk = Ḋ + (D_ν D/D_ν 𝓛) ℓ̇∗`). -/
theorem interfaceGapCrossingO_of_icc (hG : GainAtInterface_icc) (hL : LossAtInterface_icc) :
    InterfaceGapCrossingO_icc := by
  intro θ₀ hθ c₀ hr he v hv1 hvψ hmI hmR
  have hW := Ico_sub_W_icc hθ
  have hs := sin_pos_W hW
  have h0 := deltaI_of_interface_icc hθ hr he
  obtain ⟨-, hΦ⟩ := slopeO_signs_icc hθ hr
  obtain ⟨δ, hδA, hδ1, hδL⟩ := l1631_dir_icc hθ hr
  rw [← hδ1] at hΦ
  -- the derivative of the obtuse system
  have hJ := hasFDerivAt_JOf (p0 := (θ₀, c₀)) hW he h0
  have hPO : HasFDerivAt PhiO _ (θ₀, c₀) := hJ.prodMk
    ((diffAt_of_SP contDiffOn_MIO hW).hasFDerivAt.prodMk
      (diffAt_of_SP contDiffOn_MRO hW).hasFDerivAt)
  have hA : ∀ z : E3, partialC PhiO (θ₀, c₀) z =
      (sin θ₀ * fderiv ℝ DeltaI (θ₀, c₀) (0, z), fderiv ℝ momI (θ₀, c₀) (0, z),
        fderiv ℝ momR (θ₀, c₀) (0, z)) := by
    intro z
    show fderiv ℝ PhiO (θ₀, c₀) (0, z) = _
    rw [hPO.fderiv]
    simp only [ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul]
    rfl
  have hwI : fderiv ℝ momI (θ₀, c₀) (0, δ) = 0 := by
    have := congrArg (fun x : E3 => x.2.1) ((hA δ).symm.trans hδA); exact this
  have hwR : fderiv ℝ momR (θ₀, c₀) (0, δ) = 0 := by
    have := congrArg (fun x : E3 => x.2.2) ((hA δ).symm.trans hδA); exact this
  -- the decomposition `v = v̇ + α w`
  set w : P := (0, δ) with hw
  set α := v.1 - v.2.2.1 - v.2.1 with hα
  set vd : P := v - α • w with hvd
  have hvd1 : vd.1 = 1 := by simp [hvd, hw, hv1]
  have hvdφ : vd.2.1 = v.2.1 - α * δ.1 := by simp [hvd, hw]
  have hvdψ : vd.2.2.1 = v.2.2.1 - α * δ.2.1 := by simp [hvd, hw]
  have hvdL : vd.1 - vd.2.2.1 - vd.2.1 = 0 := by
    rw [hvd1, hvdφ, hvdψ, hα, hv1]
    linear_combination (-(1 - v.2.2.1 - v.2.1)) * hδL
  have hmIvd : fderiv ℝ momI (θ₀, c₀) vd = 0 := by
    have hmI' : fderiv ℝ momI (θ₀, c₀) v = 0 := hmI
    rw [hvd, map_sub, map_smul, hmI', hwI, smul_zero, sub_zero]
  have hmRvd : fderiv ℝ momR (θ₀, c₀) vd = 0 := by
    have hmR' : fderiv ℝ momR (θ₀, c₀) v = 0 := hmR
    rw [hvd, map_sub, map_smul, hmR', hwR, smul_zero, sub_zero]
  have hgain := hG θ₀ hθ c₀ hr he vd hvd1 hvdL hmIvd hmRvd
  have hloss := hL θ₀ hθ c₀ hr he w rfl (by simp only [hw]; linarith) hwI hwR
  simp only [hw] at hloss
  -- the chain rule
  have hsplit : fderiv ℝ gapD (θ₀, c₀) v =
      fderiv ℝ gapD (θ₀, c₀) vd + α * fderiv ℝ gapD (θ₀, c₀) w := by
    have : v = vd + α • w := by simp [hvd]
    conv_lhs => rw [this]
    rw [map_add, map_smul, smul_eq_mul]
  -- `α = (1 - 2 Φ̇)/(2 (1 + Φ_L))`
  have hαeq : α * (2 * (1 + δ.1)) = 1 - 2 * vd.2.1 := by
    rw [hvdφ, hα, hv1, hvψ]
    have : δ.2.1 = -1 - δ.1 := by linarith
    nlinarith
  set rr := rE (θ₀, c₀) with hrr
  have hr0 : 0 < rr := by rw [hrr, rE]; exact div_pos (exp_pos _) hs
  set Dw := fderiv ℝ gapD (θ₀, c₀) w with hDw
  have hpos : 0 < fderiv ℝ gapD (θ₀, c₀) v := by
    rw [hsplit]
    rcases le_or_gt 0 (1 - 2 * vd.2.1) with hm | hm
    · have hα0 : 0 ≤ α := by
        by_contra hc
        have : α * (2 * (1 + δ.1)) < 0 := mul_neg_of_neg_of_pos (not_le.mp hc) (by linarith)
        linarith
      have k1 : α * (-Dw) ≤ α * (rr * (2 * (1 + δ.1))) := mul_le_mul_of_nonneg_left hloss.2 hα0
      have k2 : α * (rr * (2 * (1 + δ.1))) = rr * (1 - 2 * vd.2.1) := by
        rw [← hαeq]; ring
      rw [max_eq_right hm] at hgain
      nlinarith
    · have hα0 : α < 0 := by
        by_contra hc
        have : 0 ≤ α * (2 * (1 + δ.1)) := mul_nonneg (not_lt.mp hc) (by linarith)
        linarith
      have k1 : 0 ≤ α * Dw := mul_nonneg_of_nonpos_of_nonpos hα0.le hloss.1
      rw [max_eq_left hm.le, mul_zero] at hgain
      linarith
  rw [fderiv_DeltaI_eq_gapD hW he h0 v (by rw [hvψ, hv1])]
  have : 0 < sin θ₀ * fderiv ℝ gapD (θ₀, c₀) v := mul_pos hs hpos
  simp only
  linarith

end
end AngledSofa.FiveSofa.L1631

-- copied from SofaProof/FiveSofa/L1621Defs.lean (AngledSofa.FiveSofa.L1621.GainDir)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- The data of `GainAtInterface_icc`: an interface root `(θ₀, c₀)` and the direction `v` of the
fixed-length variation (`δθ = 1`, `δL = 0`, both moments fixed to first order). -/
def GainDir_icc (θ₀ : ℝ) (c₀ : E3) (v : P) : Prop :=
  θ₀ ∈ Icc (π / 2) θ₂ ∧ ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 ∧ c₀.2.1 = θ₀ / 2 ∧
    v.1 = 1 ∧ v.1 - v.2.2.1 - v.2.1 = 0 ∧
    fderiv ℝ momI (θ₀, c₀) v = 0 ∧ fderiv ℝ momR (θ₀, c₀) v = 0

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Defs.lean (AngledSofa.FiveSofa.L1621.Lem1621)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **Lemma 16.2.1** (16.12), at the interface: at fixed lengths the two initial moments decrease
with the angle and the final height increases, `ṗ < 0`, `v̇ < 0`, `V̇ > 0`. -/
def Lem1621_icc : Prop :=
  ∀ θ₀ c₀ v, GainDir_icc θ₀ c₀ v →
    fderiv ℝ pP (θ₀, c₀) v < 0 ∧ fderiv ℝ vP (θ₀, c₀) v < 0 ∧ 0 < fderiv ℝ VP (θ₀, c₀) v

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Defs.lean (AngledSofa.FiveSofa.L1621.EndpointFormula1621)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **Step 1, the endpoint of the first arm** (proof of Lemma 16.2.1, `Ṗ = e^{-kx} ṗ - j` with
`P = sX`; proof of Lemma 16.3.1, "the moment in (16.13) already covers…"): the derivative of
`X(L)` at fixed length, apart from the contribution `rE ṗ` of the initial value,
`(-Ẋ(L) - rE ξ∗)/s = r² j(L) - a w`. In `θ`-units this reads
`s (rE ṗ - U̇) = jI/s - aU`. -/
def EndpointFormula1621_icc : Prop :=
  ∀ θ₀ c₀ v, GainDir_icc θ₀ c₀ v →
    sin θ₀ * (rE (θ₀, c₀) * fderiv ℝ pP (θ₀, c₀) v - fderiv ℝ UP (θ₀, c₀) v) =
      jI θ₀ (uP (θ₀, c₀)) (θ₀ - c₀.2.1 - c₀.1) / sin θ₀ - (-cos θ₀) * UP (θ₀, c₀)

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Defs.lean (AngledSofa.FiveSofa.L1621.Cheb1613)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The bound (16.13)** on the integral `j`, a statement about the first arm alone:
`r² j(x) = (1 - aX(x)) ∫_u^{X(x)} t dt/(1 - at)² ≥ (X(x)² - u²)/(2(1 - au))`. By Chebyshev's
inequality for the increasing factors `t` and `(1 - at)⁻²` this is at least `(X(x)² - u²)/2`. -/
def Cheb1613_icc : Prop :=
  ∀ θ ∈ Icc (π / 2) θ₂, ∀ u L : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ L → L ≤ 1 →
    (((fw θ u L - tan (θ / 2)) / sin θ) ^ 2 - u ^ 2) / 2 ≤ jI θ u L / sin θ

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Defs.lean (AngledSofa.FiveSofa.L1621.SineMomentV)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The initial response** (proof of Lemma 16.3.1, "Both ends of the reflected arm"):
`-v̇/s ≥ (1 - a)(1 - kL/2)(L - m_L) > (1 - a)/4`, from `f∗ ≥ Y - a` and the sine moment. In
`θ`-units this is `-s v̇ > (1 - a)/4`. It is an input to (16.23) (`Phase1623_icc`), not to the final
comparison. -/
def SineMomentV_icc : Prop :=
  ∀ θ₀ c₀ v, GainDir_icc θ₀ c₀ v → (1 + cos θ₀) / 4 < -(sin θ₀ * fderiv ℝ vP (θ₀, c₀) v)

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Defs.lean (AngledSofa.FiveSofa.L1621.Chord1622)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The chord bound (16.22)**: at a match `Y` is concave, so `f∗ ≥ w - a + (v - w)(1 - x/L)`,
and `V̇ = ∫ P^k f∗ ≥ m_L (w - a + (v - w)/4)`. Here `w = V`. In `θ`-units this is
`s² V̇ ≥ m_L (w - a + (v - w)/4)`. -/
def Chord1622_icc : Prop :=
  ∀ θ₀ c₀ v, GainDir_icc θ₀ c₀ v →
    Moments.mL (θ₀ - c₀.2.1 - c₀.1) *
        (VP (θ₀, c₀) + cos θ₀ + (vP (θ₀, c₀) - VP (θ₀, c₀)) / 4) ≤
      sin θ₀ ^ 2 * fderiv ℝ VP (θ₀, c₀) v

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Defs.lean (AngledSofa.FiveSofa.L1621.Phase1623)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The available length (16.23)**: `(ℓ̇∗ - ξ∗)/s² ≤ y/(1 + y)` with `y = (v - 1)/2`, from the
two projections of the phase equations (16.4), `SineMomentV_icc` and (16.10). In `θ`-units this is
`(1 - 2Φ̇) + ṗ ≤ y/(1 + y)`. -/
def Phase1623_icc : Prop :=
  ∀ θ₀ c₀ v, GainDir_icc θ₀ c₀ v →
    1 - 2 * v.2.1 + fderiv ℝ pP (θ₀, c₀) v ≤
      (vP (θ₀, c₀) - 1) / 2 / (1 + (vP (θ₀, c₀) - 1) / 2)

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Bridge.lean (AngledSofa.FiveSofa.L1621.endpointFormula1621)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology Metric AngledSofa.FivePhase AngledSofa.ObtuseFive
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The endpoint formula** (`EndpointFormula1621_icc`): `s(rE ṗ - U̇) = jI/s - aU`. -/
theorem endpointFormula1621_icc : EndpointFormula1621_icc := by
  intro θ₀ c₀ v hd
  obtain ⟨hθ, -, -, hv1, hvL, -, -⟩ := hd
  have hW := Ico_sub_W_icc hθ
  have hs := (sin_pos_W hW).ne'
  set p0 : P := (θ₀, c₀) with hp0
  have hU := bridge_UP (p0 := p0) hW hv1 hvL
  have hp := bridge_pP (p0 := p0) hW hv1
  have hF := dXθ_formula hW (uP p0) (LP p0)
  have hUe : UP p0 = Xf θ₀ (uP p0) (LP p0) := UP_eq hs
  have hL : LP p0 = θ₀ - c₀.2.1 - c₀.1 := rfl
  have hrE : rE p0 = exp (cos θ₀ / sin θ₀ * LP p0) / sin θ₀ := rfl
  have hp1 : p0.1 = θ₀ := rfl
  rw [hp1] at hU hp
  rw [hU, hp, hrE, hUe, ← hL]
  set E := rexp (cos θ₀ / sin θ₀ * LP p0) with hE
  clear_value E
  field_simp
  linear_combination (-(sin θ₀)) * hF + jI θ₀ (uP p0) (LP p0) * mul_inv_cancel₀ hs

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621BridgeY.lean (AngledSofa.FiveSofa.L1621.bridge_VP')
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology Metric AngledSofa.FivePhase AngledSofa.ObtuseFive
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



theorem bridge_VP'_icc {θ₀ : ℝ} {c₀ : E3} {v : P} (hd : GainDir_icc θ₀ c₀ v) :
    fderiv ℝ VP (θ₀, c₀) v = yTot θ₀ (uP (θ₀, c₀)) (vP (θ₀, c₀))
      (fderiv ℝ uP (θ₀, c₀) v) (fderiv ℝ vP (θ₀, c₀) v) (LP (θ₀, c₀)) := by
  obtain ⟨hθ, -, -, hv1, hvL, -, -⟩ := hd
  exact bridge_VP (p0 := (θ₀, c₀)) (Ico_sub_W_icc hθ) hv1 hvL

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621BridgeY.lean (AngledSofa.FiveSofa.L1621.bridge_momI')
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology Metric AngledSofa.FivePhase AngledSofa.ObtuseFive
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



theorem bridge_momI'_icc {θ₀ : ℝ} {c₀ : E3} {v : P} (hd : GainDir_icc θ₀ c₀ v) :
    (∫ x in (0 : ℝ)..LP (θ₀, c₀), yTot θ₀ (uP (θ₀, c₀)) (vP (θ₀, c₀))
      (fderiv ℝ uP (θ₀, c₀) v) (fderiv ℝ vP (θ₀, c₀) v) x * sin x) = 0 := by
  obtain ⟨hθ, -, -, hv1, hvL, hI, -⟩ := hd
  rw [← bridge_momI (p0 := (θ₀, c₀)) (Ico_sub_W_icc hθ) hv1 hvL, hI]

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621BridgeY.lean (AngledSofa.FiveSofa.L1621.bridge_momR')
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology Metric AngledSofa.FivePhase AngledSofa.ObtuseFive
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



theorem bridge_momR'_icc {θ₀ : ℝ} {c₀ : E3} {v : P} (hd : GainDir_icc θ₀ c₀ v) :
    (∫ x in (0 : ℝ)..LP (θ₀, c₀), yTot θ₀ (uP (θ₀, c₀)) (vP (θ₀, c₀))
      (fderiv ℝ uP (θ₀, c₀) v) (fderiv ℝ vP (θ₀, c₀) v) x * cos x) =
        fderiv ℝ pP (θ₀, c₀) v := by
  obtain ⟨hθ, -, -, hv1, hvL, -, hR⟩ := hd
  have := bridge_momR (p0 := (θ₀, c₀)) (Ico_sub_W_icc hθ) hv1 hvL
  rw [hR] at this
  linarith

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Cheb.lean (AngledSofa.FiveSofa.L1621.cheb1613)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set AngledSofa.ObtuseFive



theorem cheb1613_icc : Cheb1613_icc := by
  intro θ hθ u L _ _ hL0 _
  obtain ⟨hs, hk0, -, -⟩ := trig_bounds_Ico_icc hθ
  have hsne := hs.ne'
  have hτs : tan (θ / 2) * sin θ = 1 - cos θ := FiveSofa.tau_eq hsne
  have hsc := sin_sq_add_cos_sq θ
  have hτ1 : tan (θ / 2) * (1 + cos θ) = sin θ := by
    have : tan (θ / 2) * (1 + cos θ) * sin θ = sin θ * sin θ := by
      linear_combination (1 + cos θ) * hτs - hsc
    exact mul_right_cancel₀ hsne this
  set X : ℝ → ℝ := fun x => (fw θ u x - tan (θ / 2)) / sin θ with hX
  set k := cos θ / sin θ with hk
  have hXd : ∀ x, HasDerivAt X (1 / sin θ + k * X x) x := by
    intro x
    have h := ((hasDerivAt_fw θ u x).sub_const (tan (θ / 2))).div_const (sin θ)
    refine h.congr_deriv ?_
    simp only [hX, hk]
    field_simp
    linear_combination hτ1
  have hXc : Continuous X := by
    simp only [hX]
    exact ((continuous_fw θ u).sub continuous_const).div_const (sin θ)
  have hX0 : X 0 = u := by
    simp only [hX]
    rw [show fw θ u 0 = tan (θ / 2) + sin θ * u from linODE_self _ _ _ _]
    field_simp; ring
  set I : ℝ → ℝ := fun L => ∫ x in (0 : ℝ)..L, exp (-k * x) * X x with hI
  have hic : Continuous fun x => exp (-k * x) * X x := by fun_prop
  have hId : ∀ y, HasDerivAt I (exp (-k * y) * X y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hic.intervalIntegrable _ _)
      (hic.stronglyMeasurableAtFilter _ _) hic.continuousAt
  have he : ∀ y, HasDerivAt (fun y => exp (-k * y)) (exp (-k * y) * (-k)) y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul (-k)).exp
  set Ψ : ℝ → ℝ := fun y => I y / sin θ - exp (-k * y) * ((X y) ^ 2 - u ^ 2) / 2 with hΨ
  have hΨd : ∀ y, HasDerivAt Ψ (exp (-k * y) * (-k) * ((X y) ^ 2 + u ^ 2) / 2) y := by
    intro y
    have h := ((hId y).div_const (sin θ)).sub
      (((he y).mul (((hXd y).pow 2).sub_const (u ^ 2))).div_const 2)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hΨ0 : Ψ 0 = 0 := by
    simp only [hΨ, hI, intervalIntegral.integral_same, hX0, zero_div, sub_self, mul_zero]
  have hΨL := nonneg_of_hasDerivAt hΨd hΨ0 (fun y _ => by
    have : 0 ≤ -k := hk0
    positivity) hL0
  -- back to `j`
  have hj : jI θ u L = exp (k * L) * I L := by
    simp only [jI, hI]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hX]
    rw [show k * (L - x) = k * L + -k * x by ring, exp_add]
    ring
  rw [hj]
  have e1 : exp (k * L) * exp (-k * L) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have hEp : 0 < exp (k * L) := exp_pos _
  simp only [hΨ] at hΨL
  have h2 := mul_le_mul_of_nonneg_left hΨL hEp.le
  have e2 : exp (k * L) * (I L / sin θ - exp (-k * L) * ((X L) ^ 2 - u ^ 2) / 2) =
      exp (k * L) * I L / sin θ - (exp (k * L) * exp (-k * L)) * (((X L) ^ 2 - u ^ 2) / 2) := by
    ring
  rw [e1, one_mul] at e2
  rw [mul_zero, e2] at h2
  show ((X L) ^ 2 - u ^ 2) / 2 ≤ exp (k * L) * I L / sin θ
  linarith

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621LemMain.lean (AngledSofa.FiveSofa.L1621.gain_core)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments
  AngledSofa.ObtuseFive AngledSofa.FivePhase AngledSofa.PivotNum AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The fixed-length variation at an interface root**: Lemma 16.2.1 (16.12), the initial
response bound and the chord bound (16.22). -/
theorem gain_core_icc {θ₀ : ℝ} {c₀ : E3} {v : P} (hd : GainDir_icc θ₀ c₀ v) :
    fderiv ℝ pP (θ₀, c₀) v < 0 ∧ fderiv ℝ vP (θ₀, c₀) v < 0 ∧ 0 < fderiv ℝ VP (θ₀, c₀) v ∧
      (1 + cos θ₀) / 4 < -(sin θ₀ * fderiv ℝ vP (θ₀, c₀) v) ∧
      Moments.mL (θ₀ - c₀.2.1 - c₀.1) *
          (VP (θ₀, c₀) + cos θ₀ + (vP (θ₀, c₀) - VP (θ₀, c₀)) / 4) ≤
        sin θ₀ ^ 2 * fderiv ℝ VP (θ₀, c₀) v := by
  have hV := bridge_VP'_icc hd
  have hI := bridge_momI'_icc hd
  have hRm := bridge_momR'_icc hd
  obtain ⟨hθ, hr, he, hv1, -, -, -⟩ := hd
  have hW := Ico_sub_W_icc hθ
  have hpP := bridge_pP (p0 := (θ₀, c₀)) hW hv1
  obtain ⟨φ, ψ, lam⟩ := c₀
  simp only at he hr hpP hV hI hRm ⊢
  obtain ⟨hs, hsa, ha0, ha1, -, -⟩ := trig_facts_icc hθ
  have hsne := hs.ne'
  have hVeq := VP_eq (p := (θ₀, (φ, ψ, lam))) hsne
  have hLlen := two_thirds_lt_L_icc hθ hr he
  have hM := (momentSetup_obtuse_icc hθ hr).1
  have hLP : LP (θ₀, (φ, ψ, lam)) = θ₀ - ψ - φ := rfl
  rw [hLP] at hV hI hRm hVeq
  have huM : (fI θ₀ lam φ - tan (θ₀ / 2)) / sin θ₀ = uP (θ₀, (φ, ψ, lam)) := rfl
  rw [huM] at hM
  have hX : ∀ x, Xa θ₀ φ lam x = Xf θ₀ (uP (θ₀, (φ, ψ, lam))) x := fun x => Xa_eq_Xf hsne φ lam x
  have hY : ∀ x, Y₁a θ₀ φ lam x = Yf θ₀ (uP (θ₀, (φ, ψ, lam))) (vP (θ₀, (φ, ψ, lam))) x :=
    fun x => Y₁a_eq_Yf hsne φ lam x
  generalize uP (θ₀, (φ, ψ, lam)) = u at hM hX hY hV hI hRm hVeq hpP ⊢
  generalize vP (θ₀, (φ, ψ, lam)) = w at hY hV hI hRm hVeq ⊢
  generalize fderiv ℝ uP (θ₀, (φ, ψ, lam)) v = du at hV hI hRm hpP ⊢
  generalize fderiv ℝ vP (θ₀, (φ, ψ, lam)) v = dv at hV hI hRm ⊢
  generalize fderiv ℝ pP (θ₀, (φ, ψ, lam)) v = dp at hRm hpP ⊢
  generalize fderiv ℝ VP (θ₀, (φ, ψ, lam)) v = dV at hV ⊢
  rw [hVeq]
  have hL0 : 0 < θ₀ - ψ - φ := hM.L_pos
  have hu0 : 0 < u := hM.u_pos
  have hXu : ∀ x ∈ Icc 0 (θ₀ - ψ - φ), u ≤ Xf θ₀ u x := fun x hx => by
    rw [← hX]; exact SetupO.X_ge_u hM hx
  have hVle : ∀ x ∈ Icc 0 (θ₀ - ψ - φ), Yf θ₀ u w (θ₀ - ψ - φ) ≤ Yf θ₀ u w x := fun x hx => by
    have := hM.V_le hx
    rwa [SetupO.pw_eq le_rfl, SetupO.pw_eq hx.2, hY, hY] at this
  have hVgt : 2 / 3 < Yf θ₀ u w (θ₀ - ψ - φ) := by
    have := hM.V_gt
    rwa [SetupO.pw_eq le_rfl, hY] at this
  have hY0 : Yf θ₀ u w 0 = w := Yf_zero hsne u w
  have hchord : ∀ x ∈ Icc 0 (θ₀ - ψ - φ), Yf θ₀ u w (θ₀ - ψ - φ) +
      (w - Yf θ₀ u w (θ₀ - ψ - φ)) * (1 - x / (θ₀ - ψ - φ)) ≤ Yf θ₀ u w x := fun x hx => by
    have := SetupO.chord_le hM hx
    rwa [hY, hY, hY, hY0] at this
  have hsec : ∀ q : ℝ → ℝ, Continuous q → RatioSin q (θ₀ - ψ - φ) →
      0 ≤ ∫ x in (0 : ℝ)..θ₀ - ψ - φ, q x * (Yf θ₀ u w x - 1) := fun q hq hrq => by
    have := hM.second_comparison hq hrq
    rwa [intervalIntegral.integral_congr (g := fun x => q x * (Yf θ₀ u w x - 1)) fun x hx => by
      rw [uIcc_of_le hL0.le] at hx
      simp only [SetupO.pw_eq hx.2, hY]] at this
  have hua := SetupO.u_add_a_lt hM
  have hcheb : ∀ x ∈ Icc 0 (θ₀ - ψ - φ), (Xf θ₀ u x ^ 2 - u ^ 2) / 2 ≤ jI θ₀ u x / sin θ₀ :=
    fun x hx => cheb1613_icc θ₀ hθ u x hu0.le (by linarith [hM.u_lt]) hx.1
      (by linarith [hx.2, hM.L_le])
  have hjc : Continuous (jI θ₀ u) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_jI u x).continuousAt
  have hRY : ∀ x ∈ Icc 0 (θ₀ - ψ - φ), Yf θ₀ u w x - -cos θ₀ ≤
      Yf θ₀ u w x + cos θ₀ / 2 + cos θ₀ * Xf θ₀ u x + jI θ₀ u x / (2 * sin θ₀) := fun x hx => by
    have := R_alg ha0 hu0.le (hXu x hx) hua (hcheb x hx)
    have e : jI θ₀ u x / (2 * sin θ₀) = jI θ₀ u x / sin θ₀ / 2 := by field_simp
    rw [e]; linarith
  have hy : ∀ x, HasDerivAt (yTot θ₀ u w du dv)
      (-(cos θ₀ / sin θ₀) * yTot θ₀ u w du dv x +
        ((Yf θ₀ u w x + cos θ₀ / 2 + cos θ₀ * Xf θ₀ u x + jI θ₀ u x / (2 * sin θ₀)) -
          exp (-(-(cos θ₀ / sin θ₀)) * x) * dp / 2) / sin θ₀ ^ 2) x := by
    intro x
    refine (hasDerivAt_yTot hW u w du dv x).congr_deriv ?_
    rw [neg_neg, hpP]
  have hy0 : yTot θ₀ u w du dv 0 = dv := by
    simp only [yTot, dYθ_zero hW, Yf_zero hsne]; ring
  have hκa : -(cos θ₀ / sin θ₀) * sin θ₀ = -cos θ₀ := by field_simp
  have hYc := continuous_Yf θ₀ u w
  have hXc := continuous_Xf θ₀ u
  obtain ⟨k1, k2, k3, k4, k5⟩ := gain_abstract hs hM.s_ge hM.s_le ha0 ha1 hκa hL0 hM.L_le hLlen
    hYc hVle hVgt hY0 hchord hsec (by fun_prop) hRY hy hI hRm hy0
  rw [← hV] at k3 k5
  refine ⟨k1, k2, k3, by linarith, ?_⟩
  have e : Yf θ₀ u w (θ₀ - ψ - φ) + cos θ₀ + (w - Yf θ₀ u w (θ₀ - ψ - φ)) / 4 =
      Yf θ₀ u w (θ₀ - ψ - φ) - -cos θ₀ + (w - Yf θ₀ u w (θ₀ - ψ - φ)) / 4 := by ring
  rw [e]; exact k5

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621LemMain.lean (AngledSofa.FiveSofa.L1621.lem1621)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments
  AngledSofa.ObtuseFive AngledSofa.FivePhase AngledSofa.PivotNum AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



theorem lem1621_icc : Lem1621_icc := fun _ _ _ hd =>
  ⟨(gain_core_icc hd).1, (gain_core_icc hd).2.1, (gain_core_icc hd).2.2.1⟩

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621LemMain.lean (AngledSofa.FiveSofa.L1621.sineMomentV)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments
  AngledSofa.ObtuseFive AngledSofa.FivePhase AngledSofa.PivotNum AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



theorem sineMomentV_icc : SineMomentV_icc := fun _ _ _ hd => (gain_core_icc hd).2.2.2.1

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621LemMain.lean (AngledSofa.FiveSofa.L1621.chord1622)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments
  AngledSofa.ObtuseFive AngledSofa.FivePhase AngledSofa.PivotNum AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



theorem chord1622_icc : Chord1622_icc := fun _ _ _ hd => (gain_core_icc hd).2.2.2.2

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Ph2.lean (AngledSofa.FiveSofa.L1621.phase1623_of)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive
  AngledSofa.FiveSofa.L1631
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The available length (16.23)**, from Lemma 16.2.1 (`ṗ < 0`) and the initial response
`SineMomentV_icc`. -/
theorem phase1623_of_icc (hL : Lem1621_icc) (hSV : SineMomentV_icc) : Phase1623_icc := by
  intro θ₀ c₀ v hd
  have hdp := (hL θ₀ c₀ v hd).1
  have hdv := hSV θ₀ c₀ v hd
  obtain ⟨hθ, hroot, -, hv1, -, -, -⟩ := hd
  have hW := Ico_sub_W_icc hθ
  obtain ⟨hs, -, ha0, ha1, hπ, hθ₁⟩ := FiveSofa.trig_facts_icc hθ
  obtain ⟨hD1, hD2⟩ := phase_derivs (p0 := (θ₀, c₀)) (v := v) hW hv1
  have hS := (FiveSofa.momentSetup_obtuse_icc hθ hroot).1
  have hτ := l1621_tau_W hW
  have E1 := AngledSofa.Obtuse.PatternI.phaseA1955 (θ := θ₀) (φ := c₀.1) (lam := c₀.2.2)
    hs.ne' hτ
  have E2 := AngledSofa.Obtuse.PatternI.phaseB1955 (θ := θ₀) (φ := c₀.1) (lam := c₀.2.2)
    hs.ne' hτ
  obtain ⟨hφ0, hψ1, hψ2, -⟩ := hroot
  -- static facts at the root
  have hvY : FiveSofa.Y₁a θ₀ c₀.1 c₀.2.2 0 = vP (θ₀, c₀) := FiveSofa.Y₁a_zero
  have hpls := SetupO.p_le_sin hS
  have h2av := hS.two_av_lt
  have hsge := hS.s_ge
  have hu0 : 0 < uP (θ₀, c₀) := hS.u_pos
  rw [hvY] at hpls h2av
  have hL0 := hS.L_pos
  have hLπ := hS.L_lt
  have hsL0 : 0 < sin (θ₀ - c₀.2.1 - c₀.1) := sin_pos_of_pos_of_lt_pi hL0 (by linarith)
  have hsL1 : sin (θ₀ - c₀.2.1 - c₀.1) ≤ 1 := sin_le_one _
  have hsu : 0 < sin θ₀ * uP (θ₀, c₀) := mul_pos hs hu0
  have hpls' : sin θ₀ * uP (θ₀, c₀) ≤ (vP (θ₀, c₀) - 1) * sin (θ₀ - c₀.2.1 - c₀.1) := hpls
  have hv1' : 1 < vP (θ₀, c₀) := by
    by_contra h
    push Not at h
    have : (vP (θ₀, c₀) - 1) * sin (θ₀ - c₀.2.1 - c₀.1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hsL0.le
    linarith
  have hvu : -cos θ₀ * uP (θ₀, c₀) ≤ vP (θ₀, c₀) - 1 := by
    have h1 : (vP (θ₀, c₀) - 1) * sin (θ₀ - c₀.2.1 - c₀.1) ≤ vP (θ₀, c₀) - 1 :=
      mul_le_of_le_one_right (by linarith) hsL1
    have h2 : -cos θ₀ * uP (θ₀, c₀) ≤ sin θ₀ * uP (θ₀, c₀) :=
      mul_le_mul_of_nonneg_right (by linarith) hu0.le
    linarith
  have hφ3 : c₀.1 < π / 3 := by linarith
  have hφs : 0 < sin c₀.1 := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_pos])
  have hφc : 0 < cos c₀.1 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  exact phase1623_alg (s := sin θ₀) (cθ := cos θ₀) (sφ := sin c₀.1) (cφ := cos c₀.1)
    (lam := c₀.2.2) (p := pP (θ₀, c₀)) (u := uP (θ₀, c₀)) (v := vP (θ₀, c₀)) (dφ := v.2.1)
    (dlam := v.2.2.2) (dp := fderiv ℝ pP (θ₀, c₀) v) (dv := fderiv ℝ vP (θ₀, c₀) v)
    hsge (sin_sq_add_cos_sq θ₀) (by linarith) ha1 hφs hφc (sin_sq_add_cos_sq c₀.1)
    (cos_le_one _) (l1621_half_angle hφ0 hφ3 hsge) rfl hu0 hv1'.le hvu
    h2av E1 E2 hD1 hD2 hdp.le hdv

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Ph2.lean (AngledSofa.FiveSofa.L1621.phase1623)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive
  AngledSofa.FiveSofa.L1631
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The available length (16.23)** (proof of Lemma 16.3.1). -/
theorem phase1623_icc : Phase1623_icc := phase1623_of_icc lem1621_icc sineMomentV_icc

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1623Loss.lean (AngledSofa.FiveSofa.L1623.loss_half_bounds)
namespace AngledSofa.FiveSofa.L1623
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- The trigonometric bounds at the half angle: `sin(θ/2) ≤ 411/500`, `cos(θ/2) ≥ 57/100`. -/
theorem loss_half_bounds_icc {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) :
    0 ≤ sin (θ / 2) ∧ sin (θ / 2) ≤ 411 / 500 ∧ 57 / 100 ≤ cos (θ / 2) := by
  have hθ2 : θ < 2 := hθ.2.trans_lt FiveSofa.θ₂_lt_two
  have ha1 : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
  have hp := pi_gt_three
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hσ0 : 0 ≤ sin (θ / 2) := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hγ0 : 0 ≤ cos (θ / 2) :=
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_gt_three]⟩).le
  have hc2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    have := cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  have hsc := sin_sq_add_cos_sq (θ / 2)
  refine ⟨hσ0, ?_, ?_⟩
  · nlinarith
  · nlinarith

end
end AngledSofa.FiveSofa.L1623

-- copied from SofaProof/FiveSofa/L1623Loss.lean (AngledSofa.FiveSofa.L1623.loss_core)
namespace AngledSofa.FiveSofa.L1623
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- The core of the loss estimate, in the coordinates `(L, u, v) = sig θ c`. -/
theorem loss_core_icc {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {φ ψ lam : ℝ}
    (hc : ObtuseTypeRoot θ φ ψ lam) (he : ψ = θ / 2) {uL vL : ℝ}
    (e1 : fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) (1, 0, 0) +
      uL * fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) (0, 1, 0) +
      vL * fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) (0, 0, 1) = 0)
    (e2 : fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) (1, 0, 0) +
      uL * fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) (0, 1, 0) +
      vL * fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) (0, 0, 1) = 0) :
    fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (1, 0, 0) +
        uL * fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (0, 1, 0) +
        vL * fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (0, 0, 1) ≤ 0 ∧
      -(fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (1, 0, 0) +
        uL * fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (0, 1, 0) +
        vL * fderiv ℝ (Gw θ) (sig θ (φ, ψ, lam)) (0, 0, 1)) ≤
      exp (cos θ / sin θ * (θ - ψ - φ)) / sin θ * (2 * (1 + phiResp θ (φ, ψ, lam) uL vL)) := by
  have hW := Ico_sub_W_icc hθ
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_bounds_Ico_icc hθ
  have hsne : sin θ ≠ 0 := hs.ne'
  have hθ2 : θ < 2 := hθ.2.trans_lt FiveSofa.θ₂_lt_two
  have hcos0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_gt_three])
  have ha1 : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
  have hsc := sin_sq_add_cos_sq θ
  have hc' := hc
  obtain ⟨hφ0, hψ1, hψ2, hmatch⟩ := hc'
  set L := θ - ψ - φ with hLdef
  have hL0 : 0 < L := by rw [hLdef]; linarith
  have hL1 : L ≤ 1 := by rw [hLdef]; linarith
  set ξ := θ / 2 - φ - L with hξdef
  have hξ0 : ξ = 0 := by rw [hξdef, hLdef, he]; ring
  set u := uOf θ φ lam with hu
  set v := vOf θ φ lam with hv
  have hsig : sig θ (φ, ψ, lam) = (L, u, v) := rfl
  set f := fw θ u L with hf
  set g := gw θ u v L with hg
  set τ := tan (θ / 2) with hτdef
  have hτ : τ * sin θ = 1 - cos θ := FiveSofa.tau_eq hsne
  -- the root data
  obtain ⟨hM, -⟩ := FiveSofa.momentSetup_obtuse_icc hθ hc
  obtain ⟨hlam2, hlam3⟩ := lamBounds_obtuse_icc hθ hc
  have hYL : FiveSofa.Moments.pw L (FiveSofa.Y₁a θ φ lam) (FiveSofa.Y₂o θ φ ψ lam) L =
      (g - τ) / sin θ := by
    rw [FiveSofa.Moments.MomentSetup.pw_of_le le_rfl]
    simp only [FiveSofa.Y₁a, gII_shift hsne]; rfl
  have hV1 : (g - τ) / sin θ < 1 := hYL ▸ hM.V_lt_one
  have hV0 : 2 / 3 < (g - τ) / sin θ := hYL ▸ hM.V_gt
  have hu0 : 0 < u := hM.u_pos
  -- the junction: `f = g`
  have hroot : (f - g) * sin θ * C₀ θ ξ +
      S₁ θ ξ * ((cos θ + 1 / 2) * (f + g) + τ - sin θ) = 0 := by
    have e1 : θ - ψ = φ + L := by rw [hLdef]; ring
    have e2 : ψ - θ / 2 = ξ := by rw [hξdef, hLdef]; ring
    have h := hmatch.1
    rw [e1, e2, fMid_shift hsne, gII_shift hsne] at h
    exact h
  rw [hξ0, C₀_zero, S₁_zero, mul_one, zero_mul, add_zero] at hroot
  have hfg : f = g := by
    have := (mul_eq_zero.mp hroot).resolve_right hsne
    linarith
  -- the phase angle
  have hφ2 : φ < θ / 2 := by linarith
  have hsφ0 : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_gt_three])
  have hlamsin : sin θ * lam * sin φ = sin θ ^ 2 * u + (1 - cos φ) / 2 - cos θ := by
    rw [hu]
    unfold uOf fI
    have := FiveSofa.tau_eq hsne
    field_simp
    linear_combination 2 * this
  have hφa : 4 * -cos θ / (11 * sin θ) ≤ φ := by
    have h1 : -cos θ ≤ sin θ * lam * sin φ := by
      rw [hlamsin]
      have := mul_pos (pow_pos hs 2) hu0
      linarith [cos_le_one φ]
    have h2 : sin θ * lam * sin φ ≤ sin θ * (11 / 4) * sin φ := by
      have := mul_le_mul_of_nonneg_left hlam3.le hs.le
      exact mul_le_mul_of_nonneg_right this hsφ0.le
    have h3 : 4 * -cos θ / (11 * sin θ) ≤ sin φ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact h3.trans (sin_le hφ0.le)
  have hsA : 7 / 10 ≤ sin (θ - φ) := sin_ge_seven_tenths (by linarith [hθ.1]) (by linarith)
  have hgeo : φ + L + ξ ≤ TB (-cos θ / sin θ) := by
    have := sub_pi_div_two_le hθ.1 (by linarith [pi_gt_three])
    have e : φ + L + ξ = θ / 2 := by rw [hξdef]; ring
    rw [e, TB]
    linarith
  have hsa : sin θ ^ 2 = 1 - (-cos θ) ^ 2 := by linarith
  obtain ⟨-, -, hD, -⟩ := numeric_core (by linarith) ha1.le hL0.le hs hsa
    (by rw [hξ0] at hgeo; linarith)
  -- the linearized moment equations
  set DI := fderiv ℝ (MIw θ) (sig θ (φ, ψ, lam)) with hDI
  set DR := fderiv ℝ (MRw θ) (sig θ (φ, ψ, lam)) with hDR
  have hI1 : DI (1, 0, 0) = Yw θ u v L * sin L := by rw [hDI, hsig]; exact fderiv_MIw_L θ _
  have hI2 : DI (0, 1, 0) = -(Iuw θ L / (2 * sin θ)) := by
    rw [hDI, hsig]; exact fderiv_MIw_u hsne _
  have hI3 : DI (0, 0, 1) = Ivw θ L := by rw [hDI, hsig]; exact fderiv_MIw_v hsne _
  have hR1 : DR (1, 0, 0) = Yw θ u v L * cos L := by rw [hDR, hsig]; exact fderiv_MRw_L θ _
  have hR2 : DR (0, 1, 0) = -(Juw θ L / (2 * sin θ)) - sin θ := by
    rw [hDR, hsig]; exact fderiv_MRw_u hsne _
  have hR3 : DR (0, 0, 1) = Jvw θ L := by rw [hDR, hsig]; exact fderiv_MRw_v hsne _
  have hYw : Yw θ u v L = (g - τ) / sin θ - 1 := rfl
  rw [hI1, hI2, hI3, hYw] at e1
  rw [hR1, hR2, hR3, hYw] at e2
  have h1 : vL * Ivw θ L - uL / (2 * sin θ) * Iuw θ L = (1 - (g - τ) / sin θ) * sin L := by
    linear_combination e1
  have h2 : vL * Jvw θ L - uL / (2 * sin θ) * Juw θ L =
      (1 - (g - τ) / sin θ) * cos L + sin θ * uL := by
    linear_combination e2
  set gs := vL * exp (-(cos θ / sin θ) * L) - uL * Ew θ L / (2 * sin θ) with hgsdef
  obtain ⟨hgs0, huL0, hr1, hr2, -, hvL0, hvb⟩ := lin_bounds (k := cos θ / sin θ)
    (gs := gs) hs rfl (by linarith) ht1 hL0 hL1 hD (by linarith) h1 h2 rfl
  obtain ⟨hgI, hIβ⟩ := lin_gs_upper (k := cos θ / sin θ) (gs := gs) hs rfl (by linarith)
    hL0 hL1 huL0 h1 h2 rfl
  -- the variation of the gap
  rw [hsig, fderiv_Gw_L, fderiv_Gw_u hsne, fderiv_Gw_v hsne]
  dsimp only
  rw [← hf, ← hg, ← hτdef, ← hfg]
  set k := cos θ / sin θ with hk
  set s := sin θ with hsdef
  set A := -cos θ with hA
  set U := (f - τ) / s with hU
  set E := exp (k * L) with hE
  have hQ := loss_Q0 (k := k) (f := f) (A := A) (U := U) hs
    (by rw [hk, hA]; field_simp) (by rw [hA]; linarith) (by rw [hA]; linarith) rfl
  set Q0 := (k * f + τ / s) - (-k * f + (1 / 2 - τ / (2 * s) - f / (2 * s))) with hQ0
  have hDeq : ((-k * f + (1 / 2 - τ / (2 * s) - f / (2 * s))) - (k * f + τ / s)) / s +
      uL * ((-(Ew θ L / 2) - s * E) / s) + vL * exp (-k * L) =
      -(Q0 + uL * s * E - s * gs) / s := by
    rw [hQ0, hgsdef]
    field_simp
    ring
  rw [hDeq]
  have hU1 : U < 1 := by rw [hU, hfg]; exact hV1
  have hU0 : 2 / 3 < U := by rw [hU, hfg]; exact hV0
  have hE0 : 0 < E := exp_pos _
  have hkL : k * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le
  have hE1 : E ≤ 1 := by rw [hE]; exact exp_le_one_iff.mpr hkL
  have hs1 : s ≤ 1 := sin_le_one θ
  have hs117 : 117 / 125 ≤ s := loss_s_ge hs hs2
  refine ⟨?_, ?_⟩
  · -- claim 1
    rw [div_nonpos_iff]
    refine Or.inr ⟨?_, hs.le⟩
    rw [neg_nonneg.symm, neg_neg]
    set β := 1 + k * L with hβ
    have hβ0 : 1 - 3 / 8 * L ≤ β := by
      have := mul_le_mul_of_nonneg_right (show -3 / 8 ≤ k by linarith) hL0.le
      rw [hβ]; linarith
    have hQ17 : 17 / 15 ≤ Q0 := by
      rw [hQ]; exact loss_Q_ge (by linarith) hU1.le (by rw [hA]; linarith)
    have hcb : L ^ 2 / 2 - 5 * L ^ 4 / 96 ≤ 1 - cos L := by
      have := Real.cos_bound (x := L) (by rw [abs_of_pos hL0]; exact hL1)
      rw [abs_of_pos hL0] at this
      have := (abs_le.mp this).2
      linarith
    have hCpos : 0 ≤ 1 - cos L := by linarith [cos_le_one L]
    have hZm : 1 - (g - τ) / sin θ ≤ FiveSofa.Moments.mL L := hYL ▸ hM.one_sub_V_le
    have hCpos' : 0 < 1 - cos L := by
      have := slopeO_cos_ge hL0 hL1
      have : 0 < L ^ 2 := by positivity
      linarith
    have hmL : FiveSofa.Moments.mL L * (1 - cos L) = L - sin L := slopeO_mL_mul hCpos'
    have hZC : (1 - (g - τ) / sin θ) * (1 - cos L) ≤ L ^ 3 / 6 := by
      have := mul_le_mul_of_nonneg_right hZm hCpos
      linarith [sin_ge_sub_cube hL0.le]
    have hZ0 : 0 ≤ 1 - (g - τ) / sin θ := by linarith
    have hsinL0 : 0 ≤ sin L := sin_nonneg_of_nonneg_of_le_pi hL0.le (by linarith [pi_gt_three])
    have hgc : gs * β * (1 - cos L) ^ 2 ≤ L ^ 4 / 6 :=
      loss_gc hCpos hsinL0 (sin_le hL0.le) hL0.le
        ((mul_le_mul_of_nonneg_left hIβ hgs0.le).trans hgI) hZC
    have hnum := gs_numeric hL0 hL1 hβ0 hgs0 hcb hgc
    exact loss_claim1 hs hs1 hQ17 hr1 (by rw [hβ, hE]; linarith [add_one_le_exp (k * L)])
      (by linarith) (loss_m_nonneg hL0 hL1) hgs0 hnum
  · -- claim 2
    obtain ⟨hσ0, hσ1, hγ⟩ := loss_half_bounds_icc hθ
    have hφeq : φ = θ / 2 - L := by rw [hLdef, he]; ring
    have hsφ : sin φ = sin (θ / 2) * cos L - cos (θ / 2) * sin L := by rw [hφeq, sin_sub]
    have hnum : s * r2B L s + sin φ * kBB L s (-k) ≤ s := by
      rw [hsφ]
      exact loss_numeric hL0 hL1 hs117 hs1 ht0 ht1 hσ0 hσ1 hγ
    have hEeq : 1 - A * U = (1 - A * u) * E := by
      have := one_add_cos_fw hsne u L
      rw [hA, hU, hE, hk, hsdef]
      linear_combination this
    have key := loss_claim2 (r := r2B L s) (κ := kBB L s (-k)) (sφ := sin φ)
      (sA := sin (θ - φ)) (lam := lam) hs hQ hU1.le hEeq (by rw [hA]; linarith) hu0.le hE0 hE1
      huL0 hr2 hvL0 hvb hgs0 (loss_r2B_le_one hL0.le hL1 hs117 hs1) hnum
      (mul_nonneg (by linarith) huL0) hlam2
    have e : phiResp θ (φ, ψ, lam) uL vL = (sin (θ - φ) * uL - sin φ * vL) / lam := rfl
    rw [e, neg_div, neg_neg, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs]
    linarith

end
end AngledSofa.FiveSofa.L1623

-- copied from SofaProof/FiveSofa/L1623Loss.lean (AngledSofa.FiveSofa.L1623.lossAtInterface)
namespace AngledSofa.FiveSofa.L1623
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- **The loss along the diagonal at the interface** (proof of Lemma 16.3.1, second inequality
of (16.21)). -/
theorem lossAtInterface_icc : LossAtInterface_icc := by
  intro θ hθ c₀ hr he w hw1 hwL hmI hmR
  obtain ⟨w1, δ⟩ := w
  simp only at hw1
  subst hw1
  obtain ⟨φ, ψ, lam⟩ := c₀
  simp only at hr he
  have hW := Ico_sub_W_icc hθ
  have hs := sin_pos_W hW
  have hsne := hs.ne'
  have hl : (φ, ψ, lam).2.2 ≠ 0 := by
    simp only; linarith [(lamBounds_obtuse_icc hθ hr).1]
  have hφ : sin (φ, ψ, lam).1 ≠ 0 := by
    have h1 := hr.1
    have h2 : φ < π := by
      linarith [hr.2.1, hr.2.2.1, hθ.2.trans_lt FiveSofa.θ₂_lt_two, pi_gt_three]
    exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  set c : E3 := (φ, ψ, lam) with hcdef
  set q := fderiv ℝ (sig θ) c δ with hqdef
  have hq1 : q.1 = 1 := by
    rw [hqdef, fderiv_sig_apply]
    simp only at hwL ⊢
    linarith
  have hq : q = (1, q.2.1, q.2.2) := Prod.ext hq1 rfl
  -- the moments
  have hdI : DifferentiableAt ℝ momI (θ, c) := diffAt_of_SP (p0 := (θ, c)) contDiffOn_MIO hW
  have hdR : DifferentiableAt ℝ momR (θ, c) := diffAt_of_SP (p0 := (θ, c)) contDiffOn_MRO hW
  have hdG : DifferentiableAt ℝ gapD (θ, c) := diffAt_of_SP (p0 := (θ, c)) contDiffOn_gapD hW
  have hIeq : ∀ c' : E3, momI (θ, c') = MIw θ (sig θ c') := fun c' =>
    congrArg (fun x : E3 => x.2.1) (phiO_eq_sig hsne c')
  have hReq : ∀ c' : E3, momR (θ, c') = MRw θ (sig θ c') := fun c' =>
    congrArg (fun x : E3 => x.2.2) (phiO_eq_sig hsne c')
  have hI := partial_sig hdI ((contDiff_MIw θ).differentiable (by norm_num) _) hIeq δ
  have hR := partial_sig hdR ((contDiff_MRw θ).differentiable (by norm_num) _) hReq δ
  have hG := partial_sig hdG ((contDiff_Gw θ).differentiable (by norm_num) _)
    (gapD_eq_Gw hsne) δ
  rw [hI, ← hqdef, hq, clm_apply3, one_mul] at hmI
  rw [hR, ← hqdef, hq, clm_apply3, one_mul] at hmR
  rw [hG, ← hqdef, hq, clm_apply3, one_mul]
  -- the phase response
  have ha := isInvertible_of_det_ne (det_ne_zero_of_injective (sig_injective hsne hl hφ))
  have hδ1 : δ.1 = phiResp θ c q.2.1 q.2.2 := by
    have : (fderiv ℝ (sig θ) c).inverse q = δ := ha.inverse_apply_self δ
    rw [← this, hq, inverse_sig_apply_fst hsne hl hφ]
  simp only
  rw [hδ1]
  exact loss_core_icc hθ hr he hmI hmR

end
end AngledSofa.FiveSofa.L1623

-- copied from SofaProof/FiveSofa/L1623Loss.lean (AngledSofa.FiveSofa.L1623.interfaceGapCrossingO_of_gain)
namespace AngledSofa.FiveSofa.L1623
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ



/-- `InterfaceGapCrossingO_icc` with only the gain half of (16.21) left open. -/
theorem interfaceGapCrossingO_of_gain_icc (hG : GainAtInterface_icc) : InterfaceGapCrossingO_icc :=
  interfaceGapCrossingO_of_icc hG lossAtInterface_icc

end
end AngledSofa.FiveSofa.L1623

-- copied from SofaProof/FiveSofa/L1621Asm.lean (AngledSofa.FiveSofa.L1621.gain_static)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ
open AngledSofa.FiveSofa.Moments intervalIntegral



/-- **The static data at an interface root**: the two arms meet (`U = V`), the bounds of
Lemma 16.1.2, and the final comparison `gain_numeric`. -/
theorem gain_static_icc (h6 : KLmL1608) {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) {φ ψ lam : ℝ}
    (hr : ObtuseTypeRoot θ φ ψ lam) (he : ψ = θ / 2) :
    UP (θ, (φ, ψ, lam)) = VP (θ, (φ, ψ, lam)) ∧
      UP (θ, (φ, ψ, lam)) =
        (fw θ (uP (θ, (φ, ψ, lam))) (θ - ψ - φ) - tan (θ / 2)) / sin θ ∧
      0 ≤ uP (θ, (φ, ψ, lam)) ∧ uP (θ, (φ, ψ, lam)) ≤ 1 ∧ 0 ≤ θ - ψ - φ ∧ θ - ψ - φ ≤ 1 ∧
      0 < Moments.mL (θ - ψ - φ) * (VP (θ, (φ, ψ, lam)) - -cos θ +
          (vP (θ, (φ, ψ, lam)) - VP (θ, (φ, ψ, lam))) / 4) +
        sin θ * ((VP (θ, (φ, ψ, lam)) ^ 2 - uP (θ, (φ, ψ, lam)) ^ 2) / 2 -
          -cos θ * VP (θ, (φ, ψ, lam))) ∧
      sin θ * exp (cos θ / sin θ * (θ - ψ - φ)) *
          ((vP (θ, (φ, ψ, lam)) - 1) / 2 / (1 + (vP (θ, (φ, ψ, lam)) - 1) / 2)) <
        Moments.mL (θ - ψ - φ) * (VP (θ, (φ, ψ, lam)) - -cos θ +
          (vP (θ, (φ, ψ, lam)) - VP (θ, (φ, ψ, lam))) / 4) +
        sin θ * ((VP (θ, (φ, ψ, lam)) ^ 2 - uP (θ, (φ, ψ, lam)) ^ 2) / 2 -
          -cos θ * VP (θ, (φ, ψ, lam))) := by
  have hW := Ico_sub_W_icc hθ
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_bounds_Ico_icc hθ
  have hsne : sin θ ≠ 0 := hs.ne'
  have hθ2 : θ < 2 := hθ.2.trans_lt FiveSofa.θ₂_lt_two
  have hcos0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_gt_three])
  have ha1 : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
  have hsc := sin_sq_add_cos_sq θ
  have hc' := hr
  obtain ⟨hφ0, hψ1, hψ2, hmatch⟩ := hc'
  set L := θ - ψ - φ with hLdef
  have hL0 : 0 < L := by rw [hLdef]; linarith
  have hL1 : L ≤ 1 := by rw [hLdef]; linarith
  set ξ := θ / 2 - φ - L with hξdef
  have hξ0 : ξ = 0 := by rw [hξdef, hLdef, he]; ring
  set u := uOf θ φ lam with hu
  set v := vOf θ φ lam with hv
  have huP : uP (θ, (φ, ψ, lam)) = u := rfl
  have hvP : vP (θ, (φ, ψ, lam)) = v := rfl
  set f := fw θ u L with hf
  set g := gw θ u v L with hg
  set τ := tan (θ / 2) with hτdef
  have e1 : θ - ψ = φ + L := by rw [hLdef]; ring
  have hUP : UP (θ, (φ, ψ, lam)) = (f - τ) / sin θ := by
    simp only [UP]; rw [e1, fMid_shift hsne]
  have hVP : VP (θ, (φ, ψ, lam)) = (g - τ) / sin θ := by
    simp only [VP]; rw [e1, gII_shift hsne]
  -- the root data
  obtain ⟨hM, -⟩ := FiveSofa.momentSetup_obtuse_icc hθ hr
  have hYL : FiveSofa.Moments.pw L (FiveSofa.Y₁a θ φ lam) (FiveSofa.Y₂o θ φ ψ lam) L =
      (g - τ) / sin θ := by
    rw [FiveSofa.Moments.MomentSetup.pw_of_le le_rfl]
    simp only [FiveSofa.Y₁a, gII_shift hsne]; rfl
  have hY0 : FiveSofa.Moments.pw L (FiveSofa.Y₁a θ φ lam) (FiveSofa.Y₂o θ φ ψ lam) 0 = v := by
    rw [FiveSofa.Moments.MomentSetup.pw_of_le hL0.le]
    simp only [FiveSofa.Y₁a, add_zero]
    have e0 := gII_shift hsne φ lam 0
    rw [add_zero] at e0
    rw [e0]
    rw [show gw θ u v 0 = tan (θ / 2) + sin θ * v from linODE_self _ _ _ _]
    field_simp; ring
  have hY10 : FiveSofa.Y₁a θ φ lam 0 = v := by
    rw [← hY0, FiveSofa.Moments.MomentSetup.pw_of_le hL0.le]
  have hV1 : (g - τ) / sin θ < 1 := hYL ▸ hM.V_lt_one
  have hV0 : 2 / 3 < (g - τ) / sin θ := hYL ▸ hM.V_gt
  have hu0 : 0 < u := hM.u_pos
  have hule : u ≤ Moments.kL L / (1 + -cos θ) := hM.u_le
  have hvle : v - 1 ≤ (1 - -cos θ) * (L - Moments.mL L) / sin θ := hY10 ▸ hM.v_le
  have hwv : (g - τ) / sin θ ≤ v := by
    have := hM.V_le (x := 0) ⟨le_rfl, hL0.le⟩
    rw [hYL, hY0] at this; exact this
  have hsharp := sharp_one_sub_V hM
  rw [hYL] at hsharp
  have hLle : L ≤ 0.966 := hM.L_le
  -- the junction: `f = g`
  have hroot : (f - g) * sin θ * C₀ θ ξ +
      S₁ θ ξ * ((cos θ + 1 / 2) * (f + g) + τ - sin θ) = 0 := by
    have e2 : ψ - θ / 2 = ξ := by rw [hξdef, hLdef]; ring
    have h := hmatch.1
    rw [e1, e2, fMid_shift hsne, gII_shift hsne] at h
    exact h
  rw [hξ0, C₀_zero, S₁_zero, mul_one, zero_mul, add_zero] at hroot
  have hfg : f = g := by
    have := (mul_eq_zero.mp hroot).resolve_right hsne
    linarith
  have hEeq : 1 - -cos θ * ((g - τ) / sin θ) = (1 - -cos θ * u) * exp (cos θ / sin θ * L) := by
    have := L1623.one_add_cos_fw hsne u L
    rw [← hf, ← hfg] at *
    linear_combination this
  have hu6 : u < 1 / 6 := hM.u_lt
  have hLπ : L ≤ π := by linarith [pi_gt_three]
  have key := gain_numeric hs (by linarith) (by linarith) ha1 hL0 hL1
    (FiveSofa.Moments.third_le_mL hL0 hLπ) (FiveSofa.Moments.mL_lt hL0 hLle) hu0 hule
    (h6 L hL0 hLle) hV0 hV1 hsharp hvle hwv hEeq
  rw [hUP, hVP, huP, hvP, hfg]
  exact ⟨rfl, by rw [← hfg], hu0.le, by linarith, hL0.le, hL1, key⟩

end
end AngledSofa.FiveSofa.L1621

-- copied from SofaProof/FiveSofa/L1621Asm.lean (AngledSofa.FiveSofa.L1621.gainAtInterface_of)
namespace AngledSofa.FiveSofa.L1621
section
open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631
local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ
open AngledSofa.FiveSofa.Moments intervalIntegral



/-- **The fixed-length gain at the interface** (first inequality of (16.21)), from the open
steps of `L1621Defs.lean`. -/
theorem gainAtInterface_of_icc (h1 : Lem1621_icc) (h2 : EndpointFormula1621_icc) (h3 : Cheb1613_icc)
    (h4 : Chord1622_icc) (h5 : Phase1623_icc) (h6 : KLmL1608) : GainAtInterface_icc := by
  intro θ hθ c hr he v hv1 hvL hmI hmR
  have hd : GainDir_icc θ c v := ⟨hθ, hr, he, hv1, hvL, hmI, hmR⟩
  obtain ⟨hp, -, -⟩ := h1 θ c v hd
  have hEF := h2 θ c v hd
  have hCh := h4 θ c v hd
  have hPh := h5 θ c v hd
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at hr he hEF hCh hPh
  obtain ⟨hUV, hUf, hu0, hu1, hL0, hL1, hpos, hlt⟩ := gain_static_icc h6 hθ hr he
  have hCb := h3 θ hθ _ _ hu0 hu1 hL0 hL1
  rw [← hUf] at hCb
  have hW := Ico_sub_W_icc hθ
  have hs := sin_pos_W hW
  set p0 : P := (θ, (φ, ψ, lam)) with hp0
  -- the derivative of the gap
  have hdV : DifferentiableAt ℝ VP p0 := diffAt_of_SP (p0 := p0) contDiffOn_VP hW
  have hdU : DifferentiableAt ℝ UP p0 := diffAt_of_SP (p0 := p0) contDiffOn_UP hW
  have hD : fderiv ℝ gapD p0 v = fderiv ℝ VP p0 v - fderiv ℝ UP p0 v := by
    have := (hdV.hasFDerivAt.sub hdU.hasFDerivAt).fderiv
    rw [gapD_eq_VP_sub_UP, show (fun p => VP p - UP p) = VP - UP from rfl, this]; rfl
  rw [hD]
  set dP := fderiv ℝ pP p0 v
  set dU := fderiv ℝ UP p0 v
  set dV := fderiv ℝ VP p0 v
  set r := rE p0 with hr
  set E := exp (cos θ / sin θ * (θ - ψ - φ)) with hE
  have hrE : r = E / sin θ := rfl
  set w := VP p0
  set u := uP p0
  set vv := vP p0
  set m := Moments.mL (θ - ψ - φ)
  set Y := (vv - 1) / 2 / (1 + (vv - 1) / 2) with hY
  rw [hUV] at hEF hCb
  -- `s² G ≥ m (…) + s(…)` with `G = dV - dU + r dP`
  have k1 : (w ^ 2 - u ^ 2) / 2 - -cos θ * w ≤ sin θ * (r * dP - dU) := by
    rw [hEF]; linarith
  have k2 := mul_le_mul_of_nonneg_left k1 hs.le
  have hG : m * (w - -cos θ + (vv - w) / 4) + sin θ * ((w ^ 2 - u ^ 2) / 2 - -cos θ * w) ≤
      sin θ ^ 2 * (dV - dU + r * dP) := by
    have e : sin θ ^ 2 * (dV - dU + r * dP) = sin θ ^ 2 * dV + sin θ * (sin θ * (r * dP - dU)) := by
      ring
    rw [e]
    have : m * (w - -cos θ + (vv - w) / 4) = m * (w + cos θ + (vv - w) / 4) := by ring
    linarith
  have hs2 : 0 < sin θ ^ 2 := by positivity
  have hG0 : 0 < dV - dU + r * dP := by
    have := lt_of_lt_of_le hpos hG
    exact pos_of_mul_pos_right this hs2.le
  have hGY : r * Y < dV - dU + r * dP := by
    have h := lt_of_lt_of_le hlt hG
    have e : sin θ * E * Y = sin θ ^ 2 * (r * Y) := by rw [hrE]; field_simp
    rw [e] at h
    exact lt_of_mul_lt_mul_left h hs2.le
  have hr0 : 0 < r := by rw [hrE]; exact div_pos (exp_pos _) hs
  have hrP : r * dP < 0 := mul_neg_of_pos_of_neg hr0 hp
  rcases le_or_gt (1 - 2 * v.2.1) 0 with hm | hm
  · rw [max_eq_left hm, mul_zero]; linarith
  · rw [max_eq_right hm.le]
    have : r * (1 - 2 * v.2.1 + dP) ≤ r * Y := mul_le_mul_of_nonneg_left hPh hr0.le
    nlinarith

end
end AngledSofa.FiveSofa.L1621
