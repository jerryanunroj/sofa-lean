import SofaProof.FiveSofa.OSigma
import SofaProof.FiveSofa.ObtuseMoves
import SofaProof.ObtuseFive.SignsGerver

/-!
# The obtuse five-phase sofa moves (Theorem 13.5.4 at the constants of Theorem 13.6.3)

For `π/2 < θ < θ₂` and a root `c = (φ, ψ, λ)` of either order of the cuts, the arm
`f = obtuseFivePhaseArm θ φ ψ λ` satisfies `OSetup θ φ ψ f` and the extra hypotheses of
`OSetup.sigmaData`, given the conditions of Theorem 13.5.4 at that root.  Hence
`ObtuseSigma θ` holds and the five-phase sofa is a moving sofa (`fiveMoves_of`).

* `hasDerivAt_fivePhaseArm_ode`, `hasDerivAt_obtuseTypeArm_ode`: the arm equation
  `f' = (g + c f)/s - ρ_α` off the three breaks (Lemma 13.5.2), for the Gerver type and the
  obtuse type.  For the obtuse type the arm is also differentiable at `ψ`, where the two
  middle pieces meet (the junction (J_O)).
* Phase I (Lemma 13.4.1): `f_I` increases and `G` is at least `min (G(0), G(φ))` on `[0, φ]`,
  given `λ ≥ 2`.
* The named conditions `FiveConditions` are those of Theorem 13.5.4 that the paper proves in
  Section 16.5 ("Proof of Theorem 13.6.3(e)") from the bounds (16.1.2) of Lemma 16.1.2.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set MeasureTheory Filter Topology FivePhase ObtuseFive

/-! ### The arm equation, Gerver type (adapted from `Setup.hasDerivAt_arm` in `Arm.lean`) -/

theorem hasDerivAt_fivePhaseArm_ode {θ φ ψ lam : ℝ} (hs : sin θ ≠ 0)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (fivePhaseArm θ φ ψ lam)
      ((fivePhaseArm θ φ ψ lam (θ - t) + cos θ * fivePhaseArm θ φ ψ lam t) / sin θ -
        rhoT θ φ ψ (fivePhaseArm θ φ ψ lam) t) t := by
  have hφT : φ < θ - ψ := by linarith
  have hTχ : θ - ψ < θ - φ := by linarith
  have hψT : ψ ≤ θ - ψ := by linarith
  have arm_V : ∀ {x}, θ - φ < x → fivePhaseArm θ φ ψ lam x = gI θ lam (θ - x) := fun hx =>
    fivePhaseArm_of_gt (by linarith) (by linarith) hx
  simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or] at ht
  obtain ⟨ht1, ht2, ht3⟩ := ht
  rcases lt_or_gt_of_ne ht1 with hA | hA
  · -- phase I
    have hev : fI θ lam =ᶠ[𝓝 t] fivePhaseArm θ φ ψ lam :=
      eventuallyEq_of_mem (Iio_mem_nhds hA) fun x hx => (fivePhaseArm_of_le (le_of_lt hx)).symm
    have h := (hasDerivAt_fI_ode hs lam t).congr_of_eventuallyEq hev.symm
    rw [fivePhaseArm_of_le hA.le, arm_V (by linarith), sub_sub_cancel]
    rw [rhoT, if_pos hA.le]
    exact h
  rcases lt_or_gt_of_ne ht2 with hB | hB
  · -- phases II and III
    have h := hasDerivAt_fivePhaseArm_mid (lam := lam) hA hB
    refine h.congr_deriv ?_
    rw [rhoT, if_neg (not_le.mpr hA), if_pos hB.le, Ga]
    field_simp
    ring
  rcases lt_or_gt_of_ne ht3 with hC | hC
  · -- phase IV
    have hev : fIV θ φ ψ lam =ᶠ[𝓝 t] fivePhaseArm θ φ ψ lam :=
      eventuallyEq_of_mem (Ioo_mem_nhds hB hC) fun x hx =>
        (fivePhaseArm_of_IV (by linarith [hx.1]) hx.1 hx.2.le).symm
    have h := (hasDerivAt_fIV θ φ ψ lam t).congr_of_eventuallyEq hev.symm
    refine h.congr_deriv ?_
    rw [rhoT, if_neg (by linarith), if_neg (not_le.mpr hB), if_pos hC.le, Ga,
      fivePhaseArm_of_IV (by linarith) hB hC.le, fivePhaseArm_of_mid (by linarith) (by linarith)]
    field_simp
    ring
  · -- phase V
    have hev : (fun x => gI θ lam (θ - x)) =ᶠ[𝓝 t] fivePhaseArm θ φ ψ lam :=
      eventuallyEq_of_mem (Ioi_mem_nhds hC) fun x hx => (arm_V hx).symm
    have h := ((hasDerivAt_gI_ode hs lam (θ - t)).comp_const_sub θ t).congr_of_eventuallyEq
      hev.symm
    refine h.congr_deriv ?_
    rw [rhoT, if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hC), arm_V hC,
      fivePhaseArm_of_le (by linarith)]
    ring

/-! ### The arm equation, obtuse type -/

section ObtuseType

variable {θ φ ψ lam : ℝ}

theorem obtuseTypeArm_I {t : ℝ} (h : t ≤ φ) : obtuseTypeArm θ φ ψ lam t = fI θ lam t := by
  rw [obtuseTypeArm, if_pos h]

theorem obtuseTypeArm_II {t : ℝ} (h₁ : φ < t) (h₂ : t ≤ θ - ψ) :
    obtuseTypeArm θ φ ψ lam t = fMid θ φ lam t := by
  rw [obtuseTypeArm, if_neg (not_le.mpr h₁), if_pos h₂]

theorem obtuseTypeArm_M {t : ℝ} (h₀ : φ < θ - ψ) (h₁ : θ - ψ < t) (h₂ : t ≤ ψ) :
    obtuseTypeArm θ φ ψ lam t =
      armMiddle θ (ψ - θ / 2) ((fMid θ φ lam (θ - ψ) + gII θ φ lam (θ - ψ)) / 2) (t - θ / 2) := by
  rw [obtuseTypeArm, if_neg (by linarith), if_neg (not_le.mpr h₁), if_pos h₂]

theorem obtuseTypeArm_III {t : ℝ} (h₀ : φ < θ - ψ) (hψ : θ - ψ ≤ ψ) (h₁ : ψ < t)
    (h₂ : t ≤ θ - φ) : obtuseTypeArm θ φ ψ lam t = gII θ φ lam (θ - t) := by
  rw [obtuseTypeArm, if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr h₁),
    if_pos h₂]

theorem obtuseTypeArm_V {t : ℝ} (h₀ : φ < θ - ψ) (hψ : θ - ψ ≤ ψ) (h₁ : θ - φ < t) :
    obtuseTypeArm θ φ ψ lam t = gI θ lam (θ - t) := by
  rw [obtuseTypeArm, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
    if_neg (not_le.mpr h₁)]

theorem hasDerivAt_obtuseTypeArm_ode (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < π) (hφ : 0 < φ)
    (h1 : θ / 2 ≤ ψ) (h2 : φ < θ - ψ) (hJ : junctionO θ φ ψ lam) {t : ℝ}
    (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (obtuseTypeArm θ φ ψ lam)
      ((obtuseTypeArm θ φ ψ lam (θ - t) + cos θ * obtuseTypeArm θ φ ψ lam t) / sin θ -
        rhoT θ φ ψ (obtuseTypeArm θ φ ψ lam) t) t := by
  set F := obtuseTypeArm θ φ ψ lam with hF
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ₁).ne'
  have hc := cos_ne_half_of hθ₀ hθ₁
  have hTψ : θ - ψ ≤ ψ := by linarith
  have hψχ : ψ < θ - φ := by linarith
  have hC : C₀ θ (ψ - θ / 2) ≠ 0 :=
    (C₀_pos hθ₁ (by rw [abs_le]; constructor <;> linarith)).ne'
  obtain ⟨hl, hr⟩ := armMiddle_of_junction hs hc hC hJ
  set P := (fMid θ φ lam (θ - ψ) + gII θ φ lam (θ - ψ)) / 2 with hP
  -- the two middle pieces
  have hMd : ∀ x, HasDerivAt (fun t => armMiddle θ (ψ - θ / 2) P (t - θ / 2))
      ((armMiddle θ (ψ - θ / 2) P (θ / 2 - x) + cos θ * armMiddle θ (ψ - θ / 2) P (x - θ / 2)) /
        sin θ - (1 + (armMiddle θ (ψ - θ / 2) P (θ / 2 - x) - tan (θ / 2)) / sin θ) / 2) x :=
    fun x => by
      have := (hasDerivAt_armMiddle hs hc hC P (x - θ / 2)).comp_sub_const x (θ / 2)
      rwa [show -(x - θ / 2) = θ / 2 - x by ring] at this
  have hIIId : ∀ x, HasDerivAt (fun t => gII θ φ lam (θ - t))
      ((fMid θ φ lam (θ - x) + cos θ * gII θ φ lam (θ - x)) / sin θ -
        (1 + (fMid θ φ lam (θ - x) - tan (θ / 2)) / sin θ) / 2) x := fun x => by
    refine ((hasDerivAt_gII θ φ lam (θ - x)).comp_const_sub θ x).congr_deriv ?_
    field_simp
    ring
  have rIV : ∀ {x}, θ - ψ < x → x ≤ θ - φ →
      rhoT θ φ ψ F x = (1 + (F (θ - x) - tan (θ / 2)) / sin θ) / 2 := fun h₁ h₂ => by
    rw [rhoT, if_neg (by linarith), if_neg (not_le.mpr h₁), if_pos h₂, Ga]
  simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or] at ht
  obtain ⟨ht1, ht2, ht3⟩ := ht
  rcases lt_or_gt_of_ne ht1 with hA | hA
  · -- phase I
    have hev : fI θ lam =ᶠ[𝓝 t] F :=
      eventuallyEq_of_mem (Iio_mem_nhds hA) fun x hx => (obtuseTypeArm_I (le_of_lt hx)).symm
    have h := (hasDerivAt_fI_ode hs lam t).congr_of_eventuallyEq hev.symm
    rw [hF, obtuseTypeArm_I hA.le, obtuseTypeArm_V h2 hTψ (by linarith), sub_sub_cancel]
    rw [rhoT, if_pos hA.le]
    exact h
  rcases lt_or_gt_of_ne ht2 with hB | hB
  · -- phase II
    have hev : fMid θ φ lam =ᶠ[𝓝 t] F :=
      eventuallyEq_of_mem (Ioo_mem_nhds hA hB) fun x hx => (obtuseTypeArm_II hx.1 hx.2.le).symm
    have h := (hasDerivAt_fMid θ φ lam t).congr_of_eventuallyEq hev.symm
    refine h.congr_deriv ?_
    rw [rhoT, if_neg (not_le.mpr hA), if_pos hB.le, Ga, hF, obtuseTypeArm_II hA hB.le]
    field_simp
    ring
  rcases lt_or_gt_of_ne ht3 with hC' | hC'
  · -- the middle phase and phase IV
    rw [rIV hB hC'.le]
    rcases lt_trichotomy t ψ with hD | hD | hD
    · have hev : (fun t => armMiddle θ (ψ - θ / 2) P (t - θ / 2)) =ᶠ[𝓝 t] F :=
        eventuallyEq_of_mem (Ioo_mem_nhds hB hD) fun x hx =>
          (obtuseTypeArm_M h2 hx.1 hx.2.le).symm
      refine (hMd t).congr_of_eventuallyEq hev.symm |>.congr_deriv ?_
      rw [hF, obtuseTypeArm_M h2 hB hD.le, obtuseTypeArm_M h2 (by linarith) (by linarith),
        show θ - t - θ / 2 = θ / 2 - t by ring]
    · -- at `ψ` the two pieces are glued by the junction (J_O)
      rw [hD]
      have hTψ' : θ - ψ < ψ := by linarith [hB, hD.le, hD.ge]
      have hfT : F (θ - ψ) = fMid θ φ lam (θ - ψ) := obtuseTypeArm_II h2 le_rfl
      have hfψ : F ψ = gII θ φ lam (θ - ψ) := by
        rw [hF, obtuseTypeArm_M h2 hTψ' le_rfl, hr]
      have hL : HasDerivWithinAt F
          ((F (θ - ψ) + cos θ * F ψ) / sin θ - (1 + (F (θ - ψ) - tan (θ / 2)) / sin θ) / 2)
          (Iic ψ) ψ := by
        have h := (hMd ψ).hasDerivWithinAt (s := Iic ψ)
        refine (h.congr_of_eventuallyEq (mem_of_superset (Ioc_mem_nhdsLE hTψ')
          fun x hx => obtuseTypeArm_M h2 hx.1 hx.2) (obtuseTypeArm_M h2 hTψ' le_rfl)).congr_deriv
          ?_
        rw [hfT, hfψ, show θ / 2 - ψ = -(ψ - θ / 2) by ring, hl, hr]
      have hR : HasDerivWithinAt F
          ((F (θ - ψ) + cos θ * F ψ) / sin θ - (1 + (F (θ - ψ) - tan (θ / 2)) / sin θ) / 2)
          (Ici ψ) ψ := by
        have h := (hIIId ψ).hasDerivWithinAt (s := Ici ψ)
        refine (h.congr_of_eventuallyEq (mem_of_superset (Icc_mem_nhdsGE hψχ)
          fun x hx => ?_) hfψ).congr_deriv ?_
        · rcases eq_or_lt_of_le hx.1 with e | e
          · rw [← e]; exact hfψ
          · exact obtuseTypeArm_III h2 hTψ e hx.2
        · rw [hfT, hfψ]
      have := hL.union hR
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · have hev : (fun t => gII θ φ lam (θ - t)) =ᶠ[𝓝 t] F :=
        eventuallyEq_of_mem (Ioo_mem_nhds hD hC') fun x hx =>
          (obtuseTypeArm_III h2 hTψ hx.1 hx.2.le).symm
      refine (hIIId t).congr_of_eventuallyEq hev.symm |>.congr_deriv ?_
      rw [hF, obtuseTypeArm_III h2 hTψ hD hC'.le,
        obtuseTypeArm_II (by linarith) (by linarith)]
  · -- phase V
    have hev : (fun x => gI θ lam (θ - x)) =ᶠ[𝓝 t] F :=
      eventuallyEq_of_mem (Ioi_mem_nhds hC') fun x hx => (obtuseTypeArm_V h2 hTψ hx).symm
    have h := ((hasDerivAt_gI_ode hs lam (θ - t)).comp_const_sub θ t).congr_of_eventuallyEq
      hev.symm
    refine h.congr_deriv ?_
    rw [rhoT, if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hC'), hF,
      obtuseTypeArm_V h2 hTψ hC', obtuseTypeArm_I (by linarith)]
    ring

end ObtuseType

/-! ### Phase I (Lemma 13.4.1) -/

section PhaseI

variable {θ φ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) (hlam : 2 ≤ lam) (hφ : 0 < φ)
  (hφm : φ < θ / 2)
include hθ₀ hθ₁ hlam hφ hφm

/-- `f_I` increases on `[0, φ]` (Lemma 13.4.1). -/
theorem fI_monotoneOn : MonotoneOn (fI θ lam) (Icc 0 φ) := by
  obtain ⟨hs, -, -, -, -, -, -⟩ := obtuse_trig hθ₀ hθ₁
  refine monotoneOn_Icc_of_deriv (fun x _ => (hasDerivAt_fI θ lam x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_fI θ lam x) fun x hx => ?_
  have hc : 1 / 2 ≤ cos x := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith [pi_pos])
      (by linarith [hx.2, pi_pos])
  have h1 := sin_le_one x
  have : sin x / (2 * sin θ) ≤ 1 / (2 * 0.86) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have : -sin x / (2 * sin θ) = -(sin x / (2 * sin θ)) := by ring
  nlinarith

omit hθ₀ hθ₁ hlam hφ hφm in
theorem hasDerivAt_gI' (x : ℝ) :
    HasDerivAt (fun x => -cos x / 2 + cos θ * sin x / (2 * sin θ) - lam * cos (θ - x))
      (sin x / 2 + cos θ * cos x / (2 * sin θ) - lam * sin (θ - x)) x := by
  have h := (((hasDerivAt_cos x).neg.div_const 2).add
    (((hasDerivAt_sin x).const_mul (cos θ)).div_const (2 * sin θ))).sub
    (((hasDerivAt_cos (θ - x)).comp_const_sub θ x).const_mul lam)
  refine h.congr_deriv ?_
  ring

/-- `g_I` is at least `min (g_I(0), g_I(φ))` on `[0, φ]` (Lemma 13.4.1, concavity). -/
theorem gI_min_le {x : ℝ} (hx : x ∈ Icc 0 φ) : min (gI θ lam 0) (gI θ lam φ) ≤ gI θ lam x := by
  obtain ⟨hs, -, -, hc0, -, -, -⟩ := obtuse_trig hθ₀ hθ₁
  have hanti : AntitoneOn (fun x => -cos x / 2 + cos θ * sin x / (2 * sin θ) - lam * cos (θ - x))
      (Icc 0 φ) := by
    refine antitoneOn_Icc_of_deriv (fun x _ => (hasDerivAt_gI' (θ := θ) (lam := lam) x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_gI' (θ := θ) (lam := lam) x) fun x hx => ?_
    have hcx : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos],
      by linarith [hx.2, pi_pos]⟩
    have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_pos])
    have hss : sin x ≤ sin (θ - x) := by
      have e := sin_sub_sin (θ - x) x
      rw [show (θ - x - x) / 2 = θ / 2 - x by ring, show (θ - x + x) / 2 = θ / 2 by ring] at e
      have h1 := sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1, pi_pos] :
        θ / 2 - x ≤ π)
      have h2 := cos_nonneg_of_mem_Icc (x := θ / 2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      nlinarith [mul_nonneg h1 h2]
    have : cos θ * cos x / (2 * sin θ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc0 hcx) (by linarith)
    nlinarith
  refine min_le_of_sign_once (fun x _ => (hasDerivAt_gI θ lam x).continuousAt.continuousWithinAt)
    (fun y _ => hasDerivAt_gI θ lam y) (fun y z hy hz hyz hneg => ?_) hx
  exact (hanti (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hz) hyz).trans hneg

omit hφ hφm in
/-- `G(0) = λ - 1/s² > 1/6`. -/
theorem gI_zero_gt : 1 / 6 < (gI θ lam 0 - tan (θ / 2)) / sin θ := by
  obtain ⟨hs, -, -, -, -, -, hinv⟩ := obtuse_trig hθ₀ hθ₁
  have hs0 : sin θ ≠ 0 := by linarith
  have e : (gI θ lam 0 - tan (θ / 2)) / sin θ = lam - (1 / sin θ) ^ 2 := by
    simp only [gI, sin_zero, cos_zero, sub_zero, tan_half_eq hs0]
    field_simp
    ring
  rw [e]
  have : (1 / sin θ) ^ 2 < 1.17 ^ 2 := by
    have : 0 < 1 / sin θ := by positivity
    nlinarith
  nlinarith

end PhaseI

/-! ### The conditions of Theorem 13.5.4 at the five-phase constants -/

/-- **The conditions of Theorem 13.5.4 at a five-phase root** `(φ, ψ, λ)`, for the arm
`f = obtuseFivePhaseArm θ φ ψ λ` (with `F = (f - τ)/s`, `G(t) = F(θ - t)`):

* (P0) `φ + 2L ≤ π`, `L = θ - ψ - φ`;
* (P1) `F` increases strictly on `[φ, θ - φ]`;
* `F(ψ) ≥ 1/2` and `F(θ/2) < 1`: for `ψ < θ/2` this is (P2); in either order the paper gets
  `F(ψ) = V > 2/3` from (16.1.2) ("Proof of Theorem 13.6.3(e)", Section 16.5), and for
  `ψ ≥ θ/2` the second bound follows from (P1) and `F(ψ) < 1`;
* (P3) `s min (G(0), G(φ)) > G(φ) - 1`;
* (P4) `sin φ > G(φ) (θ - φ - π/2)₊²`;
* `u = F(φ) < 1/6`, from (16.1.2) of Lemma 16.1.2; Section 16.5 ("The swept niche") uses it
  with Lemma 13.4.1 to get `G > F` on phase I.

The paper proves all of them in Section 16.5 ("Proof of Theorem 13.6.3(e)") from the bounds
(16.1.2) of Lemma 16.1.2 (`0 < u < 1/6`, `1 < v < 5/3`, `2/3 < V < 1`, `2 ≤ λ < 11/4`, ...). -/
structure FiveConditions (θ φ ψ lam : ℝ) : Prop where
  P0 : φ + 2 * (θ - ψ - φ) ≤ π
  P1 : StrictMonoOn (Fa θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - φ))
  P2a : 1 / 2 ≤ Fa θ (obtuseFivePhaseArm θ φ ψ lam) ψ
  P2b : Fa θ (obtuseFivePhaseArm θ φ ψ lam) (θ / 2) < 1
  P3 : Ga θ (obtuseFivePhaseArm θ φ ψ lam) φ - 1 <
    sin θ * min (Ga θ (obtuseFivePhaseArm θ φ ψ lam) 0) (Ga θ (obtuseFivePhaseArm θ φ ψ lam) φ)
  P4 : Ga θ (obtuseFivePhaseArm θ φ ψ lam) φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ
  u_lt : Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ < 1 / 6

/-- **Theorem 13.6.3(e), the validity conditions** (proved in Section 16.5 from Lemma 16.1.2):
at every five-phase root on `(π/2, θ₂)`, of either order of the cuts, the conditions
`FiveConditions` of Theorem 13.5.4 hold. -/
def FiveValidity : Prop :=
  ∀ θ ∈ Ioo (π / 2) θ₂, ∀ c, obtuseTriple θ c → FiveConditions θ c.1 c.2.1 c.2.2

/-! ### `OSetup` at a root -/

section Root

variable {θ φ ψ lam : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂)
include hθ

theorem lt_two_pi_div_three : θ < 2 * π / 3 := hθ.2.trans θ₂_lt_two_pi_div_three

omit hθ in
/-- At a root the arm is `f_I` on phase I and `g_I(θ - ·)` on phase V. -/
theorem phaseI_of_root (hc : obtuseTriple θ (φ, ψ, lam)) :
    (∀ x ∈ Icc 0 φ, obtuseFivePhaseArm θ φ ψ lam x = fI θ lam x) ∧
      ∀ x ∈ Icc 0 φ, obtuseFivePhaseArm θ φ ψ lam (θ - x) = gI θ lam x := by
  rcases hc with ⟨hφ, hφψ, hψ, hJ, -⟩ | ⟨hφ, h1, h2, -⟩
  · simp only [obtuseFivePhaseArm, if_pos hψ]
    refine ⟨fun x hx => fivePhaseArm_of_le hx.2, fun x hx => ?_⟩
    rcases eq_or_lt_of_le hx.2 with e | e
    · rw [e, fivePhaseArm_of_IV (by linarith) (by linarith) le_rfl]; exact hJ
    · rw [fivePhaseArm_of_gt (by linarith) (by linarith) (by linarith), sub_sub_cancel]
  · simp only at h1 h2
    simp only [obtuseFivePhaseArm, if_neg (not_lt.mpr h1)]
    refine ⟨fun x hx => obtuseTypeArm_I hx.2, fun x hx => ?_⟩
    rcases eq_or_lt_of_le hx.2 with e | e
    · rw [e, obtuseTypeArm_III (by linarith) (by linarith) (by linarith) le_rfl, sub_sub_cancel,
        gII_self]
    · rw [obtuseTypeArm_V (by linarith) (by linarith) (by linarith), sub_sub_cancel]

/-- **`OSetup` at a root** of either order, given (P0) and (P1). -/
theorem oSetup_of_root (hc : obtuseTriple θ (φ, ψ, lam)) (hP0 : φ + 2 * (θ - ψ - φ) ≤ π)
    (hP1 : StrictMonoOn (Fa θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - φ))) :
    OSetup θ φ ψ (obtuseFivePhaseArm θ φ ψ lam) := by
  have hθ₀ := hθ.1
  have hθ₁ := lt_two_pi_div_three hθ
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

/-- **Theorem 13.5.4 at a five-phase root**: the niche boundary satisfies `SigmaData`. -/
theorem sigmaData_of_root (hc : obtuseTriple θ (φ, ψ, lam)) (hlam : 2 ≤ lam)
    (hV : FiveConditions θ φ ψ lam) :
    ∃ a b, SigmaData θ (obtuseFivePhaseArm θ φ ψ lam) φ ψ a b := by
  have S := oSetup_of_root hθ hc hV.P0 hV.P1
  have hθ₀ := hθ.1
  have hθ₁ := lt_two_pi_div_three hθ
  obtain ⟨hfI, hgI⟩ := phaseI_of_root hc
  set f := obtuseFivePhaseArm θ φ ψ lam with hf
  have hFa : ∀ x ∈ Icc 0 φ, Fa θ f x = (fI θ lam x - tan (θ / 2)) / sin θ := fun x hx => by
    rw [Fa, hfI x hx]
  have hGa : ∀ x ∈ Icc 0 φ, Ga θ f x = (gI θ lam x - tan (θ / 2)) / sin θ := fun x hx => by
    rw [Ga, hgI x hx]
  have h0φ : (0 : ℝ) ∈ Icc 0 φ := ⟨le_rfl, S.hφ.le⟩
  have hφφ : φ ∈ Icc 0 φ := ⟨S.hφ.le, le_rfl⟩
  have hφm := S.φ_lt_m
  -- phase I
  have hF : ∀ x ∈ Icc 0 φ, Fa θ f x ≤ Fa θ f φ := fun x hx => by
    rw [hFa x hx, hFa φ hφφ]
    have := fI_monotoneOn hθ₀.le hθ₁ hlam S.hφ hφm hx hφφ hx.2
    exact div_le_div_of_nonneg_right (by linarith) S.hs.le
  have hmin : ∀ x ∈ Icc 0 φ, min (Ga θ f 0) (Ga θ f φ) ≤ Ga θ f x := fun x hx => by
    have := gI_min_le hθ₀.le hθ₁ hlam S.hφ hφm hx
    rw [hGa x hx, hGa 0 h0φ, hGa φ hφφ]
    rcases le_total (gI θ lam 0) (gI θ lam φ) with h | h
    · rw [min_eq_left h] at this
      exact (min_le_left _ _).trans (div_le_div_of_nonneg_right (by linarith) S.hs.le)
    · rw [min_eq_right h] at this
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith) S.hs.le)
  have hG1 := S.one_lt_Ga_phi
  have hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x := fun x hx => by
    have h1 : (Ga θ f φ - 1) * sin (ψ + x) ≤ Ga θ f φ - 1 := by
      nlinarith [sin_le_one (ψ + x)]
    have h2 := mul_le_mul_of_nonneg_left (hmin x hx) S.hs.le
    linarith [hV.P3]
  have hFG : ∀ x ∈ Icc 0 φ, Fa θ f x < Ga θ f x := fun x hx => by
    have h0 := gI_zero_gt hθ₀.le hθ₁ hlam
    rw [← hGa 0 h0φ] at h0
    have := hmin x hx
    have : 1 / 6 < min (Ga θ f 0) (Ga θ f φ) := lt_min h0 (by linarith)
    linarith [hF x hx, hV.u_lt]
  exact ⟨_, _, S.sigmaData (by linarith) hF hG hFG hV.P2a hV.P2b hV.P4⟩

end Root

/-- **`ObtuseSigma` on `(π/2, θ₂)`** from uniqueness of the root (Theorem 13.6.3(b)), the bound on
`λ` (Theorem 13.6.3(a)) and the validity conditions (Theorem 13.6.3(e)). -/
theorem obtuseSigma_of (hU : FiveUnique) (hL : LamBounds) (hV : FiveValidity) :
    ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ := by
  intro θ h0 h1
  have hc := root_constants hU ⟨h0.le, h1⟩
  exact sigmaData_of_root ⟨h0, h1⟩ hc (hL θ ⟨h0.le, h1⟩ _ hc).1 (hV θ ⟨h0, h1⟩ _ hc)

/-- **The obtuse five-phase sofa is a moving sofa** (Theorem 12.4.1 / Theorem 13.6.3(e) with
Theorem 13.5.4), from the named inputs `FiveUnique`, `LamBounds` and `FiveValidity`. -/
theorem fiveMoves_of (hU : FiveUnique) (hL : LamBounds) (hV : FiveValidity) :
    Obtuse.FiveMoves :=
  fiveMoves_of_sigma (obtuseSigma_of hU hL hV)

end FiveSofa

end AngledSofa
