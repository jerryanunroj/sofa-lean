import SofaProof.FiveSofa.BoundsLam
import SofaProof.AcuteMono.RA.Clearance

/-!
# `λ ≥ 2` at the right angle for a Gerver-type root (Lemma 16.1.2 at `θ = π/2`)

At `θ = π/2`, `𝖺 = 0` and the identity (16.1.5) reads `λ² = (1 + v)² + u + u²`.  A Gerver-type
root satisfies the sign conditions (`gerver_signs`), so it is a five-phase sofa in the sense
of `FivePhaseSpec`.  The acute clearance argument, which holds for `θ ≤ π/2`, then gives
`v = G(φ) > 1` (`FiveSofa.RA.Setup.one_lt_Ga_phi`, from the proof of Lemma 10.6.2).  Hence
`λ > 2`.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set FivePhase ObtuseFive

/-- The identity (16.1.5) at `θ = π/2`, `λ² = (1 + v)² + u + u²`, with `u > 0` and `v > 1`. -/
theorem lam_ge_right_of {φ lam : ℝ} (hφ : 0 < φ) (hφ2 : φ < π / 2)
    (hf : tan (π / 2 / 2) < fI (π / 2) lam φ)
    (hv1 : 1 < (gI (π / 2) lam φ - tan (π / 2 / 2)) / sin (π / 2)) : 2 ≤ lam := by
  set θ := π / 2 with hθ
  have hs1 : sin θ = 1 := sin_pi_div_two
  have hc0 : cos θ = 0 := cos_pi_div_two
  have hs : 0 < sin θ := by rw [hs1]; norm_num
  have hτ : tan (θ / 2) = sin θ / (1 + cos θ) := by
    rw [tan_half_eq hs.ne', div_eq_div_iff hs.ne' (by rw [hc0]; norm_num), hs1, hc0]; norm_num
  have hid := lam_sq_identity (S := sin θ) (C := cos θ) (P := sin φ) (Q := cos φ) (L := lam)
    (u := (fI θ lam φ - tan (θ / 2)) / sin θ) (v := (gI θ lam φ - tan (θ / 2)) / sin θ)
    hs.ne' (by rw [hc0]; norm_num) (sin_sq_add_cos_sq θ) (sin_sq_add_cos_sq φ)
    (by rw [fI, hτ]) (by rw [gI, hτ, sin_sub])
  set u := (fI θ lam φ - tan (θ / 2)) / sin θ with hu
  set v := (gI θ lam φ - tan (θ / 2)) / sin θ with hv
  have hu0 : 0 < u := div_pos (by linarith) hs
  rw [hc0] at hid
  have hid' : lam ^ 2 = (1 + v) ^ 2 + u + u ^ 2 := by rw [hid]; ring
  have hlam0 : 0 < lam := by
    have hsp : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos])
    have hfI : fI θ lam φ = (1 + cos φ) / 2 + lam * sin φ := by
      rw [fI, hs1]; ring
    have hτ1 : tan (θ / 2) = 1 := by rw [hτ, hs1, hc0]; norm_num
    have hu' : u = (1 + cos φ) / 2 + lam * sin φ - 1 := by
      rw [hu, hfI, hτ1, hs1, div_one]
    by_contra hn
    push Not at hn
    have : lam * sin φ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn hsp.le
    linarith [cos_le_one φ]
  have h4 : 4 < lam ^ 2 := by rw [hid']; nlinarith
  nlinarith

/-- **`λ ≥ 2` at a Gerver-type root at the right angle.** -/
theorem lam_ge_right_gerver {φ ψ lam : ℝ} (hG : GerverTypeRoot (π / 2) φ ψ lam) : 2 ≤ lam := by
  set θ := π / 2 with hθ
  have h0 : 0 < θ := by positivity
  have hθ₁ : θ < 2 * π / 3 := by rw [hθ]; linarith [pi_pos]
  have hs1 : sin θ = 1 := sin_pi_div_two
  have hc0 : cos θ = 0 := cos_pi_div_two
  have hs : 0 < sin θ := by rw [hs1]; norm_num
  obtain ⟨hf, hg⟩ := gerver_signs le_rfl hθ₁ hG
  obtain ⟨hφ, hφψ, hψ, hJ, hM⟩ := hG
  have hspec : FivePhaseSpec θ φ ψ lam := by
    refine ⟨hφ, hφψ, hψ, ?_, ?_, hJ, hM⟩
    · rw [fivePhaseArm_of_le le_rfl]; exact hf.le
    · rw [fivePhaseArm_of_IV (by linarith) (by linarith) le_rfl, hJ]; exact hg.le
  have S : RA.Setup θ φ ψ lam := ⟨h0, le_rfl, hspec⟩
  have hv1 : 1 < Ga θ (fivePhaseArm θ φ ψ lam) φ := S.one_lt_Ga_phi
  have hgφ : fivePhaseArm θ φ ψ lam (θ - φ) = gI θ lam φ := by
    rw [fivePhaseArm_of_IV (by linarith) (by linarith) le_rfl, hJ]
  have hfφ : fivePhaseArm θ φ ψ lam φ = fI θ lam φ := fivePhaseArm_of_le le_rfl
  rw [Ga, hgφ] at hv1
  exact lam_ge_right_of hφ (by linarith) hf hv1

/-- **`λ ≥ 2` at an obtuse-type root at the right angle**, given the other monotonicity bounds
of Lemma 16.1.2 there (`Y' < 0` and the middle piece).  At `θ = π/2` phase II is the line
`F(t) = u + (t - φ)`, so (P1) holds, and the clearance of the niche boundary gives `v > 1`. -/
theorem lam_ge_right_obtuse {φ ψ lam : ℝ} (hO : ObtuseTypeRoot (π / 2) φ ψ lam)
    (hY : StrictAntiOn (Ga (π / 2) (obtuseFivePhaseArm (π / 2) φ ψ lam)) (Icc φ (π / 2 - ψ)))
    (hmid : StrictMonoOn (Fa (π / 2) (obtuseFivePhaseArm (π / 2) φ ψ lam)) (Icc (π / 2 - ψ) ψ)) :
    2 ≤ lam := by
  set θ := π / 2 with hθ
  have h0 : 0 < θ := by positivity
  have hθ₁ : θ < 2 * π / 3 := by rw [hθ]; linarith [pi_pos]
  have hπ : θ < π := by rw [hθ]; linarith [pi_pos]
  have hs1 : sin θ = 1 := sin_pi_div_two
  have hc0 : cos θ = 0 := cos_pi_div_two
  have hs : 0 < sin θ := by rw [hs1]; norm_num
  have hτ : tan (θ / 2) = sin θ / (1 + cos θ) := by
    rw [tan_half_eq hs.ne', div_eq_div_iff hs.ne' (by rw [hc0]; norm_num), hs1, hc0]; norm_num
  have hτ1 : tan (θ / 2) = 1 := by rw [hτ, hs1, hc0]; norm_num
  have hc : obtuseTriple θ (φ, ψ, lam) := Or.inr hO
  set f := obtuseFivePhaseArm θ φ ψ lam with hfdef
  obtain ⟨hφ, h1, h2, hM⟩ := hO
  -- phase II: `F' = 1`
  have hII : StrictMonoOn (Fa θ f) (Icc φ (θ - ψ)) := by
    have hm : StrictMonoOn (fMid θ φ lam) (Icc φ (θ - ψ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_fMid θ φ lam).continuousOn fun x _ => ?_
      rw [(hasDerivAt_fMid θ φ lam x).deriv, hc0, hs1, hτ1]; norm_num
    intro x hx y hy hxy
    simp only [Fa]
    rw [hfdef, arm_phaseII hc hx, arm_phaseII hc hy]
    have := hm hx hy hxy
    exact div_lt_div_of_pos_right (by linarith) hs
  have hYr : StrictMonoOn (Fa θ f) (Icc ψ (θ - φ)) := fun x hx y hy hxy => by
    have := hY ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith : θ - y < θ - x)
    simpa only [Ga_eq, sub_sub_cancel] using this
  have P1 : StrictMonoOn (Fa θ f) (Icc φ (θ - φ)) :=
    StrictMonoOn.Icc_glue (StrictMonoOn.Icc_glue hII hmid (by linarith) (by linarith)) hYr
      (by linarith) (by linarith)
  have hG : StrictAntiOn (Ga θ f) (Icc φ (θ - φ)) :=
    fun x hx y hy hxy => P1 ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hfφ : f φ = fI θ lam φ := (phaseI_of_root hc).1 φ ⟨hφ.le, le_rfl⟩
  have hgφ : f (θ - φ) = gI θ lam φ := (phaseI_of_root hc).2 φ ⟨hφ.le, le_rfl⟩
  have hfI : tan (θ / 2) < fI θ lam φ := (obtuse_signs_bounds le_rfl hθ₁ ⟨hφ, h1, h2, hM⟩).1
  have hF : 0 < Fa θ f φ := by rw [Fa, hfφ]; exact div_pos (by linarith) hs
  have hf_eq : f = obtuseTypeArm θ φ ψ lam := funext fun t => if_neg (not_lt.mpr h1)
  have hJ : junctionO θ φ ψ lam := hM.1
  have hv1 : 1 < Ga θ f φ := by
    rw [hf_eq] at hG hF ⊢
    have S : OSetup θ φ ψ (obtuseTypeArm θ φ ψ lam) :=
      { h0 := h0, hπ := hπ, hφ := hφ, hφψ := by linarith, hψχ := h2
        hf := continuous_obtuseTypeArm le_rfl hπ hφ.le h1 (by linarith) hJ
        ode := fun t ht => hasDerivAt_obtuseTypeArm_ode le_rfl hπ hφ h1 (by linarith) hJ ht
        matching := hM.2, G_anti := hG, F_pos := hF, P0 := by linarith }
    exact S.one_lt_Ga_phi
  rw [Ga, hgφ] at hv1
  exact lam_ge_right_of hφ (by linarith) hfI hv1

end FiveSofa

end AngledSofa
