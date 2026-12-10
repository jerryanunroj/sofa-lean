import SofaProof.Obtuse.PatternI.S1931Tails

/-!
# `RefTails` for the obtuse family (Lemma 19.3.3(c), Section 19.3.1)

The tail hypotheses `TailD` for `G_θ`, `π/2 < θ ≤ θ_c`:

* five-phase range `(π/2, θ₂)`: the tail `E_D|_{[0, ψ]}` lies in the rectangle of the
  `Σ`-construction (`SigmaData.rect`, `boxD`), it clears the `β`-walls by Lemma 8.5.2(i) in the
  mirrored form `OSetup.avalEB_ge_all` (Theorem 13.5.4), it ends at `q(χ)` (`junction`), and
  `ρ_β = (1 + F)/2 < 1` on `[φ, ψ]` (`OSetup.Fa_lt_one_tail`);
* three-phase range `[θ₂, θ_c]`: `E_D(τ) ∈ S` (`R2093.Three.mem_e`), the clearance is
  `B_{E_D(x)}(t) ≥ 0` from the proof of Theorem 13.4.5 (`ThreeSofa.Hyp.bW_tail_ge`), the join is
  `q(ψ) = E_D(ψ)` (`qx_psi`, `qy_psi`) with `ψ = χ = θ − t₁` (empty gap), and `ρ ≤ 1`
  (`ThreeSofa.Hyp.rho_le_one`).

`refTails_holds` is the field `refTails` of the reference triple.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.FiveSofa (aval bval InCap Q1 Q2 Mid Fa ED1 ED2 EB1 EB2)
open scoped RealInnerProductSpace

/-- The tail hypotheses on the five-phase range. -/
theorem tailD_five (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) {θ : ℝ}
    (h0 : π / 2 < θ) (h2 : θ < θ₂) (hσ : FiveSofa.ObtuseSigma θ) :
    TailD θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1 (ObtuseMono.armO θ)
      (ObtuseMono.rhoB θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1
        (ObtuseMono.armO θ))
      (FiveSofa.OSetup.breaksD θ (obtuseFivePhaseConstants θ).1
        (obtuseFivePhaseConstants θ).2.1) := by
  obtain ⟨a, b, D⟩ := hσ
  have S := ObtuseMono.sliceHyp_branch po hfv ⟨h0, h2⟩ D
  have OS := ObtuseMono.oSetup_branch po hfv ⟨h0, h2⟩
  set φ := (obtuseFivePhaseConstants θ).1
  set ψ := (obtuseFivePhaseConstants θ).2.1
  have hf := S.hf
  refine ⟨SliceHyp.betaDensity S, S.hφ.le, D.hψ, S.hψχ, fun x hx => ?_,
    fun t ht x hx => ?_, D.junction1, D.junction2, fun x hx => ?_⟩
  · have hb := D.boxD x hx
    have h0' : 0 ≤ ED2 θ (ObtuseMono.armO θ) x := by
      have := D.ED2_mono.monotoneOn ⟨le_rfl, D.hψ.le⟩ hx hx.1
      rwa [FiveSofa.ED2_zero_gen] at this
    exact D.rect _ hb.1 _ ⟨h0', hb.2⟩
  · rw [FiveSofa.bval_eq_aval hf, FiveSofa.ED1_eq hf, sub_sub_cancel, FiveSofa.ED2_eq hf]
    exact OS.avalEB_ge_all ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · rcases lt_or_ge x φ with h | h
    · rw [S.rho_I h]; norm_num
    · rw [S.rho_II h hx.2.le]
      have := OS.Fa_lt_one_tail ⟨h, hx.2.le⟩
      linarith

/-- The tail hypotheses on the three-phase range (with the empty gap `ψ = χ`). -/
theorem tailD_three {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) :
    TailD θ (threePhaseAngle θ) (θ - threePhaseAngle θ) (threePhaseArm θ (threePhaseAngle θ))
      (rho3 θ (threePhaseAngle θ)) {threePhaseAngle θ, θ - threePhaseAngle θ} := by
  obtain ⟨H, h1, h1', hT2, hN, hW, hG0⟩ := three_hyp h2 hc
  have A := three_armFacts h2 hc
  set t₁ := threePhaseAngle θ
  set f := threePhaseArm θ t₁
  have hex : ∀ x ∈ Icc 0 (θ - t₁), ED1 θ f x = ThreeSofa.ex θ t₁ x := fun x hx => by
    rw [ThreeSofa.ex, H.cx_eq hx.1 hx.2]; rfl
  have hey : ∀ x ∈ Icc 0 (θ - t₁), ED2 θ f x = ThreeSofa.ey θ t₁ x := fun x hx => by
    rw [ThreeSofa.ey, H.cy_eq hx.1 hx.2]; rfl
  have hψ0 := H.psi_pos
  refine ⟨three_betaDensity h2 hc, H.t1_pos.le, hψ0, le_rfl, fun x hx => ?_,
    fun t ht x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · have hm := R2093.Three.mem_e H h1 h1' hT2 hW hN hG0 hx
    have := ((A.mem_iff _).1 hm).1
    rw [mk_zero, mk_one] at this
    rwa [hex x hx, hey x hx]
  · rw [hex x hx, hey x hx]
    exact H.bW_tail_ge h1 h1' hT2 hx ⟨ht.1, by linarith [ht.2, H.t1_pos]⟩
  · rw [hex _ ⟨hψ0.le, le_rfl⟩]; exact H.qx_psi.symm
  · rw [hey _ ⟨hψ0.le, le_rfl⟩]; exact H.qy_psi.symm
  · unfold rho3
    rw [if_pos hx.2.le]
    exact H.rho_le_one h1 h1' hT2 hx.2.le

/-- **`RefTails θ`** for `π/2 < θ ≤ θ_c` (the field `refTails` of the reference triple). -/
theorem refTails_holds (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → RefTails θ := by
  intro θ h0 hc
  rcases lt_or_ge θ θ₂ with h | h
  · exact (tailD_five po hfv h0 h (hσ θ h0 h)).refTails (ObtuseMono.Gobtuse_eq_armO h) (phiG_of_lt h) (psiG_of_lt h)
  · exact (tailD_three h hc).refTails (Gobtuse_of_le h) (phiG_of_le h) (psiG_of_le h)

end AngledSofa.Obtuse.PatternI
