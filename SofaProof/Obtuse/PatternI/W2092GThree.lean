import SofaProof.Obtuse.PatternI.W2092GFrame
import SofaProof.ThreeSofa.Niche
import SofaProof.ThreeSofa.Assembly3
import SofaProof.ThreeSofa.Floor

/-!
# The facts on `G_θ` on the three-phase range `[θ₂, θc]`

For `θ₂ ≤ θ ≤ θc`, `G_θ = threePhaseSofa θ t₁` with `t₁ = threePhaseAngle θ`. We prove the
hypotheses `ArmFacts` of `W2092GFrame.lean` for the three-phase arm:

* the contact points `c_β(t)` lie in `G_θ`. This uses the slice description of the cap
  (Lemma 13.3.2, `ThreeSofa.Hyp.cap_iff`), the swept niche (Section 16.5.1,
  `ThreeSofa.sweptNiche_on'`), and the width comparison `c_β₁ ≤ c_β₁(0) ≤ Ln ≤ x₀` (the proof of
  Lemma 13.3.6). On the last phase `c_β` does not move (Lemma 13.4.4);
* `f(0) = 1/s` (`ThreeSofa.Hyp.Cb1_self`, Lemma 13.2.4(d));
* `q₂ ≤ H ≤ 1` (`ThreeSofa.Hyp.qy_le_Hn`, `ThreeSofa.Hyp.Hn_le_one`).

## Main statements

* `three_armFacts`: `ArmFacts θ (threePhaseArm θ (threePhaseAngle θ))` on `[θ₂, θc]`.
* `three_gobtuseFacts`: `GobtuseFacts θ` on `[θ₂, θc]`, given that `G_θ` is regularly closed
  (Proposition 20.9.1).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse

/-- The standing facts of the three-phase family at `θ ∈ [θ₂, θc]`. -/
theorem three_hyp {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) :
    ThreeSofa.Hyp θ (threePhaseAngle θ) ∧ 0 < ThreeSofa.G1 θ (threePhaseAngle θ) ∧
      ThreeSofa.G1 θ (threePhaseAngle θ) ≤ 1 ∧ ThreeSofa.T2 θ (threePhaseAngle θ) ∧
      ThreeSofa.SweptNiche θ (threePhaseAngle θ) ∧
      1 - sin (θ - threePhaseAngle θ) ≤ sin (threePhaseAngle θ) / 2 ∧
      0 < ThreeSofa.GG θ (threePhaseAngle θ) 0 := by
  have hθc := (Theta3.θc_lt_β' ThreePhaseMatch.g3StrictAnti).le
  have hβ : θ ≤ Theta3.β := hc.trans hθc
  have hθ := ThreeSofa.mem_range_of_le h2 hβ
  obtain ⟨hgt, hlt, -⟩ := ThreePhaseMatch.mem_range_bounds hθ
  have hs := ThreePhaseMatch.threePhaseAngle_spec hgt hlt
  have H : ThreeSofa.Hyp θ (threePhaseAngle θ) := ⟨hgt, hlt, hs⟩
  obtain ⟨h1, h1'⟩ := ThreeSofa.T1_of_mem hθ h2 hs
  have hT2 := ThreeSofa.T2_of_le_β h2 hβ hs
  have h56 : θ ≤ 5 * π / 6 := by linarith [Theta3.β_le, pi_lt_d2]
  have hc4 : cos θ < -(1 / 4) := by linarith [ThreeSofa.cos_lt_of_θ₂_le h2 hlt]
  have hG0 := Theta3.G0_pos_of_θc_le hθc θ ⟨h2, hc⟩
  rw [← H.eq_angle, ← H.GG_zero] at hG0
  exact ⟨H, h1, h1', hT2, ThreeSofa.sweptNiche_on' θ _ h2 hc hs,
    H.one_sub_sin_psi_le h1 h1' hT2 hc4 h56, hG0⟩

/-- **`ArmFacts` for the three-phase arm** on `[θ₂, θc]`. -/
theorem three_armFacts {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) :
    ArmFacts θ (threePhaseArm θ (threePhaseAngle θ)) := by
  obtain ⟨H, h1, h1', hT2, hN, hW, hG0⟩ := three_hyp h2 hc
  set t₁ := threePhaseAngle θ
  set f := threePhaseArm θ t₁
  have hψ0 : 0 ≤ θ - t₁ := H.psi_pos.le
  -- The contact points on `[0, ψ]`.
  have hmain : ∀ r ∈ Icc 0 (θ - t₁),
      !₂[ThreeSofa.cx θ t₁ r, ThreeSofa.cy θ t₁ r] ∈ threePhaseSofa θ t₁ := by
    intro r hr
    have hy : ThreeSofa.cy θ t₁ r ∈ Icc (0 : ℝ) 1 := by
      rw [← H.image_cy h1 h1' hT2]; exact ⟨r, hr, rfl⟩
    obtain ⟨r', hr', e1, e2⟩ := H.Lc_spec h1 h1' hT2 hy
    have hrr : r' = r := (H.cy_strictAnti h1 h1' hT2).injOn hr' hr e1
    rw [hrr] at e2
    have hle := H.cx_le_cx0 h1 h1' hT2 hW hr.1 hr.2
    have hx0 := H.cx0_le_x0 h1 h1' hT2 hW
    refine (H.mem_iff_of_swept h1 h1' hT2 hN _ _).2 ⟨hy, ⟨e2.le, by linarith⟩, ?_⟩
    rintro ⟨hyH, hl, -⟩
    have := H.cx0_le_Ln h1 h1' hT2 hW ⟨hy.1, hyH.le⟩
    linarith
  refine ⟨H.θ_pos, H.lt, H.continuous_arm, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · change !₂[ThreeSofa.Cb0 θ f t, ThreeSofa.Cb1 θ f t] ∈ threePhaseSofa θ t₁
    rcases le_total t (θ - t₁) with h | h
    · rw [← H.cx_eq ht.1 h, ← H.cy_eq ht.1 h]
      exact hmain t ⟨ht.1, h⟩
    · rw [(H.Cb_const h).1, (H.Cb_const h).2, ← H.cx_eq hψ0 le_rfl, ← H.cy_eq hψ0 le_rfl]
      exact hmain _ ⟨hψ0, le_rfl⟩
  · have := H.Cb1_self
    rw [ThreeSofa.Cb1, ThreeSofa.Y1_self H.continuous_arm, sub_self] at this
    simp only [f]
    linarith
  · change ThreeSofa.qy θ t₁ t ≤ 1
    exact (H.qy_le_Hn h1 hG0 ht).trans (H.Hn_le_one h1 h1' hT2)

/-- **`GobtuseFacts θ` on the three-phase range `[θ₂, θc]`**, given that `G_θ` is regularly
closed (Proposition 20.9.1). -/
theorem three_gobtuseFacts {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc)
    (hreg : closure (interior (Gobtuse θ)) = Gobtuse θ) : GobtuseFacts θ := by
  have hG : Gobtuse θ = sofaOfArm θ (threePhaseArm θ (threePhaseAngle θ)) := Gobtuse_of_le h2
  exact (three_armFacts h2 hc).gobtuseFacts hG (hG ▸ hreg)

end AngledSofa.Obtuse.PatternI
