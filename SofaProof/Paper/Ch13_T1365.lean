import SofaProof.Paper.Ch21Lem2111
import SofaProof.Paper.Ch13_T1345

/-!
# Theorem 13.6.5 (Comparison with the teardrop), part (a) and the closing sentence

Let `T(θ)` be the area of the teardrop (`Tarea`, the closed form of Theorem 14.1.3) and
`G(θ) = |G_θ|` (`ObtuseMono.volG θ`, the measure of the specification's `Gobtuse θ`).

* (a) On `(π/2, θ₂]` the five-phase area decreases strictly to `G₃(θ₂)`. Throughout this
  interval `G > T` (`theorem_13_6_5_a`). Stated as: the five-phase area
  `∫₀^θ ρ_β (1 + cos t) dt` (`ObtuseMono.obtuseFiveArea`) equals `G` on `(π/2, θ₂)`, is strictly
  decreasing there and tends to `G₃(θ₂)` as `θ ↑ θ₂`; `G` is strictly decreasing on `(π/2, θ₂]`
  with `G(θ₂) = G₃(θ₂)`; and `T(θ) < G(θ)` for every `θ ∈ (π/2, θ₂]`.
* "Thus `G − T` decreases strictly on `(π/2, θ₃]`, changing sign at `θc`"
  (`theorem_13_6_5_sign`): `G − T` is strictly decreasing on `(π/2, θ₃]`, vanishes at `θc`,
  `θ₂ < θc < θ₃`, and it is positive before `θc` and negative after it on that interval.

Part (b) is `ThreePhaseMatch.thetaC_existsUnique`, `ThreePhaseMatch.gap_strictAntiOn` with
`ThreePhaseMatch.g3StrictAnti` (`ThreePhase/ThetaC.lean`), as cited in `PAPER_MAP.md`.

Proof of `G > T` (the paper's argument through (b)): `G(θ) ≥ G(θ₂) = G₃(θ₂) > G₃(θc) = T(θc)
> T(θ₂) ≥ T(θ)`, by (a), the strict decrease of `G₃` on `I₃`, the definition of `θc`, and the
strict increase of `T` (Theorem 14.1.3, `Monotonicity.Tarea_strictMonoOn`). On `[θ₂, θ₃]`,
`G = G₃` by Theorem 13.6.1(d) (`ThreeSofa.theorem_13_6_1_d`).
-/

noncomputable section

namespace AngledSofa.Paper.T1365

open Real Set Filter Topology MeasureTheory AngledSofa.ObtuseMono AngledSofa.ThreePhaseMatch

/-- `G₃ ≥ 0` on `[θ₂, θ₃]`: by (13.13), `ρ_β ≥ 1/2` on `[0, θ - t₁]`. -/
theorem G3_nonneg {θ : ℝ} (h2 : θ₂ ≤ θ) (h3 : θ ≤ Theta3.θ₃) : 0 ≤ G3 θ := by
  have hθ := ThreeSofa.mem_range_of_le_θ₃ h2 h3
  have hs := threePhaseSpec_threePhaseAngle Obtuse.Ch21.po hθ
  obtain ⟨hgt, hlt, -⟩ := ThreeSofa.mem_threePhaseRange_bounds hθ
  have H : ThreeSofa.Hyp θ (threePhaseAngle θ) := ⟨hgt, hlt, hs⟩
  obtain ⟨hT1, hT2, hT3, -⟩ := ThreeSofa.theorem_13_6_1_d θ _ h2 h3 hs
  have hr := (ThreeSofa.theorem_13_4_5 hgt hlt hs hT1 hT2 hT3
    (ThreeSofa.G0_nonneg_of_le_θ₃ h2 h3 hs)).2.1
  rw [G3, H.threePhaseArea_eq]
  have hle : 0 ≤ θ - threePhaseAngle θ := by linarith [hs.1, hs.2.1]
  refine intervalIntegral.integral_nonneg hle fun r hr' => ?_
  have := (hr r hr').1
  have : 0 ≤ 1 + cos r := by linarith [neg_one_le_cos r]
  positivity

/-- `G = G₃` on `[θ₂, θ₃]` (Theorem 13.6.1(d)). -/
theorem volG_eq_G3 {θ : ℝ} (h2 : θ₂ ≤ θ) (h3 : θ ≤ Theta3.θ₃) : volG θ = G3 θ := by
  have hθ := ThreeSofa.mem_range_of_le_θ₃ h2 h3
  have hs := threePhaseSpec_threePhaseAngle Obtuse.Ch21.po hθ
  have hv := (ThreeSofa.theorem_13_6_1_d θ _ h2 h3 hs).2.2.2.2
  rw [volG, Gobtuse_of_le h2, hv]
  exact ENNReal.toReal_ofReal (G3_nonneg h2 h3)

theorem θ₂_lt_θc' : θ₂ < θc := θ₂_lt_θc Obtuse.Ch21.po

theorem θc_lt_θ₃' : θc < Theta3.θ₃ := Theta3.θc_lt_θ₃ (θc_le_β Obtuse.Ch21.po')

/-- `G₃(θ₂) > T(θ₂)`: `G₃(θ₂) > G₃(θc) = T(θc) > T(θ₂)`. -/
theorem T_lt_G3_θ₂ : Tarea θ₂ < G3 θ₂ := by
  have po := Obtuse.Ch21.po
  have h1 : G3 θc < G3 θ₂ := g3StrictAnti (mem_threePhaseRange_of_mem_Icc po le_rfl θ₂_lt_θc'.le)
    (mem_threePhaseRange_of_mem_Icc po θ₂_lt_θc'.le le_rfl) θ₂_lt_θc'
  have h2 : Tarea θ₂ < Tarea θc := Monotonicity.Tarea_strictMonoOn
    ⟨(pi_div_two_lt_θ₂ po).le, θ₂_lt_θc'.trans (θc_lt_pi po)⟩
    ⟨(pi_div_two_lt_θc po).le, θc_lt_pi po⟩ θ₂_lt_θc'
  rw [G3_θc g3StrictAnti] at h1
  linarith

/-- **Theorem 13.6.5(a)**. On `(π/2, θ₂]` the five-phase area decreases strictly to `G₃(θ₂)`,
and throughout this interval `G > T`:

* the five-phase area `∫₀^θ ρ_β (1 + cos t) dt` is `|G_θ|` on `(π/2, θ₂)`, is strictly
  decreasing there, and tends to `G₃(θ₂)` as `θ ↑ θ₂`;
* `G(θ) = |G_θ|` is strictly decreasing on `(π/2, θ₂]`, with `G(θ₂) = G₃(θ₂)`;
* `T(θ) < G(θ)` for every `θ ∈ (π/2, θ₂]`. -/
theorem theorem_13_6_5_a :
    (∀ θ ∈ Ioo (π / 2) θ₂, volG θ = obtuseFiveArea θ) ∧
    StrictAntiOn obtuseFiveArea (Ioo (π / 2) θ₂) ∧
    Tendsto obtuseFiveArea (𝓝[<] θ₂) (𝓝 (G3 θ₂)) ∧
    StrictAntiOn volG (Ioc (π / 2) θ₂) ∧ volG θ₂ = G3 θ₂ ∧
    ∀ θ ∈ Ioc (π / 2) θ₂, Tarea θ < volG θ := by
  have po := Obtuse.Ch21.po
  have hform : ∀ θ ∈ Ioo (π / 2) θ₂, volG θ = obtuseFiveArea θ :=
    obtuseFiveAreaFormula po Obtuse.Ch21.valid Obtuse.Ch21.sigma
  have hanti : StrictAntiOn volG (Ioc (π / 2) θ₂) := by
    intro x hx y hy hxy
    exact (ENNReal.toReal_lt_toReal (volume_Gobtuse_ne_top po hy)
      (volume_Gobtuse_ne_top po hx)).mpr (Obtuse.Ch21.fiveAnti hx hy hxy)
  have h₂₃ : θ₂ ≤ Theta3.θ₃ := θ₂_lt_θc'.le.trans θc_lt_θ₃'.le
  have hv2 : volG θ₂ = G3 θ₂ := volG_eq_G3 le_rfl h₂₃
  have hlim : Tendsto volG (𝓝[<] θ₂) (𝓝 (volG θ₂)) :=
    obtuseFiveAreaLeftLimitθ₂ po Obtuse.Ch21.valid
      (ObtuseFive.obtuseBranchEndθ₂_of_regEnd obtuseFiveInputs.unique
        ObtuseFive.regularizedEndθ₂)
  refine ⟨hform, ?_, ?_, hanti, hv2, ?_⟩
  · intro x hx y hy hxy
    rw [← hform x hx, ← hform y hy]
    exact hanti ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hxy
  · rw [← hv2]
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (pi_div_two_lt_θ₂ po)] with θ hθ
    exact hform θ hθ
  · intro θ hθ
    have h1 : volG θ₂ ≤ volG θ := hanti.antitoneOn hθ ⟨pi_div_two_lt_θ₂ po, le_rfl⟩ hθ.2
    have h2 : Tarea θ ≤ Tarea θ₂ := Monotonicity.Tarea_strictMonoOn.monotoneOn
      ⟨hθ.1.le, hθ.2.trans_lt (θ₂_lt_θc'.trans (θc_lt_pi po))⟩
      ⟨(pi_div_two_lt_θ₂ po).le, θ₂_lt_θc'.trans (θc_lt_pi po)⟩ hθ.2
    linarith [T_lt_G3_θ₂]

/-- **Theorem 13.6.5, closing sentence**: `G - T` decreases strictly on `(π/2, θ₃]`, changing
sign at `θc` (with `θ₂ < θc < θ₃`). -/
theorem theorem_13_6_5_sign :
    StrictAntiOn (fun θ => volG θ - Tarea θ) (Ioc (π / 2) Theta3.θ₃) ∧
    θ₂ < θc ∧ θc < Theta3.θ₃ ∧ volG θc = Tarea θc ∧
    (∀ θ ∈ Ioo (π / 2) θc, Tarea θ < volG θ) ∧
    (∀ θ ∈ Ioc θc Theta3.θ₃, volG θ < Tarea θ) := by
  have po := Obtuse.Ch21.po
  obtain ⟨-, -, -, hanti, -, -⟩ := theorem_13_6_5_a
  have h₂₃ : θ₂ ≤ Theta3.θ₃ := θ₂_lt_θc'.le.trans θc_lt_θ₃'.le
  have hπ : Theta3.θ₃ < π :=
    (ThreeSofa.mem_threePhaseRange_bounds (ThreeSofa.mem_range_of_le_θ₃ h₂₃ le_rfl)).2.1
  -- `G` is strictly decreasing on `(π/2, θ₃]`
  have hG : StrictAntiOn volG (Ioc (π / 2) Theta3.θ₃) := by
    intro x hx y hy hxy
    have h3 : ∀ {a b : ℝ}, θ₂ ≤ a → a < b → b ≤ Theta3.θ₃ → volG b < volG a := by
      intro a b ha hab hb
      rw [volG_eq_G3 ha (hab.le.trans hb), volG_eq_G3 (ha.trans hab.le) hb]
      exact g3StrictAnti (ThreeSofa.mem_range_of_le_θ₃ ha (hab.le.trans hb))
        (ThreeSofa.mem_range_of_le_θ₃ (ha.trans hab.le) hb) hab
    rcases le_or_gt y θ₂ with hy2 | hy2
    · exact hanti ⟨hx.1, hxy.le.trans hy2⟩ ⟨hy.1, hy2⟩ hxy
    rcases le_or_gt θ₂ x with hx2 | hx2
    · exact h3 hx2 hxy hy.2
    · have := hanti ⟨hx.1, hx2.le⟩ ⟨pi_div_two_lt_θ₂ po, le_rfl⟩ hx2
      linarith [h3 le_rfl hy2 hy.2]
  have hT : ∀ {x y : ℝ}, x ∈ Ioc (π / 2) Theta3.θ₃ → y ∈ Ioc (π / 2) Theta3.θ₃ → x < y →
      Tarea x < Tarea y := fun hx hy hxy => Monotonicity.Tarea_strictMonoOn
    ⟨hx.1.le, hx.2.trans_lt hπ⟩ ⟨hy.1.le, hy.2.trans_lt hπ⟩ hxy
  have hD : StrictAntiOn (fun θ => volG θ - Tarea θ) (Ioc (π / 2) Theta3.θ₃) :=
    fun x hx y hy hxy => by
      have := hG hx hy hxy
      have := hT hx hy hxy
      simp only; linarith
  have hc : volG θc = Tarea θc := by
    rw [volG_eq_G3 θ₂_lt_θc'.le θc_lt_θ₃'.le, G3_θc g3StrictAnti]
  have hcmem : θc ∈ Ioc (π / 2) Theta3.θ₃ := ⟨pi_div_two_lt_θc po, θc_lt_θ₃'.le⟩
  refine ⟨hD, θ₂_lt_θc', θc_lt_θ₃', hc, ?_, ?_⟩
  · intro θ hθ
    have := hD ⟨hθ.1, hθ.2.le.trans θc_lt_θ₃'.le⟩ hcmem hθ.2
    simp only [hc, sub_self] at this
    linarith
  · intro θ hθ
    have := hD hcmem ⟨(pi_div_two_lt_θc po).trans hθ.1, hθ.2⟩ hθ.1
    simp only [hc, sub_self] at this
    linarith

end AngledSofa.Paper.T1365
