import SofaProof.FiveSofa.OInstance
import SofaProof.Obtuse.GobtuseMem
import SofaProof.AcuteMono.Reduce

/-!
# Theorem 13.6.5(a): the obtuse five-phase area decreases strictly on `(π / 2, θ₂]`

We follow the paper's proof of Theorem 13.6.5(a) (Section 16.5.2, "Comparison with the
teardrop"), which has three steps:

1. On each open five-phase branch, `(π/2, θ₁)` (Gerver type) and `(θ₁, θ₂)` (obtuse type), the
   phase data vary analytically (Theorem 13.6.3), and Proposition 13.3.5 with (9.6) gives
   `G'(θ) = -s ∫_I F G dt`, `I = [φ, θ - φ]`.  This is the named input
   `ObtuseFiveAreaVariation`.
2. `∫_I F G > 0` by positivity on the open core.  This is proved here
   (`coreFGo_pos`), from the validity conditions (P0)–(P4) of Theorem 13.5.4
   (`FiveSofa.FiveValidity`, an existing input of `ObtuseRestInputs`): they give `OSetup` at
   the branch constants (`FiveSofa.oSetup_of_root`), so `F, G > 0` on the core.
3. "The area is continuous at θ₁ and θ₂ by the matching of the phase data": at `θ₂` the last
   five-phase sofa is the first three-phase sofa.  These are the named inputs
   `ObtuseFiveAreaContinuousθ₁` and `ObtuseFiveAreaLeftLimitθ₂`.

The gluing of the two open branches with the junction values is proved here
(`strictAntiOn_Ioc_of_glue`), and so is the passage from the real areas to the measures
(`Gobtuse θ` is compact).  The result is `fiveAnti_of`, the field `fiveAnti` of
`ObtuseRestInputs`.
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa

/-! ## The objects -/

/-- The arm of the five-phase sofa `G_θ` on the Gerver branch, `π / 2 < θ < θ₂`. -/
def armO (θ : ℝ) : ℝ → ℝ :=
  obtuseFivePhaseArm θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1
    (obtuseFivePhaseConstants θ).2.2

/-- `∫_I F G` over the open core `I = [φ, θ - φ]`, with `F = (f - τ)/s`, `G = (g - τ)/s`. -/
def coreFGo (θ : ℝ) : ℝ :=
  ∫ t in (obtuseFivePhaseConstants θ).1..θ - (obtuseFivePhaseConstants θ).1,
    Fa θ (armO θ) t * Ga θ (armO θ) t

/-- The area `G(θ) = |G_θ|` as a real number. -/
def volG (θ : ℝ) : ℝ := (volume (Gobtuse θ)).toReal

/-! ## The named inputs -/

/-- **The variation formula on the open five-phase branches** (proof of Theorem 13.6.5(a),
Section 16.5.2; Theorem 13.6.3 for the analytic dependence of the phase data, and
Proposition 13.3.5 with (9.6) for the derivative): on `(π/2, θ₁)` and on `(θ₁, θ₂)`,
`G'(θ) = -s ∫_I F G` (open obligation). -/
def ObtuseFiveAreaVariation : Prop :=
  ∀ θ ∈ Ioo (π / 2) θ₂, θ ≠ θ₁ → HasDerivAt volG (-(sin θ) * coreFGo θ) θ

/-- **Continuity of the area at `θ₁`** (proof of Theorem 13.6.5(a), Section 16.5.2: "The area is
continuous at θ₁ and θ₂ by the matching of the phase data"), where the Gerver-type branch meets
the obtuse-type branch (open obligation). -/
def ObtuseFiveAreaContinuousθ₁ : Prop := ContinuousAt volG θ₁

/-- **The left limit of the area at `θ₂`** (proof of Theorem 13.6.5(a), Section 16.5.2: "At θ2
the last five-phase sofa is the first three-phase sofa", and the area is continuous there): the
five-phase areas tend to the three-phase area `|G_{θ₂}|` as `θ ↑ θ₂` (open obligation). -/
def ObtuseFiveAreaLeftLimitθ₂ : Prop := Tendsto volG (𝓝[<] θ₂) (𝓝 (volG θ₂))

/-! ## Gluing -/

section Glue

variable {f : ℝ → ℝ} {a b c : ℝ}

/-- Two strictly decreasing open pieces, glued at a point of continuity and closed at the
right end by a left limit, give a function strictly decreasing on `(a, c]`. -/
theorem strictAntiOn_Ioc_of_glue (hbc : b < c) (h1 : StrictAntiOn f (Ioo a b))
    (h2 : StrictAntiOn f (Ioo b c)) (hb : ContinuousAt f b)
    (hc : Tendsto f (𝓝[<] c) (𝓝 (f c))) : StrictAntiOn f (Ioc a c) := by
  have hbl : Tendsto f (𝓝[<] b) (𝓝 (f b)) := hb.tendsto.mono_left nhdsWithin_le_nhds
  have hbr : Tendsto f (𝓝[>] b) (𝓝 (f b)) := hb.tendsto.mono_left nhdsWithin_le_nhds
  have g2 : StrictAntiOn f (Icc b c) :=
    AcuteMono.strictAntiOn_Icc_of_limits hbc h2 (fun _ _ => rfl) rfl rfl hbr hc
  have hleft : ∀ x ∈ Ioo a b, f b < f x := fun x hx => AcuteMono.gt_of_tendsto_right h1 hbl hx
  intro x hx y hy hxy
  rcases lt_or_ge x b with hxb | hxb
  · rcases lt_or_ge y b with hyb | hyb
    · exact h1 ⟨hx.1, hxb⟩ ⟨hx.1.trans hxy, hyb⟩ hxy
    · have e1 := hleft x ⟨hx.1, hxb⟩
      rcases hyb.eq_or_lt with rfl | hyb'
      · exact e1
      · exact (g2 ⟨le_rfl, hbc.le⟩ ⟨hyb, hy.2⟩ hyb').trans e1
  · exact g2 ⟨hxb, hx.2⟩ ⟨hxb.trans hxy.le, hy.2⟩ hxy

end Glue

/-! ## Positivity on the core -/

section Branch

variable (po : ObtuseParameters)
include po

theorem obtuseTriple_branch {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    obtuseTriple θ ((obtuseFivePhaseConstants θ).1, (obtuseFivePhaseConstants θ).2.1,
      (obtuseFivePhaseConstants θ).2.2) :=
  (po.branch.2.2 θ ⟨hθ.1.le, hθ.2⟩).root

theorem oSetup_branch (hfv : FiveValidity) {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    OSetup θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1 (armO θ) :=
  have hV := hfv θ hθ _ (obtuseTriple_branch po hθ)
  oSetup_of_root hθ (obtuseTriple_branch po hθ) hV.P0 hV.P1

/-- **`∫_I F G > 0`** on the five-phase branch, from (P0)–(P4). -/
theorem coreFGo_pos (hfv : FiveValidity) {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) : 0 < coreFGo θ := by
  have S := oSetup_branch po hfv hθ
  have hf := S.hf
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact ((continuous_Fa hf).mul (continuous_Ga hf)).intervalIntegrable _ _
  · intro t ht
    exact mul_pos (S.Fa_pos ⟨ht.1.le, ht.2.le⟩) (S.Ga_pos ⟨ht.1.le, ht.2.le⟩)
  · exact S.φ_lt_θφ

theorem θ₂_lt_pi : θ₂ < π := po.order.2.2.1.trans po.order.2.2.2

/-- `G_θ` has finite area for `π / 2 < θ ≤ θ₂`. -/
theorem volume_Gobtuse_ne_top {θ : ℝ} (hθ : θ ∈ Ioc (π / 2) θ₂) : volume (Gobtuse θ) ≠ ⊤ := by
  have h0 : 0 < θ := lt_trans (by positivity) hθ.1
  have hπ : θ < π := hθ.2.trans_lt (θ₂_lt_pi po)
  unfold Gobtuse
  split_ifs
  · exact (Obtuse.isCompact_sofaOfArm h0 hπ _).measure_lt_top.ne
  · exact (Obtuse.isCompact_sofaOfArm h0 hπ _).measure_lt_top.ne

/-- The real area decreases strictly on an open branch, given the variation formula. -/
theorem volG_strictAntiOn_of_deriv (hfv : FiveValidity) (hV : ObtuseFiveAreaVariation)
    {a b : ℝ} (ha : π / 2 ≤ a) (hb : b ≤ θ₂) (hab : θ₁ ∉ Ioo a b) :
    StrictAntiOn volG (Ioo a b) := by
  have hmem : ∀ x ∈ Ioo a b, x ∈ Ioo (π / 2) θ₂ ∧ x ≠ θ₁ := fun x hx =>
    ⟨⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩, fun h => hab (h ▸ hx)⟩
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x hx
    exact (hV x (hmem x hx).1 (hmem x hx).2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    obtain ⟨hx1, hx2⟩ := hmem x hx
    rw [(hV x hx1 hx2).deriv]
    have h1 := coreFGo_pos po hfv hx1
    have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi (lt_trans (by positivity) hx1.1)
      (hx1.2.trans (θ₂_lt_pi po))
    nlinarith

end Branch

/-- **Theorem 13.6.5(a)**: the area of `G_θ` decreases strictly on `(π / 2, θ₂]`, given the
variation formula on the open branches and the continuity at the junctions, with the
validity conditions (P0)–(P4) of Theorem 13.5.4. -/
theorem fiveAnti_of (po : ObtuseParameters) (hfv : FiveValidity) (hV : ObtuseFiveAreaVariation)
    (hJ₁ : ObtuseFiveAreaContinuousθ₁) (hJ₂ : ObtuseFiveAreaLeftLimitθ₂) :
    StrictAntiOn (fun θ => volume (Gobtuse θ)) (Ioc (π / 2) θ₂) := by
  have h1 : StrictAntiOn volG (Ioo (π / 2) θ₁) :=
    volG_strictAntiOn_of_deriv po hfv hV le_rfl (po.order.2.1.le) (fun h => lt_irrefl _ h.2)
  have h2 : StrictAntiOn volG (Ioo θ₁ θ₂) :=
    volG_strictAntiOn_of_deriv po hfv hV po.order.1.le le_rfl (fun h => lt_irrefl _ h.1)
  have hG := strictAntiOn_Ioc_of_glue po.order.2.1 h1 h2 hJ₁ hJ₂
  intro x hx y hy hxy
  exact (ENNReal.toReal_lt_toReal (volume_Gobtuse_ne_top po hy) (volume_Gobtuse_ne_top po hx)).mp
    (hG hx hy hxy)

end AngledSofa.ObtuseMono
