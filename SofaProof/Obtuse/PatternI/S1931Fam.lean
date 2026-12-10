import SofaProof.Obtuse.PatternI.S1931Dens
import SofaProof.ObtuseMono.AreaFormula

/-!
# Proposition 19.3.2 for both families of `G_θ`

We verify the density data of `S1931Dens.lean` for the two families of `G_θ`:

* the five-phase sofa (`π/2 < θ < θ₂`), with the datum `(φ, ψ)` of its constants and the
  balanced density `ρ_β = rhoB` of table (13.3), from the slice data `SliceHyp`
  (`ObtuseMono/SliceArea.lean`);
* the three-phase sofa (`θ₂ ≤ θ ≤ θc`), with the datum `(t₁, θ − t₁)` and
  `ρ_β = 1/2` on `[0, t₁)`, `(1 + F)/2` on `[t₁, θ − t₁]` and `0` afterward
  (`ThreeSofa.rho`, Lemma 13.4.4 for the last phase).

## Main statements

* `psiG θ = ψ_G`, the second cut of the datum of `G_θ`.
* `prop1932_holds`: **Proposition 19.3.2** (`Prop1932 θ ψ_G`) for `π/2 < θ ≤ θc`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory Filter AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.FiveSofa (aval bval InCap InWedge Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 Mid Fa Ga ED1 ED2)
open scoped RealInnerProductSpace ENNReal

/-- `ψ_G`: the second cut of the datum of `G_θ` (Proposition 19.3.2). For `θ < θ₂` it is the
second five-phase constant; for `θ ≥ θ₂` it is `θ − t₁`. -/
def psiG (θ : ℝ) : ℝ :=
  if θ < θ₂ then (obtuseFivePhaseConstants θ).2.1 else θ - threePhaseAngle θ

theorem intervalIntegrable_of_bound {ρ g : ℝ → ℝ} (hρ : Measurable ρ) (hg : Continuous g)
    (h : ∀ t, |ρ t| ≤ g t) (a b : ℝ) : IntervalIntegrable ρ volume a b := by
  refine (hg.intervalIntegrable a b).mono_fun hρ.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs]
  exact (h t).trans (le_abs_self _)

/-! ## The five-phase family -/

section Five

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ}

theorem measurable_rhoB (hf : Continuous f) : Measurable (ObtuseMono.rhoB θ φ ψ f) := by
  have hF := (FiveSofa.continuous_Fa (θ := θ) hf).measurable
  unfold ObtuseMono.rhoB
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      ((hF.const_add 1).div_const 2)
      (Measurable.ite (measurableSet_le measurable_id measurable_const) hF measurable_const))

theorem abs_rhoB_le (t : ℝ) : |ObtuseMono.rhoB θ φ ψ f t| ≤ 1 + |Fa θ f t| := by
  have := abs_nonneg (Fa θ f t)
  unfold ObtuseMono.rhoB
  split_ifs
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  · rw [abs_div, abs_two]
    have := abs_add_le 1 (Fa θ f t)
    rw [abs_one] at this; linarith
  · linarith
  · rw [abs_zero]; linarith

/-- The density data of the five-phase sofa, from the slice data. -/
theorem SliceHyp.betaDensity (S : ObtuseMono.SliceHyp θ f φ ψ a b B) :
    BetaDensity θ f (ObtuseMono.rhoB θ φ ψ f) B where
  arm := S.armFacts
  countable := S.hB
  meas := measurable_rhoB S.hf
  integ := intervalIntegrable_of_bound (measurable_rhoB S.hf)
    (continuous_const.add (FiveSofa.continuous_Fa S.hf).abs) abs_rhoB_le
  nonneg := fun t ht => by
    unfold ObtuseMono.rhoB
    split_ifs with h1 h2 h3
    · norm_num
    · have := S.hF t ⟨not_lt.1 h1, h2.trans S.hψχ⟩; linarith
    · exact (S.hF t ⟨not_lt.1 h1, h3⟩).le
    · exact le_rfl
  d1 := fun t ht hB => by
    have e : Cb1 θ f = fun s => ED1 θ f s - sin s := by funext s; simp [FiveSofa.ED1]
    rw [e]
    exact ((S.hED1 t ht hB).sub (hasDerivAt_sin t)).congr_deriv (by ring)
  d2 := fun t ht hB => by
    have e : Cb2 θ f = fun s => ED2 θ f s + cos s := by funext s; simp [FiveSofa.ED2]
    rw [e]
    exact ((S.hED2 t ht hB).add (hasDerivAt_cos t)).congr_deriv (by ring)

/-- The balance law (13.3) of the table `rhoB`. -/
theorem rhoB_balance (hφψ : φ ≤ ψ) (hψχ : ψ ≤ θ - φ) {x : ℝ} (hx : x ∈ Icc 0 θ) :
    ObtuseMono.rhoB θ φ ψ f x =
      (if x ∈ Icc φ (θ - φ) then Fa θ f x else 0) +
        (if x ∈ Icc 0 ψ then 1 - ObtuseMono.rhoB θ φ ψ f x else 0) := by
  unfold ObtuseMono.rhoB
  simp only [mem_Icc]
  by_cases h1 : x < φ
  · rw [if_pos h1, if_neg (by intro h; linarith [h.1]), if_pos ⟨hx.1, by linarith⟩]; ring
  rw [if_neg h1]
  push Not at h1
  by_cases h2 : x ≤ ψ
  · rw [if_pos h2, if_pos ⟨h1, h2.trans hψχ⟩, if_pos ⟨hx.1, h2⟩]; ring
  rw [if_neg h2]
  push Not at h2
  by_cases h3 : x ≤ θ - φ
  · rw [if_pos h3, if_pos ⟨h1, h3⟩, if_neg (by intro h; linarith [h.2])]; ring
  · rw [if_neg h3, if_neg (by intro h; exact h3 h.2), if_neg (by intro h; linarith [h.2])]
    ring

theorem phiG_of_lt {θ : ℝ} (h : θ < θ₂) : phiG θ = (obtuseFivePhaseConstants θ).1 := by
  rw [phiG, if_pos h]

theorem psiG_of_lt {θ : ℝ} (h : θ < θ₂) : psiG θ = (obtuseFivePhaseConstants θ).2.1 := by
  rw [psiG, if_pos h]

theorem phiG_of_le {θ : ℝ} (h : θ₂ ≤ θ) : phiG θ = threePhaseAngle θ := by
  rw [phiG, if_neg (not_lt.2 h)]

theorem psiG_of_le {θ : ℝ} (h : θ₂ ≤ θ) : psiG θ = θ - threePhaseAngle θ := by
  rw [psiG, if_neg (not_lt.2 h)]

/-- **Proposition 19.3.2** on the five-phase range `(π/2, θ₂)`. -/
theorem prop1932_five (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) {θ : ℝ}
    (h0 : π / 2 < θ) (h2 : θ < θ₂) (hσ : FiveSofa.ObtuseSigma θ) : Prop1932 θ (psiG θ) := by
  obtain ⟨a, b, D⟩ := hσ
  have S := ObtuseMono.sliceHyp_branch po hfv ⟨h0, h2⟩ D
  rw [psiG_of_lt h2]
  have hφ := phiG_of_lt h2
  refine prop1932_of_density (SliceHyp.betaDensity S) (ObtuseMono.Gobtuse_eq_armO h2) (hφ ▸ S.hφ)
    (hφ ▸ S.hφm) (hφ ▸ S.hφψ) (hφ ▸ S.hψχ) fun x hx _ => ?_
  rw [hφ]
  exact rhoB_balance S.hφψ S.hψχ hx

end Five

/-! ## The three-phase family -/

section Three

/-- The density `ρ_β` of the three-phase sofa: `ThreeSofa.rho` on `[0, θ − t₁]` and `0` on the
last phase, where `c_β` does not move (Lemma 13.4.4). -/
def rho3 (θ t₁ t : ℝ) : ℝ := if t ≤ θ - t₁ then ThreeSofa.rho θ t₁ t else 0

variable {θ : ℝ}

theorem three_betaDensity (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) :
    BetaDensity θ (threePhaseArm θ (threePhaseAngle θ)) (rho3 θ (threePhaseAngle θ))
      {threePhaseAngle θ, θ - threePhaseAngle θ} := by
  obtain ⟨H, h1, h1', hT2, -, -, -⟩ := three_hyp h2 hc
  set t₁ := threePhaseAngle θ
  have hrc := H.continuous_rho
  have hm : Measurable (rho3 θ t₁) :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) hrc.measurable
      measurable_const
  refine ⟨three_armFacts h2 hc, (countable_singleton _).insert _, hm,
    intervalIntegrable_of_bound hm hrc.abs fun t => ?_, fun t ht => ?_, fun t ht hB => ?_,
    fun t ht hB => ?_⟩
  · unfold rho3; split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  · unfold rho3; split_ifs with h
    · linarith [H.rho_ge_half h1 h1' hT2 h]
    · exact le_rfl
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hB
    rcases lt_or_gt_of_ne hB.2 with h | h
    · have e := (H.hasDerivAt_Cb ⟨⟨ht.1, h⟩, hB.1⟩).1
      unfold rho3; rw [if_pos h.le]; exact e
    · have hev : (fun s => Cb1 θ (threePhaseArm θ t₁) s) =ᶠ[nhds t]
          fun _ => Cb1 θ (threePhaseArm θ t₁) (θ - t₁) := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        exact (H.Cb_const (le_of_lt hs)).1
      unfold rho3; rw [if_neg (not_le.2 h), zero_mul, neg_zero]
      exact (hasDerivAt_const t _).congr_of_eventuallyEq hev
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hB
    rcases lt_or_gt_of_ne hB.2 with h | h
    · have e := (H.hasDerivAt_Cb ⟨⟨ht.1, h⟩, hB.1⟩).2
      unfold rho3; rw [if_pos h.le]; exact e
    · have hev : (fun s => Cb2 θ (threePhaseArm θ t₁) s) =ᶠ[nhds t]
          fun _ => Cb2 θ (threePhaseArm θ t₁) (θ - t₁) := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        exact (H.Cb_const (le_of_lt hs)).2
      unfold rho3; rw [if_neg (not_le.2 h), zero_mul, neg_zero]
      exact (hasDerivAt_const t _).congr_of_eventuallyEq hev

/-- **Proposition 19.3.2** on the three-phase range `[θ₂, θc]`. -/
theorem prop1932_three (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) : Prop1932 θ (psiG θ) := by
  obtain ⟨H, -, -, -, -, -, -⟩ := three_hyp h2 hc
  rw [psiG_of_le h2]
  have hφ := phiG_of_le h2
  have hp := H.t1_pos
  have hl := H.t1_lt
  refine prop1932_of_density (three_betaDensity h2 hc) (Gobtuse_of_le h2) (hφ ▸ hp) (hφ ▸ hl)
    (by rw [hφ]; linarith) (by rw [hφ]) fun x hx hB => ?_
  rw [hφ]
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hB
  unfold rho3 ThreeSofa.rho
  by_cases h1 : x ≤ θ - threePhaseAngle θ
  · rw [if_pos h1, if_pos (show x ∈ Icc 0 (θ - threePhaseAngle θ) from ⟨hx.1, h1⟩)]
    by_cases h3 : x ≤ threePhaseAngle θ
    · rw [if_pos h3, if_neg (show x ∉ Icc (threePhaseAngle θ) (θ - threePhaseAngle θ) from
        fun h => hB.1 (le_antisymm h3 h.1))]
      ring
    · rw [if_neg h3, if_pos (show x ∈ Icc (threePhaseAngle θ) (θ - threePhaseAngle θ) from
        ⟨(not_le.1 h3).le, h1⟩)]
      simp only [ThreeSofa.FF, Fa]; ring
  · rw [if_neg h1, if_neg (show x ∉ Icc (threePhaseAngle θ) (θ - threePhaseAngle θ) from
      fun h => h1 h.2), if_neg (show x ∉ Icc 0 (θ - threePhaseAngle θ) from fun h => h1 h.2)]
    ring

end Three

/-- **Proposition 19.3.2** (`Prop1932 θ ψ_G`) for `π/2 < θ ≤ θc`. -/
theorem prop1932_holds (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → Prop1932 θ (psiG θ) := by
  intro θ h0 hc
  rcases lt_or_ge θ θ₂ with h | h
  · exact prop1932_five po hfv h0 h (hσ θ h0 h)
  · exact prop1932_three h hc

end AngledSofa.Obtuse.PatternI
