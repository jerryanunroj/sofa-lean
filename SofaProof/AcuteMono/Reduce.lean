import SofaProof.FiveSofa.Area
import SofaProof.RightAngle.Bridge

/-!
# The acute five-phase branch of Corollary 22.2.1

Corollary 22.2.1 ("Monotonicity in the angle") asserts that `μ = sofaConstant` is strictly
decreasing on `(0, θc]`. This file treats the acute five-phase branch `[φ*, π/2]`: it proves
`StrictAntiOn sofaConstant (Icc φStar (π / 2))` (`h5_of`) from three analytic facts about the
five-phase area `area5 θ = fivePhaseArea θ c(θ)`, `c = fivePhaseConstants`:

* `FiveAreaVariation`: the variation formula of the proof of Corollary 22.2.1 on the open
  branch, `μ'(θ) = -s ∫_I F(t) G(t) dt` with `I = [φ, θ - φ]` (the corner-contact interval,
  Theorem 10.3.3's balance `ρ_α - (1 - ρ_α) 1_{[θ-ψ,θ]} = G 1_I`), for `φ* < θ < π/2`;
* `FiveAreaLimitLeft`: continuity of the area at `φ*` from the right ("as `θ ↓ φ*` the cuts and
  the displacement tend to zero ... giving continuity of area by Green's formula",
  Theorem 10.5.1, Remark A.3.2);
* `FiveAreaLimitRight`: continuity at `π/2` from the left ("at `π/2` the two families meet at
  Gerver's sofa").

Proved here: `F, G > 0` on the core (Lemma 10.6.1), hence `μ' < 0` on the open branch; the
values of `μ` on the branch (`μ(φ*) = A₁(φ*)`, `μ(θ) = |G_θ| = area5 θ` for `φ* < θ < π/2`
given the height bound of Proposition A.5.1, and Baek's value at `π/2`); and the gluing of the
open branch with its two endpoints through the one-sided limits.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory

/-- The five-phase arm at the selected constants `c(θ) = fivePhaseConstants θ`. -/
def arm5 (θ : ℝ) : ℝ → ℝ :=
  fivePhaseArm θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 (fivePhaseConstants θ).2.2

/-- The area `|G_θ|` of the five-phase sofa at the selected constants (Theorem 10.4.1). -/
def area5 (θ : ℝ) : ℝ :=
  FiveSofa.fivePhaseArea θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
    (fivePhaseConstants θ).2.2

/-- `∫_I F(t) G(t) dt` over the corner-contact interval `I = [φ, θ - φ]`, with
`F = (f - τ)/s`, `G = (g - τ)/s`. -/
def coreFG (θ : ℝ) : ℝ :=
  ∫ t in (fivePhaseConstants θ).1..θ - (fivePhaseConstants θ).1,
    FiveSofa.Fa θ (arm5 θ) t * FiveSofa.Ga θ (arm5 θ) t

/-- **The variation formula** of the proof of Corollary 22.2.1 on the acute five-phase branch:
`μ'(θ) = -s ∫_I F G` for `φ* < θ < π/2` (open obligation). -/
def FiveAreaVariation : Prop :=
  ∀ θ : ℝ, φStar < θ → θ < π / 2 → HasDerivAt area5 (-(sin θ) * coreFG θ) θ

/-- Continuity of the five-phase area at `φ*`: it tends to the one-phase area `A₁(φ*)` as
`θ ↓ φ*` (proof of Corollary 22.2.1; Theorem 10.5.1, Remark A.3.2) (open obligation). -/
def FiveAreaLimitLeft : Prop :=
  Tendsto area5 (𝓝[>] φStar) (𝓝 (A₁ φStar))

/-- Continuity of the five-phase area at `π/2`: it tends to the area of Gerver's sofa as
`θ ↑ π/2` (proof of Corollary 22.2.1) (open obligation). -/
def FiveAreaLimitRight : Prop :=
  Tendsto area5 (𝓝[<] (π / 2)) (𝓝 (volume GerverFormula.sofa).toReal)

/-! ## Signs on the open branch -/

theorem setup_of (pa : AcuteParameters) {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ < π / 2) :
    FiveSofa.Setup θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2 :=
  ⟨(φStar_pos pa).trans h₀, h₁, fivePhaseSpec_fivePhaseConstants pa h₀ h₁.le⟩

/-- `∫_I F G > 0`: both arms exceed `τ` (Lemma 10.6.1). -/
theorem coreFG_pos (pa : AcuteParameters) {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ < π / 2) :
    0 < coreFG θ := by
  have S := setup_of pa h₀ h₁
  have hf : Continuous (arm5 θ) := S.continuous_arm
  have hφ := S.φpos
  have hlt := S.φ_lt_θφ
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · apply Continuous.intervalIntegrable
    unfold FiveSofa.Fa FiveSofa.Ga
    fun_prop
  · intro t ht
    have ht' : t ∈ Icc 0 θ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact mul_pos (S.Fa_pos ht') (S.Ga_pos ht')
  · exact hlt

/-- On the open branch the five-phase area is strictly decreasing, given the variation
formula. -/
theorem area5_strictAntiOn (pa : AcuteParameters) (hV : FiveAreaVariation) :
    StrictAntiOn area5 (Ioo φStar (π / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x hx
    exact (hV x hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hV x hx.1 hx.2).deriv]
    have := coreFG_pos pa hx.1 hx.2
    have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi ((φStar_pos pa).trans hx.1)
      (by linarith [hx.2, pi_pos])
    nlinarith

/-! ## Gluing an open branch with one-sided limits -/

section Glue

variable {f : ℝ → ℝ} {a b La Lb : ℝ}

theorem lt_of_tendsto_left (hf : StrictAntiOn f (Ioo a b)) (hL : Tendsto f (𝓝[>] a) (𝓝 La))
    {x : ℝ} (hx : x ∈ Ioo a b) : f x < La := by
  have hz : (a + x) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have h1 : f x < f ((a + x) / 2) := hf hz hx (by linarith [hx.1])
  have h2 : f ((a + x) / 2) ≤ La := by
    apply ge_of_tendsto hL
    filter_upwards [Ioo_mem_nhdsGT (show a < (a + x) / 2 by linarith [hx.1])] with w hw
    exact (hf ⟨hw.1, by linarith [hw.2, hz.2]⟩ hz hw.2).le
  linarith

theorem gt_of_tendsto_right (hf : StrictAntiOn f (Ioo a b)) (hL : Tendsto f (𝓝[<] b) (𝓝 Lb))
    {x : ℝ} (hx : x ∈ Ioo a b) : Lb < f x := by
  have hz : (x + b) / 2 ∈ Ioo a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have h1 : f ((x + b) / 2) < f x := hf hx hz (by linarith [hx.2])
  have h2 : Lb ≤ f ((x + b) / 2) := by
    apply le_of_tendsto hL
    filter_upwards [Ioo_mem_nhdsLT (show (x + b) / 2 < b by linarith [hx.2])] with w hw
    exact (hf hz ⟨by linarith [hw.1, hz.1], hw.2⟩ hw.1).le
  linarith

/-- A function on `[a, b]` that is strictly decreasing inside and whose endpoint values are the
one-sided limits is strictly decreasing on `[a, b]`. -/
theorem strictAntiOn_Icc_of_limits {g : ℝ → ℝ} (hab : a < b) (hf : StrictAntiOn f (Ioo a b))
    (hgf : ∀ x ∈ Ioo a b, g x = f x) (hga : g a = La) (hgb : g b = Lb)
    (hLa : Tendsto f (𝓝[>] a) (𝓝 La)) (hLb : Tendsto f (𝓝[<] b) (𝓝 Lb)) :
    StrictAntiOn g (Icc a b) := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hxa
  · rw [hga]
    rcases hy.2.eq_or_lt with rfl | hyb
    · rw [hgb]
      exact (gt_of_tendsto_right hf hLb hm).trans (lt_of_tendsto_left hf hLa hm)
    · rw [hgf y ⟨hxy, hyb⟩]; exact lt_of_tendsto_left hf hLa ⟨hxy, hyb⟩
  · rcases hy.2.eq_or_lt with rfl | hyb
    · rw [hgb, hgf x ⟨hxa, hxy⟩]; exact gt_of_tendsto_right hf hLb ⟨hxa, hxy⟩
    · rw [hgf x ⟨hxa, hxy.trans hyb⟩, hgf y ⟨hxa.trans hxy, hyb⟩]
      exact hf ⟨hxa, hxy.trans hyb⟩ ⟨hxa.trans hxy, hyb⟩ hxy

end Glue

/-! ## The values of `μ` on the branch -/

theorem sofaConstant_eq_area5 (pa : AcuteParameters) (ba : AcuteBounds)
    (hH : ∀ θ, φStar < θ → θ < π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
      FiveSofa.FiveHeight θ φ ψ lam)
    {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ < π / 2) :
    sofaConstant θ = ENNReal.ofReal (area5 θ) := by
  obtain ⟨φ, ψ, lam, hs, -, hv⟩ := ba.five θ h₀ h₁.le
  have he := hs.eq_fivePhaseConstants pa h₀ h₁.le
  rw [hv, FiveSofa.volume_fivePhaseSofa ((φStar_pos pa).trans h₀) h₁ hs (hH θ h₀ h₁ φ ψ lam hs),
    area5, ← he]

theorem gerver_ne_top : volume GerverFormula.sofa ≠ ⊤ := by
  rw [← RightAngle.sofaConstant_pi_div_two_eq_volume_gerverFormula_sofa,
    RightAngle.sofaConstant_pi_div_two]
  exact MovingSofa.sofaConstant_ne_top

theorem one_le_gerver : (1 : ℝ) ≤ (volume GerverFormula.sofa).toReal := by
  have h : (1 : ENNReal) ≤ volume GerverFormula.sofa := by
    rw [← RightAngle.sofaConstant_pi_div_two_eq_volume_gerverFormula_sofa,
      RightAngle.sofaConstant_pi_div_two]
    exact MovingSofa.one_le_sofaConstant
  have := ENNReal.toReal_mono gerver_ne_top h
  simpa using this

/-! ## The acute five-phase branch of Corollary 22.2.1 -/

/-- **Corollary 22.2.1 on `[φ*, π/2]`**, from the variation formula and the continuity of the
five-phase area at both ends. -/
theorem h5_of (pa : AcuteParameters) (ba : AcuteBounds)
    (hH : ∀ θ, φStar < θ → θ < π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
      FiveSofa.FiveHeight θ φ ψ lam)
    (hV : FiveAreaVariation) (hL : FiveAreaLimitLeft) (hR : FiveAreaLimitRight) :
    StrictAntiOn sofaConstant (Icc φStar (π / 2)) := by
  have hlt := φStar_lt_pi_div_two pa
  have hpos := φStar_pos pa
  set gv := (volume GerverFormula.sofa).toReal
  -- the real values of `μ` on the branch
  set g : ℝ → ℝ := fun x => if x = φStar then A₁ φStar else if x = π / 2 then gv else area5 x
    with hg
  have hgf : ∀ x ∈ Ioo φStar (π / 2), g x = area5 x := fun x hx => by
    simp only [hg, if_neg hx.1.ne', if_neg hx.2.ne]
  have hga : g φStar = A₁ φStar := by simp [hg]
  have hgb : g (π / 2) = gv := by simp [hg, hlt.ne']
  have hA := strictAntiOn_Icc_of_limits hlt (area5_strictAntiOn pa hV) hgf hga hgb hL hR
  have hval : ∀ x ∈ Icc φStar (π / 2), sofaConstant x = ENNReal.ofReal (g x) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hxa
    · rw [hga]; exact (ba.one φStar hpos le_rfl).2.2
    rcases hx.2.eq_or_lt with rfl | hxb
    · rw [hgb, RightAngle.sofaConstant_pi_div_two_eq_volume_gerverFormula_sofa,
        ENNReal.ofReal_toReal gerver_ne_top]
    rw [hgf x ⟨hxa, hxb⟩]
    exact sofaConstant_eq_area5 pa ba hH hxa hxb
  have hgpos : ∀ x ∈ Icc φStar (π / 2), 0 < g x := by
    intro x hx
    have h1 : 0 < gv := lt_of_lt_of_le one_pos one_le_gerver
    rcases hx.2.eq_or_lt with rfl | hxb
    · rw [hgb]; exact h1
    · have := hA hx ⟨hlt.le, le_rfl⟩ hxb
      rw [hgb] at this
      linarith
  intro x hx y hy hxy
  rw [hval x hx, hval y hy]
  exact (ENNReal.ofReal_lt_ofReal_iff (hgpos x hx)).2 (hA hx hy hxy)

end AngledSofa.AcuteMono
