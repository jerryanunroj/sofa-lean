import SofaProof.AcuteMono.CornerVar

/-!
# Assembling the Green-form derivative of the area (`FiveGreenArea`)

`fivePhaseArea` is `2 K - M - (D + Q + B)`: the cap term `K`, the reflection constant `M`, and
the niche terms of the `D`-tail, the reversed core and the `B`-tail (`area5_eq_green`). Lemma 9.6.7
differentiates each of these by Green's formula along its own curve:

* `K = ∫_φ^θ c_{α,1} ∂_t c_{α,2}`, with `K' = ∫_φ^θ ρ_α (Ẏ·u_α - f)`; the end terms vanish
  because the heights `c_{α,2}(φ) = 0` and `c_{α,2}(θ) = 1` are fixed (`CapGreen`);
* `B = ∫_{θ-ψ}^θ E_{B,2} ∂_t E_{B,1}`, with `B' = ∫ (1 - ρ_α)(Ẏ·u_α - f) - E_{B,2}(θ - ψ) ·
  d/dθ E_{B,1}(θ - ψ)`; the end term at `θ` vanishes because `E_{B,2}(θ) = 0` (`BGreen`);
* `Q = -∫_φ^{θ-φ} q₂ ∂_t q₁`, with `Q' = ∫ (G Ẏ·u_α + F Ẏ·u_β - τ G) - [q₂ · d/dθ q₁]_φ^{θ-φ}`
  (`CoreGreen`).

These three are the remaining analytic obligations. This file proves the bookkeeping: `D = B`
by the reflection symmetry of the sofa (`DTerm_eq_BTerm`), the end terms cancel by the matching
`q(φ) = E_B(θ - ψ)` along the family and the reflection `q(θ - t) = (M - q₁(t), q₂(t))`, and the
`D`-tail term of `greenRHS` is the `B`-tail term minus `M' q₂(φ)` (`DG_eq`). Together they give
`FiveGreenArea` (`fiveGreenArea_of_pieces`).
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory intervalIntegral FivePhase FiveSofa

/-- The cap term `∫_φ^θ ρ_α sin (θ - t) c_{α,1}`. -/
def capTerm (θ : ℝ) : ℝ :=
  ∫ t in (fivePhaseConstants θ).1..θ,
    rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 (fivePhaseConstants θ).2.2 t *
      sin (θ - t) * Ca1 θ (arm5 θ) t

/-- The `D`-tail term. -/
def DTerm (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(fivePhaseConstants θ).2.1,
    (1 - rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2 (θ - t)) * cos t * ED2 θ (arm5 θ) t

/-- The core term. -/
def coreTerm (θ : ℝ) : ℝ :=
  ∫ t in (fivePhaseConstants θ).1..θ - (fivePhaseConstants θ).1,
    (Ga θ (arm5 θ) t * cos (θ - t) + Fa θ (arm5 θ) t * cos t) * Q2 θ (arm5 θ) t

/-- The `B`-tail term. -/
def BTerm (θ : ℝ) : ℝ :=
  ∫ t in θ - (fivePhaseConstants θ).2.1..θ,
    (1 - rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2 t) * cos (θ - t) * EB2 θ (arm5 θ) t

theorem area5_eq_green (θ : ℝ) :
    area5 θ = 2 * capTerm θ - Mid θ (arm5 θ) - (DTerm θ + coreTerm θ + BTerm θ) := rfl

/-- **Green's formula for the cap term** (open obligation). -/
def CapGreen : Prop :=
  ∀ θ₀ : ℝ, φStar < θ₀ → θ₀ < π / 2 → ∀ Y₁ Y₂ : ℝ → ℝ, IsCornerVariation θ₀ Y₁ Y₂ →
    HasDerivAt capTerm
      (∫ t in (fivePhaseConstants θ₀).1..θ₀,
        rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1
          (fivePhaseConstants θ₀).2.2 t * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t)) θ₀

/-- **Green's formula for the `B`-tail term** (open obligation). -/
def BGreen : Prop :=
  ∀ θ₀ : ℝ, φStar < θ₀ → θ₀ < π / 2 → ∀ Y₁ Y₂ : ℝ → ℝ, IsCornerVariation θ₀ Y₁ Y₂ →
    HasDerivAt BTerm
      ((∫ t in θ₀ - (fivePhaseConstants θ₀).2.1..θ₀,
        (1 - rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1
          (fivePhaseConstants θ₀).2.2 t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t)) -
        EB2 θ₀ (arm5 θ₀) (θ₀ - (fivePhaseConstants θ₀).2.1) *
          deriv (fun θ => EB1 θ (arm5 θ) (θ - (fivePhaseConstants θ).2.1)) θ₀) θ₀

/-- **Green's formula for the core term** (open obligation). -/
def CoreGreen : Prop :=
  ∀ θ₀ : ℝ, φStar < θ₀ → θ₀ < π / 2 → ∀ Y₁ Y₂ : ℝ → ℝ, IsCornerVariation θ₀ Y₁ Y₂ →
    HasDerivAt coreTerm
      ((∫ t in (fivePhaseConstants θ₀).1..θ₀ - (fivePhaseConstants θ₀).1,
        (Ga θ₀ (arm5 θ₀) t * dotA θ₀ Y₁ Y₂ t + Fa θ₀ (arm5 θ₀) t * dotB Y₁ Y₂ t -
          tan (θ₀ / 2) * Ga θ₀ (arm5 θ₀) t)) -
        Q2 θ₀ (arm5 θ₀) (θ₀ - (fivePhaseConstants θ₀).1) *
          deriv (fun θ => Q1 θ (arm5 θ) (θ - (fivePhaseConstants θ).1)) θ₀ +
        Q2 θ₀ (arm5 θ₀) (fivePhaseConstants θ₀).1 *
          deriv (fun θ => Q1 θ (arm5 θ) (fivePhaseConstants θ).1) θ₀) θ₀

section Assembly

variable (pa : AcuteParameters)
include pa

/-- `D = B`: the `D`-tail is the mirror image of the `B`-tail. -/
theorem DTerm_eq_BTerm {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ < π / 2) : DTerm θ = BTerm θ := by
  have S := setup_of pa h₀ h₁
  have hf : Continuous (arm5 θ) := S.continuous_arm
  unfold DTerm BTerm
  have key := intervalIntegral.integral_comp_sub_left
    (fun u => (1 - rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2 u) * cos (θ - u) * EB2 θ (arm5 θ) u)
    (a := 0) (b := (fivePhaseConstants θ).2.1) θ
  simp only [sub_zero] at key
  rw [← key]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [ED2, EB2, Cb2_eq hf, sub_sub_cancel]

/-- The variation of `M = y₁(0) + y₁(θ)`. -/
theorem hasDerivAt_Mid {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsCornerVariation θ₀ Y₁ Y₂) :
    HasDerivAt (fun θ => Mid θ (arm5 θ)) (midDot θ₀ Y₁) θ₀ := by
  have S := setup_of pa h₀ h₁
  have hcos : cos (θ₀ / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, S.h0],
    by linarith [pi_pos, S.h1]⟩).ne'
  have ht : HasDerivAt (fun θ => tan (θ / 2)) (1 / cos (θ₀ / 2) ^ 2 / 2) θ₀ := by
    have := (hasDerivAt_tan hcos).comp θ₀ ((hasDerivAt_id θ₀).div_const 2)
    exact this.congr_deriv (by ring)
  have hy := hasDerivAt_along_sub (t := 0) (by simpa using hY.2.2.1 θ₀ ⟨S.h0.le, le_rfl⟩)
  simp only [sub_zero] at hy
  refine (ht.add hy).congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_) |>.congr_deriv ?_
  · show Mid θ (arm5 θ) = tan (θ / 2) + Y1 θ (arm5 θ) θ
    rw [Mid, Y1_zero]
  · simp only [midDot]; ring

/-- The reflection relations for the variation of the outer corner. -/
theorem corner_sym {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsCornerVariation θ₀ Y₁ Y₂) :
    (∀ t ∈ Icc 0 θ₀, Y₁ (θ₀ - t) + Y1t θ₀ (arm5 θ₀) (θ₀ - t) = midDot θ₀ Y₁ - Y₁ t) ∧
    (∀ t ∈ Icc 0 θ₀, Y₂ (θ₀ - t) + Y2t θ₀ (arm5 θ₀) (θ₀ - t) = Y₂ t) := by
  have hnear : ∀ᶠ θ in 𝓝 θ₀, Continuous (arm5 θ) := by
    filter_upwards [Ioo_mem_nhds h₀ h₁] with θ hθ
    exact (setup_of pa hθ.1 hθ.2).continuous_arm
  have hM := hasDerivAt_Mid pa h₀ h₁ hY
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have ht' : θ₀ - t ∈ Icc 0 θ₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hL := hasDerivAt_along_sub (hY.2.2.1 (θ₀ - t) ht')
    have hR := hM.sub (hasDerivAt_along_const (hY.2.2.1 t ht))
    have heq : (fun θ => Y1 θ (arm5 θ) (θ - t)) =ᶠ[𝓝 θ₀]
        fun θ => Mid θ (arm5 θ) - Y1 θ (arm5 θ) t := by
      filter_upwards [hnear] with θ hθ using Y1_sub hθ t
    exact (hL.congr_of_eventuallyEq heq.symm).unique hR
  · have ht' : θ₀ - t ∈ Icc 0 θ₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hL := hasDerivAt_along_sub (hY.2.2.2 (θ₀ - t) ht')
    have hR := hasDerivAt_along_const (hY.2.2.2 t ht)
    have heq : (fun θ => Y2 θ (arm5 θ) (θ - t)) =ᶠ[𝓝 θ₀] fun θ => Y2 θ (arm5 θ) t := by
      filter_upwards [hnear] with θ hθ using Y2_sub hθ t
    exact (hL.congr_of_eventuallyEq heq.symm).unique hR

/-- `∫_{θ-ψ}^θ (1 - ρ_α) sin (θ - t) = E_{B,2}(θ - ψ) = q₂(φ)`. -/
theorem integral_one_sub_rho_sin {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ < π / 2) :
    ∫ t in θ - (fivePhaseConstants θ).2.1..θ,
      (1 - rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
        (fivePhaseConstants θ).2.2 t) * sin (θ - t) =
      Q2 θ (arm5 θ) (fivePhaseConstants θ).1 := by
  have S := setup_of pa h₀ h₁
  have hf : Continuous (arm5 θ) := S.continuous_arm
  have hi := S.intervalIntegrable_one_sub_rhoA_mul (k := fun t => sin (θ - t)) (by fun_prop)
    (θ - (fivePhaseConstants θ).2.1) θ
  have hi' : IntervalIntegrable (fun t => (rhoA θ (fivePhaseConstants θ).1
      (fivePhaseConstants θ).2.1 (fivePhaseConstants θ).2.2 t - 1) * sin (θ - t)) volume
      (θ - (fivePhaseConstants θ).2.1) θ := by
    convert hi.neg using 1; funext t; simp only [Pi.neg_apply]; ring
  have hFTC := integral_eq_sub_of_deriv_off (breaks_countable θ _ _) (continuous_EB2 hf)
    (fun x hx => S.hasDerivAt_EB2 hx) hi'
  have e1 : ∫ t in θ - (fivePhaseConstants θ).2.1..θ,
      (rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
        (fivePhaseConstants θ).2.2 t - 1) * sin (θ - t) =
      -∫ t in θ - (fivePhaseConstants θ).2.1..θ,
        (1 - rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
          (fivePhaseConstants θ).2.2 t) * sin (θ - t) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; ext t; ring
  have e2 := S.EB2_self
  have e3 := S.match2
  simp only [arm5] at hFTC e1 ⊢
  rw [e1, e2] at hFTC
  rw [e3]
  linarith

/-- **The `D`-tail term of `greenRHS`** is the `B`-tail term minus `M' q₂(φ)`. -/
theorem DG_eq {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsCornerVariation θ₀ Y₁ Y₂) :
    (∫ t in (0 : ℝ)..(fivePhaseConstants θ₀).2.1,
      (1 - rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1
        (fivePhaseConstants θ₀).2.2 (θ₀ - t)) * dotB Y₁ Y₂ t) =
    (∫ t in θ₀ - (fivePhaseConstants θ₀).2.1..θ₀,
      (1 - rhoA θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1
        (fivePhaseConstants θ₀).2.2 t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t)) -
      midDot θ₀ Y₁ * Q2 θ₀ (arm5 θ₀) (fivePhaseConstants θ₀).1 := by
  have S := setup_of pa h₀ h₁
  have hf : Continuous (arm5 θ₀) := S.continuous_arm
  have hs : sin θ₀ ≠ 0 := S.hs.ne'
  obtain ⟨hs₁, hs₂⟩ := corner_sym pa h₀ h₁ hY
  set ψ₀ := (fivePhaseConstants θ₀).2.1
  set ρ := rhoA θ₀ (fivePhaseConstants θ₀).1 ψ₀ (fivePhaseConstants θ₀).2.2
  set M' := midDot θ₀ Y₁
  -- the reflection `t ↦ θ₀ - t`
  have e1 : (∫ t in (0 : ℝ)..ψ₀, (1 - ρ (θ₀ - t)) * dotB Y₁ Y₂ t) =
      ∫ u in θ₀ - ψ₀..θ₀, (1 - ρ u) * dotB Y₁ Y₂ (θ₀ - u) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun u => (1 - ρ u) * dotB Y₁ Y₂ (θ₀ - u)) (a := 0) (b := ψ₀) θ₀
    simp only [sub_sub_cancel, sub_zero] at this
    exact this
  have hψ0 : 0 ≤ θ₀ - ψ₀ := by linarith [S.φ_lt_θψ, S.φpos]
  have hψ1 : θ₀ - ψ₀ ≤ θ₀ := by linarith [S.φpos, S.φψ]
  have e2 : ∫ u in θ₀ - ψ₀..θ₀, (1 - ρ u) * dotB Y₁ Y₂ (θ₀ - u) =
      ∫ u in θ₀ - ψ₀..θ₀, ((1 - ρ u) * (dotA θ₀ Y₁ Y₂ u - arm5 θ₀ u) -
        M' * ((1 - ρ u) * sin (θ₀ - u))) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hψ1] at hu
    have hu' : u ∈ Icc 0 θ₀ := ⟨hψ0.trans hu.1, hu.2⟩
    have a1 := hs₁ u hu'
    have a2 := hs₂ u hu'
    simp only [Y1t, Y2t, sub_sub_cancel] at a1 a2
    rw [neg_div] at a1
    simp only [dotB, dotA]
    have hY1 : Y₁ (θ₀ - u) = M' - Y₁ u +
        (arm5 θ₀ u * cos u + arm5 θ₀ (θ₀ - u) * cos (θ₀ - u)) / sin θ₀ := by linarith
    have hY2 : Y₂ (θ₀ - u) = Y₂ u -
        (arm5 θ₀ u * sin u - arm5 θ₀ (θ₀ - u) * sin (θ₀ - u)) / sin θ₀ := by linarith
    rw [hY1, hY2]
    have hsin : sin θ₀ = sin (θ₀ - u) * cos u + cos (θ₀ - u) * sin u := by
      rw [← sin_add, sub_add_cancel]
    have key : (arm5 θ₀ u * cos u + arm5 θ₀ (θ₀ - u) * cos (θ₀ - u)) / sin θ₀ * sin (θ₀ - u) +
        (arm5 θ₀ u * sin u - arm5 θ₀ (θ₀ - u) * sin (θ₀ - u)) / sin θ₀ * cos (θ₀ - u) =
        arm5 θ₀ u := by
      field_simp
      rw [hsin]; ring
    linear_combination (-(1 - ρ u)) * key
  have i1 := S.intervalIntegrable_one_sub_rhoA_mul
    (k := fun u => dotA θ₀ Y₁ Y₂ u - arm5 θ₀ u)
    (by unfold dotA; have := hY.1; have := hY.2.1; fun_prop) (θ₀ - ψ₀) θ₀
  have i2 := S.intervalIntegrable_one_sub_rhoA_mul (k := fun u => sin (θ₀ - u)) (by fun_prop)
    (θ₀ - ψ₀) θ₀
  rw [e1, e2, intervalIntegral.integral_sub i1 (i2.const_mul M'),
    intervalIntegral.integral_const_mul, integral_one_sub_rho_sin pa h₀ h₁]

theorem hasDerivAt_Q1_phi {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsCornerVariation θ₀ Y₁ Y₂) :
    DifferentiableAt ℝ (fun θ => Q1 θ (arm5 θ) (fivePhaseConstants θ).1) θ₀ := by
  have S := setup_of pa h₀ h₁
  have hc := differentiableAt_fivePhaseConstants pa h₀ h₁
  have hφ : DifferentiableAt ℝ (fun θ => (fivePhaseConstants θ).1) θ₀ :=
    differentiableAt_fst.comp θ₀ hc
  have hφd := hφ.hasDerivAt
  have hcurve : HasDerivAt (fun θ : ℝ => ((θ, (fivePhaseConstants θ).1) : ℝ × ℝ))
      ((1 : ℝ), deriv (fun θ => (fivePhaseConstants θ).1) θ₀) θ₀ :=
    (hasDerivAt_id θ₀).prodMk hφd
  have hY1 := (hY.2.2.1 (fivePhaseConstants θ₀).1 S.mem_φ).comp_hasDerivAt θ₀ hcurve
  have hcos2 : cos (θ₀ / 2) ≠ 0 := (trig_ne S.h0 S.h1).2.2
  have htan : DifferentiableAt ℝ (fun θ => tan (θ / 2)) θ₀ := by
    have := (hasDerivAt_tan hcos2).comp θ₀ ((hasDerivAt_id θ₀).div_const 2)
    exact this.differentiableAt
  have := hY1.differentiableAt.sub ((htan.mul (hφ.cos)).sub hφ.sin)
  exact this

/-- **`FiveGreenArea` from the Green formulas for the cap, the `B`-tail and the core.** -/
theorem fiveGreenArea_of_pieces (hK : CapGreen) (hB : BGreen) (hQ : CoreGreen) :
    FiveGreenArea := by
  intro θ₀ h₀ h₁ Y₁ Y₂ hY
  have S := setup_of pa h₀ h₁
  have hf : Continuous (arm5 θ₀) := S.continuous_arm
  have hs : sin θ₀ ≠ 0 := S.hs.ne'
  have hKd := hK θ₀ h₀ h₁ Y₁ Y₂ hY
  have hBd := hB θ₀ h₀ h₁ Y₁ Y₂ hY
  have hQd := hQ θ₀ h₀ h₁ Y₁ Y₂ hY
  have hM := hasDerivAt_Mid pa h₀ h₁ hY
  have hDd : HasDerivAt DTerm _ θ₀ := hBd.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds h₀ h₁] with θ hθ using DTerm_eq_BTerm pa hθ.1 hθ.2)
  have hA := ((hKd.const_mul 2).sub hM).sub ((hDd.add hQd).add hBd)
  have hA' : HasDerivAt area5 _ θ₀ :=
    hA.congr_of_eventuallyEq (Eventually.of_forall fun θ => area5_eq_green θ)
  refine hA'.congr_deriv ?_
  -- the end terms
  have hmatch : deriv (fun θ => EB1 θ (arm5 θ) (θ - (fivePhaseConstants θ).2.1)) θ₀ =
      deriv (fun θ => Q1 θ (arm5 θ) (fivePhaseConstants θ).1) θ₀ := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds h₀ h₁] with θ hθ
    exact ((setup_of pa hθ.1 hθ.2).match1).symm
  have hrefl : deriv (fun θ => Q1 θ (arm5 θ) (θ - (fivePhaseConstants θ).1)) θ₀ =
      midDot θ₀ Y₁ - deriv (fun θ => Q1 θ (arm5 θ) (fivePhaseConstants θ).1) θ₀ := by
    have heq : (fun θ => Q1 θ (arm5 θ) (θ - (fivePhaseConstants θ).1)) =ᶠ[𝓝 θ₀]
        fun θ => Mid θ (arm5 θ) - Q1 θ (arm5 θ) (fivePhaseConstants θ).1 := by
      filter_upwards [Ioo_mem_nhds h₀ h₁] with θ hθ
      have S' := setup_of pa hθ.1 hθ.2
      exact Q1_sub S'.hs.ne' S'.continuous_arm _
    rw [heq.deriv_eq, deriv_fun_sub hM.differentiableAt (hasDerivAt_Q1_phi pa h₀ h₁ hY), hM.deriv]
  have hEB2 : EB2 θ₀ (arm5 θ₀) (θ₀ - (fivePhaseConstants θ₀).2.1) =
      Q2 θ₀ (arm5 θ₀) (fivePhaseConstants θ₀).1 := S.match2.symm
  have hQ2 : Q2 θ₀ (arm5 θ₀) (θ₀ - (fivePhaseConstants θ₀).1) =
      Q2 θ₀ (arm5 θ₀) (fivePhaseConstants θ₀).1 := Q2_sub hs hf _
  have hDG := DG_eq pa h₀ h₁ hY
  rw [hmatch, hrefl, hEB2, hQ2]
  unfold greenRHS
  rw [hDG]
  simp only [arm5]
  ring

end Assembly

end AngledSofa.AcuteMono
