import SofaProof.ObtuseMono.ObtuseArmSmooth4
import SofaProof.ObtuseMono.AreaDerivReduce
import SofaProof.AcuteMono.CornerVar

/-!
# The variation of the outer corner along the obtuse branch (`ObtuseCornerVariation`)

The outer corner of the five-phase sofa at angle `θ` is
`y₁(θ, t) = τ(θ) - (∫_0^t h₁(θ, x) dx) / sin θ` and `y₂(θ, t) = 1 + (∫_0^t h₂(θ, x) dx) / sin θ`,
with `h₁(θ, x) = f(θ - x) cos (θ - x) + f(x) cos x`, `h₂(θ, x) = f(θ - x) sin (θ - x) - f(x) sin x`
and `f = armO θ`.  At `θ₀ ∈ (π/2, θ₂)`, `θ₀ ≠ θ₁`, the map `θ ↦ h_i(θ, x)` is a continuous
selection of the `C¹` functions of `(γ(θ), x)` given by the phase formulas, with `γ` strictly
differentiable at `θ₀` (Theorem 13.6.3(a), from `GerverSimple` and `ObtuseSimple`).  So it is
Lipschitz near `θ₀`, uniformly in `x` (`AcuteMono.lipschitz_sel`), and it is differentiable at
`θ₀` off the breakpoints (`hasDerivAt_armO`, `hasDerivAt_armO_refl`).  By
`AcuteMono.hasFDerivAt_primitive_family` the outer corner is jointly differentiable at
`(θ₀, t)`, and its variation at fixed time is continuous.  This proves `ObtuseCornerVariation`
(`obtuseCornerVariation`), the regularity of the family used in Lemma 9.6.7.

The premise `DifferentiableAt ℝ obtuseFivePhaseConstants θ₀` of `ObtuseCornerVariation` is not
enough for the uniform Lipschitz bounds; we use the strict differentiability of the branch,
which holds off `θ₁` under `GerverSimple` and `ObtuseSimple` (the hypotheses of
`ObtuseMono.obtuseConstDiff`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory ObtuseFive
open AcuteMono (lipschitz_sel primD primD_eq continuous_primD hasFDerivAt_primitive_family
  family_deriv_props Y1t Y2t)
open scoped NNReal Interval

/-- The integrand of `y₁`. -/
def hY1O (θ x : ℝ) : ℝ := armO θ (θ - x) * cos (θ - x) + armO θ x * cos x

/-- The integrand of `y₂`. -/
def hY2O (θ x : ℝ) : ℝ := armO θ (θ - x) * sin (θ - x) - armO θ x * sin x

/-- The variation of the arm at fixed time `x` (off the breakpoints). -/
def armDO (θ₀ x : ℝ) : ℝ := fderiv ℝ (armQ (phO θ₀ x)) (gamO θ₀, x) (gamOD θ₀, 0)

/-- The variation of `θ ↦ armO θ (θ - x)` (off the breakpoints). -/
def armDRO (θ₀ x : ℝ) : ℝ := fderiv ℝ (armQR (phO θ₀ (θ₀ - x))) (gamO θ₀, x) (gamOD θ₀, 0)

/-- The variation of `h₁` at fixed time. -/
def hY1dO (θ₀ x : ℝ) : ℝ :=
  armDRO θ₀ x * cos (θ₀ - x) + armO θ₀ (θ₀ - x) * -sin (θ₀ - x) + armDO θ₀ x * cos x

/-- The variation of `h₂` at fixed time. -/
def hY2dO (θ₀ x : ℝ) : ℝ :=
  armDRO θ₀ x * sin (θ₀ - x) + armO θ₀ (θ₀ - x) * cos (θ₀ - x) - armDO θ₀ x * sin x

theorem Y1_armO_eq (θ t : ℝ) :
    FiveSofa.Y1 θ (armO θ) t = tan (θ / 2) - (∫ x in (0 : ℝ)..t, hY1O θ x) / sin θ := by
  simp [FiveSofa.Y1, outerCorner, hY1O]

theorem Y2_armO_eq (θ t : ℝ) :
    FiveSofa.Y2 θ (armO θ) t = 1 + (∫ x in (0 : ℝ)..t, hY2O θ x) / sin θ := by
  simp [FiveSofa.Y2, outerCorner, hY2O]

/-- The open region of the branch off `θ₁`. -/
def URg : Set ℝ := Ioo (π / 2) θ₂ ∩ {θ₁}ᶜ

theorem isOpen_URg : IsOpen URg := isOpen_Ioo.inter isOpen_compl_singleton

theorem trig_ne_O {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) : sin θ ≠ 0 ∧ cos (θ / 2) ≠ 0 :=
  ⟨(sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1).ne',
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'⟩

section Family

variable (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
include po hfv

theorem continuousOn_armO_param {x : ℝ} : ContinuousOn (fun θ => armO θ x) URg := fun _ hθ =>
  ((continuousAt_armO po hfv (x := x) hθ.1 hθ.2).comp
    (f := fun θ : ℝ => (θ, x)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

theorem continuousOn_armO_refl_param {x : ℝ} :
    ContinuousOn (fun θ => armO θ (θ - x)) URg := fun θ hθ =>
  ((continuousAt_armO po hfv (x := θ - x) hθ.1 hθ.2).comp
    (f := fun θ : ℝ => (θ, θ - x))
    (continuousAt_id.prodMk (continuousAt_id.sub continuousAt_const))).continuousWithinAt

variable (hG : GerverSimple) (hO : ObtuseSimple)
include hG hO

/-- Uniform Lipschitz bounds for `h₁` and `h₂`. -/
theorem lipschitz_hYO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∃ ε > 0, Metric.ball θ₀ ε ⊆ URg ∧ ∀ x ∈ K,
      LipschitzOnWith C (fun θ => hY1O θ x) (Metric.ball θ₀ ε) ∧
      LipschitzOnWith C (fun θ => hY2O θ x) (Metric.ball θ₀ ε) := by
  have hγ := hasStrictDerivAt_gamO po hG hO hθ hne
  have hU : URg ∈ 𝓝 θ₀ := isOpen_URg.mem_nhds ⟨hθ, hne⟩
  have hW : θ₀ ∈ AngW := Ico_sub_W ⟨hθ.1.le, hθ.2⟩
  have hC := (C₀_branch_pos po hfv hθ).ne'
  obtain ⟨C₁, ε₁, hε₁, hb₁, hL₁⟩ := lipschitz_sel (ι := Fin 6 × Fin 6) hγ hK
    (G := fun j z => armQR j.1 z * cos (z.1.1 - z.2) + armQ j.2 z * cos z.2)
    (fun j t _ => by
      have h1 := contDiffAt_armQR j.1 (z := (gamO θ₀, t)) hW hC
      have h2 := contDiffAt_armQ j.2 (z := (gamO θ₀, t)) hW hC
      fun_prop) hU (F := hY1O)
    (fun x _ => by
      unfold hY1O
      exact ((continuousOn_armO_refl_param po hfv).mul (by fun_prop)).add
        ((continuousOn_armO_param po hfv).mul continuousOn_const))
    (fun θ _ x _ => ⟨(phO θ (θ - x), phO θ x), by
      rw [hY1O, armO_eq_phase θ (θ - x), armO_eq_phase θ x]; rfl⟩)
  obtain ⟨C₂, ε₂, hε₂, hb₂, hL₂⟩ := lipschitz_sel (ι := Fin 6 × Fin 6) hγ hK
    (G := fun j z => armQR j.1 z * sin (z.1.1 - z.2) - armQ j.2 z * sin z.2)
    (fun j t _ => by
      have h1 := contDiffAt_armQR j.1 (z := (gamO θ₀, t)) hW hC
      have h2 := contDiffAt_armQ j.2 (z := (gamO θ₀, t)) hW hC
      fun_prop) hU (F := hY2O)
    (fun x _ => by
      unfold hY2O
      exact ((continuousOn_armO_refl_param po hfv).mul (by fun_prop)).sub
        ((continuousOn_armO_param po hfv).mul continuousOn_const))
    (fun θ _ x _ => ⟨(phO θ (θ - x), phO θ x), by
      rw [hY2O, armO_eq_phase θ (θ - x), armO_eq_phase θ x]; rfl⟩)
  refine ⟨max C₁ C₂, min ε₁ ε₂, lt_min hε₁ hε₂,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hb₁, fun x hx => ⟨?_, ?_⟩⟩
  · exact ((hL₁ x hx).weaken (le_max_left _ _)).mono
      (Metric.ball_subset_ball (min_le_left _ _))
  · exact ((hL₂ x hx).weaken (le_max_right _ _)).mono
      (Metric.ball_subset_ball (min_le_right _ _))

theorem hasDerivAt_hY1O {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) {x : ℝ}
    (hx : x ∉ brkO θ₀) : HasDerivAt (fun θ => hY1O θ x) (hY1dO θ₀ x) θ₀ := by
  have hA := hasDerivAt_armO po hfv hG hO hθ hne hx
  have hR := hasDerivAt_armO_refl po hfv hG hO hθ hne hx
  have hcos : HasDerivAt (fun θ => cos (θ - x)) (-sin (θ₀ - x)) θ₀ := by
    exact ((hasDerivAt_id' θ₀).sub_const x).cos.congr_deriv (by simp)
  exact (hR.mul hcos).add (hA.mul_const _)

theorem hasDerivAt_hY2O {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) {x : ℝ}
    (hx : x ∉ brkO θ₀) : HasDerivAt (fun θ => hY2O θ x) (hY2dO θ₀ x) θ₀ := by
  have hA := hasDerivAt_armO po hfv hG hO hθ hne hx
  have hR := hasDerivAt_armO_refl po hfv hG hO hθ hne hx
  have hsin : HasDerivAt (fun θ => sin (θ - x)) (cos (θ₀ - x)) θ₀ := by
    exact ((hasDerivAt_id' θ₀).sub_const x).sin.congr_deriv (by simp)
  exact (hR.mul hsin).sub (hA.mul_const _)

/-- The data of the variation of the outer corner at `θ₀`. -/
theorem corner_dataO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) :
    ∃ s ∈ 𝓝 θ₀, s ⊆ URg ∧ ∃ C : ℝ≥0,
      (∀ x ∈ Icc (-1) (θ₀ + 1), LipschitzOnWith C (fun θ => hY1O θ x) s) ∧
      (∀ x ∈ Icc (-1) (θ₀ + 1), LipschitzOnWith C (fun θ => hY2O θ x) s) ∧
      (∀ θ ∈ s, Continuous (hY1O θ)) ∧ (∀ θ ∈ s, Continuous (hY2O θ)) := by
  obtain ⟨C, ε, hε, hb, hL⟩ := lipschitz_hYO po hfv hG hO hθ hne
    (K := Icc (-1) (θ₀ + 1)) isCompact_Icc
  refine ⟨Metric.ball θ₀ ε, Metric.ball_mem_nhds _ hε, hb, C, fun x hx => (hL x hx).1,
    fun x hx => (hL x hx).2, fun θ hθ' => ?_, fun θ hθ' => ?_⟩
  · have hf := (oSetup_branch po hfv (hb hθ').1).hf
    unfold hY1O; fun_prop
  · have hf := (oSetup_branch po hfv (hb hθ').1).hf
    unfold hY2O; fun_prop

/-- The derivative at fixed time is integrable. -/
theorem integrableOn_hYdO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) :
    IntegrableOn (hY1dO θ₀) (Icc (-1) (θ₀ + 1)) ∧
      IntegrableOn (hY2dO θ₀) (Icc (-1) (θ₀ + 1)) := by
  obtain ⟨s, hs, -, C, hL1, hL2, hc1, hc2⟩ := corner_dataO po hfv hG hO hθ hne
  obtain ⟨m1, b1⟩ := family_deriv_props hs hc1 hL1 (brkO_countable θ₀)
    fun x _ hx => hasDerivAt_hY1O po hfv hG hO hθ hne hx
  obtain ⟨m2, b2⟩ := family_deriv_props hs hc2 hL2 (brkO_countable θ₀)
    fun x _ hx => hasDerivAt_hY2O po hfv hG hO hθ hne hx
  exact ⟨IntegrableOn.of_bound (by simp [Real.volume_Icc]) m1 C b1,
    IntegrableOn.of_bound (by simp [Real.volume_Icc]) m2 C b2⟩

end Family

/-- The variation `Ẏ₁` of the outer corner at fixed time. -/
def YdotO1 (θ₀ t : ℝ) : ℝ :=
  1 / cos (θ₀ / 2) ^ 2 / 2 -
    (primD θ₀ (hY1dO θ₀) t * (sin θ₀)⁻¹ +
      (∫ x in (0 : ℝ)..t, hY1O θ₀ x) * (-cos θ₀ / sin θ₀ ^ 2))

/-- The variation `Ẏ₂` of the outer corner at fixed time. -/
def YdotO2 (θ₀ t : ℝ) : ℝ :=
  primD θ₀ (hY2dO θ₀) t * (sin θ₀)⁻¹ + (∫ x in (0 : ℝ)..t, hY2O θ₀ x) * (-cos θ₀ / sin θ₀ ^ 2)

section Family2

variable (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) (hG : GerverSimple)
  (hO : ObtuseSimple)
include po hfv hG hO

/-- **The outer corner varies differentiably along the obtuse branch.** -/
theorem isObtuseCornerVariation {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) :
    IsObtuseCornerVariation θ₀ (YdotO1 θ₀) (YdotO2 θ₀) := by
  have OS := oSetup_branch po hfv hθ
  obtain ⟨hs0, hc20⟩ := trig_ne_O hθ.1 OS.hπ
  obtain ⟨s, hs, hsU, C, hL1, hL2, hcs1, hcs2⟩ := corner_dataO po hfv hG hO hθ hne
  obtain ⟨hi1, hi2⟩ := integrableOn_hYdO po hfv hG hO hθ hne
  have hθs : θ₀ ∈ s := mem_of_mem_nhds hs
  have hcont1 : Continuous (hY1O θ₀) := hcs1 θ₀ hθs
  have hcont2 : Continuous (hY2O θ₀) := hcs2 θ₀ hθs
  have hprim : ∀ k : ℝ → ℝ, Continuous k → Continuous fun t => ∫ x in (0 : ℝ)..t, k x :=
    fun k hk => intervalIntegral.continuous_primitive (fun a b => hk.intervalIntegrable a b) 0
  have htan : HasDerivAt (fun θ => tan (θ / 2)) (1 / cos (θ₀ / 2) ^ 2 / 2) θ₀ := by
    have := (hasDerivAt_tan hc20).comp θ₀ ((hasDerivAt_id θ₀).div_const 2)
    exact this.congr_deriv (by simp; ring)
  have hinv : HasDerivAt (fun θ => (sin θ)⁻¹) (-cos θ₀ / sin θ₀ ^ 2) θ₀ := by
    exact (hasDerivAt_sin θ₀).inv hs0
  have hprimF : ∀ t ∈ Icc 0 θ₀, ∀ (k : ℝ → ℝ → ℝ) (kd : ℝ → ℝ),
      (∀ θ ∈ s, Continuous (k θ)) →
      (∀ x ∈ Icc (-1) (θ₀ + 1), LipschitzOnWith C (fun θ => k θ x) s) →
      (∀ x ∈ Icc (-1) (θ₀ + 1), x ∉ brkO θ₀ → HasDerivAt (fun θ => k θ x) (kd x) θ₀) →
      HasFDerivAt (fun z : ℝ × ℝ => ∫ x in (0 : ℝ)..z.2, k z.1 x)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (primD θ₀ kd t) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (k θ₀ t)) (θ₀, t) := by
    intro t ht k kd hk hkL hkd
    rw [primD_eq OS.h0.le ht]
    exact hasFDerivAt_primitive_family hs ⟨by norm_num, by linarith [OS.h0]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ hk hkL (brkO_countable θ₀) hkd
  have hinvF' : ∀ t : ℝ, HasFDerivAt (fun z : ℝ × ℝ => (sin z.1)⁻¹)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-cos θ₀ / sin θ₀ ^ 2)) (θ₀, t) := by
    intro t
    have := hinv.hasFDerivAt.comp (θ₀, t) (hasFDerivAt_fst (𝕜 := ℝ) (p := (θ₀, t)))
    exact this.congr_fderiv (by ext <;> simp)
  have htanF : ∀ t : ℝ, HasFDerivAt (fun z : ℝ × ℝ => tan (z.1 / 2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 / cos (θ₀ / 2) ^ 2 / 2)) (θ₀, t) := by
    intro t
    have := htan.hasFDerivAt.comp (θ₀, t) (hasFDerivAt_fst (𝕜 := ℝ) (p := (θ₀, t)))
    exact this.congr_fderiv (by ext <;> simp)
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · unfold YdotO1
    exact continuous_const.sub (((continuous_primD hi1).mul continuous_const).add
      ((hprim _ hcont1).mul continuous_const))
  · unfold YdotO2
    exact ((continuous_primD hi2).mul continuous_const).add
      ((hprim _ hcont2).mul continuous_const)
  · have hP := hprimF t ht hY1O (hY1dO θ₀) hcs1 hL1
      fun x _ hx => hasDerivAt_hY1O po hfv hG hO hθ hne hx
    have := (htanF t).sub (hP.mul (hinvF' t))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv ?_
    · rw [Y1_armO_eq, div_eq_mul_inv]; rfl
    · ext
      · simp [YdotO1]; ring
      · simp [Y1t, hY1O]; ring
  · have hP := hprimF t ht hY2O (hY2dO θ₀) hcs2 hL2
      fun x _ hx => hasDerivAt_hY2O po hfv hG hO hθ hne hx
    have := (hasFDerivAt_const (1 : ℝ) (θ₀, t)).add (hP.mul (hinvF' t))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv ?_
    · rw [Y2_armO_eq, div_eq_mul_inv]; rfl
    · ext
      · simp [YdotO2]; ring
      · simp [Y2t, hY2O]; ring

/-- **`ObtuseCornerVariation`** (the regularity of the family in Lemma 9.6.7, from
Theorem 13.6.3(a)). -/
theorem obtuseCornerVariation : ObtuseCornerVariation := fun θ₀ hθ hne _ =>
  ⟨YdotO1 θ₀, YdotO2 θ₀, isObtuseCornerVariation po hfv hG hO hθ hne⟩

end Family2

end AngledSofa.ObtuseMono
