import SofaProof.AcuteMono.ArmFamily
import SofaProof.AcuteMono.PrimFamily

/-!
# The variation of the outer corner along the family (`FiveCornerVariation`)

The outer corner of the five-phase sofa at angle `θ` is
`y₁(θ, t) = τ(θ) - (∫_0^t h₁(θ, x) dx) / sin θ` and `y₂(θ, t) = 1 + (∫_0^t h₂(θ, x) dx) / sin θ`,
with `h₁(θ, x) = f(θ - x) cos (θ - x) + f(x) cos x`, `h₂(θ, x) = f(θ - x) sin (θ - x) - f(x) sin x`
and `f = arm5 θ`. Along the family, `θ ↦ h_i(θ, x)` is a continuous selection of smooth
functions of `(γ(θ), x)`, so it is Lipschitz near `θ₀` uniformly in `x`
(`lipschitz_sel`), and it is differentiable at `θ₀` off the breakpoints `φ, ψ, θ - ψ, θ - φ`
(`hasDerivAt_hY1`, `hasDerivAt_hY2`). By `hasFDerivAt_primitive_family` the outer corner is
then jointly differentiable at `(θ₀, t)`, and its variation at fixed time is continuous. This
proves `FiveCornerVariation` (`fiveCornerVariation`).
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase
open scoped NNReal Interval

/-- **Lipschitz bounds for continuous selections along a family.** -/
theorem lipschitz_sel {ι : Type*} [Finite ι] {γ : ℝ → ParA} {γ' : ParA} {θ₀ : ℝ}
    (hγ : HasStrictDerivAt γ γ' θ₀) {K : Set ℝ} (hK : IsCompact K) {G : ι → ParA × ℝ → ℝ}
    (hG : ∀ j, ∀ t ∈ K, ContDiffAt ℝ 1 (G j) (γ θ₀, t)) {U : Set ℝ} (hU : U ∈ 𝓝 θ₀)
    {F : ℝ → ℝ → ℝ} (hF : ∀ x ∈ K, ContinuousOn (fun θ => F θ x) U)
    (hsel : ∀ θ ∈ U, ∀ x ∈ K, ∃ j, F θ x = G j (γ θ, x)) :
    ∃ C : ℝ≥0, ∃ ε > 0, Metric.ball θ₀ ε ⊆ U ∧ ∀ x ∈ K,
      LipschitzOnWith C (fun θ => F θ x) (Metric.ball θ₀ ε) := by
  have := Fintype.ofFinite ι
  have hP : ∀ j, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 θ₀, ∀ t ∈ K,
      LipschitzOnWith C (fun θ => G j (γ θ, t)) s := fun j =>
    lipschitzOnWith_family hK hγ (hG j)
  choose CP sP hsP hLP using hP
  set C : ℝ≥0 := Finset.univ.sup CP
  have hCP : ∀ j, CP j ≤ C := fun j => Finset.le_sup (f := CP) (Finset.mem_univ j)
  have hmem : (⋂ j, sP j) ∩ U ∈ 𝓝 θ₀ := inter_mem (iInter_mem.2 hsP) hU
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hmem
  have hball : Metric.ball θ₀ ε ⊆ U := fun θ hθ => (hεs hθ).2
  have hoc : (Metric.ball θ₀ ε).OrdConnected := by
    rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  refine ⟨C, ε, hε, hball, fun x hx => ?_⟩
  exact lipschitzOnWith_of_selection (P := fun j θ => G j (γ θ, x)) Metric.isOpen_ball hoc
    ((hF x hx).mono hball)
    (fun j => ((hLP j x hx).weaken (hCP j)).mono fun θ hθ => mem_iInter.1 (hεs hθ).1 j)
    (fun θ hθ => hsel θ (hball hθ) x hx)

/-- The integrand of `y₁`. -/
def hY1 (θ x : ℝ) : ℝ := arm5 θ (θ - x) * cos (θ - x) + arm5 θ x * cos x

/-- The integrand of `y₂`. -/
def hY2 (θ x : ℝ) : ℝ := arm5 θ (θ - x) * sin (θ - x) - arm5 θ x * sin x

/-- The variation of the arm at fixed time `x` (off the breakpoints). -/
def armD (θ₀ x : ℝ) : ℝ := fderiv ℝ (armP (phaseIdx θ₀ x)) (gam θ₀, x) (gamD θ₀, 0)

/-- The variation of `θ ↦ arm5 θ (θ - x)` (off the breakpoints). -/
def armDR (θ₀ x : ℝ) : ℝ :=
  fderiv ℝ (armR (phaseIdx θ₀ (θ₀ - x))) (gam θ₀, x) (gamD θ₀, 0)

/-- The variation of `h₁` at fixed time. -/
def hY1d (θ₀ x : ℝ) : ℝ :=
  armDR θ₀ x * cos (θ₀ - x) + arm5 θ₀ (θ₀ - x) * -sin (θ₀ - x) + armD θ₀ x * cos x

/-- The variation of `h₂` at fixed time. -/
def hY2d (θ₀ x : ℝ) : ℝ :=
  armDR θ₀ x * sin (θ₀ - x) + arm5 θ₀ (θ₀ - x) * cos (θ₀ - x) - armD θ₀ x * sin x

/-- The breakpoints of `h₁`, `h₂` at `θ₀`. -/
def brk (θ₀ : ℝ) : Set ℝ :=
  {(fivePhaseConstants θ₀).1, (fivePhaseConstants θ₀).2.1, θ₀ - (fivePhaseConstants θ₀).2.1,
    θ₀ - (fivePhaseConstants θ₀).1}

theorem brk_countable (θ₀ : ℝ) : (brk θ₀).Countable := by
  unfold brk; exact (((countable_singleton _).insert _).insert _).insert _

theorem Y1_arm5_eq (θ t : ℝ) :
    FiveSofa.Y1 θ (arm5 θ) t = tan (θ / 2) - (∫ x in (0 : ℝ)..t, hY1 θ x) / sin θ := by
  simp [FiveSofa.Y1, outerCorner, hY1]

theorem Y2_arm5_eq (θ t : ℝ) :
    FiveSofa.Y2 θ (arm5 θ) t = 1 + (∫ x in (0 : ℝ)..t, hY2 θ x) / sin θ := by
  simp [FiveSofa.Y2, outerCorner, hY2]

section Family

variable (pa : AcuteParameters)
include pa

theorem continuousOn_arm5_param {x : ℝ} :
    ContinuousOn (fun θ => arm5 θ x) (Ioo φStar (π / 2)) := fun θ hθ =>
  ((continuousAt_arm5 pa (x₁ := x) hθ.1 hθ.2).comp
    (f := fun θ : ℝ => (θ, x)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

theorem continuousOn_arm5_refl_param {x : ℝ} :
    ContinuousOn (fun θ => arm5 θ (θ - x)) (Ioo φStar (π / 2)) := fun θ hθ =>
  ((continuousAt_arm5 pa (x₁ := θ - x) hθ.1 hθ.2).comp
    (f := fun θ : ℝ => (θ, θ - x))
    (continuousAt_id.prodMk (continuousAt_id.sub continuousAt_const))).continuousWithinAt

theorem continuous_arm5 {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ < π / 2) : Continuous (arm5 θ) :=
  (setup_of pa h₀ h₁).continuous_arm

/-- Uniform Lipschitz bounds for `h₁` and `h₂`. -/
theorem lipschitz_hY {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∃ ε > 0, Metric.ball θ₀ ε ⊆ Ioo φStar (π / 2) ∧ ∀ x ∈ K,
      LipschitzOnWith C (fun θ => hY1 θ x) (Metric.ball θ₀ ε) ∧
      LipschitzOnWith C (fun θ => hY2 θ x) (Metric.ball θ₀ ε) := by
  have S := setup_of pa h₀ h₁
  obtain ⟨hs, hc, hc2⟩ := trig_ne S.h0 S.h1
  have hγ := hasStrictDerivAt_gam pa h₀ h₁
  have hU := Ioo_mem_nhds h₀ h₁
  have hsel : ∀ θ ∈ Ioo φStar (π / 2), sin θ ≠ 0 ∧ cos θ ≠ 0 := fun θ hθ => by
    have := trig_ne ((φStar_pos pa).trans hθ.1) hθ.2; exact ⟨this.1, this.2.1⟩
  obtain ⟨C₁, ε₁, hε₁, hb₁, hL₁⟩ := lipschitz_sel (ι := Fin 4 × Fin 4) hγ hK
    (G := fun j z => armR j.1 z * cos (z.1.1 - z.2) + armP j.2 z * cos z.2)
    (fun j t _ => by
      have h1 := (contDiffAt_armR j.1 (z := (gam θ₀, t)) hs hc hc2).of_le (m := 1) le_top
      have h2 := (contDiffAt_armP j.2 (z := (gam θ₀, t)) hs hc hc2).of_le (m := 1) le_top
      fun_prop) hU (F := hY1)
    (fun x _ => by
      unfold hY1
      exact ((continuousOn_arm5_refl_param pa).mul (by fun_prop)).add
        ((continuousOn_arm5_param pa).mul continuousOn_const))
    (fun θ hθ x _ => ⟨(phaseIdx θ (θ - x), phaseIdx θ x), by
      simp only [hY1, arm5_eq_phase (hsel θ hθ).1 (hsel θ hθ).2]; rfl⟩)
  obtain ⟨C₂, ε₂, hε₂, hb₂, hL₂⟩ := lipschitz_sel (ι := Fin 4 × Fin 4) hγ hK
    (G := fun j z => armR j.1 z * sin (z.1.1 - z.2) - armP j.2 z * sin z.2)
    (fun j t _ => by
      have h1 := (contDiffAt_armR j.1 (z := (gam θ₀, t)) hs hc hc2).of_le (m := 1) le_top
      have h2 := (contDiffAt_armP j.2 (z := (gam θ₀, t)) hs hc hc2).of_le (m := 1) le_top
      fun_prop) hU (F := hY2)
    (fun x _ => by
      unfold hY2
      exact ((continuousOn_arm5_refl_param pa).mul (by fun_prop)).sub
        ((continuousOn_arm5_param pa).mul continuousOn_const))
    (fun θ hθ x _ => ⟨(phaseIdx θ (θ - x), phaseIdx θ x), by
      simp only [hY2, arm5_eq_phase (hsel θ hθ).1 (hsel θ hθ).2]; rfl⟩)
  refine ⟨max C₁ C₂, min ε₁ ε₂, lt_min hε₁ hε₂,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hb₁, fun x hx => ⟨?_, ?_⟩⟩
  · exact ((hL₁ x hx).weaken (le_max_left _ _)).mono
      (Metric.ball_subset_ball (min_le_left _ _))
  · exact ((hL₂ x hx).weaken (le_max_right _ _)).mono
      (Metric.ball_subset_ball (min_le_right _ _))

omit pa in
theorem not_brk {θ₀ x : ℝ} (hx : x ∉ brk θ₀) :
    x ≠ (fivePhaseConstants θ₀).1 ∧ x ≠ θ₀ - (fivePhaseConstants θ₀).2.1 ∧
      x ≠ θ₀ - (fivePhaseConstants θ₀).1 ∧ θ₀ - x ≠ (fivePhaseConstants θ₀).1 ∧
      θ₀ - x ≠ θ₀ - (fivePhaseConstants θ₀).2.1 ∧ θ₀ - x ≠ θ₀ - (fivePhaseConstants θ₀).1 := by
  simp only [brk, mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨a, b, c, d⟩ := hx
  refine ⟨a, c, d, fun h => d (by linarith), fun h => b (by linarith), fun h => a (by linarith)⟩

theorem hasDerivAt_hY1 {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {x : ℝ}
    (hx : x ∉ brk θ₀) : HasDerivAt (fun θ => hY1 θ x) (hY1d θ₀ x) θ₀ := by
  obtain ⟨a, b, c, d, e, f⟩ := not_brk hx
  have hA := hasDerivAt_arm5 pa h₀ h₁ a b c
  have hR := hasDerivAt_arm5_refl pa h₀ h₁ d e f
  have hcos : HasDerivAt (fun θ => cos (θ - x)) (-sin (θ₀ - x)) θ₀ := by
    exact ((hasDerivAt_id' θ₀).sub_const x).cos.congr_deriv (by simp)
  exact (hR.mul hcos).add (hA.mul_const _)

theorem hasDerivAt_hY2 {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {x : ℝ}
    (hx : x ∉ brk θ₀) : HasDerivAt (fun θ => hY2 θ x) (hY2d θ₀ x) θ₀ := by
  obtain ⟨a, b, c, d, e, f⟩ := not_brk hx
  have hA := hasDerivAt_arm5 pa h₀ h₁ a b c
  have hR := hasDerivAt_arm5_refl pa h₀ h₁ d e f
  have hsin : HasDerivAt (fun θ => sin (θ - x)) (cos (θ₀ - x)) θ₀ := by
    exact ((hasDerivAt_id' θ₀).sub_const x).sin.congr_deriv (by simp)
  exact (hR.mul hsin).sub (hA.mul_const _)

/-- The data of the variation of the outer corner at `θ₀`. -/
theorem corner_data {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) :
    ∃ s ∈ 𝓝 θ₀, s ⊆ Ioo φStar (π / 2) ∧ ∃ C : ℝ≥0,
      (∀ x ∈ Icc (-1) (θ₀ + 1), LipschitzOnWith C (fun θ => hY1 θ x) s) ∧
      (∀ x ∈ Icc (-1) (θ₀ + 1), LipschitzOnWith C (fun θ => hY2 θ x) s) ∧
      (∀ θ ∈ s, Continuous (hY1 θ)) ∧ (∀ θ ∈ s, Continuous (hY2 θ)) := by
  obtain ⟨C, ε, hε, hb, hL⟩ := lipschitz_hY pa h₀ h₁ (K := Icc (-1) (θ₀ + 1)) isCompact_Icc
  refine ⟨Metric.ball θ₀ ε, Metric.ball_mem_nhds _ hε, hb, C, fun x hx => (hL x hx).1,
    fun x hx => (hL x hx).2, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · have hf := continuous_arm5 pa (hb hθ).1 (hb hθ).2
    unfold hY1; fun_prop
  · have hf := continuous_arm5 pa (hb hθ).1 (hb hθ).2
    unfold hY2; fun_prop

/-- The derivative at fixed time is integrable. -/
theorem integrableOn_hYd {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) :
    IntegrableOn (hY1d θ₀) (Icc (-1) (θ₀ + 1)) ∧ IntegrableOn (hY2d θ₀) (Icc (-1) (θ₀ + 1)) := by
  obtain ⟨s, hs, -, C, hL1, hL2, hc1, hc2⟩ := corner_data pa h₀ h₁
  obtain ⟨m1, b1⟩ := family_deriv_props hs hc1 hL1 (brk_countable θ₀)
    fun x _ hx => hasDerivAt_hY1 pa h₀ h₁ hx
  obtain ⟨m2, b2⟩ := family_deriv_props hs hc2 hL2 (brk_countable θ₀)
    fun x _ hx => hasDerivAt_hY2 pa h₀ h₁ hx
  exact ⟨IntegrableOn.of_bound (by simp [Real.volume_Icc]) m1 C b1,
    IntegrableOn.of_bound (by simp [Real.volume_Icc]) m2 C b2⟩

end Family

/-- The variation of `∫_0^t h_i` at fixed time, extended continuously to all `t`. -/
def primD (θ₀ : ℝ) (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, (Icc (-1) (θ₀ + 1)).indicator k x

theorem primD_eq {θ₀ : ℝ} {k : ℝ → ℝ} {t : ℝ} (h0 : 0 ≤ θ₀) (ht : t ∈ Icc 0 θ₀) :
    primD θ₀ k t = ∫ x in (0 : ℝ)..t, k x := by
  unfold primD
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le ht.1] at hx
  have hx' : x ∈ Icc (-1 : ℝ) (θ₀ + 1) := ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
  exact indicator_of_mem hx' k

theorem continuous_primD {θ₀ : ℝ} {k : ℝ → ℝ} (hk : IntegrableOn k (Icc (-1) (θ₀ + 1))) :
    Continuous (primD θ₀ k) := by
  have hi : Integrable ((Icc (-1) (θ₀ + 1)).indicator k) :=
    (integrable_indicator_iff measurableSet_Icc).2 hk
  exact intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable) 0

/-- The variation `Ẏ₁` of the outer corner at fixed time. -/
def Ydot1 (θ₀ t : ℝ) : ℝ :=
  1 / cos (θ₀ / 2) ^ 2 / 2 -
    (primD θ₀ (hY1d θ₀) t * (sin θ₀)⁻¹ + (∫ x in (0 : ℝ)..t, hY1 θ₀ x) * (-cos θ₀ / sin θ₀ ^ 2))

/-- The variation `Ẏ₂` of the outer corner at fixed time. -/
def Ydot2 (θ₀ t : ℝ) : ℝ :=
  primD θ₀ (hY2d θ₀) t * (sin θ₀)⁻¹ + (∫ x in (0 : ℝ)..t, hY2 θ₀ x) * (-cos θ₀ / sin θ₀ ^ 2)

section Family2

variable (pa : AcuteParameters)
include pa

/-- **`FiveCornerVariation`**: the outer corner varies differentiably along the family. -/
theorem isCornerVariation {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) :
    IsCornerVariation θ₀ (Ydot1 θ₀) (Ydot2 θ₀) := by
  have S := setup_of pa h₀ h₁
  obtain ⟨hs0, hc0, hc20⟩ := trig_ne S.h0 S.h1
  obtain ⟨s, hs, hsU, C, hL1, hL2, hcs1, hcs2⟩ := corner_data pa h₀ h₁
  obtain ⟨hi1, hi2⟩ := integrableOn_hYd pa h₀ h₁
  have hθs : θ₀ ∈ s := mem_of_mem_nhds hs
  have hcont1 : Continuous (hY1 θ₀) := hcs1 θ₀ hθs
  have hcont2 : Continuous (hY2 θ₀) := hcs2 θ₀ hθs
  have hprim : ∀ k : ℝ → ℝ, Continuous k → Continuous fun t => ∫ x in (0 : ℝ)..t, k x :=
    fun k hk => intervalIntegral.continuous_primitive (fun a b => hk.intervalIntegrable a b) 0
  -- the derivatives of `tan (θ / 2)` and `1 / sin θ`
  have htan : HasDerivAt (fun θ => tan (θ / 2)) (1 / cos (θ₀ / 2) ^ 2 / 2) θ₀ := by
    have := (hasDerivAt_tan hc20).comp θ₀ ((hasDerivAt_id θ₀).div_const 2)
    exact this.congr_deriv (by simp; ring)
  have hinv : HasDerivAt (fun θ => (sin θ)⁻¹) (-cos θ₀ / sin θ₀ ^ 2) θ₀ := by
    exact (hasDerivAt_sin θ₀).inv hs0
  have hprimF : ∀ t ∈ Icc 0 θ₀, ∀ (k : ℝ → ℝ → ℝ) (kd : ℝ → ℝ),
      (∀ θ ∈ s, Continuous (k θ)) →
      (∀ x ∈ Icc (-1) (θ₀ + 1), LipschitzOnWith C (fun θ => k θ x) s) →
      (∀ x ∈ Icc (-1) (θ₀ + 1), x ∉ brk θ₀ → HasDerivAt (fun θ => k θ x) (kd x) θ₀) →
      HasFDerivAt (fun z : ℝ × ℝ => ∫ x in (0 : ℝ)..z.2, k z.1 x)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (primD θ₀ kd t) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (k θ₀ t)) (θ₀, t) := by
    intro t ht k kd hk hkL hkd
    rw [primD_eq S.h0.le ht]
    exact hasFDerivAt_primitive_family hs ⟨by norm_num, by linarith [S.h0]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ hk hkL (brk_countable θ₀) hkd
  have hinvF : HasFDerivAt (fun z : ℝ × ℝ => (sin z.1)⁻¹)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-cos θ₀ / sin θ₀ ^ 2)) (θ₀, 0) := by
    have := hinv.hasFDerivAt.comp (θ₀, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (θ₀, (0 : ℝ))))
    exact this.congr_fderiv (by ext <;> simp)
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
  · unfold Ydot1
    exact continuous_const.sub (((continuous_primD hi1).mul continuous_const).add
      ((hprim _ hcont1).mul continuous_const))
  · unfold Ydot2
    exact ((continuous_primD hi2).mul continuous_const).add
      ((hprim _ hcont2).mul continuous_const)
  · have hP := hprimF t ht hY1 (hY1d θ₀) hcs1 hL1 fun x _ hx => hasDerivAt_hY1 pa h₀ h₁ hx
    have := (htanF t).sub (hP.mul (hinvF' t))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv ?_
    · rw [Y1_arm5_eq, div_eq_mul_inv]; rfl
    · ext
      · simp [Ydot1]; ring
      · simp [Y1t, hY1]; ring
  · have hP := hprimF t ht hY2 (hY2d θ₀) hcs2 hL2 fun x _ hx => hasDerivAt_hY2 pa h₀ h₁ hx
    have := (hasFDerivAt_const (1 : ℝ) (θ₀, t)).add (hP.mul (hinvF' t))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv ?_
    · rw [Y2_arm5_eq, div_eq_mul_inv]; rfl
    · ext
      · simp [Ydot2]; ring
      · simp [Y2t, hY2]; ring

theorem fiveCornerVariation : FiveCornerVariation := fun θ₀ h₀ h₁ =>
  ⟨Ydot1 θ₀, Ydot2 θ₀, isCornerVariation pa h₀ h₁⟩

end Family2

end AngledSofa.AcuteMono
