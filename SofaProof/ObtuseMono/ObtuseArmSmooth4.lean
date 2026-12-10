import SofaProof.ObtuseMono.ObtuseArmSmooth3

/-!
# The obtuse five-phase arm along the branch: the variation at fixed time

At `θ₀ ∈ (π/2, θ₂)`, `θ₀ ≠ θ₁`, the family `γ(θ) = (θ, c(θ))` is strictly differentiable
(`hasStrictDerivAt_gamO`, from `hasStrictFDerivAt_obtuseConst`).  Off the breakpoints
`φ, ψ, θ₀ - ψ, θ₀ - φ` the phase of a continuously moving time is eventually constant
(`phO_eventually`), so `θ ↦ armO θ x` and `θ ↦ armO θ (θ - x)` are differentiable at `θ₀`
(`hasDerivAt_armO`, `hasDerivAt_armO_refl`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology ObtuseFive
open AcuteMono (eventually_le_iff hasDerivAt_family)

/-- The velocity of the family, `γ'(θ₀) = (1, c'(θ₀))`. -/
def gamOD (θ₀ : ℝ) : ParO := ((1 : ℝ), fderiv ℝ obtuseFivePhaseConstants θ₀ 1)

/-- The breakpoints of the arm at `θ₀`; the set is invariant under `x ↦ θ₀ - x`. -/
def brkO (θ₀ : ℝ) : Set ℝ :=
  {(obtuseFivePhaseConstants θ₀).1, (obtuseFivePhaseConstants θ₀).2.1,
    θ₀ - (obtuseFivePhaseConstants θ₀).2.1, θ₀ - (obtuseFivePhaseConstants θ₀).1}

theorem brkO_countable (θ₀ : ℝ) : (brkO θ₀).Countable := by
  unfold brkO; exact (((countable_singleton _).insert _).insert _).insert _

theorem not_brkO {θ₀ x : ℝ} (hx : x ∉ brkO θ₀) :
    x ≠ (obtuseFivePhaseConstants θ₀).1 ∧ x ≠ θ₀ - (obtuseFivePhaseConstants θ₀).2.1 ∧
      x ≠ (obtuseFivePhaseConstants θ₀).2.1 ∧ x ≠ θ₀ - (obtuseFivePhaseConstants θ₀).1 := by
  simp only [brkO, mem_insert_iff, mem_singleton_iff, not_or] at hx
  exact ⟨hx.1, hx.2.2.1, hx.2.1, hx.2.2.2⟩

theorem not_brkO_refl {θ₀ x : ℝ} (hx : x ∉ brkO θ₀) :
    θ₀ - x ≠ (obtuseFivePhaseConstants θ₀).1 ∧
      θ₀ - x ≠ θ₀ - (obtuseFivePhaseConstants θ₀).2.1 ∧
      θ₀ - x ≠ (obtuseFivePhaseConstants θ₀).2.1 ∧
      θ₀ - x ≠ θ₀ - (obtuseFivePhaseConstants θ₀).1 := by
  simp only [brkO, mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨a, b, c, d⟩ := hx
  exact ⟨fun h => d (by linarith), fun h => b (by linarith), fun h => c (by linarith),
    fun h => a (by linarith)⟩

section Branch

variable (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
include po

/-- **The family is strictly differentiable** off `θ₁` (Theorem 13.6.3(a)). -/
theorem hasStrictDerivAt_gamO (hG : GerverSimple) (hO : ObtuseSimple) {θ₀ : ℝ}
    (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) : HasStrictDerivAt gamO (gamOD θ₀) θ₀ :=
  (hasStrictDerivAt_id θ₀).prodMk (hasStrictFDerivAt_obtuseConst po hG hO hθ hne).hasStrictDerivAt

/-- Off the breakpoints at `θ₀`, the phase of a continuously moving time does not change. -/
theorem phO_eventually {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) {u : ℝ → ℝ}
    (hu : ContinuousAt u θ₀) (h1 : u θ₀ ≠ (obtuseFivePhaseConstants θ₀).1)
    (h2 : u θ₀ ≠ θ₀ - (obtuseFivePhaseConstants θ₀).2.1)
    (h3 : u θ₀ ≠ (obtuseFivePhaseConstants θ₀).2.1)
    (h4 : u θ₀ ≠ θ₀ - (obtuseFivePhaseConstants θ₀).1) :
    ∀ᶠ θ in 𝓝 θ₀, phO θ (u θ) = phO θ₀ (u θ₀) := by
  have hc := continuousAt_obtuseConst po hθ
  have hφ : ContinuousAt (fun θ => (obtuseFivePhaseConstants θ).1) θ₀ :=
    continuous_fst.continuousAt.comp hc
  have hψ : ContinuousAt (fun θ => (obtuseFivePhaseConstants θ).2.1) θ₀ :=
    continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp hc)
  have e1 := eventually_le_iff hu hφ h1
  have e2 := eventually_le_iff (g := fun θ => θ - (obtuseFivePhaseConstants θ).2.1) hu
    (continuousAt_id.sub hψ) h2
  have e3 := eventually_le_iff hu hψ h3
  have e4 := eventually_le_iff (g := fun θ => θ - (obtuseFivePhaseConstants θ).1) hu
    (continuousAt_id.sub hφ) h4
  have hty : ∀ᶠ θ in 𝓝 θ₀, ((obtuseFivePhaseConstants θ).2.1 < θ / 2 ↔
      (obtuseFivePhaseConstants θ₀).2.1 < θ₀ / 2) := by
    have hd : ContinuousAt (fun θ => (obtuseFivePhaseConstants θ).2.1 - θ / 2) θ₀ :=
      hψ.sub (continuousAt_id.div_const 2)
    rcases type_cases po hθ hne with h | h
    · filter_upwards [hd.eventually (gt_mem_nhds
        (show (obtuseFivePhaseConstants θ₀).2.1 - θ₀ / 2 < 0 by linarith))] with θ hθ'
      try simp only at hθ'
      exact ⟨fun _ => h, fun _ => by linarith⟩
    · filter_upwards [hd.eventually (lt_mem_nhds
        (show 0 < (obtuseFivePhaseConstants θ₀).2.1 - θ₀ / 2 by linarith))] with θ hθ'
      try simp only at hθ'
      exact ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩
  filter_upwards [e1, e2, e3, e4, hty] with θ k1 k2 k3 k4 kt
  try simp only at k2 k4
  simp only [phO, phG, phT, kt, k1, k2, k3, k4]

include hfv

/-- **The variation of the arm at fixed time**, off the breakpoints. -/
theorem hasDerivAt_armO (hG : GerverSimple) (hO : ObtuseSimple) {θ₀ : ℝ}
    (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) {x : ℝ} (hx : x ∉ brkO θ₀) :
    HasDerivAt (fun θ => armO θ x)
      (fderiv ℝ (armQ (phO θ₀ x)) (gamO θ₀, x) (gamOD θ₀, 0)) θ₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := not_brkO hx
  have hW : (gamO θ₀, x).1.1 ∈ AngW := Ico_sub_W ⟨hθ.1.le, hθ.2⟩
  have hC := (C₀_branch_pos po hfv hθ).ne'
  have hd := hasDerivAt_family (G := armQ (phO θ₀ x)) (t := x)
    (hasStrictDerivAt_gamO po hG hO hθ hne).hasDerivAt
    ((contDiffAt_armQ _ (z := (gamO θ₀, x)) hW hC).differentiableAt (by simp))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [phO_eventually po hθ hne (u := fun _ => x) continuousAt_const h1 h2 h3 h4]
    with θ hj
  rw [armO_eq_phase, hj]

/-- **The variation of the arm at the reflected time**, off the breakpoints. -/
theorem hasDerivAt_armO_refl (hG : GerverSimple) (hO : ObtuseSimple) {θ₀ : ℝ}
    (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) {x : ℝ} (hx : x ∉ brkO θ₀) :
    HasDerivAt (fun θ => armO θ (θ - x))
      (fderiv ℝ (armQR (phO θ₀ (θ₀ - x))) (gamO θ₀, x) (gamOD θ₀, 0)) θ₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := not_brkO_refl hx
  have hW : (gamO θ₀, x).1.1 ∈ AngW := Ico_sub_W ⟨hθ.1.le, hθ.2⟩
  have hC := (C₀_branch_pos po hfv hθ).ne'
  have hd := hasDerivAt_family (G := armQR (phO θ₀ (θ₀ - x))) (t := x)
    (hasStrictDerivAt_gamO po hG hO hθ hne).hasDerivAt
    ((contDiffAt_armQR _ (z := (gamO θ₀, x)) hW hC).differentiableAt (by simp))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [phO_eventually po hθ hne (u := fun θ => θ - x)
    (continuousAt_id.sub continuousAt_const) h1 h2 h3 h4] with θ hj
  rw [armO_refl_eq_phase, hj]

end Branch

end AngledSofa.ObtuseMono
