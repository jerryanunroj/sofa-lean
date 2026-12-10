import SofaProof.FivePhase.Edges

/-!
# Continuity of the residuals on the triangle

The skeleton argument of Appendix A needs the residuals `N` and `T` to be continuous on the
triangle `0 ≤ φ ≤ ψ ≤ θ / 2` (without the corner `(θ / 2, θ / 2)`, where the continuity
equation (P) degenerates).  Proposition A.1.1 states that they are even real analytic; here
we prove continuity, which is what the argument uses.

The slope of (P) is positive on the whole triangle (`slope_pos_tri`, from (A.5) and the
computation at `φ = 0`), so the offset `d = dOf θ φ ψ` is continuous there.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral

/-! ## Parametric integrals -/

theorem continuous_integral_param {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => ∫ t in a x..b x, f x t := by
  have hfx : ∀ x, Continuous (f x) := fun x => hf.comp (Continuous.prodMk_right x)
  have e : (fun x => ∫ t in a x..b x, f x t) =
      fun x => (∫ t in (0 : ℝ)..b x, f x t) - ∫ t in (0 : ℝ)..a x, f x t := by
    funext x
    rw [intervalIntegral.integral_interval_sub_left ((hfx x).intervalIntegrable _ _)
      ((hfx x).intervalIntegrable _ _)]
  rw [e]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hb).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf ha)

/-- `linODE` is jointly continuous in its data. -/
theorem continuous_linODE_param {X : Type*} [TopologicalSpace X] (k : ℝ) {r : X → ℝ → ℝ}
    (hr : Continuous (Function.uncurry r)) {t₀ a t : X → ℝ} (ht₀ : Continuous t₀)
    (ha : Continuous a) (ht : Continuous t) :
    Continuous fun x => linODE k (r x) (t₀ x) (a x) (t x) := by
  simp only [linODE]
  refine Continuous.add (by fun_prop) (continuous_integral_param ?_ ht₀ ht)
  have : Continuous fun p : X × ℝ => r p.1 p.2 := hr
  change Continuous fun p : X × ℝ => exp (k * (t p.1 - p.2)) * r p.1 p.2
  fun_prop

theorem continuous_F0_param {X : Type*} [TopologicalSpace X] (θ : ℝ) {φ x : X → ℝ}
    (hφ : Continuous φ) (hx : Continuous x) : Continuous fun p => F0 θ (φ p) (x p) :=
  continuous_linODE_param _ (r := fun _ _ => 1) continuous_const hφ continuous_const hx

theorem continuous_Bcoef_param {X : Type*} [TopologicalSpace X] (θ : ℝ) {φ ψ x : X → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hx : Continuous x) :
    Continuous fun p => Bcoef θ (φ p) (ψ p) (x p) := by
  unfold Bcoef
  refine continuous_linODE_param _ ?_ (by fun_prop) (by fun_prop) hx
  change Continuous fun q : X × ℝ =>
    exp (cos θ / sin θ * (θ - q.2 - φ q.1)) / (2 * sin θ)
  fun_prop

theorem continuous_Ccoef_param {X : Type*} [TopologicalSpace X] (θ : ℝ) {φ ψ x : X → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hx : Continuous x) :
    Continuous fun p => Ccoef θ (φ p) (ψ p) (x p) := by
  unfold Ccoef
  refine continuous_linODE_param _ ?_ (by fun_prop)
    (continuous_F0_param θ hφ (by fun_prop)) hx
  have : Continuous fun q : X × ℝ => F0 θ (φ q.1) (θ - q.2) :=
    continuous_F0_param θ (hφ.comp continuous_fst) (by fun_prop)
  change Continuous fun q : X × ℝ => F0 θ (φ q.1) (θ - q.2) / (2 * sin θ) + 1 / 2
  fun_prop

theorem continuous_Fx_param {X : Type*} [TopologicalSpace X] (θ : ℝ) {φ ψ d x : X → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hd : Continuous d) (hx : Continuous x) :
    Continuous fun p => Fx θ (φ p) (ψ p) (d p) (x p) := by
  have hF0 := continuous_F0_param θ hφ hx
  have hB := continuous_Bcoef_param θ hφ hψ hx
  have hC := continuous_Ccoef_param θ hφ hψ hx
  unfold Fx
  refine Continuous.if_le (by fun_prop) (by fun_prop) hx (by fun_prop) ?_
  intro p hp
  rw [hp, Bcoef, Ccoef, linODE_self, linODE_self]
  ring

/-! ## The offset on the triangle -/

/-- The slope of (P) on the diagonal. -/
theorem slope_diag_pos {θ φ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) (hφ : 0 < φ) (hφH : φ < θ / 2) :
    Bcoef θ φ φ (θ - φ) * sin φ < sin (θ - φ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hθ
  rw [Bcoef_diag]
  have hI := integral_exp_mul_sin hs.ne' φ
  have hpos : 0 < ∫ y in φ..θ - φ, exp (cos θ / sin θ * (y - φ)) * sin y :=
    intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun y hy => mul_pos (exp_pos _)
        (sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2]))) (by linarith)
  rw [hI] at hpos
  have := (mul_pos_iff_of_pos_left hs).mp hpos
  linarith

/-- **The slope of (P) is positive on the whole triangle** ((A.5), and `= sin θ` at
`φ = 0`). -/
theorem slope_pos_tri {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) {p : ℝ × ℝ}
    (hp : p ∈ Skeleton.tri (θ / 2)) :
    0 < sin (θ - p.1) - Bcoef θ p.1 p.2 (θ - p.1) * sin p.1 := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  rcases h0.lt_or_eq with hφ | hφ
  · rcases h1.lt_or_eq with hlt | heq
    · linarith [slope_pos hθ₀ hθ hφ hlt h2]
    · rw [← heq]; linarith [slope_diag_pos hθ₀ hθ hφ h3]
  · rw [← hφ]; simp [sin_pos_of_pos_of_lt_pi hθ₀ hθ]

theorem continuousOn_dOf {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) :
    ContinuousOn (fun p : ℝ × ℝ => dOf θ p.1 p.2) (Skeleton.tri (θ / 2)) := by
  have hB := continuous_Bcoef_param θ (φ := fun p : ℝ × ℝ => p.1) (ψ := fun p => p.2)
    (x := fun p => θ - p.1) continuous_fst continuous_snd (by fun_prop)
  have hC := continuous_Ccoef_param θ (φ := fun p : ℝ × ℝ => p.1) (ψ := fun p => p.2)
    (x := fun p => θ - p.1) continuous_fst continuous_snd (by fun_prop)
  unfold dOf
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun p hp => (slope_pos_tri hθ₀ hθ hp).ne'

/-! ## The residuals -/

/-- `N` with the offset `d` as a free parameter. -/
def Ngen (θ φ ψ d : ℝ) : ℝ :=
  (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (x + φ)) - d * cos θ

/-- `T` with the offset `d` as a free parameter. -/
def Tgen (θ φ ψ d : ℝ) : ℝ :=
  (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x + φ)) - d * sin θ

theorem continuous_Ngen (θ : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ => Ngen θ q.1 q.2.1 q.2.2 := by
  unfold Ngen
  refine Continuous.sub (continuous_integral_param ?_ (by fun_prop) (by fun_prop)) (by fun_prop)
  have := continuous_Fx_param θ (X := (ℝ × ℝ × ℝ) × ℝ) (φ := fun q => q.1.1)
    (ψ := fun q => q.1.2.1) (d := fun q => q.1.2.2) (x := fun q => q.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  change Continuous fun q : (ℝ × ℝ × ℝ) × ℝ =>
    (Fx θ q.1.1 q.1.2.1 q.1.2.2 q.2 - 1) * cos (q.2 + q.1.1)
  fun_prop

theorem continuous_Tgen (θ : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ => Tgen θ q.1 q.2.1 q.2.2 := by
  unfold Tgen
  refine Continuous.sub (continuous_integral_param ?_ (by fun_prop) (by fun_prop)) (by fun_prop)
  have := continuous_Fx_param θ (X := (ℝ × ℝ × ℝ) × ℝ) (φ := fun q => q.1.1)
    (ψ := fun q => q.1.2.1) (d := fun q => q.1.2.2) (x := fun q => q.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  change Continuous fun q : (ℝ × ℝ × ℝ) × ℝ =>
    (Fx θ q.1.1 q.1.2.1 q.1.2.2 q.2 - 1) * sin (q.2 + q.1.1)
  fun_prop

/-- **Continuity of `N`** on the triangle (Proposition A.1.1 gives analyticity). -/
theorem continuousOn_Nres {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) :
    ContinuousOn (fun p : ℝ × ℝ => Nres θ p.1 p.2) (Skeleton.tri (θ / 2)) := by
  have h := (continuous_Ngen θ).comp_continuousOn
    (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk
      (continuousOn_dOf hθ₀ hθ)))
  exact h

/-- **Continuity of `T`** on the triangle. -/
theorem continuousOn_Tres {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) :
    ContinuousOn (fun p : ℝ × ℝ => Tres θ p.1 p.2) (Skeleton.tri (θ / 2)) := by
  have h := (continuous_Tgen θ).comp_continuousOn
    (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk
      (continuousOn_dOf hθ₀ hθ)))
  exact h

end AngledSofa.FivePhase
