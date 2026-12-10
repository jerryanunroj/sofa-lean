import SofaProof.FivePhase.Crossing

/-!
# Joint continuity of the residuals in the angle and the cuts

`FivePhase.Continuity` proves that the residuals `N`, `T` of Section 10.5 are continuous in the
cuts `(φ, ψ)` on the triangle `0 ≤ φ ≤ ψ ≤ θ / 2` (without the corner) at a fixed angle.  The
endpoint limits of Corollary 22.2.1 need continuity in the angle as well.  We prove that
`(θ, φ, ψ) ↦ N, T, d` are continuous on

  `D = {0 < θ < π, 0 ≤ φ ≤ ψ ≤ θ / 2, φ < θ / 2}`,

through the closed forms `NC`, `TC` (Partials, ClosedForm), with every ingredient a `linODE`
whose data depend continuously on `(θ, φ, ψ)`.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase

section Param

variable {X : Type*} [TopologicalSpace X]

/-- `linODE` is jointly continuous in all its data, including the coefficient. -/
theorem continuous_linODE_param' {k : X → ℝ} (hk : Continuous k) {r : X → ℝ → ℝ}
    (hr : Continuous (Function.uncurry r)) {t₀ a t : X → ℝ} (ht₀ : Continuous t₀)
    (ha : Continuous a) (ht : Continuous t) :
    Continuous fun x => linODE (k x) (r x) (t₀ x) (a x) (t x) := by
  simp only [linODE]
  refine Continuous.add (by fun_prop) (continuous_integral_param ?_ ht₀ ht)
  have : Continuous fun p : X × ℝ => r p.1 p.2 := hr
  change Continuous fun p : X × ℝ => exp (k p.1 * (t p.1 - p.2)) * r p.1 p.2
  fun_prop

variable {θ : X → ℝ} (hθ : Continuous θ) (hs : ∀ p, sin (θ p) ≠ 0)
include hθ hs

theorem continuous_cot : Continuous fun p => cos (θ p) / sin (θ p) :=
  (continuous_cos.comp hθ).div (continuous_sin.comp hθ) hs

theorem continuous_F0' {φ x : X → ℝ} (hφ : Continuous φ) (hx : Continuous x) :
    Continuous fun p => F0 (θ p) (φ p) (x p) :=
  continuous_linODE_param' (continuous_cot hθ hs) (r := fun _ _ => 1) continuous_const hφ
    continuous_const hx

theorem continuous_Bcoef' {φ ψ x : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hx : Continuous x) : Continuous fun p => Bcoef (θ p) (φ p) (ψ p) (x p) := by
  have hk := continuous_cot hθ hs
  have hs' : Continuous fun p => sin (θ p) := continuous_sin.comp hθ
  unfold Bcoef
  refine continuous_linODE_param' hk ?_ (by fun_prop) (by fun_prop) hx
  change Continuous fun q : X × ℝ =>
    exp (cos (θ q.1) / sin (θ q.1) * (θ q.1 - q.2 - φ q.1)) / (2 * sin (θ q.1))
  have hk' : Continuous fun q : X × ℝ => cos (θ q.1) / sin (θ q.1) := hk.comp continuous_fst
  refine Continuous.div (by fun_prop) (by fun_prop) fun q => ?_
  exact mul_ne_zero two_ne_zero (hs q.1)

theorem continuous_Ccoef' {φ ψ x : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hx : Continuous x) : Continuous fun p => Ccoef (θ p) (φ p) (ψ p) (x p) := by
  have hk := continuous_cot hθ hs
  unfold Ccoef
  refine continuous_linODE_param' hk ?_ (by fun_prop)
    (continuous_F0' hθ hs hφ (by fun_prop)) hx
  have h1 : Continuous fun q : X × ℝ => F0 (θ q.1) (φ q.1) (θ q.1 - q.2) :=
    continuous_F0' (hθ.comp continuous_fst) (fun q => hs q.1) (hφ.comp continuous_fst)
      (by fun_prop)
  change Continuous fun q : X × ℝ =>
    F0 (θ q.1) (φ q.1) (θ q.1 - q.2) / (2 * sin (θ q.1)) + 1 / 2
  refine Continuous.add (Continuous.div h1 (by fun_prop) fun q => ?_) continuous_const
  exact mul_ne_zero two_ne_zero (hs q.1)

theorem continuous_midArm' {φ d x : X → ℝ} (hφ : Continuous φ) (hd : Continuous d)
    (hx : Continuous x) : Continuous fun p => midArm (θ p) (φ p) (d p) (x p) := by
  have hk := continuous_cot hθ hs
  have := continuous_F0' hθ hs hφ hx
  unfold midArm
  fun_prop

/-- The slope of (P). -/
def slopeOf (θ φ ψ : ℝ) : ℝ := sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ

theorem continuous_dOf' {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hm : ∀ p, slopeOf (θ p) (φ p) (ψ p) ≠ 0) :
    Continuous fun p => dOf (θ p) (φ p) (ψ p) := by
  have hB := continuous_Bcoef' hθ hs hφ hψ (x := fun p => θ p - φ p) (by fun_prop)
  have hC := continuous_Ccoef' hθ hs hφ hψ (x := fun p => θ p - φ p) (by fun_prop)
  unfold dOf
  exact Continuous.div (by fun_prop) (by fun_prop) hm

theorem continuous_NC' {φ ψ d : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hd : Continuous d) : Continuous fun p => NC (θ p) (φ p) (ψ p) (d p) := by
  have hB := continuous_Bcoef' hθ hs hφ hψ (x := fun p => θ p - φ p) (by fun_prop)
  have hC := continuous_Ccoef' hθ hs hφ hψ (x := fun p => θ p - φ p) (by fun_prop)
  have hM := continuous_midArm' hθ hs hφ hd hψ
  unfold NC
  fun_prop

theorem continuous_TC' {φ ψ d : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hd : Continuous d) : Continuous fun p => TC (θ p) (φ p) (ψ p) (d p) := by
  have hM := continuous_midArm' hθ hs hφ hd hψ
  unfold TC
  fun_prop

end Param

/-! ## The domain `D` -/

/-- `0 < θ < π` and `(φ, ψ)` in the triangle without its corner. -/
def Dom : Set (ℝ × ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 < π ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 / 2 ∧ q.2.1 < q.1 / 2}

theorem mem_tri_of_mem_Dom {q : ℝ × ℝ × ℝ} (hq : q ∈ Dom) :
    (q.2.1, q.2.2) ∈ Skeleton.tri (q.1 / 2) :=
  ⟨hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩

theorem sin_ne_of_mem_Dom {q : ℝ × ℝ × ℝ} (hq : q ∈ Dom) : sin q.1 ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi hq.1 hq.2.1).ne'

theorem slope_pos_of_mem_Dom {q : ℝ × ℝ × ℝ} (hq : q ∈ Dom) :
    0 < slopeOf q.1 q.2.1 q.2.2 :=
  slope_pos_tri hq.1 hq.2.1 (p := (q.2.1, q.2.2)) (mem_tri_of_mem_Dom hq)

/-- The coordinates on the subtype `Dom`. -/
private theorem cont_coords :
    Continuous (fun q : Dom => (q : ℝ × ℝ × ℝ).1) ∧
    Continuous (fun q : Dom => (q : ℝ × ℝ × ℝ).2.1) ∧
    Continuous (fun q : Dom => (q : ℝ × ℝ × ℝ).2.2) :=
  ⟨continuous_fst.comp continuous_subtype_val,
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val),
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)⟩

theorem continuousOn_dOf_Dom :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => dOf q.1 q.2.1 q.2.2) Dom := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3⟩ := cont_coords
  exact continuous_dOf' h1 (fun q => sin_ne_of_mem_Dom q.2) h2 h3
    (fun q => (slope_pos_of_mem_Dom q.2).ne')

theorem continuousOn_Nres_Dom :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => Nres q.1 q.2.1 q.2.2) Dom := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3⟩ := cont_coords
  have hd := continuous_dOf' h1 (fun q => sin_ne_of_mem_Dom q.2) h2 h3
    (fun q => (slope_pos_of_mem_Dom q.2).ne')
  have := continuous_NC' h1 (fun q => sin_ne_of_mem_Dom q.2) h2 h3 hd
  refine this.congr fun q => ?_
  obtain ⟨-, -, -, h4, h5, -⟩ := q.2
  simp only [domRestrict_apply]
  exact (Nres_eq_NC (sin_ne_of_mem_Dom q.2) h4 (by linarith)).symm

theorem continuousOn_Tres_Dom :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => Tres q.1 q.2.1 q.2.2) Dom := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3⟩ := cont_coords
  have hd := continuous_dOf' h1 (fun q => sin_ne_of_mem_Dom q.2) h2 h3
    (fun q => (slope_pos_of_mem_Dom q.2).ne')
  have := continuous_TC' h1 (fun q => sin_ne_of_mem_Dom q.2) h2 h3 hd
  refine this.congr fun q => ?_
  obtain ⟨-, -, -, h4, h5, -⟩ := q.2
  simp only [domRestrict_apply]
  exact (Tres_eq_TC (sin_ne_of_mem_Dom q.2) h4 (by linarith)).symm

end AngledSofa.AcuteMono
