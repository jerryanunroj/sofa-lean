/-
Sanity lemmas for `SofaStatement/ChallengeObtuse.lean`.  Everything in this file is proved.
-/
import SofaStatement.ChallengeObtuse
import SofaStatement.Tests

/-!
# Tests of the statement for obtuse hallways

These lemmas check that the definitions of `ChallengeObtuse.lean` mean what they should.
None of them is needed for the statement; all of them are proved (no `sorry`).

1. **The hallway for an obtuse angle**: the whole hallway lies to the left of its outer corner,
   and a needle can turn *against* the corner, by `π - θ` (the turn of the teardrop).
2. **The teardrop**: its tip is the origin, its radii of curvature solve the system
   [paper, (14.2)], and at `θ = π / 2` the three boundary curves and the area are explicit.
3. **The middle phase**: `S₁' = C₀`, `C₂' = S₁`, `C₀' = κ₃² S₁`, and the arm length `armMiddle`
   solves the equation of [paper, (13.2)] with `ρ_α = (1 + G) / 2`; the junction equation makes
   it continuous at both ends.
4. **The three-phase and the five-phase arm lengths**: each phase solves its equation, the
   specs make the arm lengths continuous, and the three-phase equations are the five-phase
   equations of obtuse type at `ψ = θ - φ`.
5. **Relation with `Challenge.lean`**: for `ψ < θ / 2` the spec and the sofa of this file are
   `FivePhaseSpec` and `fivePhaseSofa`.
-/

noncomputable section

namespace AngledSofa

open Topology MeasureTheory Real
open scoped unitInterval ENNReal

/-! ## 1. The hallway for an obtuse angle

`hallway θ`, `IsMovingSofa θ` and `sofaConstant θ` are those of `Challenge.lean`; the tests
`left_mem_firstArm`, `ray_mem_secondArm`, `outer_corner_mem`, `isMovingSofa_needle`,
`volume_cornerRhombus` and `one_le_sofaConstant` of `Tests.lean` hold for every `0 < θ < π`.
-/

/-- For an obtuse angle the whole hallway lies to the left of its outer corner. -/
theorem hallway_subset_left {θ : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < π) {p : ℝ²}
    (hp : p ∈ hallway θ) : p 0 ≤ tan (θ / 2) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ₁
  have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
  rw [mem_hallway] at hp
  obtain ⟨h1, h2, -⟩ := hp
  rw [tan_half_eq hs.ne', le_div_iff₀ hs]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (neg_nonneg.mpr hc)]

/-- The unit segment on the outer wall of the first arm that ends at the outer corner
$(\tan\frac\theta2, 1)$. -/
def outerNeedle (θ : ℝ) : Set ℝ² := {!₂[tan (θ / 2) - r, 1] | (r) (_ : 0 ≤ r ∧ r ≤ 1)}

theorem outerNeedle_eq_image (θ : ℝ) :
    outerNeedle θ = (fun r : ℝ => (!₂[tan (θ / 2) - r, 1] : ℝ²)) '' Set.Icc 0 1 := by
  ext p
  simp [outerNeedle, Set.mem_Icc]

theorem continuous_outerNeedle_param (θ : ℝ) :
    Continuous fun r : ℝ => (!₂[tan (θ / 2) - r, 1] : ℝ²) := by
  fun_prop

open EuclideanGeometry in
/-- The rotation by `φ` about the outer corner $(\tan\frac\theta2, 1)$ of the hallway. -/
def rotateAboutOuterCorner (θ φ : ℝ) : E(2) :=
  rotateTranslate ↑φ (o.rotation ↑(-φ) !₂[tan (θ / 2), 1] - !₂[tan (θ / 2), 1])

open EuclideanGeometry in
theorem rotateAboutOuterCorner_apply (θ φ r : ℝ) :
    rotateAboutOuterCorner θ φ !₂[tan (θ / 2) - r, 1] =
      !₂[tan (θ / 2) - r * cos φ, 1 - r * sin φ] := by
  rw [rotateAboutOuterCorner, rotateTranslate_apply, rotation_apply_coord]
  have : (!₂[tan (θ / 2) - r, 1] : ℝ²) +
      (!₂[tan (θ / 2) * (↑(-φ) : Real.Angle).cos - 1 * (↑(-φ) : Real.Angle).sin,
        tan (θ / 2) * (↑(-φ) : Real.Angle).sin + 1 * (↑(-φ) : Real.Angle).cos] -
        !₂[tan (θ / 2), 1]) =
      !₂[tan (θ / 2) * cos φ + sin φ - r, -(tan (θ / 2) * sin φ) + cos φ] := by
    ext i
    fin_cases i <;> simp
  rw [this, rotation_apply_coord]
  ext i
  fin_cases i
  · simp
    linear_combination (tan (θ / 2)) * sin_sq_add_cos_sq φ
  · simp
    linear_combination sin_sq_add_cos_sq φ

open EuclideanGeometry in
/-- **A needle turns against the corner**: the segment `outerNeedle θ` is a moving sofa for the
motion that rotates it about the outer corner by `π - θ`, *counterclockwise* (the sofas of
`Challenge.lean` turn clockwise, by `θ`).  This is the turn of the teardrop
[paper, Section 14.1], and it shows that `IsMovingSofa θ` allows it. -/
theorem isMovingSofa_outerNeedle {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) :
    IsMovingSofa θ (outerNeedle θ) fun t => rotateAboutOuterCorner θ (t * (π - θ)) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h₀ h₁).ne'
  have hY := tan_half_mul_sin_add_cos hs
  have hmem : ∀ (t : I) (r : ℝ), 0 ≤ r → r ≤ 1 →
      (!₂[tan (θ / 2) - r * cos (t * (π - θ)), 1 - r * sin (t * (π - θ))] : ℝ²) ∈ firstArm θ := by
    intro t r hr0 hr1
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hφ0 : 0 ≤ (t : ℝ) * (π - θ) := mul_nonneg ht0 (by linarith)
    have hφ1 : (t : ℝ) * (π - θ) ≤ π - θ := mul_le_of_le_one_left (by linarith) ht1
    have h1 : 0 ≤ sin (θ + t * (π - θ)) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h2 : 0 ≤ sin (t * (π - θ)) := sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith)
    have h3 : sin (t * (π - θ)) ≤ 1 := sin_le_one _
    rw [sin_add] at h1
    rw [mk_mem_firstArm]
    refine ⟨?_, by nlinarith, by nlinarith⟩
    nlinarith [mul_nonneg hr0 h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [outerNeedle_eq_image]
    exact (isConnected_Icc zero_le_one).image _ (continuous_outerNeedle_param θ).continuousOn
  · rw [outerNeedle_eq_image]
    exact (isCompact_Icc.image (continuous_outerNeedle_param θ)).isClosed
  · refine continuous_E2 fun x => ?_
    simp only [rotateAboutOuterCorner, rotateTranslate_apply, map_add, map_sub,
      Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
    fun_prop
  · ext x : 1
    simp [rotateAboutOuterCorner, rotateTranslate_apply]
  · rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    have := hmem 0 r hr0 hr1
    simpa using this
  · rintro t _ ⟨_, ⟨r, ⟨hr0, hr1⟩, rfl⟩, rfl⟩
    rw [rotateAboutOuterCorner_apply]
    exact Or.inl (hmem t r hr0 hr1)
  · rintro _ ⟨_, ⟨r, ⟨hr0, hr1⟩, rfl⟩, rfl⟩
    rw [rotateAboutOuterCorner_apply, mk_mem_secondArm]
    simp only [Set.Icc.coe_one, one_mul, cos_pi_sub, sin_pi_sub]
    have hs' := sin_pos_of_pos_of_lt_pi h₀ h₁
    have hs1 := sin_le_one θ
    have e : (tan (θ / 2) - r * -cos θ) * sin θ + (1 - r * sin θ) * cos θ = 1 := by
      linear_combination hY
    rw [e]
    refine ⟨zero_le_one, le_rfl, ?_⟩
    nlinarith [mul_nonneg hr0 hs'.le]

/-! ## 2. The teardrop [paper, Section 14.1] -/

namespace Teardrop

/-- The tip of the teardrop is the origin: `A(0) = 0`. -/
theorem A_zero (θ : ℝ) : A θ 0 = 0 := by
  ext i
  fin_cases i <;> simp [A]

/-- The tip of the teardrop is the origin: `C(π - θ) = 0`. -/
theorem C_end (θ : ℝ) : C θ (π - θ) = 0 := by
  ext i
  fin_cases i <;> simp [C]

theorem q_zero (θ : ℝ) : q θ 0 = !₂[-(2 - cos θ) / (2 * sin θ), 1 / 2] := by
  simp [q, A_zero]

theorem two_sub_cos_pos (θ : ℝ) : 0 < 2 - cos θ := by linarith [cos_le_one θ]

theorem two_add_cos_pos (θ : ℝ) : 0 < 2 + cos θ := by linarith [neg_one_le_cos θ]

/-- $\hat\sigma\chi = 2 + \cos\theta$. -/
theorem sigmaHat_mul_χ (θ : ℝ) : sigmaHat θ * χ θ = 2 + cos θ := by
  have h1 := two_sub_cos_pos θ
  have h2 := two_add_cos_pos θ
  rw [sigmaHat, χ, ← sqrt_mul (by nlinarith)]
  have : (4 - cos θ ^ 2) * ((2 + cos θ) / (2 - cos θ)) = (2 + cos θ) ^ 2 := by
    field_simp
    ring
  rw [this, sqrt_sq h2.le]

/-- $\chi\,(2 - \cos\theta) = \hat\sigma$. -/
theorem χ_mul_two_sub_cos (θ : ℝ) : χ θ * (2 - cos θ) = sigmaHat θ := by
  have h1 := two_sub_cos_pos θ
  have h2 := two_add_cos_pos θ
  have h3 : 0 ≤ (2 + cos θ) / (2 - cos θ) := by positivity
  have e : χ θ * (2 - cos θ) = sqrt ((2 + cos θ) / (2 - cos θ) * (2 - cos θ) ^ 2) := by
    rw [sqrt_mul h3, sqrt_sq h1.le, χ]
  rw [e, sigmaHat]
  congr 1
  field_simp
  ring

/-- **The radii of the teardrop solve [paper, (14.2)]**:
`s ρA' = 2 ρC + c ρA - 1`. -/
theorem hasDerivAt_ρA {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (ρA θ) ((2 * ρC θ t + cos θ * ρA θ t - 1) / sin θ) t := by
  have h2 := two_add_cos_pos θ
  have hτ : HasDerivAt (fun t : ℝ => ν θ * (t - (π - θ) / 2)) (ν θ) t := by
    simpa using ((hasDerivAt_id t).sub_const ((π - θ) / 2)).const_mul (ν θ)
  have h := ((hτ.cos.add (hτ.sin.const_mul (χ θ))).const_mul (m θ)).const_add (1 / (2 + cos θ))
  refine h.congr_deriv ?_
  have e1 : ν θ * (π - θ - t - (π - θ) / 2) = -(ν θ * (t - (π - θ) / 2)) := by ring
  rw [ρC, ρA, ρA, e1, cos_neg, sin_neg]
  have hν1 : ν θ * χ θ = (2 + cos θ) / sin θ := by
    rw [ν, div_mul_eq_mul_div, sigmaHat_mul_χ]
  have hν2 : ν θ = χ θ * (2 - cos θ) / sin θ := by
    rw [χ_mul_two_sub_cos, ν]
  generalize ν θ * (t - (π - θ) / 2) = y
  have key : m θ * (-sin y * ν θ + χ θ * (cos y * ν θ)) =
      m θ * ((2 + cos θ) * cos y - χ θ * (2 - cos θ) * sin y) / sin θ := by
    rw [show χ θ * (cos y * ν θ) = cos y * (ν θ * χ θ) by ring, hν1]
    nth_rewrite 1 [hν2]
    field_simp
    ring
  rw [key]
  field_simp
  ring

/-- `s ρC' = 1 - 2 ρA - c ρC`. -/
theorem hasDerivAt_ρC {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (ρC θ) ((1 - 2 * ρA θ t - cos θ * ρC θ t) / sin θ) t := by
  have h := (hasDerivAt_ρA hs (π - θ - t)).comp t ((hasDerivAt_id' t).const_sub (π - θ))
  have e : ρC θ (π - θ - t) = ρA θ t := by
    rw [ρC]; congr 1; ring
  have h' : HasDerivAt (ρC θ)
      ((2 * ρC θ (π - θ - t) + cos θ * ρA θ (π - θ - t) - 1) / sin θ * -1) t := h
  refine h'.congr_deriv ?_
  rw [e, show ρA θ (π - θ - t) = ρC θ t from rfl]
  ring

/-- `ρA(π - θ) = (1 - 2 c) / (2 s²)` [paper, Lemma 14.1.6]. -/
theorem ρA_end {θ : ℝ} (hs : sin θ ≠ 0) (hΦ : cos (X θ) + χ θ * sin (X θ) ≠ 0) :
    ρA θ (π - θ) = (1 - 2 * cos θ) / (2 * sin θ ^ 2) := by
  have h2 := (two_add_cos_pos θ).ne'
  have e : ν θ * (π - θ - (π - θ) / 2) = X θ := by
    rw [ν, X]; ring
  rw [ρA, e, m]
  field_simp
  linear_combination (2 : ℝ) * sin_sq_add_cos_sq θ

/-! ### The teardrop at `θ = π / 2`

There `ρA = ρC = 1 / 2`: the teardrop is bounded by a half circle of radius `1 / 2` about
`(-1 / 2, 0)`, two horizontal edges of length `1 / 2`, and an arc of radius `√2 / 2` about the
same point.  Its area is `π / 8 + 1 / 2 + (π / 8 - 1 / 4) = (1 + π) / 4`, which is
`Tarea (π / 2)` below. -/

theorem m_pi_div_two : m (π / 2) = 0 := by simp [m]

theorem ρA_pi_div_two (t : ℝ) : ρA (π / 2) t = 1 / 2 := by simp [ρA, m_pi_div_two]

theorem ρC_pi_div_two (t : ℝ) : ρC (π / 2) t = 1 / 2 := by rw [ρC, ρA_pi_div_two]

/-- At `θ = π / 2` the arc `A` is a quarter of the circle of radius `1 / 2` about
`(-1 / 2, 0)`. -/
theorem A_pi_div_two (t : ℝ) : A (π / 2) t = !₂[(cos t - 1) / 2, sin t / 2] := by
  have h1 : ∫ x in (0 : ℝ)..t, (1 / 2 : ℝ) * cos (π / 2 + x) = (cos t - 1) / 2 := by
    simp [cos_add]
    ring
  have h2 : ∫ x in (0 : ℝ)..t, (1 / 2 : ℝ) * sin (π / 2 + x) = sin t / 2 := by
    simp [sin_add]
    ring
  simp only [A, ρA_pi_div_two, h1, h2]

/-- At `θ = π / 2` the arc `C` is a quarter of the same circle. -/
theorem C_pi_div_two (t : ℝ) : C (π / 2) t = !₂[-(1 - sin t) / 2, -cos t / 2] := by
  have e : π - π / 2 = π / 2 := by ring
  have h1 : ∫ x in t..(π / 2), (1 / 2 : ℝ) * cos x = (1 - sin t) / 2 := by
    simp
    ring
  have h2 : ∫ x in t..(π / 2), (1 / 2 : ℝ) * sin x = cos t / 2 := by
    simp
    ring
  simp only [C, ρC_pi_div_two, e, h1, h2]
  ext i
  fin_cases i <;> simp <;> ring

/-- At `θ = π / 2` the path of the inner corner is an arc of the circle of radius `√2 / 2`
about `(-1 / 2, 0)`, from `(-1, 1 / 2)` to `(-1, -1 / 2)`. -/
theorem q_pi_div_two (t : ℝ) :
    q (π / 2) t = !₂[-1 / 2 - (cos t + sin t) / 2, (cos t - sin t) / 2] := by
  rw [q, A_pi_div_two, C_pi_div_two, C_pi_div_two]
  ext i
  fin_cases i <;> simp <;> ring

end Teardrop

/-- `T(π / 2) = (1 + π) / 4` [paper, Theorem 14.1.3]. -/
theorem Tarea_pi_div_two : Tarea (π / 2) = (1 + π) / 4 := by
  have h4 : sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hX : Teardrop.X (π / 2) = π / 2 := by
    simp [Teardrop.X, Teardrop.sigmaHat, h4]
    ring
  simp [Tarea, hX, Teardrop.sigmaHat, h4]
  ring

theorem convex_teardrop (θ : ℝ) : Convex ℝ (teardrop θ) := convex_convexHull ℝ _

/-! ## 3. The middle phase [paper, Section 13.4] -/

theorem continuous_C₀ (θ : ℝ) : Continuous (C₀ θ) := by
  unfold C₀
  split_ifs <;> fun_prop

theorem C₀_zero (θ : ℝ) : C₀ θ 0 = 1 := by
  unfold C₀
  split_ifs <;> simp

theorem C₀_neg (θ ξ : ℝ) : C₀ θ (-ξ) = C₀ θ ξ := by
  unfold C₀
  split_ifs <;> simp

/-- `S₁' = C₀`. -/
theorem hasDerivAt_S₁ (θ ξ : ℝ) : HasDerivAt (S₁ θ) (C₀ θ ξ) ξ :=
  ((continuous_C₀ θ).integral_hasStrictDerivAt 0 ξ).hasDerivAt

theorem continuous_S₁ (θ : ℝ) : Continuous (S₁ θ) :=
  continuous_iff_continuousAt.mpr fun ξ => (hasDerivAt_S₁ θ ξ).continuousAt

/-- `C₂' = S₁`. -/
theorem hasDerivAt_C₂ (θ ξ : ℝ) : HasDerivAt (C₂ θ) (S₁ θ ξ) ξ :=
  ((continuous_S₁ θ).integral_hasStrictDerivAt 0 ξ).hasDerivAt

theorem S₁_zero (θ : ℝ) : S₁ θ 0 = 0 := by simp [S₁]

theorem C₂_zero (θ : ℝ) : C₂ θ 0 = 0 := by simp [C₂]

theorem S₁_neg (θ ξ : ℝ) : S₁ θ (-ξ) = -S₁ θ ξ := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := ξ) (C₀ θ)
  simp only [C₀_neg, neg_zero] at h
  rw [S₁, S₁, h, intervalIntegral.integral_symm]

theorem C₂_neg (θ ξ : ℝ) : C₂ θ (-ξ) = C₂ θ ξ := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := ξ) (S₁ θ)
  simp only [S₁_neg, neg_zero, intervalIntegral.integral_neg] at h
  rw [C₂, C₂, intervalIntegral.integral_symm, ← h, neg_neg]

/-- `S₁ = sinh (κ₃ ξ) / κ₃` when `κ₃² ≥ 0`, written without division. -/
theorem sqrt_mul_S₁_of_nonneg {θ : ℝ} (h : 0 ≤ kappa3Sq θ) (ξ : ℝ) :
    sqrt (kappa3Sq θ) * S₁ θ ξ = sinh (sqrt (kappa3Sq θ) * ξ) := by
  have hC : C₀ θ = fun x => cosh (sqrt (kappa3Sq θ) * x) := by
    funext x; rw [C₀, if_pos h]
  rw [S₁, hC, ← intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => sinh (sqrt (kappa3Sq θ) * x))
    (f' := fun x => sqrt (kappa3Sq θ) * cosh (sqrt (kappa3Sq θ) * x)) (a := 0) (b := ξ)
    (fun x _ => by
      have h := ((hasDerivAt_id' x).const_mul (sqrt (kappa3Sq θ))).sinh
      exact h.congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa using this

/-- `S₁ = sin (|κ₃| ξ) / |κ₃|` when `κ₃² < 0`, written without division. -/
theorem sqrt_mul_S₁_of_neg {θ : ℝ} (h : kappa3Sq θ < 0) (ξ : ℝ) :
    sqrt (-kappa3Sq θ) * S₁ θ ξ = sin (sqrt (-kappa3Sq θ) * ξ) := by
  have hC : C₀ θ = fun x => cos (sqrt (-kappa3Sq θ) * x) := by
    funext x; rw [C₀, if_neg (not_le.mpr h)]
  rw [S₁, hC, ← intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => sin (sqrt (-kappa3Sq θ) * x))
    (f' := fun x => sqrt (-kappa3Sq θ) * cos (sqrt (-kappa3Sq θ) * x)) (a := 0) (b := ξ)
    (fun x _ => by
      have h := ((hasDerivAt_id' x).const_mul (sqrt (-kappa3Sq θ))).sin
      exact h.congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [this]
  simp

/-- `C₀' = κ₃² S₁`. -/
theorem hasDerivAt_C₀ (θ ξ : ℝ) : HasDerivAt (C₀ θ) (kappa3Sq θ * S₁ θ ξ) ξ := by
  by_cases h : 0 ≤ kappa3Sq θ
  · have hC : C₀ θ = fun x => cosh (sqrt (kappa3Sq θ) * x) := by
      funext x; rw [C₀, if_pos h]
    rw [hC]
    have h1 := ((hasDerivAt_id' ξ).const_mul (sqrt (kappa3Sq θ))).cosh
    refine h1.congr_deriv ?_
    rw [← sqrt_mul_S₁_of_nonneg h]
    nth_rewrite 3 [← Real.mul_self_sqrt h]
    ring
  · have h' : kappa3Sq θ < 0 := not_le.mp h
    have hC : C₀ θ = fun x => cos (sqrt (-kappa3Sq θ) * x) := by
      funext x; rw [C₀, if_neg h]
    rw [hC]
    have h1 := ((hasDerivAt_id' ξ).const_mul (sqrt (-kappa3Sq θ))).cos
    refine h1.congr_deriv ?_
    rw [← sqrt_mul_S₁_of_neg h']
    have e : kappa3Sq θ = -(sqrt (-kappa3Sq θ) * sqrt (-kappa3Sq θ)) := by
      rw [Real.mul_self_sqrt (by linarith)]; ring
    nth_rewrite 3 [e]
    ring

/-- `C₀ = 1 + κ₃² C₂`. -/
theorem C₀_eq (θ ξ : ℝ) : C₀ θ ξ = 1 + kappa3Sq θ * C₂ θ ξ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ξ)
    (fun x _ => hasDerivAt_C₀ θ x)
    (Continuous.intervalIntegrable (by have := continuous_S₁ θ; fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul, C₀_zero] at h
  rw [C₂]
  linarith

/-! ### The arm length in the middle phase -/

/-- `κ₃² s² = (c - 1/2)(c + 1/2)`. -/
theorem kappa3Sq_mul_sin_sq {θ : ℝ} (hs : sin θ ≠ 0) :
    kappa3Sq θ * sin θ ^ 2 = (cos θ - 1 / 2) * (cos θ + 1 / 2) := by
  rw [kappa3Sq]
  field_simp
  ring

/-- `2 s² K₀ = (c - 1/2)(τ - s)`. -/
theorem two_sin_sq_mul_K₀ {θ : ℝ} (hs : sin θ ≠ 0) :
    2 * sin θ ^ 2 * K₀ θ = (cos θ - 1 / 2) * (tan (θ / 2) - sin θ) := by
  rw [K₀, tan_half_eq hs]
  field_simp
  linear_combination (2 * cos θ - 1) * sin_sq_add_cos_sq θ

/-- The even part of the middle arm length takes the value `P₂` at `± h`. -/
theorem armMiddle_add_neg {θ h : ℝ} (hC : C₀ θ h ≠ 0) (P₂ : ℝ) :
    armMiddle θ h P₂ h + armMiddle θ h P₂ (-h) = 2 * P₂ := by
  have e := C₀_eq θ h
  rw [armMiddle, armMiddle, S₁_neg, C₂_neg]
  have : (P₂ - K₀ θ * C₂ θ h) / C₀ θ h + (kappa3Sq θ * P₂ + K₀ θ) / C₀ θ h * C₂ θ h = P₂ := by
    field_simp
    rw [e]
    ring
  linear_combination 2 * this

/-- **The middle phase solves the first equation of [paper, (13.2)]**,
`f' = (g + c f) / s - ρ_α`, with `ρ_α = (1 + G) / 2`, `G = (g - τ) / s`, and the symmetric
`g(ξ) = f(-ξ)`. -/
theorem hasDerivAt_armMiddle {θ h : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 1 / 2)
    (hC : C₀ θ h ≠ 0) (P₂ ξ : ℝ) :
    HasDerivAt (armMiddle θ h P₂)
      ((armMiddle θ h P₂ (-ξ) + cos θ * armMiddle θ h P₂ ξ) / sin θ -
        (1 + (armMiddle θ h P₂ (-ξ) - tan (θ / 2)) / sin θ) / 2) ξ := by
  have hc' : cos θ - 1 / 2 ≠ 0 := sub_ne_zero.mpr hc
  obtain ⟨Dc, hDc⟩ : ∃ Dc, Dc = (kappa3Sq θ * P₂ + K₀ θ) / C₀ θ h := ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ pc, pc = (P₂ - K₀ θ * C₂ θ h) / C₀ θ h := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = sin θ * Dc / (cos θ - 1 / 2) := ⟨_, rfl⟩
  have hE : E * (cos θ - 1 / 2) = sin θ * Dc := by
    rw [hE', div_mul_cancel₀ _ hc']
  have hD : Dc = kappa3Sq θ * pc + K₀ θ := by
    rw [hDc, hpc]
    field_simp
    rw [C₀_eq θ h]
    ring
  have hκ := kappa3Sq_mul_sin_sq hs
  have hK := two_sin_sq_mul_K₀ hs
  have hfun : armMiddle θ h P₂ = fun ξ => pc + Dc * C₂ θ ξ + E * S₁ θ ξ := by
    funext x; rw [armMiddle, hpc, hE', hDc]
  have hder : HasDerivAt (fun ξ => pc + Dc * C₂ θ ξ + E * S₁ θ ξ)
      (Dc * S₁ θ ξ + E * C₀ θ ξ) ξ :=
    (((hasDerivAt_C₂ θ ξ).const_mul Dc).const_add pc).add ((hasDerivAt_S₁ θ ξ).const_mul E)
  rw [hfun]
  refine hder.congr_deriv ?_
  simp only [S₁_neg, C₂_neg]
  rw [C₀_eq θ ξ]
  have hT : (cos θ - 1 / 2) *
      (2 * sin θ * (Dc * S₁ θ ξ + E * (1 + kappa3Sq θ * C₂ θ ξ)) -
        (2 * ((pc + Dc * C₂ θ ξ + E * -S₁ θ ξ) + cos θ * (pc + Dc * C₂ θ ξ + E * S₁ θ ξ)) -
          sin θ - ((pc + Dc * C₂ θ ξ + E * -S₁ θ ξ) - tan (θ / 2)))) = 0 := by
    linear_combination ((cos θ - 1 / 2) * (-2 * S₁ θ ξ) +
        2 * sin θ * (1 + kappa3Sq θ * C₂ θ ξ)) * hE +
      (2 * Dc * C₂ θ ξ + 2 * pc) * hκ + (2 * sin θ ^ 2) * hD + hK
  have hT' := (mul_eq_zero.mp hT).resolve_left hc'
  field_simp
  linarith

/-- **The junction equation makes the arm length continuous**: if
`(f₂ - g₂) s C₀(h) + S₁(h) [(c + 1/2)(f₂ + g₂) + τ - s] = 0`, the middle arm length with
`P₂ = (f₂ + g₂) / 2` takes the values `f₂` at `-h` and `g₂` at `h`. -/
theorem armMiddle_of_junction {θ h f₂ g₂ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 1 / 2)
    (hC : C₀ θ h ≠ 0)
    (hJ : (f₂ - g₂) * sin θ * C₀ θ h +
      S₁ θ h * ((cos θ + 1 / 2) * (f₂ + g₂) + tan (θ / 2) - sin θ) = 0) :
    armMiddle θ h ((f₂ + g₂) / 2) (-h) = f₂ ∧ armMiddle θ h ((f₂ + g₂) / 2) h = g₂ := by
  have hc' : cos θ - 1 / 2 ≠ 0 := sub_ne_zero.mpr hc
  have hsum := armMiddle_add_neg hC ((f₂ + g₂) / 2)
  have hκ := kappa3Sq_mul_sin_sq hs
  have hK := two_sin_sq_mul_K₀ hs
  -- the odd part at `h`
  have hodd : armMiddle θ h ((f₂ + g₂) / 2) h - armMiddle θ h ((f₂ + g₂) / 2) (-h) = g₂ - f₂ := by
    rw [armMiddle, armMiddle, S₁_neg, C₂_neg]
    have key : sin θ * ((kappa3Sq θ * ((f₂ + g₂) / 2) + K₀ θ) / C₀ θ h) / (cos θ - 1 / 2) *
        S₁ θ h = (g₂ - f₂) / 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hc', mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hC]
      have : (2 * sin θ ^ 2) * (sin θ * (kappa3Sq θ * ((f₂ + g₂) / 2) + K₀ θ) * S₁ θ h) =
          (2 * sin θ ^ 2) * ((g₂ - f₂) / 2 * (cos θ - 1 / 2) * C₀ θ h) := by
        linear_combination (sin θ * S₁ θ h * (f₂ + g₂)) * hκ + (sin θ * S₁ θ h) * hK +
          (sin θ * (cos θ - 1 / 2)) * hJ
      exact mul_left_cancel₀ (by positivity) this
    linear_combination 2 * key
  constructor <;> linarith

theorem continuous_C₂ (θ : ℝ) : Continuous (C₂ θ) :=
  continuous_iff_continuousAt.mpr fun ξ => (hasDerivAt_C₂ θ ξ).continuousAt

theorem continuous_armMiddle (θ h P₂ : ℝ) : Continuous (armMiddle θ h P₂) := by
  have h1 := continuous_S₁ θ
  have h2 := continuous_C₂ θ
  unfold armMiddle
  fun_prop

/-- `κ₃² ≥ -1`. -/
theorem neg_one_le_kappa3Sq (θ : ℝ) : -1 ≤ kappa3Sq θ := by
  by_cases hs : sin θ = 0
  · simp [kappa3Sq, hs]
  · have hs2 : 0 < sin θ ^ 2 := by positivity
    rw [kappa3Sq, le_div_iff₀ (by positivity)]
    nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (cos θ)]

/-- `C₀ > 0` on the range used by the sofas: `|ξ| ≤ θ / 2 < π / 2`. -/
theorem C₀_pos {θ ξ : ℝ} (hθ : θ < π) (hξ : |ξ| ≤ θ / 2) : 0 < C₀ θ ξ := by
  unfold C₀
  split_ifs with hk
  · exact cosh_pos _
  · have h1 : sqrt (-kappa3Sq θ) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [neg_one_le_kappa3Sq θ])
    have h0 : 0 ≤ sqrt (-kappa3Sq θ) := sqrt_nonneg _
    have h2 : |sqrt (-kappa3Sq θ) * ξ| ≤ θ / 2 := by
      rw [abs_mul, abs_of_nonneg h0]
      calc sqrt (-kappa3Sq θ) * |ξ| ≤ 1 * |ξ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ θ / 2 := by rw [one_mul]; exact hξ
    obtain ⟨h3, h4⟩ := abs_le.mp h2
    exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-! ## 4. The three-phase and the five-phase arm lengths [paper, Sections 13.4 and 13.5] -/

theorem gII_self (θ φ lam : ℝ) : gII θ φ lam φ = gI θ lam φ :=
  linODE_self _ _ _ _

/-- **Phase II, the other arm length**: `g' = -k g + A₀ - f / (2 s)`. -/
theorem hasDerivAt_gII (θ φ lam t : ℝ) :
    HasDerivAt (gII θ φ lam)
      (-(cos θ / sin θ) * gII θ φ lam t +
        (1 / 2 - tan (θ / 2) / (2 * sin θ) - fMid θ φ lam t / (2 * sin θ))) t :=
  hasDerivAt_linODE _ (by have := continuous_fMid θ φ lam; fun_prop) _ _ _

theorem continuous_gII (θ φ lam : ℝ) : Continuous (gII θ φ lam) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gII θ φ lam t).continuousAt

/-- The right-hand side for `gII` is the second equation of [paper, (13.2)],
`g' = ρ_β - (f + c g) / s`, with `ρ_β = (1 + F) / 2`, `F = (f - τ) / s`.  (The first equation,
`f' = (g + c f) / s - ρ_α` with `ρ_α = G`, is `arm_ode_mid` of `Tests.lean`: `fMid` is used
unchanged.) -/
theorem arm_ode_gII (θ f g : ℝ) :
    (1 + (f - tan (θ / 2)) / sin θ) / 2 - (f + cos θ * g) / sin θ =
      -(cos θ / sin θ) * g + (1 / 2 - tan (θ / 2) / (2 * sin θ) - f / (2 * sin θ)) := by
  ring

/-- The constant `λ` of the three-phase sofa makes `f_I(t₁) = τ` [paper, Definition 13.4.3]. -/
theorem fI_lam3 {θ t₁ : ℝ} (hs : sin θ ≠ 0) (ht : sin t₁ ≠ 0) :
    fI θ (lam3 θ t₁) t₁ = tan (θ / 2) := by
  rw [fI, lam3, tan_half_eq hs]
  field_simp
  ring

/-- The three-phase arm length starts like every arm length of `Challenge.lean`:
`f(0) = 1 / sin θ`. -/
theorem threePhaseArm_zero {θ t₁ : ℝ} (ht : 0 ≤ t₁) : threePhaseArm θ t₁ 0 = 1 / sin θ := by
  rw [threePhaseArm, if_pos ht, fI_zero]

theorem threePhaseArm_self {θ t₁ : ℝ} (hs : sin θ ≠ 0) (ht : sin t₁ ≠ 0) :
    threePhaseArm θ t₁ t₁ = tan (θ / 2) := by
  rw [threePhaseArm, if_pos le_rfl, fI_lam3 hs ht]

/-- **The three-phase arm length is the five-phase arm length of obtuse type with
`ψ = θ - φ`** [paper, Theorem 13.6.3(d)]: the five-phase family ends at the three-phase sofa. -/
theorem obtuseTypeArm_eq_threePhaseArm {θ t₁ : ℝ} (hs : sin θ ≠ 0) (ht : sin t₁ ≠ 0) (t : ℝ) :
    obtuseTypeArm θ t₁ (θ - t₁) (lam3 θ t₁) t = threePhaseArm θ t₁ t := by
  have e1 : θ - (θ - t₁) = t₁ := by ring
  have e2 : θ - t₁ - θ / 2 = θ / 2 - t₁ := by ring
  unfold obtuseTypeArm threePhaseArm
  rw [e1, e2, fMid_self, gII_self, fI_lam3 hs ht]
  split_ifs <;> rfl

/-- If `f t = τ`, the tail point is the inner corner: the contact point of the wall is then
opposite to the inner corner. -/
theorem tailB_eq_innerCorner {θ : ℝ} {f : ℝ → ℝ} {t : ℝ} (hs : sin θ ≠ 0)
    (h : f t = tan (θ / 2)) : tailB θ f t = innerCorner θ f t := by
  rw [tailB, innerCorner, h, tan_half_eq hs]
  congr 1
  ext i
  fin_cases i
  · simp [sin_sub, cos_sub]
    field_simp
    linear_combination (cos t) * sin_sq_add_cos_sq θ
  · simp [sin_sub, cos_sub]
    field_simp
    linear_combination (sin t) * sin_sq_add_cos_sq θ

/-- **The three-phase spec makes the arm length continuous** [paper, Lemma 13.4.4]. -/
theorem ThreePhaseSpec.continuous_arm {θ t₁ : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < π)
    (h : ThreePhaseSpec θ t₁) : Continuous (threePhaseArm θ t₁) := by
  obtain ⟨h0, h1, hM⟩ := h
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ₁).ne'
  have hc : cos θ ≠ 1 / 2 := by
    intro hc
    have := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
    linarith
  have hC : C₀ θ (θ / 2 - t₁) ≠ 0 :=
    (C₀_pos hθ₁ (by rw [abs_le]; constructor <;> linarith)).ne'
  have ht : sin t₁ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne'
  have hJ : (tan (θ / 2) - gI θ (lam3 θ t₁) t₁) * sin θ * C₀ θ (θ / 2 - t₁) +
      S₁ θ (θ / 2 - t₁) * ((cos θ + 1 / 2) * (tan (θ / 2) + gI θ (lam3 θ t₁) t₁) +
        tan (θ / 2) - sin θ) = 0 := by
    linear_combination -hM
  obtain ⟨hl, hr⟩ := armMiddle_of_junction hs hc hC hJ
  have hfI : Continuous (fI θ (lam3 θ t₁)) := by unfold fI; fun_prop
  have hgI : Continuous fun t => gI θ (lam3 θ t₁) (θ - t) := by unfold gI; fun_prop
  have hmid : Continuous fun t =>
      armMiddle θ (θ / 2 - t₁) ((tan (θ / 2) + gI θ (lam3 θ t₁) t₁) / 2) (t - θ / 2) :=
    (continuous_armMiddle _ _ _).comp (continuous_id.sub continuous_const)
  unfold threePhaseArm
  refine Continuous.if_le hfI ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le hmid hgI continuous_id continuous_const ?_
    intro t ht'
    have ht'' : t = θ - t₁ := ht'
    rw [ht'', show θ - t₁ - θ / 2 = θ / 2 - t₁ by ring, hr]
    congr 1
    ring
  · intro t ht'
    have ht'' : t = t₁ := ht'
    rw [ht'', if_pos (by linarith), fI_lam3 hs ht,
      show t₁ - θ / 2 = -(θ / 2 - t₁) by ring, hl]

/-- **The spec of obtuse type makes the arm length continuous** [paper, Lemma 13.5.2]. -/
theorem ObtuseTypeSpec.continuous_arm {θ φ ψ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < π)
    (h : ObtuseTypeSpec θ φ ψ lam) : Continuous (obtuseTypeArm θ φ ψ lam) := by
  obtain ⟨h0, h1, h2, -, -, hJ, -⟩ := h
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ₁).ne'
  have hc : cos θ ≠ 1 / 2 := by
    intro hc
    have := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
    linarith
  have hC : C₀ θ (ψ - θ / 2) ≠ 0 :=
    (C₀_pos hθ₁ (by rw [abs_le]; constructor <;> linarith)).ne'
  obtain ⟨hl, hr⟩ := armMiddle_of_junction hs hc hC hJ
  have hfI : Continuous (fI θ lam) := by unfold fI; fun_prop
  have hgI : Continuous fun t => gI θ lam (θ - t) := by unfold gI; fun_prop
  have hgII : Continuous fun t => gII θ φ lam (θ - t) :=
    (continuous_gII θ φ lam).comp (continuous_const.sub continuous_id)
  have hmid : Continuous fun t =>
      armMiddle θ (ψ - θ / 2) ((fMid θ φ lam (θ - ψ) + gII θ φ lam (θ - ψ)) / 2) (t - θ / 2) :=
    (continuous_armMiddle _ _ _).comp (continuous_id.sub continuous_const)
  unfold obtuseTypeArm
  refine Continuous.if_le hfI ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (continuous_fMid θ φ lam) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le hmid ?_ continuous_id continuous_const ?_
      · refine Continuous.if_le hgII hgI continuous_id continuous_const ?_
        intro t ht'
        have ht'' : t = θ - φ := ht'
        rw [ht'', show θ - (θ - φ) = φ by ring, gII_self]
      · intro t ht'
        have ht'' : t = ψ := ht'
        rw [ht'', if_pos (by linarith), hr]
    · intro t ht'
      have ht'' : t = θ - ψ := ht'
      rw [ht'', if_pos (by linarith), show θ - ψ - θ / 2 = -(ψ - θ / 2) by ring, hl]
  · intro t ht'
    have ht'' : t = φ := ht'
    rw [ht'', if_pos (by linarith), fMid_self]

/-- **The three-phase equations are the five-phase equations of obtuse type at `ψ = θ - φ`**
[paper, Theorem 13.6.3(d)].  If `t₁` solves `ThreePhaseSpec`, then `φ = t₁`, `ψ = θ - t₁`,
`λ = lam3 θ t₁` satisfy every condition of `ObtuseTypeSpec` except two: the strict inequality
`ψ < θ - φ` (here `ψ = θ - φ`), which is what separates the two families, and the sign condition
`τ ≤ f(θ - φ)`, which is not part of `ThreePhaseSpec`. -/
theorem ThreePhaseSpec.obtuseTypeSpec_equations {θ t₁ : ℝ} (hθ₁ : θ < π)
    (h : ThreePhaseSpec θ t₁) :
    0 < t₁ ∧ θ / 2 ≤ θ - t₁ ∧
    tan (θ / 2) ≤ obtuseTypeArm θ t₁ (θ - t₁) (lam3 θ t₁) t₁ ∧
    (fMid θ t₁ (lam3 θ t₁) (θ - (θ - t₁)) - gII θ t₁ (lam3 θ t₁) (θ - (θ - t₁))) * sin θ *
        C₀ θ (θ - t₁ - θ / 2) +
      S₁ θ (θ - t₁ - θ / 2) *
        ((cos θ + 1 / 2) *
          (fMid θ t₁ (lam3 θ t₁) (θ - (θ - t₁)) + gII θ t₁ (lam3 θ t₁) (θ - (θ - t₁))) +
          tan (θ / 2) - sin θ) = 0 ∧
    innerCorner θ (obtuseTypeArm θ t₁ (θ - t₁) (lam3 θ t₁)) t₁ =
      tailB θ (obtuseTypeArm θ t₁ (θ - t₁) (lam3 θ t₁)) (θ - (θ - t₁)) := by
  obtain ⟨h0, h1, hM⟩ := h
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ₁).ne'
  have ht : sin t₁ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne'
  have harm : obtuseTypeArm θ t₁ (θ - t₁) (lam3 θ t₁) t₁ = tan (θ / 2) := by
    rw [obtuseTypeArm_eq_threePhaseArm hs ht, threePhaseArm_self hs ht]
  have e1 : θ - (θ - t₁) = t₁ := by ring
  have e2 : θ - t₁ - θ / 2 = θ / 2 - t₁ := by ring
  refine ⟨h0, by linarith, harm.ge, ?_, ?_⟩
  · rw [e1, e2, fMid_self, gII_self, fI_lam3 hs ht]
    linear_combination -hM
  · rw [e1]
    exact (tailB_eq_innerCorner hs harm).symm

/-! ## 5. Relation with `Challenge.lean`

For `ψ < θ / 2` (Gerver type) nothing is new: the spec, the arm length and the sofa of this file
are those of `Challenge.lean`.  In particular, at `θ = π / 2` the equations of the obtuse family
of Gerver type are the equations of the acute family, whose solution is given by Gerver's
constants (`BridgeObtuse.lean`).
-/

theorem ObtuseFivePhaseSpec.of_fivePhaseSpec {θ φ ψ lam : ℝ} (h : FivePhaseSpec θ φ ψ lam) :
    ObtuseFivePhaseSpec θ φ ψ lam := Or.inl h

/-- For `ψ < θ / 2` the spec of this file is `FivePhaseSpec`. -/
theorem obtuseFivePhaseSpec_iff_of_lt {θ φ ψ lam : ℝ} (h : ψ < θ / 2) :
    ObtuseFivePhaseSpec θ φ ψ lam ↔ FivePhaseSpec θ φ ψ lam :=
  ⟨fun h' => h'.resolve_right fun h'' => absurd h (not_lt.mpr h''.2.1), Or.inl⟩

/-- For `θ / 2 ≤ ψ` the spec of this file is `ObtuseTypeSpec`. -/
theorem obtuseFivePhaseSpec_iff_of_le {θ φ ψ lam : ℝ} (h : θ / 2 ≤ ψ) :
    ObtuseFivePhaseSpec θ φ ψ lam ↔ ObtuseTypeSpec θ φ ψ lam :=
  ⟨fun h' => h'.resolve_left fun h'' => absurd h (not_le.mpr h''.2.2.1), Or.inr⟩

theorem obtuseFivePhaseArm_of_lt {θ φ ψ lam : ℝ} (h : ψ < θ / 2) :
    obtuseFivePhaseArm θ φ ψ lam = fivePhaseArm θ φ ψ lam := by
  funext t
  rw [obtuseFivePhaseArm, if_pos h]

theorem obtuseFivePhaseArm_of_le {θ φ ψ lam : ℝ} (h : θ / 2 ≤ ψ) :
    obtuseFivePhaseArm θ φ ψ lam = obtuseTypeArm θ φ ψ lam := by
  funext t
  rw [obtuseFivePhaseArm, if_neg (not_lt.mpr h)]

/-- For `ψ < θ / 2` the five-phase sofa of this file is the five-phase sofa of
`Challenge.lean`. -/
theorem obtuseFivePhaseSofa_of_lt {θ φ ψ lam : ℝ} (h : ψ < θ / 2) :
    obtuseFivePhaseSofa θ φ ψ lam = fivePhaseSofa θ φ ψ lam := by
  rw [obtuseFivePhaseSofa, fivePhaseSofa, obtuseFivePhaseArm_of_lt h]

/-- The five-phase sofa of obtuse type with `ψ = θ - φ` is the three-phase sofa. -/
theorem obtuseFivePhaseSofa_eq_threePhaseSofa {θ t₁ : ℝ} (hs : sin θ ≠ 0) (ht : sin t₁ ≠ 0)
    (h : t₁ ≤ θ / 2) :
    obtuseFivePhaseSofa θ t₁ (θ - t₁) (lam3 θ t₁) = threePhaseSofa θ t₁ := by
  rw [obtuseFivePhaseSofa, threePhaseSofa, obtuseFivePhaseArm_of_le (by linarith)]
  congr 1
  funext t
  exact obtuseTypeArm_eq_threePhaseArm hs ht t

end AngledSofa
