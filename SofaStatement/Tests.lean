import SofaStatement.Challenge

/-!
# Tests of the definitions in `Challenge.lean`

Each section pins down one convention.

1. **The hallway in coordinates**: membership, the directions of the two arms, the two corners.
2. **Rotations**: `o.rotation α` is the counterclockwise rotation by `α`.
3. **Moving sofas**: the corner rhombus (the unit square when `θ = π / 2`) is a moving sofa of
   area `1 / sin θ`, so `1 ≤ sofaConstant θ`; a unit needle on the inner wall of the first arm
   reaches the second arm by turning *clockwise* by `θ` about the inner corner.
4. **Sofas cut out by a moving hallway are moving sofas** as soon as they are connected: the
   conventions of `sofaOfRotateTranslatePath` and of `IsMovingSofa` fit together.
5. **Arm lengths**: `linODE` solves its differential equation, and `fI`, `gI`, `fMid`, `fIV`
   satisfy the equations of [paper, (10.1) and Definition 10.2.1]; `fMid` is the closed form printed in
   [paper, Proposition 10.2.2]; the one-phase arm length is the case `φ = 0`.
6. **Corners and the path**: where the hallway at time `t` puts its outer corner, its inner
   corner and the tail point; the sofa in the language of the paper (`mem_sofaOfArm_iff`).
7. **`A₁`, `φ*`, `G`.**
-/

noncomputable section

namespace AngledSofa

open Topology MeasureTheory Real
open scoped unitInterval ENNReal

/-! ## 1. The hallway in coordinates -/

theorem mem_firstArm {θ : ℝ} {p : ℝ²} :
    p ∈ firstArm θ ↔ p 0 * sin θ + p 1 * cos θ ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  constructor
  · rintro ⟨x, y, h, rfl⟩
    simpa using h
  · intro h
    exact ⟨p 0, p 1, h, by ext i; fin_cases i <;> rfl⟩

theorem mem_secondArm {θ : ℝ} {p : ℝ²} :
    p ∈ secondArm θ ↔
      0 ≤ p 0 * sin θ + p 1 * cos θ ∧ p 0 * sin θ + p 1 * cos θ ≤ 1 ∧ p 1 ≤ 1 := by
  constructor
  · rintro ⟨x, y, h, rfl⟩
    simpa using h
  · intro h
    exact ⟨p 0, p 1, h, by ext i; fin_cases i <;> rfl⟩

/-- The hallway is the region inside the two outer walls `x sin θ + y cos θ = 1` and `y = 1`,
minus the open wedge `{y < 0, x sin θ + y cos θ < 0}` behind the two inner walls
[paper, Section 2.4]. -/
theorem mem_hallway {θ : ℝ} {p : ℝ²} :
    p ∈ hallway θ ↔ p 0 * sin θ + p 1 * cos θ ≤ 1 ∧ p 1 ≤ 1 ∧
      (0 ≤ p 1 ∨ 0 ≤ p 0 * sin θ + p 1 * cos θ) := by
  rw [hallway, Set.mem_union, mem_firstArm, mem_secondArm]
  tauto

theorem mk_mem_firstArm {θ x y : ℝ} :
    !₂[x, y] ∈ firstArm θ ↔ x * sin θ + y * cos θ ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 := by
  rw [mem_firstArm]; simp

theorem mk_mem_secondArm {θ x y : ℝ} :
    !₂[x, y] ∈ secondArm θ ↔
      0 ≤ x * sin θ + y * cos θ ∧ x * sin θ + y * cos θ ≤ 1 ∧ y ≤ 1 := by
  rw [mem_secondArm]; simp

theorem mk_mem_hallway {θ a b : ℝ} :
    !₂[a, b] ∈ hallway θ ↔ a * sin θ + b * cos θ ≤ 1 ∧ b ≤ 1 ∧
      (0 ≤ b ∨ 0 ≤ a * sin θ + b * cos θ) := by
  rw [mem_hallway]; simp

/-- Points of the open wedge behind the inner corner are not in the hallway. -/
theorem notMem_hallway_of_wedge {θ : ℝ} {p : ℝ²} (h₁ : p 1 < 0)
    (h₂ : p 0 * sin θ + p 1 * cos θ < 0) : p ∉ hallway θ := by
  rw [mem_hallway]
  rintro ⟨-, -, h | h⟩ <;> linarith

/-- **The first arm runs to the left**: it contains `(-r, y)` for all `r ≥ 0`, `0 ≤ y ≤ 1`. -/
theorem left_mem_firstArm {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ π) {r y : ℝ} (hr : 0 ≤ r)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) : !₂[-r, y] ∈ firstArm θ := by
  rw [mk_mem_firstArm]
  have hs := sin_nonneg_of_nonneg_of_le_pi h₀ h₁
  have hc := cos_le_one θ
  refine ⟨?_, hy₀, hy₁⟩
  nlinarith [mul_nonneg hr hs, mul_le_mul_of_nonneg_left hc hy₀]

/-- **The second arm runs in the direction `(cos θ, -sin θ)`**, so the direction of travel turns
by `θ`: the arm contains `w (sin θ, cos θ) + r (cos θ, -sin θ)` for all `r ≥ 0`, `0 ≤ w ≤ 1`.
Here `(sin θ, cos θ)` is the unit normal of its walls, so its width is `1`. -/
theorem ray_mem_secondArm {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ π) {r w : ℝ} (hr : 0 ≤ r)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    !₂[w * sin θ + r * cos θ, w * cos θ - r * sin θ] ∈ secondArm θ := by
  rw [mk_mem_secondArm]
  have hs := sin_nonneg_of_nonneg_of_le_pi h₀ h₁
  have hc := cos_le_one θ
  have e : (w * sin θ + r * cos θ) * sin θ + (w * cos θ - r * sin θ) * cos θ = w := by
    linear_combination w * sin_sq_add_cos_sq θ
  rw [e]
  refine ⟨hw₀, hw₁, ?_⟩
  nlinarith [mul_nonneg hr hs, mul_le_mul_of_nonneg_left hc hw₀]

theorem sin_eq_half (θ : ℝ) : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
  have := sin_two_mul (θ / 2)
  rwa [show 2 * (θ / 2) = θ by ring] at this

theorem cos_eq_half (θ : ℝ) : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
  have := cos_two_mul_eq_one_sub (θ / 2)
  rwa [show 2 * (θ / 2) = θ by ring] at this

/-- `τ = tan (θ / 2) = (1 - cos θ) / sin θ` [paper, Section 1.8]. -/
theorem tan_half_eq {θ : ℝ} (hθ : sin θ ≠ 0) : tan (θ / 2) = (1 - cos θ) / sin θ := by
  have hs : sin (θ / 2) ≠ 0 := by
    intro h; apply hθ; rw [sin_eq_half, h]; ring
  have hc : cos (θ / 2) ≠ 0 := by
    intro h; apply hθ; rw [sin_eq_half, h]; ring
  rw [tan_eq_sin_div_cos, sin_eq_half θ, cos_eq_half θ]
  field_simp
  ring

/-- The point `(tan (θ / 2), 1)` lies on the outer wall `x sin θ + y cos θ = 1`. -/
theorem tan_half_mul_sin_add_cos {θ : ℝ} (hθ : sin θ ≠ 0) :
    tan (θ / 2) * sin θ + 1 * cos θ = 1 := by
  rw [tan_half_eq hθ]
  field_simp
  ring

/-- **The outer corner of the hallway is `(tan (θ / 2), 1)`**: it lies in both arms (and on both
outer walls, by `tan_half_mul_sin_add_cos`). -/
theorem outer_corner_mem {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) :
    !₂[tan (θ / 2), 1] ∈ firstArm θ ∩ secondArm θ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h₀ h₁).ne'
  rw [Set.mem_inter_iff, mk_mem_firstArm, mk_mem_secondArm, tan_half_mul_sin_add_cos hs]
  norm_num

theorem isClosed_firstArm (θ : ℝ) : IsClosed (firstArm θ) := by
  have : firstArm θ =
      {p : ℝ² | p 0 * sin θ + p 1 * cos θ ≤ 1} ∩ {p | 0 ≤ p 1} ∩ {p | p 1 ≤ 1} := by
    ext p; simp [mem_firstArm, and_assoc]
  rw [this]
  refine ((isClosed_le ?_ continuous_const).inter (isClosed_le continuous_const ?_)).inter
    (isClosed_le ?_ continuous_const)
  all_goals fun_prop

theorem isClosed_secondArm (θ : ℝ) : IsClosed (secondArm θ) := by
  have : secondArm θ =
      {p : ℝ² | 0 ≤ p 0 * sin θ + p 1 * cos θ} ∩ {p | p 0 * sin θ + p 1 * cos θ ≤ 1} ∩
        {p | p 1 ≤ 1} := by
    ext p; simp [mem_secondArm, and_assoc]
  rw [this]
  refine ((isClosed_le continuous_const ?_).inter (isClosed_le ?_ continuous_const)).inter
    (isClosed_le ?_ continuous_const)
  all_goals fun_prop

theorem isClosed_hallway (θ : ℝ) : IsClosed (hallway θ) :=
  (isClosed_firstArm θ).union (isClosed_secondArm θ)

theorem convex_firstArm (θ : ℝ) : Convex ℝ (firstArm θ) := by
  intro p hp q hq a b ha hb hab
  rw [mem_firstArm] at hp hq ⊢
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨h4, h5, h6⟩ := hq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h4 hb]
  · nlinarith [mul_nonneg ha h2, mul_nonneg hb h5]
  · nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left h6 hb]

theorem convex_secondArm (θ : ℝ) : Convex ℝ (secondArm θ) := by
  intro p hp q hq a b ha hb hab
  rw [mem_secondArm] at hp hq ⊢
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨h4, h5, h6⟩ := hq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg ha h1, mul_nonneg hb h4]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h5 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left h6 hb]

/-! ## 2. Rotations and rigid motions -/

open EuclideanGeometry in
theorem areaForm_apply (u v : ℝ²) : o.areaForm u v = u 0 * v 1 - u 1 * v 0 := by
  rw [Orientation.areaForm_to_volumeForm,
    o.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl, Module.Basis.det_apply]
  simp [Matrix.det_fin_two, Module.Basis.toMatrix]
  ring

open EuclideanGeometry in
theorem rightAngleRotation_apply (u : ℝ²) : o.rightAngleRotation u = !₂[-u 1, u 0] := by
  refine ext_inner_right ℝ fun v => ?_
  rw [Orientation.inner_rightAngleRotation_left, areaForm_apply]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring

open EuclideanGeometry in
/-- **`o.rotation α` is the counterclockwise rotation by `α`**:
`(x, y) ↦ (x cos α - y sin α, x sin α + y cos α)`. -/
theorem rotation_apply_coord (α : Real.Angle) (x y : ℝ) :
    o.rotation α !₂[x, y] = !₂[x * α.cos - y * α.sin, x * α.sin + y * α.cos] := by
  rw [Orientation.rotation_apply, rightAngleRotation_apply]
  ext i
  fin_cases i <;> simp <;> ring

open EuclideanGeometry in
/-- `rotateTranslate α p` sends $q$ to $R_\alpha(q + p)$: the translation is applied first.
(As in formal-conjectures.) -/
theorem rotateTranslate_apply (α : Real.Angle) (p q : ℝ²) :
    rotateTranslate α p q = o.rotation α (q + p) := rfl

open EuclideanGeometry in
theorem rotateTranslate_symm_apply (α : Real.Angle) (p q : ℝ²) :
    (rotateTranslate α p).symm q = o.rotation (-α) q - p := by
  rw [AffineIsometryEquiv.symm_apply_eq, rotateTranslate_apply]
  simp

theorem rotateTranslate_zero_zero : rotateTranslate 0 0 = .refl ℝ ℝ² := by
  ext q : 1
  simp [rotateTranslate_apply]

theorem mem_image_iff (e : E(2)) (S : Set ℝ²) (x : ℝ²) : x ∈ e '' S ↔ e.symm x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨e.symm x, h, by simp⟩

/-- A family of isometries of the plane is continuous for the topology of `E(2)` as soon as it
is continuous pointwise. -/
theorem continuous_E2 {X : Type*} [TopologicalSpace X] {m : X → E(2)}
    (h : ∀ x, Continuous fun t => m t x) : Continuous m := by
  refine continuous_induced_rng.mpr ?_
  rw [← (ContinuousAffineMap.decompLinearIsometryEquiv ℝ ℝ ℝ² ℝ²).toHomeomorph.comp_continuous_iff]
  refine Continuous.prodMk (h 0) (continuous_clm_apply.mpr fun x => ?_)
  have hpt : ∀ t, ((m t).toAffineIsometry.toContinuousAffineMap).contLinear x = m t x - m t 0 :=
    fun t => by
      simpa using ((m t).toAffineIsometry.toContinuousAffineMap).contLinear_map_vsub x 0
  show Continuous fun t => ((m t).toAffineIsometry.toContinuousAffineMap).contLinear x
  simp only [hpt]
  exact (h x).sub (h 0)

/-! ## 3. Moving sofas -/

theorem IsMovingSofa.volume_le_sofaConstant {θ : ℝ} {s : Set ℝ²} {m : I → E(2)}
    (h : IsMovingSofa θ s m) : volume s ≤ sofaConstant θ :=
  le_iSup₂ (α := ℝ≥0∞) s ⟨m, h⟩

/-! ### The corner rhombus

The official test of formal-conjectures is that the unit square `[0, 1]²` is a moving sofa (with
the motion that does not move).  For `θ < π / 2` the unit square is not contained in the first
arm.  Its generalization is the region where the two arms overlap, a rhombus with both heights
equal to `1` and area `1 / sin θ`; for `θ = π / 2` it is the unit square (`Bridge.lean`).
-/

/-- The **corner rhombus**: the intersection of the two arms. -/
def cornerRhombus (θ : ℝ) : Set ℝ² := firstArm θ ∩ secondArm θ

theorem zero_mem_cornerRhombus (θ : ℝ) : (0 : ℝ²) ∈ cornerRhombus θ := by
  constructor
  · rw [mem_firstArm]; simp
  · rw [mem_secondArm]; simp

/-- The corner rhombus is a moving sofa (with the motion that does not move).
This is a sanity check that the `IsMovingSofa` definition is not vacuous. -/
theorem isMovingSofa_cornerRhombus (θ : ℝ) : ∃ m, IsMovingSofa θ (cornerRhombus θ) m := by
  refine ⟨fun _ => .refl ℝ ℝ², ⟨⟨0, zero_mem_cornerRhombus θ⟩, ?_⟩, ?_, continuous_const, rfl,
    Set.inter_subset_left, fun t => ?_, ?_⟩
  · exact ((convex_firstArm θ).inter (convex_secondArm θ)).isPreconnected
  · exact (isClosed_firstArm θ).inter (isClosed_secondArm θ)
  · rw [AffineIsometryEquiv.coe_refl, Set.image_id]
    exact Set.inter_subset_left.trans Set.subset_union_left
  · rw [AffineIsometryEquiv.coe_refl, Set.image_id]
    exact Set.inter_subset_right

/-- The unit square, as in formal-conjectures. -/
def unitSquare : Set ℝ² := parallelepiped (EuclideanSpace.basisFun (Fin 2) ℝ)

theorem mem_unitSquare {p : ℝ²} : p ∈ unitSquare ↔ ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitSquare, ← OrthonormalBasis.coe_toBasis, parallelepiped_basis_eq]
  simp

/-- The shear `(x, y) ↦ ((x - y cos θ) / sin θ, y)`, which maps the unit square onto the corner
rhombus. -/
def shear (θ : ℝ) : ℝ² →ₗ[ℝ] ℝ² :=
  Matrix.toLpLin 2 2 !![1 / sin θ, -(cos θ / sin θ); 0, 1]

theorem shear_apply (θ : ℝ) (p : ℝ²) :
    shear θ p = !₂[p 0 / sin θ - cos θ / sin θ * p 1, p 1] := by
  ext i
  fin_cases i
  · simp [shear, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    ring
  · simp [shear, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

theorem det_shear (θ : ℝ) : LinearMap.det (shear θ) = 1 / sin θ := by
  rw [shear, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  simp [Matrix.det_fin_two]

theorem shear_image_unitSquare {θ : ℝ} (hθ : sin θ ≠ 0) :
    shear θ '' unitSquare = cornerRhombus θ := by
  ext p
  simp only [Set.mem_image, cornerRhombus, Set.mem_inter_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_unitSquare] at hu
    have h0 := hu 0
    have h1 := hu 1
    simp only [Set.mem_Icc] at h0 h1
    have e : (u 0 / sin θ - cos θ / sin θ * u 1) * sin θ + u 1 * cos θ = u 0 := by
      field_simp
      ring
    rw [shear_apply, mk_mem_firstArm, mk_mem_secondArm, e]
    exact ⟨⟨h0.2, h1.1, h1.2⟩, h0.1, h0.2, h1.2⟩
  · rintro ⟨h, h'⟩
    rw [mem_firstArm] at h
    rw [mem_secondArm] at h'
    refine ⟨!₂[p 0 * sin θ + p 1 * cos θ, p 1], ?_, ?_⟩
    · rw [mem_unitSquare]
      intro i
      fin_cases i
      · exact ⟨h'.1, h.1⟩
      · exact ⟨h.2.1, h.2.2⟩
    · rw [shear_apply]
      ext i
      fin_cases i
      · simp
        field_simp
        ring
      · simp

/-- **The corner rhombus has area `1 / sin θ`**: both arms have width `1`, and they cross at
the angle `θ`. -/
theorem volume_cornerRhombus {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) :
    volume (cornerRhombus θ) = ENNReal.ofReal (1 / sin θ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h₀ h₁
  rw [← shear_image_unitSquare hs.ne', Measure.addHaar_image_linearMap, det_shear, unitSquare,
    OrthonormalBasis.volume_parallelepiped, mul_one, abs_of_pos (by positivity)]

/-- The sofa constant is at least `1 / sin θ`, as witnessed by the corner rhombus. -/
theorem one_div_sin_le_sofaConstant {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) :
    ENNReal.ofReal (1 / sin θ) ≤ sofaConstant θ := by
  rw [← volume_cornerRhombus h₀ h₁]
  obtain ⟨m, hm⟩ := isMovingSofa_cornerRhombus θ
  exact hm.volume_le_sofaConstant

/-- The sofa constant is at least 1 (as in formal-conjectures). -/
theorem one_le_sofaConstant {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) : 1 ≤ sofaConstant θ := by
  refine le_trans ?_ (one_div_sin_le_sofaConstant h₀ h₁)
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (sin_pos_of_pos_of_lt_pi h₀ h₁)]
  linarith [sin_le_one θ]

/-! ### A needle turns clockwise by `θ`

This test fixes the sense of the turn.  The unit segment from `(-1, 0)` to the inner corner
`(0, 0)` lies on the inner wall of the first arm.  Rotating it **clockwise** by `θ` about the
inner corner keeps it in the hallway and brings it onto the inner wall of the second arm.
(Rotating it counterclockwise would push it into the wedge behind the inner corner.)
-/

/-- The unit segment from `(-1, 0)` to `(0, 0)`. -/
def needle : Set ℝ² := {!₂[-r, 0] | (r) (_ : 0 ≤ r ∧ r ≤ 1)}

theorem needle_eq_image : needle = (fun r : ℝ => (!₂[-r, 0] : ℝ²)) '' Set.Icc 0 1 := by
  ext p
  simp [needle, Set.mem_Icc]

theorem continuous_needle_param : Continuous fun r : ℝ => (!₂[-r, 0] : ℝ²) := by
  fun_prop

open EuclideanGeometry in
theorem isMovingSofa_needle {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ π) :
    IsMovingSofa θ needle fun t => (o.rotation ↑(-(t * θ) : ℝ)).toAffineIsometryEquiv := by
  have key : ∀ (t : I) (r : ℝ),
      (o.rotation ↑(-(t * θ) : ℝ)).toAffineIsometryEquiv !₂[-r, 0] =
        !₂[-(r * cos (t * θ)), r * sin (t * θ)] := by
    intro t r
    rw [LinearIsometryEquiv.coe_toAffineIsometryEquiv, rotation_apply_coord]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [needle_eq_image]
    exact (isConnected_Icc zero_le_one).image _ continuous_needle_param.continuousOn
  · rw [needle_eq_image]
    exact (isCompact_Icc.image continuous_needle_param).isClosed
  · refine continuous_E2 fun x => ?_
    simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv, Orientation.rotation_apply,
      Real.Angle.cos_coe, Real.Angle.sin_coe]
    fun_prop
  · ext x : 1
    simp
  · rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    rw [mk_mem_firstArm]
    have := sin_nonneg_of_nonneg_of_le_pi h₀ h₁
    refine ⟨?_, le_rfl, zero_le_one⟩
    nlinarith [mul_nonneg hr0 this]
  · rintro t _ ⟨_, ⟨r, ⟨hr0, hr1⟩, rfl⟩, rfl⟩
    rw [key]
    refine Or.inl (mk_mem_firstArm.mpr ?_)
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have h1 : 0 ≤ sin (θ - t * θ) :=
      sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    have h2 : 0 ≤ sin (t * θ) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have h3 : sin (t * θ) ≤ 1 := sin_le_one _
    rw [sin_sub] at h1
    refine ⟨?_, by positivity, by nlinarith⟩
    nlinarith [mul_nonneg hr0 h1]
  · rintro _ ⟨_, ⟨r, ⟨hr0, hr1⟩, rfl⟩, rfl⟩
    rw [key, mk_mem_secondArm]
    simp only [Set.Icc.coe_one, one_mul]
    have hs := sin_nonneg_of_nonneg_of_le_pi h₀ h₁
    have hs1 := sin_le_one θ
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ## 4. Sofas cut out by a moving hallway are moving sofas -/

theorem isClosed_sofaOfRotateTranslatePath (θ : ℝ) (p : ℝ → ℝ²) :
    IsClosed (sofaOfRotateTranslatePath θ p) := by
  have himg : ∀ (e : E(2)) {s : Set ℝ²}, IsClosed s → IsClosed (e '' s) := fun e s hs =>
    e.toHomeomorph.isClosed_image.mpr hs
  refine ((himg _ (isClosed_firstArm θ)).inter (himg _ (isClosed_secondArm θ))).inter ?_
  exact isClosed_biInter fun α _ => himg _ (isClosed_hallway θ)

theorem sofaOfRotateTranslatePath_subset_firstArm {θ : ℝ} {p : ℝ → ℝ²} (hp : p 0 = 0) :
    sofaOfRotateTranslatePath θ p ⊆ firstArm θ := by
  intro x hx
  have := hx.1.1
  rwa [hp, rotateTranslate_zero_zero, AffineIsometryEquiv.coe_refl, Set.image_id] at this

/-- **The sofa cut out by a continuous rotation path that starts at `0` is a moving sofa as soon
as it is connected.**  The motion is the inverse of the motion of the hallway: at time
`t ∈ [0, 1]` the sofa is moved by the inverse of `rotateTranslate (t θ) (p (t θ))`, a clockwise
rotation by `t θ` followed by a translation.  So `IsMovingSofa` and `sofaOfRotateTranslatePath`
use the same conventions. -/
theorem isMovingSofa_sofaOfRotateTranslatePath {θ : ℝ} (hθ : 0 ≤ θ) {p : ℝ → ℝ²}
    (hp : ContinuousOn p (Set.Icc 0 θ)) (hp₀ : p 0 = 0)
    (hconn : IsConnected (sofaOfRotateTranslatePath θ p)) :
    IsMovingSofa θ (sofaOfRotateTranslatePath θ p)
      fun t => (rotateTranslate ↑(t * θ : ℝ) (p (t * θ))).symm := by
  have hmem : ∀ t : I, (t : ℝ) * θ ∈ Set.Icc 0 θ := fun t =>
    ⟨mul_nonneg t.2.1 hθ, mul_le_of_le_one_left hθ t.2.2⟩
  refine ⟨hconn, isClosed_sofaOfRotateTranslatePath θ p, ?_, ?_,
    sofaOfRotateTranslatePath_subset_firstArm hp₀, ?_, ?_⟩
  · refine continuous_E2 fun x => ?_
    simp only [rotateTranslate_symm_apply, ← Real.Angle.coe_neg, Orientation.rotation_apply,
      Real.Angle.cos_coe, Real.Angle.sin_coe]
    refine Continuous.sub (by fun_prop) ?_
    exact hp.comp_continuous (by fun_prop) hmem
  · simp only [Set.Icc.coe_zero, zero_mul, Real.Angle.coe_zero, hp₀, rotateTranslate_zero_zero]
    rfl
  · rintro t _ ⟨x, hx, rfl⟩
    have h := Set.mem_iInter₂.mp hx.2 (t * θ) (hmem t)
    obtain ⟨y, hy, rfl⟩ := h
    simpa using hy
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hx.1.2
    simpa using hy

/-! ## 5. Arm lengths -/

theorem linODE_self (k : ℝ) (r : ℝ → ℝ) (t₀ a : ℝ) : linODE k r t₀ a t₀ = a := by
  simp [linODE]

/-- **`linODE k r t₀ a` solves `f' = k f + r`** (and `f t₀ = a` by `linODE_self`). -/
theorem hasDerivAt_linODE (k : ℝ) {r : ℝ → ℝ} (hr : Continuous r) (t₀ a t : ℝ) :
    HasDerivAt (linODE k r t₀ a) (k * linODE k r t₀ a t + r t) t := by
  have key : ∀ t, linODE k r t₀ a t =
      exp (k * t) * (exp (-(k * t₀)) * a + ∫ x in t₀..t, exp (-(k * x)) * r x) := by
    intro t
    rw [linODE, mul_add, ← mul_assoc, ← exp_add, ← intervalIntegral.integral_const_mul]
    congr 1
    · ring_nf
    · refine intervalIntegral.integral_congr fun x _ => ?_
      rw [← mul_assoc, ← exp_add]
      ring_nf
  have hcont : Continuous fun x => exp (-(k * x)) * r x := by fun_prop
  have h1 : HasDerivAt (fun t => exp (k * t)) (exp (k * t) * k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).exp
  have h2 : HasDerivAt (fun t => exp (-(k * t₀)) * a + ∫ x in t₀..t, exp (-(k * x)) * r x)
      (exp (-(k * t)) * r t) t :=
    ((hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt).const_add (exp (-(k * t₀)) * a)
  have h3 : HasDerivAt
      (fun t => exp (k * t) * (exp (-(k * t₀)) * a + ∫ x in t₀..t, exp (-(k * x)) * r x))
      (k * linODE k r t₀ a t + r t) t := by
    refine (h1.mul h2).congr_deriv ?_
    have : exp (k * t) * (exp (-(k * t)) * r t) = r t := by
      rw [← mul_assoc, ← exp_add]; simp
    rw [this, key t]
    ring
  have hfun : linODE k r t₀ a = fun t =>
      exp (k * t) * (exp (-(k * t₀)) * a + ∫ x in t₀..t, exp (-(k * x)) * r x) := funext key
  rw [hfun]
  exact h3.congr_deriv (by rw [key t])

/-! ### Phase I -/

/-- `f(0) = 1 / sin θ` [paper, Definition 10.2.1]: the end edges have length zero. -/
theorem fI_zero (θ lam : ℝ) : fI θ lam 0 = 1 / sin θ := by
  simp [fI]
  ring

theorem gI_zero (θ lam : ℝ) : gI θ lam 0 = lam * sin θ - cos θ / sin θ := by
  simp [gI]
  ring

theorem hasDerivAt_fI (θ lam t : ℝ) :
    HasDerivAt (fI θ lam) (-sin t / (2 * sin θ) + lam * cos t) t :=
  (((hasDerivAt_cos t).const_add 1).div_const (2 * sin θ)).add
    ((hasDerivAt_sin t).const_mul lam)

theorem hasDerivAt_gI (θ lam t : ℝ) :
    HasDerivAt (gI θ lam)
      (-cos t / 2 + cos θ * sin t / (2 * sin θ) - lam * cos (θ - t)) t := by
  have h1 : HasDerivAt (fun t => sin (θ - t)) (cos (θ - t) * -1) t :=
    ((hasDerivAt_id' t).const_sub θ).sin
  have h := ((((hasDerivAt_sin t).neg.div_const 2).sub
    ((((hasDerivAt_cos t).const_add 1).const_mul (cos θ)).div_const (2 * sin θ))).add
    (h1.const_mul lam))
  exact h.congr_deriv (by ring)

/-- **Phase I, first equation of [paper, (10.1)]** with `ρ_α = 0`: `f' = (g + c f) / s - 0`. -/
theorem hasDerivAt_fI_ode {θ : ℝ} (hθ : sin θ ≠ 0) (lam t : ℝ) :
    HasDerivAt (fI θ lam) ((gI θ lam t + cos θ * fI θ lam t) / sin θ - 0) t := by
  refine (hasDerivAt_fI θ lam t).congr_deriv ?_
  rw [fI, gI, sin_sub]
  field_simp
  ring

/-- **Phase I, second equation of [paper, (10.1)]** with `ρ_β = 1 / 2`:
`g' = 1 / 2 - (f + c g) / s`. -/
theorem hasDerivAt_gI_ode {θ : ℝ} (hθ : sin θ ≠ 0) (lam t : ℝ) :
    HasDerivAt (gI θ lam) (1 / 2 - (fI θ lam t + cos θ * gI θ lam t) / sin θ) t := by
  refine (hasDerivAt_gI θ lam t).congr_deriv ?_
  rw [fI, gI, sin_sub, cos_sub]
  field_simp
  linear_combination (-(2 * lam * sin θ * sin t) - 1 - cos t) * sin_sq_add_cos_sq θ

/-! ### Phases II to IV -/

theorem fMid_self (θ φ lam : ℝ) : fMid θ φ lam φ = fI θ lam φ :=
  linODE_self _ _ _ _

/-- **Phases II and III**: `f' = k f + τ / s`. -/
theorem hasDerivAt_fMid (θ φ lam t : ℝ) :
    HasDerivAt (fMid θ φ lam) (cos θ / sin θ * fMid θ φ lam t + tan (θ / 2) / sin θ) t :=
  hasDerivAt_linODE _ continuous_const _ _ _

theorem continuous_fMid (θ φ lam : ℝ) : Continuous (fMid θ φ lam) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fMid θ φ lam t).continuousAt

theorem fIV_self (θ φ ψ lam : ℝ) : fIV θ φ ψ lam (θ - ψ) = fMid θ φ lam (θ - ψ) :=
  linODE_self _ _ _ _

/-- **Phase IV**: `f' = k f + (g + τ) / (2 s) - 1 / 2` with `g t = fMid (θ - t)`. -/
theorem hasDerivAt_fIV (θ φ ψ lam t : ℝ) :
    HasDerivAt (fIV θ φ ψ lam)
      (cos θ / sin θ * fIV θ φ ψ lam t +
        ((fMid θ φ lam (θ - t) + tan (θ / 2)) / (2 * sin θ) - 1 / 2)) t :=
  hasDerivAt_linODE _ (by have := continuous_fMid θ φ lam; fun_prop) _ _ _

/-- The right-hand side in phases II and III is the first equation of [paper, (10.1)],
`f' = (g + c f) / s - ρ_α`, with `ρ_α = G = (g - τ) / s` [paper, Definition 10.2.1], whatever
`g` is. -/
theorem arm_ode_mid (θ f g : ℝ) :
    (g + cos θ * f) / sin θ - (g - tan (θ / 2)) / sin θ =
      cos θ / sin θ * f + tan (θ / 2) / sin θ := by
  ring

/-- The right-hand side in phase IV is the first equation of [paper, (10.1)] with
`ρ_α = (1 + G) / 2`, `G = (g - τ) / s` [paper, Definition 10.2.1]. -/
theorem arm_ode_IV (θ f g : ℝ) :
    (g + cos θ * f) / sin θ - (1 + (g - tan (θ / 2)) / sin θ) / 2 =
      cos θ / sin θ * f + ((g + tan (θ / 2)) / (2 * sin θ) - 1 / 2) := by
  ring

/-- **[paper, Proposition 10.2.2, II–III], the printed closed form**: `f = a₀ + C e^{k t}` with
`a₀ = -τ / c` and `C = (f(φ) - a₀) e^{-k φ}`, valid when `cos θ ≠ 0`. -/
theorem fMid_eq_closedForm {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (φ lam t : ℝ) :
    fMid θ φ lam t =
      -(tan (θ / 2) / cos θ) +
        (fI θ lam φ + tan (θ / 2) / cos θ) * exp (-(cos θ / sin θ * φ)) *
          exp (cos θ / sin θ * t) := by
  have hint : ∫ x in φ..t, exp (cos θ / sin θ * (t - x)) * (tan (θ / 2) / sin θ) =
      (-(exp (cos θ / sin θ * (t - t)) / (cos θ / sin θ)) * (tan (θ / 2) / sin θ)) -
      (-(exp (cos θ / sin θ * (t - φ)) / (cos θ / sin θ)) * (tan (θ / 2) / sin θ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -(exp (cos θ / sin θ * (t - x)) / (cos θ / sin θ)) * (tan (θ / 2) / sin θ))
      (fun x _ => ?_) ?_
    · have h := ((((hasDerivAt_id' x).const_sub t).const_mul (cos θ / sin θ)).exp.div_const
        (cos θ / sin θ)).neg.mul_const (tan (θ / 2) / sin θ)
      refine h.congr_deriv ?_
      field_simp
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [fMid, linODE, hint]
  have e : exp (cos θ / sin θ * (t - φ)) =
      exp (-(cos θ / sin θ * φ)) * exp (cos θ / sin θ * t) := by
    rw [← exp_add]; ring_nf
  rw [e]
  simp only [sub_self, mul_zero, exp_zero]
  field_simp
  ring

/-! ### The one-phase arm length -/

/-- `f_θ(0) = 1 / sin θ`: the end edges of the one-phase cap have length zero. -/
theorem onePhaseArm_zero {θ : ℝ} (hc : cos θ ≠ 0) : onePhaseArm θ 0 = 1 / sin θ := by
  simp [onePhaseArm]
  field_simp

/-- **The one-phase arm length is the five-phase arm length of phases II and III with `φ = 0`**:
it solves `f' = k f + τ / s`, `f(0) = 1 / s` [paper, Section 8.4]. -/
theorem fMid_zero_eq_onePhaseArm {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (lam t : ℝ) :
    fMid θ 0 lam t = onePhaseArm θ t := by
  rw [fMid_eq_closedForm hs hc, fI_zero, onePhaseArm, tan_half_eq hs]
  simp only [mul_zero, neg_zero, exp_zero, mul_one]
  field_simp
  ring

theorem hasDerivAt_onePhaseArm {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (onePhaseArm θ) (cos θ / sin θ * onePhaseArm θ t + tan (θ / 2) / sin θ) t := by
  have h := hasDerivAt_fMid θ 0 0 t
  rw [fMid_zero_eq_onePhaseArm hs hc] at h
  rwa [show fMid θ 0 0 = onePhaseArm θ from funext (fMid_zero_eq_onePhaseArm hs hc 0)] at h

/-! ### The five-phase arm length -/

theorem fivePhaseArm_of_le {θ φ ψ lam t : ℝ} (h : t ≤ φ) :
    fivePhaseArm θ φ ψ lam t = fI θ lam t := by
  rw [fivePhaseArm, if_pos h]

theorem fivePhaseArm_of_mid {θ φ ψ lam t : ℝ} (h₁ : φ < t) (h₂ : t ≤ θ - ψ) :
    fivePhaseArm θ φ ψ lam t = fMid θ φ lam t := by
  rw [fivePhaseArm, if_neg (not_le.mpr h₁), if_pos h₂]

theorem fivePhaseArm_of_IV {θ φ ψ lam t : ℝ} (h₁ : φ < t) (h₂ : θ - ψ < t) (h₃ : t ≤ θ - φ) :
    fivePhaseArm θ φ ψ lam t = fIV θ φ ψ lam t := by
  rw [fivePhaseArm, if_neg (not_le.mpr h₁), if_neg (not_le.mpr h₂), if_pos h₃]

theorem fivePhaseArm_of_gt {θ φ ψ lam t : ℝ} (h₁ : φ < t) (h₂ : θ - ψ < t) (h₃ : θ - φ < t) :
    fivePhaseArm θ φ ψ lam t = gI θ lam (θ - t) := by
  rw [fivePhaseArm, if_neg (not_le.mpr h₁), if_neg (not_le.mpr h₂), if_neg (not_le.mpr h₃)]

/-- `f(0) = 1 / sin θ`: the end edges of the five-phase cap have length zero
[paper, Definition 10.2.1]. -/
theorem fivePhaseArm_zero {θ φ ψ lam : ℝ} (hφ : 0 ≤ φ) :
    fivePhaseArm θ φ ψ lam 0 = 1 / sin θ := by
  rw [fivePhaseArm_of_le hφ, fI_zero]

/-- In the spec, the two sign conditions are about `fI θ lam φ` and `gI θ lam φ`. -/
theorem FivePhaseSpec.arm_values {θ φ ψ lam : ℝ} (h : FivePhaseSpec θ φ ψ lam) :
    fivePhaseArm θ φ ψ lam φ = fI θ lam φ ∧ fivePhaseArm θ φ ψ lam (θ - φ) = gI θ lam φ := by
  obtain ⟨h0, h1, h2, -, -, h5, -⟩ := h
  refine ⟨fivePhaseArm_of_le le_rfl, ?_⟩
  rw [fivePhaseArm_of_IV (by linarith) (by linarith) le_rfl, h5]

/-- **The spec makes the arm length continuous**: the three junctions of the five phases match
(at `φ` and `θ - ψ` by construction, at `θ - φ` by the continuity equation of the spec). -/
theorem FivePhaseSpec.continuous_arm {θ φ ψ lam : ℝ} (h : FivePhaseSpec θ φ ψ lam) :
    Continuous (fivePhaseArm θ φ ψ lam) := by
  obtain ⟨h0, h1, h2, -, -, h5, -⟩ := h
  have hfI : Continuous (fI θ lam) := by unfold fI; fun_prop
  have hgI : Continuous fun t => gI θ lam (θ - t) := by unfold gI; fun_prop
  have hfIV : Continuous (fIV θ φ ψ lam) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fIV θ φ ψ lam t).continuousAt
  unfold fivePhaseArm
  refine Continuous.if_le hfI ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (continuous_fMid θ φ lam) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le hfIV hgI continuous_id continuous_const ?_
      intro t ht
      have ht' : t = θ - φ := ht
      rw [ht', h5]
      congr 1
      ring
    · intro t ht
      have ht' : t = θ - ψ := ht
      rw [ht', if_pos (by linarith), fIV_self]
  · intro t ht
    have ht' : t = φ := ht
    rw [ht', if_pos (by linarith), fMid_self]

/-! ## 6. Corners and the path -/

theorem outerCorner_zero (θ : ℝ) (f : ℝ → ℝ) : outerCorner θ f 0 = !₂[tan (θ / 2), 1] := by
  simp [outerCorner]

theorem innerCorner_zero (θ : ℝ) (f : ℝ → ℝ) : innerCorner θ f 0 = 0 := by
  simp [innerCorner, outerCorner_zero]

/-- At time `0` the hallway is `hallway θ` itself. -/
theorem pathOfArm_zero (θ : ℝ) (f : ℝ → ℝ) : pathOfArm θ f 0 = 0 := by
  simp [pathOfArm, outerCorner_zero]

/-- **At time `t` the hallway is placed with its outer corner at `outerCorner θ f t`.** -/
theorem rotateTranslate_pathOfArm_outerCorner (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rotateTranslate ↑t (pathOfArm θ f t) !₂[tan (θ / 2), 1] = outerCorner θ f t := by
  rw [rotateTranslate_apply, pathOfArm]
  simp

/-- **At time `t` the hallway is placed with its inner corner at `innerCorner θ f t`.** -/
theorem rotateTranslate_pathOfArm_zero (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rotateTranslate ↑t (pathOfArm θ f t) 0 = innerCorner θ f t := by
  rw [rotateTranslate_apply, pathOfArm, zero_add, map_sub, rotation_apply_coord, innerCorner]
  simp
  ring

/-- The point of the hallway that the hallway at time `t` places at `x`, in coordinates. -/
theorem rotateTranslate_pathOfArm_symm_apply (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) (x : ℝ²) :
    (rotateTranslate ↑t (pathOfArm θ f t)).symm x =
      !₂[(x 0 - outerCorner θ f t 0) * cos t + (x 1 - outerCorner θ f t 1) * sin t + tan (θ / 2),
         -((x 0 - outerCorner θ f t 0) * sin t) + (x 1 - outerCorner θ f t 1) * cos t + 1] := by
  rw [rotateTranslate_symm_apply, pathOfArm, ← Real.Angle.coe_neg]
  have hx : x = !₂[x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hy : outerCorner θ f t = !₂[outerCorner θ f t 0, outerCorner θ f t 1] := by
    ext i; fin_cases i <;> rfl
  rw [hy]
  nth_rewrite 1 [hx]
  rw [rotation_apply_coord, rotation_apply_coord]
  ext i
  fin_cases i <;> simp <;> ring

/-- **The hallway at time `t` in the language of [paper, Definition 2.4.1].**  With `y(t)` the
outer corner, `u_α = (sin (θ - t), cos (θ - t))` and `u_β = (-sin t, cos t)`, a point `x` is in
the hallway at time `t` iff `(x - y) · u_α ≤ 0` and `(x - y) · u_β ≤ 0` (it is inside both outer
walls) and not both `(x - y) · u_α < -1` and `(x - y) · u_β < -1` (it is not in the wedge behind
the two inner walls, which are at distance `1` from the outer walls). -/
theorem mem_hallway_at_iff {θ : ℝ} (hθ : sin θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) (x : ℝ²) :
    x ∈ rotateTranslate ↑t (pathOfArm θ f t) '' hallway θ ↔
      (x 0 - outerCorner θ f t 0) * sin (θ - t) + (x 1 - outerCorner θ f t 1) * cos (θ - t) ≤ 0 ∧
      -((x 0 - outerCorner θ f t 0) * sin t) + (x 1 - outerCorner θ f t 1) * cos t ≤ 0 ∧
      (-1 ≤ -((x 0 - outerCorner θ f t 0) * sin t) + (x 1 - outerCorner θ f t 1) * cos t ∨
        -1 ≤ (x 0 - outerCorner θ f t 0) * sin (θ - t) +
          (x 1 - outerCorner θ f t 1) * cos (θ - t)) := by
  rw [mem_image_iff, rotateTranslate_pathOfArm_symm_apply, mk_mem_hallway]
  generalize x 0 - outerCorner θ f t 0 = d₀
  generalize x 1 - outerCorner θ f t 1 = d₁
  have e : (d₀ * cos t + d₁ * sin t + tan (θ / 2)) * sin θ +
      (-(d₀ * sin t) + d₁ * cos t + 1) * cos θ = d₀ * sin (θ - t) + d₁ * cos (θ - t) + 1 := by
    rw [sin_sub, cos_sub]
    linear_combination tan_half_mul_sin_add_cos hθ
  rw [e]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h3 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h3 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- The second arm at time `θ`, in the same language: there `u_α = (0, 1)`, so the arm is a
horizontal strip of height `1` below `y(θ)`, cut by the outer wall with normal
`u_β = (-sin θ, cos θ)`. -/
theorem mem_secondArm_at_iff {θ : ℝ} (hθ : sin θ ≠ 0) (f : ℝ → ℝ) (x : ℝ²) :
    x ∈ rotateTranslate ↑θ (pathOfArm θ f θ) '' secondArm θ ↔
      -1 ≤ x 1 - outerCorner θ f θ 1 ∧ x 1 - outerCorner θ f θ 1 ≤ 0 ∧
      -((x 0 - outerCorner θ f θ 0) * sin θ) + (x 1 - outerCorner θ f θ 1) * cos θ ≤ 0 := by
  rw [mem_image_iff, rotateTranslate_pathOfArm_symm_apply, mk_mem_secondArm]
  generalize x 0 - outerCorner θ f θ 0 = d₀
  generalize x 1 - outerCorner θ f θ 1 = d₁
  have e : (d₀ * cos θ + d₁ * sin θ + tan (θ / 2)) * sin θ +
      (-(d₀ * sin θ) + d₁ * cos θ + 1) * cos θ = d₁ + 1 := by
    linear_combination tan_half_mul_sin_add_cos hθ + d₁ * sin_sq_add_cos_sq θ
  rw [e]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **The sofa with arm length `f` in the language of [paper, Section 5]** (the cap minus its
niche, `K \ N(K)`, [paper, Theorem 5.3.6]): the points of the first arm at time `0` and of the second arm
at time `θ` that lie, for every `t ∈ [0, θ]`, inside the two outer walls through `y(t)` and
outside the wedge behind the two inner walls. -/
theorem mem_sofaOfArm_iff {θ : ℝ} (hθ : sin θ ≠ 0) (f : ℝ → ℝ) (x : ℝ²) :
    x ∈ sofaOfArm θ f ↔
      x ∈ firstArm θ ∧
      (-1 ≤ x 1 - outerCorner θ f θ 1 ∧ x 1 - outerCorner θ f θ 1 ≤ 0 ∧
        -((x 0 - outerCorner θ f θ 0) * sin θ) + (x 1 - outerCorner θ f θ 1) * cos θ ≤ 0) ∧
      ∀ t ∈ Set.Icc 0 θ,
        (x 0 - outerCorner θ f t 0) * sin (θ - t) + (x 1 - outerCorner θ f t 1) * cos (θ - t) ≤ 0 ∧
        -((x 0 - outerCorner θ f t 0) * sin t) + (x 1 - outerCorner θ f t 1) * cos t ≤ 0 ∧
        (-1 ≤ -((x 0 - outerCorner θ f t 0) * sin t) + (x 1 - outerCorner θ f t 1) * cos t ∨
          -1 ≤ (x 0 - outerCorner θ f t 0) * sin (θ - t) +
            (x 1 - outerCorner θ f t 1) * cos (θ - t)) := by
  rw [sofaOfArm, sofaOfRotateTranslatePath, Set.mem_inter_iff, Set.mem_inter_iff,
    mem_secondArm_at_iff hθ, pathOfArm_zero, rotateTranslate_zero_zero,
    AffineIsometryEquiv.coe_refl, Set.image_id, Set.mem_iInter₂, and_assoc]
  simp only [mem_hallway_at_iff hθ]

/-- At time `θ` the second arm is the strip `0 ≤ y ≤ 1` again [paper, Section 2.4]: the outer
corner returns to height `1`, because the sofa is symmetric. -/
theorem outerCorner_self_apply_one {θ : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x => f x * sin x) volume 0 θ) :
    outerCorner θ f θ 1 = 1 := by
  have h1 : IntervalIntegrable (fun x => f (θ - x) * sin (θ - x)) volume 0 θ := by
    have := (hf.comp_sub_left θ).symm
    simpa using this
  have h2 : ∫ x in (0 : ℝ)..θ, f (θ - x) * sin (θ - x) = ∫ x in (0 : ℝ)..θ, f x * sin x := by
    have := intervalIntegral.integral_comp_sub_left (fun x => f x * sin x) θ (a := 0) (b := θ)
    simpa using this
  simp [outerCorner, intervalIntegral.integral_sub h1 hf, h2]

/-- [paper, (10.1)], first coordinate: `y₁' = -(g cos (θ - t) + f cos t) / sin θ` with
`g t = f (θ - t)`. -/
theorem hasDerivAt_outerCorner_fst (θ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun t => outerCorner θ f t 0)
      (-(f (θ - t) * cos (θ - t) + f t * cos t) / sin θ) t := by
  have hc : Continuous fun x => f (θ - x) * cos (θ - x) + f x * cos x := by fun_prop
  have h := (((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).div_const (sin θ)).const_sub
    (tan (θ / 2))
  have e : (fun t => outerCorner θ f t 0) = fun t =>
      tan (θ / 2) - (∫ x in (0 : ℝ)..t, (f (θ - x) * cos (θ - x) + f x * cos x)) / sin θ := by
    funext t; simp [outerCorner]
  rw [e]
  exact h.congr_deriv (by ring)

/-- [paper, (10.1)], second coordinate: `y₂' = (g sin (θ - t) - f sin t) / sin θ`. -/
theorem hasDerivAt_outerCorner_snd (θ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun t => outerCorner θ f t 1)
      ((f (θ - t) * sin (θ - t) - f t * sin t) / sin θ) t := by
  have hc : Continuous fun x => f (θ - x) * sin (θ - x) - f x * sin x := by fun_prop
  have h := (((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).div_const (sin θ)).const_add 1
  have e : (fun t => outerCorner θ f t 1) = fun t =>
      1 + (∫ x in (0 : ℝ)..t, (f (θ - x) * sin (θ - x) - f x * sin x)) / sin θ := by
    funext t; simp [outerCorner]
  rw [e]
  exact h

/-- **The velocity `y'` of the outer corner satisfies `y' · u_α = -f`** [paper, (8.1)]: the
contact point `y - f v_α` of the outer wall with normal `u_α` moves along that wall.  This is
what makes `f` the distance from the outer corner to the contact point. -/
theorem outerCorner_velocity_dot_uα {θ : ℝ} (hθ : sin θ ≠ 0) (f g t : ℝ) :
    -(g * cos (θ - t) + f * cos t) / sin θ * sin (θ - t) +
      (g * sin (θ - t) - f * sin t) / sin θ * cos (θ - t) = -f := by
  have h : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  field_simp
  rw [h]
  ring

/-- **The velocity `y'` of the outer corner satisfies `y' · u_β = g`** [paper, (8.1)]. -/
theorem outerCorner_velocity_dot_uβ {θ : ℝ} (hθ : sin θ ≠ 0) (f g t : ℝ) :
    -(g * cos (θ - t) + f * cos t) / sin θ * (-sin t) +
      (g * sin (θ - t) - f * sin t) / sin θ * cos t = g := by
  have h : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  field_simp
  rw [h]
  ring

/-- **The tail point in the frame of the hallway.**  The hallway at time `t` places at
`tailB θ f t` its point `(τ - sin θ + f cos θ, 1 - cos θ - f sin θ)`.  This is the point
`(τ, 1) + f (cos θ, -sin θ) - (sin θ, cos θ)`: go from the outer corner `(τ, 1)` the distance
`f t` along the outer wall of the second arm, to the contact point, and then cross the arm to
its inner wall [paper, Definition 10.2.3]. -/
theorem rotateTranslate_pathOfArm_symm_tailB (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (rotateTranslate ↑t (pathOfArm θ f t)).symm (tailB θ f t) =
      !₂[tan (θ / 2) - sin θ + f t * cos θ, 1 - cos θ - f t * sin θ] := by
  rw [rotateTranslate_pathOfArm_symm_apply, tailB]
  have h1 : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  have h2 : cos θ = cos (θ - t) * cos t - sin (θ - t) * sin t := by
    rw [← cos_add]; ring_nf
  ext i
  fin_cases i
  · simp
    rw [h1, h2]
    ring
  · simp
    rw [h1, h2]
    ring

/-- That point lies on the inner wall `x sin θ + y cos θ = 0` of the second arm. -/
theorem tailB_on_inner_wall {θ : ℝ} (hθ : sin θ ≠ 0) (f : ℝ) :
    (tan (θ / 2) - sin θ + f * cos θ) * sin θ + (1 - cos θ - f * sin θ) * cos θ = 0 := by
  linear_combination tan_half_mul_sin_add_cos hθ - sin_sq_add_cos_sq θ

theorem sofaOfArm_subset_firstArm (θ : ℝ) (f : ℝ → ℝ) : sofaOfArm θ f ⊆ firstArm θ :=
  sofaOfRotateTranslatePath_subset_firstArm (pathOfArm_zero θ f)

theorem isClosed_sofaOfArm (θ : ℝ) (f : ℝ → ℝ) : IsClosed (sofaOfArm θ f) :=
  isClosed_sofaOfRotateTranslatePath θ _

/-- A sofa with arm length `f` is a moving sofa as soon as it is connected and its rotation
path is continuous. -/
theorem isMovingSofa_sofaOfArm {θ : ℝ} (hθ : 0 ≤ θ) {f : ℝ → ℝ}
    (hp : ContinuousOn (pathOfArm θ f) (Set.Icc 0 θ)) (hconn : IsConnected (sofaOfArm θ f)) :
    ∃ m, IsMovingSofa θ (sofaOfArm θ f) m :=
  ⟨_, isMovingSofa_sofaOfRotateTranslatePath hθ hp (pathOfArm_zero θ f) hconn⟩

/-! ## 7. `A₁`, `φ*` and `G` -/

/-- `A₁ θ = 1 / s + (e^{θ cot θ} - 1) / (s c²) - θ / c`, the form in which the paper computes it
([paper, Proposition 8.4.3], and [paper, Theorem 11.4.1] at `ω = θ`). -/
theorem A₁_eq {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) :
    A₁ θ = 1 / sin θ + (exp (θ * (cos θ / sin θ)) - 1) / (sin θ * cos θ ^ 2) - θ / cos θ := by
  rw [A₁]
  field_simp
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq θ

/-- The value `A₁ θ` of the Main Theorem is at least the area `1 / sin θ` of the corner rhombus
(in fact `A₁ θ ≥ 1 / sin θ + θ cos θ / sin² θ`), as it must be. -/
theorem one_div_sin_le_A₁ {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π / 2) : 1 / sin θ ≤ A₁ θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₁⟩
  have hE := add_one_le_exp (θ * (cos θ / sin θ))
  have key : 1 / sin θ + θ * cos θ / sin θ ^ 2 =
      (θ * (cos θ / sin θ) + 1 - sin θ ^ 2) / (sin θ * cos θ ^ 2) - θ / cos θ := by
    have hsq : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
    have e : θ * (cos θ / sin θ) + 1 - sin θ ^ 2 = θ * cos θ / sin θ + cos θ ^ 2 := by
      rw [hsq]; ring
    rw [e]
    have hs' := hs.ne'
    have hc' := hc.ne'
    field_simp
    linear_combination θ * sin_sq_add_cos_sq θ
  have mono : (θ * (cos θ / sin θ) + 1 - sin θ ^ 2) / (sin θ * cos θ ^ 2) ≤
      (exp (θ * (cos θ / sin θ)) - sin θ ^ 2) / (sin θ * cos θ ^ 2) := by
    gcongr
  have pos : 0 ≤ θ * cos θ / sin θ ^ 2 := by positivity
  rw [A₁]
  linarith

/-- The equation of the critical angle in the form of [paper, Main Theorem and Section 1.3.4]:
`e^{x cot x} = 1 + 2 cos x - cos² x`. -/
theorem phiStarSpec_iff_exp {x : ℝ} (h₀ : 0 < x) (h₁ : x < π / 2) :
    PhiStarSpec x ↔ exp (x * (cos x / sin x)) = 1 + 2 * cos x - cos x ^ 2 := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₁⟩
  have hc1 : cos x ≤ 1 := cos_le_one x
  have hd : 0 < 1 + 2 * cos x - cos x ^ 2 := by nlinarith
  simp only [PhiStarSpec, h₀, h₁, true_and, sub_eq_zero]
  constructor
  · intro h
    rw [h, exp_log hd]
  · intro h
    rw [← h, log_exp]

theorem G_of_le {θ : ℝ} (h : θ ≤ φStar) : G θ = onePhaseSofa θ := if_pos h

theorem G_of_lt {θ : ℝ} (h : φStar < θ) :
    G θ = fivePhaseSofa θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2 := if_neg (not_le.mpr h)

theorem isClosed_G (θ : ℝ) : IsClosed (G θ) := by
  unfold G
  split_ifs
  · exact isClosed_sofaOfArm _ _
  · exact isClosed_sofaOfArm _ _

theorem G_subset_firstArm (θ : ℝ) : G θ ⊆ firstArm θ := by
  unfold G
  split_ifs
  · exact sofaOfArm_subset_firstArm _ _
  · exact sofaOfArm_subset_firstArm _ _

end AngledSofa
