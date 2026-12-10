import SofaProof.Acute.Setup

/-!
# The hallway and its corners (Section 2.4, Lemma 4.1.1)

The hallway at time `t` with outer corner `y` is `hallAt θ t y`: the two closed outer
half-planes `p · u_α ≤ y · u_α`, `p · u_β ≤ y · u_β`, minus the open wedge behind the two
inner walls, which lie at distance one. Its two arms are `firstArmAt` (the strip normal to
`u_β`) and `secondArmAt` (the strip normal to `u_α`).

## Main definitions

* `cornerAt θ t a b`: the point `y` with `y · u_α = a`, `y · u_β = b` (Lemma 2.4.2).
* `wθ θ t = (u_α + u_β)/(1 + c)`, the offset from the inner to the outer corner (Lemma 2.4.2).
* `outerC θ S t = y_S(t)`, `innerC θ S t = q_S(t)`, `QplusSθ θ S t = Q⁺_S(t)`,
  `wedgeS θ S t = W_S(t)`, `suppHall θ S t = L_S(t)` (Definition 2.4.1).
* `hallAt θ t y`, `firstArmAt θ t y`, `secondArmAt θ t y`: the hallway turned by `t` with
  outer corner `y`, and its two arms (Section 2.4).
* `y0 θ = (tan (θ/2), 1)`, the outer corner of the specification's `hallway θ`.

## Main statements

* Lemma 2.4.2: `inner_outerC_u_al`, `inner_outerC_u_be`, `inner_outerC_v_al`,
  `inner_outerC_v_be`, `wθ_eq_u_al_add`, `wθ_eq_u_be_sub`, `inner_innerC_u_al`,
  `inner_innerC_u_be`.
* `suppHall_eq_hallAt`: `L_S(t)` is the hallway with outer corner `y_S(t)`.
* Lemma 2.4.3: `subset_suppHall`. Lemma 4.1.1: `exists_subset_hallAt_iff`.
* Lemma 2.4.4: `mem_QplusSθ_iff_cone`, `mem_wedgeS_iff_cone`, `neg_e1_eq`.
  Corollary 2.4.5 (the part used later): `add_smul_mem_QplusSθ`, `add_smul_mem_wedgeS`,
  `Setup.inner_down_u_al_nonpos`, `Setup.inner_down_u_be_nonpos`.
* The link with the specification (`SofaStatement/Challenge.lean`): `firstArm_eq`,
  `secondArm_eq`, `hallway_eq_hallAt`, `hallAt_eq_union`, `rotateTranslate_image_hallAt`
  (and the arms), `rotateTranslate_image_hallway`, `exists_rotateTranslate_image_hallway`,
  `rotateTranslate_pathOfArm_image_hallway`, `sofaOfRotateTranslatePath_eq`,
  `sofaOfArm_eq_hallAt`, `innerCorner_eq_sub_wθ`.
* Reduction to sofa-formal at `θ = π/2`: `outerC_pi_div_two`, `innerC_pi_div_two`,
  `QplusSθ_pi_div_two`, `wedgeS_pi_div_two`, `suppHall_pi_div_two`, `hallAt_pi_div_two_zero`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa
open scoped RealInnerProductSpace

/-! ## Corners -/

/-- The point `y` with `y · u_α(t) = a` and `y · u_β(t) = b`, namely `(b v_α − a v_β)/s`
(Lemma 2.4.2). -/
def cornerAt (θ t a b : ℝ) : ℝ² := (sin θ)⁻¹ • (b • v (al θ t) - a • v (be t))

/-- `w = (u_α + u_β)/(1 + c)`, so that `q = y − w` (Lemma 2.4.2). -/
def wθ (θ t : ℝ) : ℝ² := (1 + cos θ)⁻¹ • (u (al θ t) + u (be t))

/-- The outer corner `y_S(t) = (b v_α − a v_β)/s` of the supporting hallway, with
`a = h_S(α(t))`, `b = h_S(β(t))` (Definition 2.4.1, Lemma 2.4.2). -/
def outerC (θ : ℝ) (S : Set ℝ²) (t : ℝ) : ℝ² :=
  (sin θ)⁻¹ • (supportFn S (be t) • v (al θ t) - supportFn S (al θ t) • v (be t))

/-- The inner corner `q_S(t) = y_S(t) − w` (Definition 2.4.1, Lemma 2.4.2). -/
def innerC (θ : ℝ) (S : Set ℝ²) (t : ℝ) : ℝ² := outerC θ S t - wθ θ t

/-- `Q⁺_S(t) = H_S(α(t)) ∩ H_S(β(t))` (Definition 2.4.1). -/
def QplusSθ (θ : ℝ) (S : Set ℝ²) (t : ℝ) : Set ℝ² :=
  hpLe (al θ t) (supportFn S (al θ t)) ∩ hpLe (be t) (supportFn S (be t))

/-- The open wedge `W_S(t) = {p · u_α < a − 1, p · u_β < b − 1}` (Definition 2.4.1). -/
def wedgeS (θ : ℝ) (S : Set ℝ²) (t : ℝ) : Set ℝ² :=
  hpLt (al θ t) (supportFn S (al θ t) - 1) ∩ hpLt (be t) (supportFn S (be t) - 1)

/-- The supporting hallway `L_S(t) = Q⁺_S(t) ∖ W_S(t)` (Definition 2.4.1). -/
def suppHall (θ : ℝ) (S : Set ℝ²) (t : ℝ) : Set ℝ² := QplusSθ θ S t \ wedgeS θ S t

/-- The hallway turned by `t` with outer corner `y`: outer normals `u_α(t)`, `u_β(t)`, walls
of width one (Section 2.4). -/
def hallAt (θ t : ℝ) (y : ℝ²) : Set ℝ² :=
  (hpLe (al θ t) ⟪y, u (al θ t)⟫ ∩ hpLe (be t) ⟪y, u (be t)⟫) \
  (hpLt (al θ t) (⟪y, u (al θ t)⟫ - 1) ∩ hpLt (be t) (⟪y, u (be t)⟫ - 1))

/-- The first arm of `hallAt θ t y`: the unit strip normal to `u_β(t)`, cut by the other outer
wall (Section 2.4). It is horizontal at `t = 0`. -/
def firstArmAt (θ t : ℝ) (y : ℝ²) : Set ℝ² :=
  {p | ⟪y, u (be t)⟫ - 1 ≤ ⟪p, u (be t)⟫ ∧ ⟪p, u (be t)⟫ ≤ ⟪y, u (be t)⟫ ∧
    ⟪p, u (al θ t)⟫ ≤ ⟪y, u (al θ t)⟫}

/-- The second arm of `hallAt θ t y`: the unit strip normal to `u_α(t)`, cut by the other outer
wall (Section 2.4). It is horizontal at `t = θ`. -/
def secondArmAt (θ t : ℝ) (y : ℝ²) : Set ℝ² :=
  {p | ⟪y, u (al θ t)⟫ - 1 ≤ ⟪p, u (al θ t)⟫ ∧ ⟪p, u (al θ t)⟫ ≤ ⟪y, u (al θ t)⟫ ∧
    ⟪p, u (be t)⟫ ≤ ⟪y, u (be t)⟫}

/-- The outer corner `(tan (θ/2), 1)` of the specification's `hallway θ`. -/
def y0 (θ : ℝ) : ℝ² := !₂[tan (θ / 2), 1]

variable {θ t : ℝ} {S : Set ℝ²}

/-! ## Lemma 2.4.2 -/

theorem outerC_eq_cornerAt (θ : ℝ) (S : Set ℝ²) (t : ℝ) :
    outerC θ S t = cornerAt θ t (supportFn S (al θ t)) (supportFn S (be t)) := rfl

theorem inner_cornerAt_u_al (hθ : sin θ ≠ 0) (a b : ℝ) :
    ⟪cornerAt θ t a b, u (al θ t)⟫ = a := by
  simp only [cornerAt, real_inner_smul_left, inner_sub_left, inner_v_u, inner_v_be_u_al]
  field_simp
  ring

theorem inner_cornerAt_u_be (hθ : sin θ ≠ 0) (a b : ℝ) :
    ⟪cornerAt θ t a b, u (be t)⟫ = b := by
  simp only [cornerAt, real_inner_smul_left, inner_sub_left, inner_v_u, inner_v_al_u_be]
  field_simp
  ring

theorem inner_cornerAt_v_al (hθ : sin θ ≠ 0) (a b : ℝ) :
    ⟪cornerAt θ t a b, v (al θ t)⟫ = (b - a * cos θ) / sin θ := by
  simp only [cornerAt, real_inner_smul_left, inner_sub_left, inner_v_v, inner_v_be_v_al]
  field_simp

theorem inner_cornerAt_v_be (hθ : sin θ ≠ 0) (a b : ℝ) :
    ⟪cornerAt θ t a b, v (be t)⟫ = (b * cos θ - a) / sin θ := by
  simp only [cornerAt, real_inner_smul_left, inner_sub_left, inner_v_v, inner_v_al_v_be]
  field_simp

/-- A vector is determined by its projections on `u_α(t)` and `u_β(t)`. -/
theorem eq_of_inner_u_al_u_be (hθ : sin θ ≠ 0) {p q : ℝ²}
    (h₁ : ⟪p, u (al θ t)⟫ = ⟪q, u (al θ t)⟫) (h₂ : ⟪p, u (be t)⟫ = ⟪q, u (be t)⟫) : p = q := by
  rw [inner_u_al, inner_u_al] at h₁
  rw [inner_u_be, inner_u_be] at h₂
  have hs : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  refine ext_two ?_ ?_
  · have : (p 0 - q 0) * sin θ = 0 := by
      rw [hs]; linear_combination cos t * h₁ - cos (θ - t) * h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hθ)
  · have : (p 1 - q 1) * sin θ = 0 := by
      rw [hs]; linear_combination sin t * h₁ + sin (θ - t) * h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hθ)

theorem eq_cornerAt_iff (hθ : sin θ ≠ 0) {y : ℝ²} {a b : ℝ} :
    y = cornerAt θ t a b ↔ ⟪y, u (al θ t)⟫ = a ∧ ⟪y, u (be t)⟫ = b := by
  constructor
  · rintro rfl; exact ⟨inner_cornerAt_u_al hθ a b, inner_cornerAt_u_be hθ a b⟩
  · rintro ⟨h₁, h₂⟩
    exact eq_of_inner_u_al_u_be hθ (h₁.trans (inner_cornerAt_u_al hθ a b).symm)
      (h₂.trans (inner_cornerAt_u_be hθ a b).symm)

theorem cornerAt_inner (hθ : sin θ ≠ 0) (y : ℝ²) :
    cornerAt θ t ⟪y, u (al θ t)⟫ ⟪y, u (be t)⟫ = y :=
  ((eq_cornerAt_iff hθ).2 ⟨rfl, rfl⟩).symm

/-- **Lemma 2.4.2**: `y_S · u_α = a`. -/
theorem inner_outerC_u_al (hθ : sin θ ≠ 0) (S : Set ℝ²) (t : ℝ) :
    ⟪outerC θ S t, u (al θ t)⟫ = supportFn S (al θ t) :=
  inner_cornerAt_u_al hθ _ _

/-- **Lemma 2.4.2**: `y_S · u_β = b`. -/
theorem inner_outerC_u_be (hθ : sin θ ≠ 0) (S : Set ℝ²) (t : ℝ) :
    ⟪outerC θ S t, u (be t)⟫ = supportFn S (be t) :=
  inner_cornerAt_u_be hθ _ _

/-- **Lemma 2.4.2**: `y_S · v_α = (b − a c)/s`. -/
theorem inner_outerC_v_al (hθ : sin θ ≠ 0) (S : Set ℝ²) (t : ℝ) :
    ⟪outerC θ S t, v (al θ t)⟫ =
      (supportFn S (be t) - supportFn S (al θ t) * cos θ) / sin θ :=
  inner_cornerAt_v_al hθ _ _

/-- **Lemma 2.4.2**: `y_S · v_β = (b c − a)/s`. -/
theorem inner_outerC_v_be (hθ : sin θ ≠ 0) (S : Set ℝ²) (t : ℝ) :
    ⟪outerC θ S t, v (be t)⟫ =
      (supportFn S (be t) * cos θ - supportFn S (al θ t)) / sin θ :=
  inner_cornerAt_v_be hθ _ _

theorem inner_wθ_u_al (hc : 1 + cos θ ≠ 0) (t : ℝ) : ⟪wθ θ t, u (al θ t)⟫ = 1 := by
  simp only [wθ, real_inner_smul_left, inner_add_left, inner_u_u, inner_u_be_u_al]
  field_simp

theorem inner_wθ_u_be (hc : 1 + cos θ ≠ 0) (t : ℝ) : ⟪wθ θ t, u (be t)⟫ = 1 := by
  simp only [wθ, real_inner_smul_left, inner_add_left, inner_u_u, inner_u_al_u_be]
  field_simp
  ring

/-- **Lemma 2.4.2**: `w = u_α + τ v_α`. -/
theorem wθ_eq_u_al_add (hθ : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (t : ℝ) :
    wθ θ t = u (al θ t) + tan (θ / 2) • v (al θ t) := by
  refine eq_of_inner_u_al_u_be (t := t) hθ ?_ ?_
  · rw [inner_wθ_u_al hc, inner_add_left, real_inner_smul_left, inner_u_u, inner_v_u]; ring
  · rw [inner_wθ_u_be hc, inner_add_left, real_inner_smul_left, inner_u_al_u_be,
      inner_v_al_u_be]
    linear_combination -(tan_half_mul_sin_add_cos' hθ)

/-- **Lemma 2.4.2**: `w = u_β − τ v_β`. -/
theorem wθ_eq_u_be_sub (hθ : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (t : ℝ) :
    wθ θ t = u (be t) - tan (θ / 2) • v (be t) := by
  refine eq_of_inner_u_al_u_be (t := t) hθ ?_ ?_
  · rw [inner_wθ_u_al hc, inner_sub_left, real_inner_smul_left, inner_u_be_u_al,
      inner_v_be_u_al]
    linear_combination -(tan_half_mul_sin_add_cos' hθ)
  · rw [inner_wθ_u_be hc, inner_sub_left, real_inner_smul_left, inner_u_u, inner_v_u]; ring

/-- `w` in coordinates, `(τ cos t − sin t, cos t + τ sin t)`, as in the specification's
`innerCorner`. -/
theorem wθ_eq_coord (hθ : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (t : ℝ) :
    wθ θ t = !₂[tan (θ / 2) * cos t - sin t, cos t + tan (θ / 2) * sin t] := by
  rw [wθ_eq_u_be_sub hθ hc]
  refine ext_two ?_ ?_ <;> simp
  ring

/-- **Lemma 2.4.2**: `q_S · u_α = a − 1`. -/
theorem inner_innerC_u_al (hθ : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (S : Set ℝ²) (t : ℝ) :
    ⟪innerC θ S t, u (al θ t)⟫ = supportFn S (al θ t) - 1 := by
  rw [innerC, inner_sub_left, inner_outerC_u_al hθ, inner_wθ_u_al hc]

/-- **Lemma 2.4.2**: `q_S · u_β = b − 1`. -/
theorem inner_innerC_u_be (hθ : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (S : Set ℝ²) (t : ℝ) :
    ⟪innerC θ S t, u (be t)⟫ = supportFn S (be t) - 1 := by
  rw [innerC, inner_sub_left, inner_outerC_u_be hθ, inner_wθ_u_be hc]

/-! ## The supporting hallway -/

theorem mem_hallAt_iff {y p : ℝ²} :
    p ∈ hallAt θ t y ↔ (⟪p, u (al θ t)⟫ ≤ ⟪y, u (al θ t)⟫ ∧ ⟪p, u (be t)⟫ ≤ ⟪y, u (be t)⟫) ∧
      ¬ (⟪p, u (al θ t)⟫ < ⟪y, u (al θ t)⟫ - 1 ∧ ⟪p, u (be t)⟫ < ⟪y, u (be t)⟫ - 1) :=
  Iff.rfl

/-- Membership in `hallAt` in terms of the offset `p − y`. -/
theorem mem_hallAt_iff_sub {y p : ℝ²} :
    p ∈ hallAt θ t y ↔ ⟪p - y, u (al θ t)⟫ ≤ 0 ∧ ⟪p - y, u (be t)⟫ ≤ 0 ∧
      (-1 ≤ ⟪p - y, u (al θ t)⟫ ∨ -1 ≤ ⟪p - y, u (be t)⟫) := by
  rw [mem_hallAt_iff, inner_sub_left, inner_sub_left]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    by_contra h
    simp only [not_or, not_le] at h
    exact h3 ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rintro ⟨h4, h5⟩
    rcases h3 with h | h <;> linarith

theorem mem_firstArmAt_iff_sub {y p : ℝ²} :
    p ∈ firstArmAt θ t y ↔ -1 ≤ ⟪p - y, u (be t)⟫ ∧ ⟪p - y, u (be t)⟫ ≤ 0 ∧
      ⟪p - y, u (al θ t)⟫ ≤ 0 := by
  simp only [firstArmAt, mem_ofPred_eq, inner_sub_left]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

theorem mem_secondArmAt_iff_sub {y p : ℝ²} :
    p ∈ secondArmAt θ t y ↔ -1 ≤ ⟪p - y, u (al θ t)⟫ ∧ ⟪p - y, u (al θ t)⟫ ≤ 0 ∧
      ⟪p - y, u (be t)⟫ ≤ 0 := by
  simp only [secondArmAt, mem_ofPred_eq, inner_sub_left]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- The hallway is the union of its two arms (Section 2.4). -/
theorem hallAt_eq_union (θ t : ℝ) (y : ℝ²) :
    hallAt θ t y = firstArmAt θ t y ∪ secondArmAt θ t y := by
  ext p
  rw [mem_union, mem_hallAt_iff_sub, mem_firstArmAt_iff_sub, mem_secondArmAt_iff_sub]
  tauto

theorem firstArmAt_subset_hallAt (θ t : ℝ) (y : ℝ²) : firstArmAt θ t y ⊆ hallAt θ t y := by
  rw [hallAt_eq_union]; exact subset_union_left

theorem secondArmAt_subset_hallAt (θ t : ℝ) (y : ℝ²) : secondArmAt θ t y ⊆ hallAt θ t y := by
  rw [hallAt_eq_union]; exact subset_union_right

/-- The supporting hallway `L_S(t)` is the hallway with outer corner `y_S(t)`
(Definition 2.4.1). -/
theorem suppHall_eq_hallAt (hθ : sin θ ≠ 0) (S : Set ℝ²) (t : ℝ) :
    suppHall θ S t = hallAt θ t (outerC θ S t) := by
  simp only [suppHall, hallAt, QplusSθ, wedgeS, inner_outerC_u_al hθ, inner_outerC_u_be hθ]

/-- `Q⁺_S(t)` is the outer quadrant of the hallway with outer corner `y_S(t)`. -/
theorem QplusSθ_eq (hθ : sin θ ≠ 0) (S : Set ℝ²) (t : ℝ) :
    QplusSθ θ S t = hpLe (al θ t) ⟪outerC θ S t, u (al θ t)⟫ ∩
      hpLe (be t) ⟪outerC θ S t, u (be t)⟫ := by
  simp only [QplusSθ, inner_outerC_u_al hθ, inner_outerC_u_be hθ]

/-- The wedge is the open quadrant at the inner corner `q_S(t)`. -/
theorem wedgeS_eq (hθ : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (S : Set ℝ²) (t : ℝ) :
    wedgeS θ S t = {p | ⟪p - innerC θ S t, u (al θ t)⟫ < 0 ∧
      ⟪p - innerC θ S t, u (be t)⟫ < 0} := by
  ext p
  simp only [wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq, inner_sub_left,
    inner_innerC_u_al hθ hc, inner_innerC_u_be hθ hc, sub_neg]

theorem suppHall_subset_QplusSθ (θ : ℝ) (S : Set ℝ²) (t : ℝ) :
    suppHall θ S t ⊆ QplusSθ θ S t := sdiff_subset

theorem subset_QplusSθ (hS : IsCompact S) (θ t : ℝ) : S ⊆ QplusSθ θ S t :=
  fun _ hp => ⟨le_supportFn hS hp _, le_supportFn hS hp _⟩

/-- **Lemma 2.4.3** (supporting hallway): if `S` lies in some hallway with outer normals
`u_α(t)`, `u_β(t)`, then `S ⊆ L_S(t)`. -/
theorem subset_suppHall (hS : IsCompact S) {y : ℝ²} (h : S ⊆ hallAt θ t y) :
    S ⊆ suppHall θ S t := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact empty_subset _
  have ha : supportFn S (al θ t) ≤ ⟪y, u (al θ t)⟫ :=
    (supportFn_le_iff hS hne _ _).2 fun p hp => ((mem_hallAt_iff.1 (h hp)).1).1
  have hb : supportFn S (be t) ≤ ⟪y, u (be t)⟫ :=
    (supportFn_le_iff hS hne _ _).2 fun p hp => ((mem_hallAt_iff.1 (h hp)).1).2
  intro p hp
  refine ⟨subset_QplusSθ hS θ t hp, ?_⟩
  rintro ⟨h1, h2⟩
  exact (mem_hallAt_iff.1 (h hp)).2 ⟨by simp only [hpLt, mem_ofPred_eq] at h1; linarith,
    by simp only [hpLt, mem_ofPred_eq] at h2; linarith⟩

/-- **Lemma 4.1.1** (wedge criterion): a compact set fits some hallway with outer normals
`u_α(t)`, `u_β(t)` iff it misses its wedge `W_S(t)`. -/
theorem exists_subset_hallAt_iff (hθ : sin θ ≠ 0) (hS : IsCompact S) :
    (∃ y, S ⊆ hallAt θ t y) ↔ Disjoint S (wedgeS θ S t) := by
  constructor
  · rintro ⟨y, hy⟩
    exact Set.disjoint_left.2 fun p hp hw => (subset_suppHall hS hy hp).2 hw
  · intro hd
    refine ⟨outerC θ S t, ?_⟩
    rw [← suppHall_eq_hallAt hθ]
    exact fun p hp => ⟨subset_QplusSθ hS θ t hp, Set.disjoint_left.1 hd hp⟩

/-! ## Lemma 2.4.4 and Corollary 2.4.5 -/

/-- **Lemma 2.4.4**: `Q⁺_S(t) = y_S(t) + {λ(−v_α) + μ v_β : λ, μ ≥ 0}`. -/
theorem mem_QplusSθ_iff_cone (hθ : 0 < sin θ) {p : ℝ²} :
    p ∈ QplusSθ θ S t ↔ ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
      p = outerC θ S t + l • (-v (al θ t)) + m • v (be t) := by
  have hθ' := hθ.ne'
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := hp
    simp only [hpLe, mem_ofPred_eq] at h1 h2
    refine ⟨-⟪p - outerC θ S t, u (be t)⟫ / sin θ, -⟪p - outerC θ S t, u (al θ t)⟫ / sin θ,
      ?_, ?_, ?_⟩
    · rw [inner_sub_left, inner_outerC_u_be hθ']
      exact div_nonneg (by linarith) hθ.le
    · rw [inner_sub_left, inner_outerC_u_al hθ']
      exact div_nonneg (by linarith) hθ.le
    · refine eq_of_inner_u_al_u_be (t := t) hθ' ?_ ?_
      · simp only [inner_add_left, real_inner_smul_left, inner_neg_left, inner_v_u,
          inner_v_be_u_al, inner_sub_left]
        field_simp; ring
      · simp only [inner_add_left, real_inner_smul_left, inner_neg_left, inner_v_u,
          inner_v_al_u_be, inner_sub_left]
        field_simp; ring
  · rintro ⟨l, m, hl, hm, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp only [hpLe, mem_ofPred_eq, inner_add_left, real_inner_smul_left,
      inner_neg_left, inner_v_u, inner_v_be_u_al, inner_v_al_u_be, inner_outerC_u_al hθ',
      inner_outerC_u_be hθ'] <;> nlinarith [mul_nonneg hm hθ.le, mul_nonneg hl hθ.le]

/-- **Lemma 2.4.4**: `W_S(t) = q_S(t) + {λ(−v_α) + μ v_β : λ, μ > 0}`. -/
theorem mem_wedgeS_iff_cone (hθ : 0 < sin θ) (hc : 1 + cos θ ≠ 0) {p : ℝ²} :
    p ∈ wedgeS θ S t ↔ ∃ l m : ℝ, 0 < l ∧ 0 < m ∧
      p = innerC θ S t + l • (-v (al θ t)) + m • v (be t) := by
  have hθ' := hθ.ne'
  rw [wedgeS_eq hθ' hc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨-⟪p - innerC θ S t, u (be t)⟫ / sin θ, -⟪p - innerC θ S t, u (al θ t)⟫ / sin θ,
      div_pos (by linarith) hθ, div_pos (by linarith) hθ, ?_⟩
    refine eq_of_inner_u_al_u_be (t := t) hθ' ?_ ?_
    · simp only [inner_add_left, real_inner_smul_left, inner_neg_left, inner_v_u,
        inner_v_be_u_al, inner_sub_left]
      field_simp; ring
    · simp only [inner_add_left, real_inner_smul_left, inner_neg_left, inner_v_u,
        inner_v_al_u_be, inner_sub_left]
      field_simp; ring
  · rintro ⟨l, m, hl, hm, rfl⟩
    have e : innerC θ S t + l • (-v (al θ t)) + m • v (be t) - innerC θ S t =
        l • (-v (al θ t)) + m • v (be t) := by abel
    show _ ∧ _
    rw [e]
    refine ⟨?_, ?_⟩ <;> simp only [inner_add_left, real_inner_smul_left, inner_neg_left,
      inner_v_u, inner_v_be_u_al, inner_v_al_u_be] <;> nlinarith [mul_pos hm hθ, mul_pos hl hθ]

/-- **Lemma 2.4.4**: `(0, −1) = (cos t/s)(−v_α) + (cos (θ − t)/s) v_β`. -/
theorem neg_e1_eq (hθ : sin θ ≠ 0) (t : ℝ) :
    (!₂[0, -1] : ℝ²) = (cos t / sin θ) • (-v (al θ t)) + (cos (θ - t) / sin θ) • v (be t) := by
  have hs : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  refine ext_two ?_ ?_ <;> simp <;> field_simp <;> [ring; (rw [hs]; ring)]

/-- **Corollary 2.4.5**: `Q⁺_S(t)` is closed in every direction `d` with `d · u_α ≤ 0` and
`d · u_β ≤ 0`. -/
theorem add_smul_mem_QplusSθ {d p : ℝ²} (h₁ : ⟪d, u (al θ t)⟫ ≤ 0) (h₂ : ⟪d, u (be t)⟫ ≤ 0)
    (hp : p ∈ QplusSθ θ S t) {r : ℝ} (hr : 0 ≤ r) : p + r • d ∈ QplusSθ θ S t := by
  obtain ⟨hp1, hp2⟩ := hp
  simp only [QplusSθ, hpLe, mem_inter_iff, mem_ofPred_eq, inner_add_left,
    real_inner_smul_left] at hp1 hp2 ⊢
  exact ⟨by nlinarith [mul_nonneg hr (neg_nonneg.2 h₁)],
    by nlinarith [mul_nonneg hr (neg_nonneg.2 h₂)]⟩

/-- **Corollary 2.4.5**: the same holds for the wedge `W_S(t)`. -/
theorem add_smul_mem_wedgeS {d p : ℝ²} (h₁ : ⟪d, u (al θ t)⟫ ≤ 0) (h₂ : ⟪d, u (be t)⟫ ≤ 0)
    (hp : p ∈ wedgeS θ S t) {r : ℝ} (hr : 0 ≤ r) : p + r • d ∈ wedgeS θ S t := by
  obtain ⟨hp1, hp2⟩ := hp
  simp only [wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq, inner_add_left,
    real_inner_smul_left] at hp1 hp2 ⊢
  exact ⟨by nlinarith [mul_nonneg hr (neg_nonneg.2 h₁)],
    by nlinarith [mul_nonneg hr (neg_nonneg.2 h₂)]⟩

/-- **Corollary 2.4.5**: the downward direction `(0, −1)` is a common closed direction of all
`Q⁺_S(t)` and `W_S(t)`, `t ∈ [0, ω]`, when `θ ≤ π/2`. -/
theorem Setup.inner_down_u_al_nonpos {ω : ℝ} (h : Setup θ ω) (ht : t ∈ Icc 0 ω) :
    ⟪(!₂[0, -1] : ℝ²), u (al θ t)⟫ ≤ 0 := by
  have := h.u_al_one_nonneg ht
  rw [inner_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; linarith

theorem Setup.inner_down_u_be_nonpos {ω : ℝ} (h : Setup θ ω) (ht : t ∈ Icc 0 ω) :
    ⟪(!₂[0, -1] : ℝ²), u (be t)⟫ ≤ 0 := by
  have := h.u_be_one_nonneg ht
  rw [inner_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; linarith

/-! ## The link with the specification's hallway -/

@[simp] theorem y0_zero (θ : ℝ) : y0 θ 0 = tan (θ / 2) := by simp [y0]

@[simp] theorem y0_one (θ : ℝ) : y0 θ 1 = 1 := by simp [y0]

theorem inner_y0_u_al_zero (hθ : sin θ ≠ 0) : ⟪y0 θ, u (al θ 0)⟫ = 1 := by
  rw [inner_u_al, y0]; simpa using tan_half_mul_sin_add_cos hθ

theorem inner_y0_u_be_zero (θ : ℝ) : ⟪y0 θ, u (be 0)⟫ = 1 := by
  rw [inner_u_be_zero, y0]; simp

theorem inner_u_al_zero (θ : ℝ) (p : ℝ²) : ⟪p, u (al θ 0)⟫ = p 0 * sin θ + p 1 * cos θ := by
  rw [inner_u_al]; simp

/-- The specification's first arm is the first arm of the hallway at time `0` with outer corner
`(tan (θ/2), 1)`. -/
theorem firstArm_eq (hθ : sin θ ≠ 0) : firstArm θ = firstArmAt θ 0 (y0 θ) := by
  ext p
  rw [mem_firstArm]
  simp only [firstArmAt, mem_ofPred_eq, inner_y0_u_al_zero hθ, y0_one,
    inner_u_be_zero, inner_u_al_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h3, h1⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h3, by linarith, h2⟩

/-- The specification's second arm is the second arm of the hallway at time `0` with outer
corner `(tan (θ/2), 1)`. -/
theorem secondArm_eq (hθ : sin θ ≠ 0) : secondArm θ = secondArmAt θ 0 (y0 θ) := by
  ext p
  rw [mem_secondArm]
  simp only [secondArmAt, mem_ofPred_eq, inner_y0_u_al_zero hθ, y0_one,
    inner_u_be_zero, inner_u_al_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h2, h3⟩

/-- **The specification's hallway is `hallAt θ 0 (tan (θ/2), 1)`**: outer walls with normals
`u_α(0) = (sin θ, cos θ)` and `u_β(0) = (0, 1)` through `(tan (θ/2), 1)`. -/
theorem hallway_eq_hallAt (hθ : sin θ ≠ 0) : hallway θ = hallAt θ 0 (y0 θ) := by
  rw [hallway, firstArm_eq hθ, secondArm_eq hθ, hallAt_eq_union]

/-- An isometry `rotateTranslate t p` turns projections on `u_φ` into projections on
`u_{φ+t}`. -/
theorem inner_rotateTranslate_symm_sub (t : ℝ) (p x z : ℝ²) (φ : ℝ) :
    ⟪(rotateTranslate (t : Real.Angle) p).symm x - (rotateTranslate (t : Real.Angle) p).symm z,
      u φ⟫ = ⟪x - z, u (φ + t)⟫ := by
  rw [rotateTranslate_symm_apply, rotateTranslate_symm_apply, sub_sub_sub_cancel_right,
    ← map_sub]
  have hw : x - z = !₂[(x - z) 0, (x - z) 1] := by ext i; fin_cases i <;> rfl
  rw [hw, ← Real.Angle.coe_neg, rotation_apply_coord, inner_eq, inner_eq]
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe, cos_neg, sin_neg, u_coord_zero,
    u_coord_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, cos_add, sin_add]
  ring

theorem rotateTranslate_symm_apply_self (t : ℝ) (p x : ℝ²) :
    (rotateTranslate (t : Real.Angle) p).symm (rotateTranslate (t : Real.Angle) p x) = x :=
  AffineIsometryEquiv.symm_apply_apply _ _

theorem mem_image_rotateTranslate_iff_sub (t : ℝ) (p : ℝ²) (H : Set ℝ²) (x : ℝ²) :
    x ∈ rotateTranslate (t : Real.Angle) p '' H ↔
      (rotateTranslate (t : Real.Angle) p).symm x ∈ H := mem_image_iff _ _ _

/-- **A rigid motion `rotateTranslate t p` moves `hallAt θ s y` to `hallAt θ (s + t)` with the
moved outer corner.** -/
theorem rotateTranslate_image_hallAt (θ s t : ℝ) (p y : ℝ²) :
    rotateTranslate (t : Real.Angle) p '' hallAt θ s y =
      hallAt θ (s + t) (rotateTranslate (t : Real.Angle) p y) := by
  ext x
  rw [mem_image_rotateTranslate_iff_sub, mem_hallAt_iff_sub, mem_hallAt_iff_sub]
  conv_lhs => rw [← rotateTranslate_symm_apply_self t p y]
  rw [inner_rotateTranslate_symm_sub, inner_rotateTranslate_symm_sub, al_add, be_add]

theorem rotateTranslate_image_firstArmAt (θ s t : ℝ) (p y : ℝ²) :
    rotateTranslate (t : Real.Angle) p '' firstArmAt θ s y =
      firstArmAt θ (s + t) (rotateTranslate (t : Real.Angle) p y) := by
  ext x
  rw [mem_image_rotateTranslate_iff_sub, mem_firstArmAt_iff_sub, mem_firstArmAt_iff_sub]
  conv_lhs => rw [← rotateTranslate_symm_apply_self t p y]
  rw [inner_rotateTranslate_symm_sub, inner_rotateTranslate_symm_sub, al_add, be_add]

theorem rotateTranslate_image_secondArmAt (θ s t : ℝ) (p y : ℝ²) :
    rotateTranslate (t : Real.Angle) p '' secondArmAt θ s y =
      secondArmAt θ (s + t) (rotateTranslate (t : Real.Angle) p y) := by
  ext x
  rw [mem_image_rotateTranslate_iff_sub, mem_secondArmAt_iff_sub, mem_secondArmAt_iff_sub]
  conv_lhs => rw [← rotateTranslate_symm_apply_self t p y]
  rw [inner_rotateTranslate_symm_sub, inner_rotateTranslate_symm_sub, al_add, be_add]

/-- **The hallway moved by `rotateTranslate t p` is the hallway at time `t` whose outer corner
is the image of `(tan (θ/2), 1)`.** -/
theorem rotateTranslate_image_hallway (hθ : sin θ ≠ 0) (t : ℝ) (p : ℝ²) :
    rotateTranslate (t : Real.Angle) p '' hallway θ =
      hallAt θ t (rotateTranslate (t : Real.Angle) p (y0 θ)) := by
  rw [hallway_eq_hallAt hθ, rotateTranslate_image_hallAt, zero_add]

theorem rotateTranslate_image_firstArm (hθ : sin θ ≠ 0) (t : ℝ) (p : ℝ²) :
    rotateTranslate (t : Real.Angle) p '' firstArm θ =
      firstArmAt θ t (rotateTranslate (t : Real.Angle) p (y0 θ)) := by
  rw [firstArm_eq hθ, rotateTranslate_image_firstArmAt, zero_add]

theorem rotateTranslate_image_secondArm (hθ : sin θ ≠ 0) (t : ℝ) (p : ℝ²) :
    rotateTranslate (t : Real.Angle) p '' secondArm θ =
      secondArmAt θ t (rotateTranslate (t : Real.Angle) p (y0 θ)) := by
  rw [secondArm_eq hθ, rotateTranslate_image_secondArmAt, zero_add]

/-- Conversely, every hallway with outer normals `u_α(t)`, `u_β(t)` is a moved copy of the
specification's hallway. -/
theorem exists_rotateTranslate_image_hallway (hθ : sin θ ≠ 0) (t : ℝ) (y : ℝ²) :
    ∃ p : ℝ², rotateTranslate (t : Real.Angle) p '' hallway θ = hallAt θ t y := by
  refine ⟨(rotateTranslate (t : Real.Angle) 0).symm y - y0 θ, ?_⟩
  rw [rotateTranslate_image_hallway hθ]
  congr 1
  rw [rotateTranslate_apply, rotateTranslate_symm_apply, sub_zero, add_sub_cancel]
  simp

/-- The hallway at time `t` along the specification's `pathOfArm θ f` has outer corner
`outerCorner θ f t`. -/
theorem rotateTranslate_pathOfArm_image_hallway (hθ : sin θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    rotateTranslate (t : Real.Angle) (pathOfArm θ f t) '' hallway θ =
      hallAt θ t (outerCorner θ f t) := by
  rw [rotateTranslate_image_hallway hθ, y0, rotateTranslate_pathOfArm_outerCorner]

theorem rotateTranslate_pathOfArm_image_secondArm (hθ : sin θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    rotateTranslate (t : Real.Angle) (pathOfArm θ f t) '' secondArm θ =
      secondArmAt θ t (outerCorner θ f t) := by
  rw [rotateTranslate_image_secondArm hθ, y0, rotateTranslate_pathOfArm_outerCorner]

/-- **The specification's `sofaOfRotateTranslatePath` in hallway form**: the first arm at time
`0`, the second arm at time `θ`, and the hallways at all times `t ∈ [0, θ]`, each with the
moved outer corner. -/
theorem sofaOfRotateTranslatePath_eq (hθ : sin θ ≠ 0) (p : ℝ → ℝ²) :
    sofaOfRotateTranslatePath θ p =
      firstArmAt θ 0 (rotateTranslate 0 (p 0) (y0 θ)) ∩
      secondArmAt θ θ (rotateTranslate (θ : Real.Angle) (p θ) (y0 θ)) ∩
      ⋂ t ∈ Icc 0 θ, hallAt θ t (rotateTranslate (t : Real.Angle) (p t) (y0 θ)) := by
  rw [sofaOfRotateTranslatePath, ← rotateTranslate_image_secondArm hθ]
  have h0 := rotateTranslate_image_firstArm hθ 0 (p 0)
  rw [Real.Angle.coe_zero] at h0
  rw [← h0]
  congr 1
  refine iInter₂_congr fun t _ => ?_
  exact rotateTranslate_image_hallway hθ t (p t)

/-- **The specification's sofa with arm length `f` in hallway form.** -/
theorem sofaOfArm_eq_hallAt (hθ : sin θ ≠ 0) (f : ℝ → ℝ) :
    sofaOfArm θ f = firstArm θ ∩ secondArmAt θ θ (outerCorner θ f θ) ∩
      ⋂ t ∈ Icc 0 θ, hallAt θ t (outerCorner θ f t) := by
  rw [sofaOfArm, sofaOfRotateTranslatePath, pathOfArm_zero, rotateTranslate_zero_zero,
    AffineIsometryEquiv.coe_refl, image_id, rotateTranslate_pathOfArm_image_secondArm hθ]
  congr 1
  exact iInter₂_congr fun t _ => rotateTranslate_pathOfArm_image_hallway hθ f t

/-- The specification's inner corner is `y − w` (Lemma 2.4.2). -/
theorem innerCorner_eq_sub_wθ (hθ : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    innerCorner θ f t = outerCorner θ f t - wθ θ t := by
  rw [innerCorner, wθ_eq_coord hθ hc]

/-! ## Reduction to sofa-formal at `θ = π/2` -/

theorem outerC_pi_div_two (S : Set ℝ²) (t : ℝ) : outerC (π / 2) S t = Sofa.outerCorner S t := by
  simp only [outerC, Sofa.outerCorner, sin_pi_div_two, inv_one, one_smul, al_pi_div_two, be,
    v_add_pi_div_two, smul_neg, sub_neg_eq_add]
  abel

theorem wθ_pi_div_two (t : ℝ) : wθ (π / 2) t = u t + v t := by
  simp [wθ, be, u_add_pi_div_two]

theorem innerC_pi_div_two (S : Set ℝ²) (t : ℝ) : innerC (π / 2) S t = Sofa.innerCorner S t := by
  rw [innerC, outerC_pi_div_two, wθ_pi_div_two, outerCorner_eq]
  abel

theorem QplusSθ_pi_div_two (S : Set ℝ²) (t : ℝ) : QplusSθ (π / 2) S t = Sofa.QplusS S t := by
  simp [QplusSθ, Sofa.QplusS, be]

theorem wedgeS_pi_div_two (S : Set ℝ²) (t : ℝ) : wedgeS (π / 2) S t = Sofa.QminusS S t := by
  simp [wedgeS, Sofa.QminusS, be]

theorem suppHall_pi_div_two (S : Set ℝ²) (t : ℝ) : suppHall (π / 2) S t = suppHallway S t := by
  rw [suppHall, suppHallway_eq, QplusSθ_pi_div_two, wedgeS_pi_div_two]

theorem y0_pi_div_two : y0 (π / 2) = !₂[1, 1] := by
  rw [y0, tan_pi_div_two_div_two]

/-- At `θ = π/2` the hallway at time `0` is Baek's `L = Q⁺ ∖ Q⁻`. -/
theorem hallAt_pi_div_two_zero : hallAt (π / 2) 0 (y0 (π / 2)) = Qplus \ Qminus := by
  rw [y0_pi_div_two]
  ext p
  simp only [hallAt, al_pi_div_two, be_zero, hpLe, hpLt, mem_sdiff, mem_inter_iff, mem_ofPred_eq,
    inner_u_zero, inner_u_pi_div_two, Qplus, Qminus]
  simp

end AngledSofa.Acute
