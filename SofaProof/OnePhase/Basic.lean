import SofaStatement.Tests
import SofaProof.PhiStar

/-!
# The one-phase sofa: closed forms (Chapter 8)

Fix `θ` with `sin θ ≠ 0` and `cos θ ≠ 0` and write `s = sin θ`, `c = cos θ`, `k = c / s`,
`τ = tan (θ / 2)`.  The arm length of the stationary cap `K_θ` (Section 8.4) is
`f = onePhaseArm θ`, and `F = f - τ = (e^{k t} - s²) / (s c)`, `G(t) = F(θ - t)`.  With the frames
`u_α = (sin (θ - t), cos (θ - t))`, `v_α = (-cos (θ - t), sin (θ - t))`,
`u_β = (-sin t, cos t)`, `v_β = (-cos t, -sin t)` and `Z = (m, 1)`, `m = 1 / s - F(θ)`,
Proposition 8.4.1 gives the outer corner in closed form (equation (8.10), translated by
`(τ, 0)` to the conventions of `Challenge.lean`):

  `y = Z + (F - c / s) v_α - (G - c / s) v_β`.

We prove that `outerCorner θ (onePhaseArm θ)` is this closed form (`outerCorner_eq`), and give
the closed forms of the inner corner `q = y - u_α - τ v_α` and of the two contact points
`c_α = y - f v_α = Z - v_α / s - (G - c / s) v_β` and `c_β = y + g v_β = Z + (F - c / s) v_α +
v_β / s`, with their derivatives: `c_α' = (G / s) v_α`, `c_β' = (F / s) v_β` and
`q' = (G v_α + F v_β) / s` (equation (8.11)).

All functions are written in coordinates, as real functions of `t`.
-/

noncomputable section

namespace AngledSofa

namespace OnePhase

open Real Set

/-- `F = f_θ - τ = (e^{k t} - s²) / (s c)` (Section 8.4). -/
def F (θ t : ℝ) : ℝ := (exp (cos θ / sin θ * t) - sin θ ^ 2) / (sin θ * cos θ)

/-- `G(t) = F(θ - t)`. -/
def G (θ t : ℝ) : ℝ := F θ (θ - t)

/-- The abscissa of the axis of symmetry, `m = 1 / s - F(θ)` (the point `Z` of
Proposition 8.4.1, translated by `(τ, 0)`). -/
def m (θ : ℝ) : ℝ := 1 / sin θ - F θ θ

/-- The outer corner, first coordinate (equation (8.10)). -/
def Y1 (θ t : ℝ) : ℝ :=
  m θ - (F θ t - cos θ / sin θ) * cos (θ - t) + (G θ t - cos θ / sin θ) * cos t

/-- The outer corner, second coordinate (equation (8.10)). -/
def Y2 (θ t : ℝ) : ℝ :=
  1 + (F θ t - cos θ / sin θ) * sin (θ - t) + (G θ t - cos θ / sin θ) * sin t

/-- The inner corner `q = y - w`, first coordinate. -/
def Q1 (θ t : ℝ) : ℝ := Y1 θ t - (tan (θ / 2) * cos t - sin t)

/-- The inner corner `q = y - w`, second coordinate. -/
def Q2 (θ t : ℝ) : ℝ := Y2 θ t - (cos t + tan (θ / 2) * sin t)

/-- The contact point `c_α` of the wall with normal `u_α`, first coordinate. -/
def Ca1 (θ t : ℝ) : ℝ := m θ + cos (θ - t) / sin θ + (G θ t - cos θ / sin θ) * cos t

/-- The contact point `c_α`, second coordinate. -/
def Ca2 (θ t : ℝ) : ℝ := 1 - sin (θ - t) / sin θ + (G θ t - cos θ / sin θ) * sin t

/-- The contact point `c_β` of the wall with normal `u_β`, first coordinate. -/
def Cb1 (θ t : ℝ) : ℝ := m θ - (F θ t - cos θ / sin θ) * cos (θ - t) - cos t / sin θ

/-- The contact point `c_β`, second coordinate. -/
def Cb2 (θ t : ℝ) : ℝ := 1 + (F θ t - cos θ / sin θ) * sin (θ - t) - sin t / sin θ

/-- The signed distance of `(x, y)` beyond the outer wall with normal `u_α` at time `t`:
`(p - y(t)) · u_α(t)`. -/
def aval (θ t x y : ℝ) : ℝ := (x - Y1 θ t) * sin (θ - t) + (y - Y2 θ t) * cos (θ - t)

/-- The signed distance of `(x, y)` beyond the outer wall with normal `u_β` at time `t`:
`(p - y(t)) · u_β(t)`. -/
def bval (θ t x y : ℝ) : ℝ := -((x - Y1 θ t) * sin t) + (y - Y2 θ t) * cos t

/-! ## The arm length -/

theorem onePhaseArm_eq {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    onePhaseArm θ t = F θ t + tan (θ / 2) := by
  rw [onePhaseArm, F, tan_half_eq hs]
  field_simp
  linear_combination sin_sq_add_cos_sq θ

theorem continuous_F (θ : ℝ) : Continuous (F θ) := by
  unfold F; fun_prop

theorem continuous_G (θ : ℝ) : Continuous (G θ) := by
  unfold G; exact (continuous_F θ).comp (by fun_prop)

theorem continuous_onePhaseArm (θ : ℝ) : Continuous (onePhaseArm θ) := by
  unfold onePhaseArm; fun_prop

/-- `F' = k F + 1`. -/
theorem hasDerivAt_F {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (F θ) (cos θ / sin θ * F θ t + 1) t := by
  have h := (((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp.sub_const (sin θ ^ 2)).div_const
    (sin θ * cos θ)
  refine h.congr_deriv ?_
  simp only [F, id, mul_one]
  field_simp
  ring

/-- `G' = -(k G + 1)`. -/
theorem hasDerivAt_G {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (G θ) (-(cos θ / sin θ * G θ t + 1)) t := by
  have h := (hasDerivAt_F hs hc (θ - t)).comp t ((hasDerivAt_id t).const_sub θ)
  refine h.congr_deriv ?_
  simp [G]

theorem hasDerivAt_cos_sub (θ t : ℝ) : HasDerivAt (fun t => cos (θ - t)) (sin (θ - t)) t := by
  simpa using ((hasDerivAt_id t).const_sub θ).cos

theorem hasDerivAt_sin_sub (θ t : ℝ) : HasDerivAt (fun t => sin (θ - t)) (-cos (θ - t)) t := by
  simpa using ((hasDerivAt_id t).const_sub θ).sin

/-! ## Derivatives of the corners and contact points -/

/-- The first coordinate of [paper, (10.1)]: `y₁' = -(g cos (θ - t) + f cos t) / s`. -/
theorem hasDerivAt_Y1 {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Y1 θ)
      (-(onePhaseArm θ (θ - t) * cos (θ - t) + onePhaseArm θ t * cos t) / sin θ) t := by
  have h := ((((hasDerivAt_F hs hc t).sub_const (cos θ / sin θ)).mul
    (hasDerivAt_cos_sub θ t)).const_sub (m θ)).add
    (((hasDerivAt_G hs hc t).sub_const (cos θ / sin θ)).mul (hasDerivAt_cos t))
  refine h.congr_deriv ?_
  rw [onePhaseArm_eq hs hc, onePhaseArm_eq hs hc, tan_half_eq hs]
  simp only [G, sin_sub, cos_sub]
  field_simp
  linear_combination (-(sin θ * F θ t * cos t + sin θ * sin t + cos t)) * sin_sq_add_cos_sq θ

/-- The second coordinate of [paper, (10.1)]: `y₂' = (g sin (θ - t) - f sin t) / s`. -/
theorem hasDerivAt_Y2 {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Y2 θ)
      ((onePhaseArm θ (θ - t) * sin (θ - t) - onePhaseArm θ t * sin t) / sin θ) t := by
  have h := ((((hasDerivAt_F hs hc t).sub_const (cos θ / sin θ)).mul
    (hasDerivAt_sin_sub θ t)).const_add 1).add
    (((hasDerivAt_G hs hc t).sub_const (cos θ / sin θ)).mul (hasDerivAt_sin t))
  refine h.congr_deriv ?_
  rw [onePhaseArm_eq hs hc, onePhaseArm_eq hs hc, tan_half_eq hs]
  simp only [G, sin_sub, cos_sub]
  field_simp
  linear_combination (-(sin θ * F θ t * sin t) + sin θ * cos t - sin t) * sin_sq_add_cos_sq θ

theorem F_zero {θ : ℝ} (hc : cos θ ≠ 0) : F θ 0 = cos θ / sin θ := by
  rw [F, mul_zero, exp_zero, ← cos_sq']
  field_simp

theorem Y1_zero {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Y1 θ 0 = tan (θ / 2) := by
  rw [Y1, F_zero hc, G, sub_zero, m, tan_half_eq hs]
  simp only [sub_self, zero_mul, sub_zero, cos_zero, mul_one]
  field_simp
  ring

theorem Y2_zero {θ : ℝ} (hc : cos θ ≠ 0) : Y2 θ 0 = 1 := by
  rw [Y2, F_zero hc]
  simp

/-- **The outer corner of the one-phase cap in closed form** (Proposition 8.4.1, (8.10)). -/
theorem outerCorner_eq {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    outerCorner θ (onePhaseArm θ) t = !₂[Y1 θ t, Y2 θ t] := by
  have hf := continuous_onePhaseArm θ
  have h0 : ∀ u, HasDerivAt (fun u => outerCorner θ (onePhaseArm θ) u 0 - Y1 θ u) 0 u :=
    fun u => ((hasDerivAt_outerCorner_fst θ hf u).sub (hasDerivAt_Y1 hs hc u)).congr_deriv
      (sub_self _)
  have h1 : ∀ u, HasDerivAt (fun u => outerCorner θ (onePhaseArm θ) u 1 - Y2 θ u) 0 u :=
    fun u => ((hasDerivAt_outerCorner_snd θ hf u).sub (hasDerivAt_Y2 hs hc u)).congr_deriv
      (sub_self _)
  have e0 := is_const_of_deriv_eq_zero (fun u => (h0 u).differentiableAt)
    (fun u => (h0 u).deriv) t 0
  have e1 := is_const_of_deriv_eq_zero (fun u => (h1 u).differentiableAt)
    (fun u => (h1 u).deriv) t 0
  simp only [outerCorner_zero, Y1_zero hs hc, Y2_zero hc] at e0 e1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    simp at e0
    linarith
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    simp at e1
    linarith

/-- **The inner corner of the one-phase cap in closed form.** -/
theorem innerCorner_eq {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    innerCorner θ (onePhaseArm θ) t = !₂[Q1 θ t, Q2 θ t] := by
  rw [innerCorner, outerCorner_eq hs hc]
  ext i
  fin_cases i <;> simp [Q1, Q2]

/-- `c_α' = (G / s) v_α`, first coordinate. -/
theorem hasDerivAt_Ca1 {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Ca1 θ) (-(G θ t * cos (θ - t)) / sin θ) t := by
  have h := (((hasDerivAt_cos_sub θ t).div_const (sin θ)).const_add (m θ)).add
    (((hasDerivAt_G hs hc t).sub_const (cos θ / sin θ)).mul (hasDerivAt_cos t))
  refine h.congr_deriv ?_
  simp only [sin_sub, cos_sub]
  field_simp
  ring

/-- `c_α' = (G / s) v_α`, second coordinate. -/
theorem hasDerivAt_Ca2 {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Ca2 θ) (G θ t * sin (θ - t) / sin θ) t := by
  have h := (((hasDerivAt_sin_sub θ t).div_const (sin θ)).const_sub 1).add
    (((hasDerivAt_G hs hc t).sub_const (cos θ / sin θ)).mul (hasDerivAt_sin t))
  refine h.congr_deriv ?_
  simp only [sin_sub, cos_sub]
  field_simp
  ring

/-- `c_β' = (F / s) v_β`, first coordinate. -/
theorem hasDerivAt_Cb1 {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Cb1 θ) (-(F θ t * cos t) / sin θ) t := by
  have h := ((((hasDerivAt_F hs hc t).sub_const (cos θ / sin θ)).mul
    (hasDerivAt_cos_sub θ t)).const_sub (m θ)).sub ((hasDerivAt_cos t).div_const (sin θ))
  refine h.congr_deriv ?_
  simp only [sin_sub, cos_sub]
  field_simp
  linear_combination (-(F θ t * cos t + sin t)) * sin_sq_add_cos_sq θ

/-- `c_β' = (F / s) v_β`, second coordinate. -/
theorem hasDerivAt_Cb2 {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Cb2 θ) (-(F θ t * sin t) / sin θ) t := by
  have h := ((((hasDerivAt_F hs hc t).sub_const (cos θ / sin θ)).mul
    (hasDerivAt_sin_sub θ t)).const_add 1).sub ((hasDerivAt_sin t).div_const (sin θ))
  refine h.congr_deriv ?_
  simp only [sin_sub, cos_sub]
  field_simp
  linear_combination (cos t - F θ t * sin t) * sin_sq_add_cos_sq θ

/-- `q' = (G v_α + F v_β) / s` (equation (8.11)), first coordinate. -/
theorem hasDerivAt_Q1 {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Q1 θ) (-(G θ t * cos (θ - t) + F θ t * cos t) / sin θ) t := by
  have h := (hasDerivAt_Y1 hs hc t).sub
    (((hasDerivAt_cos t).const_mul (tan (θ / 2))).sub (hasDerivAt_sin t))
  refine h.congr_deriv ?_
  rw [onePhaseArm_eq hs hc, onePhaseArm_eq hs hc, tan_half_eq hs]
  simp only [G, cos_sub]
  field_simp
  linear_combination cos t * sin_sq_add_cos_sq θ

/-- `q' = (G v_α + F v_β) / s` (equation (8.11)), second coordinate. -/
theorem hasDerivAt_Q2 {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Q2 θ) ((G θ t * sin (θ - t) - F θ t * sin t) / sin θ) t := by
  have h := (hasDerivAt_Y2 hs hc t).sub
    ((hasDerivAt_cos t).add ((hasDerivAt_sin t).const_mul (tan (θ / 2))))
  refine h.congr_deriv ?_
  rw [onePhaseArm_eq hs hc, onePhaseArm_eq hs hc, tan_half_eq hs]
  simp only [G, sin_sub]
  field_simp
  linear_combination sin t * sin_sq_add_cos_sq θ

/-! ## Values at the ends and symmetry -/

theorem G_self (θ : ℝ) : G θ θ = F θ 0 := by simp [G]

theorem G_sub (θ t : ℝ) : G θ (θ - t) = F θ t := by simp [G]

theorem F_sub (θ t : ℝ) : F θ (θ - t) = G θ t := rfl

theorem Q1_zero {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Q1 θ 0 = 0 := by
  simp [Q1, Y1_zero hs hc]

theorem Q2_zero {θ : ℝ} (hc : cos θ ≠ 0) : Q2 θ 0 = 0 := by
  simp [Q2, Y2_zero hc]

theorem Y2_self {θ : ℝ} (hc : cos θ ≠ 0) : Y2 θ θ = 1 := by
  simp [Y2, G_self, F_zero hc]

theorem Q2_self {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Q2 θ θ = 0 := by
  rw [Q2, Y2_self hc]
  linear_combination -(tan_half_mul_sin_add_cos hs)

theorem Q1_self {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Q1 θ θ = 2 * m θ := by
  rw [Q1, Y1, G_self, F_zero hc, m, tan_half_eq hs]
  simp only [sub_self, cos_zero, mul_one]
  field_simp
  linear_combination sin_sq_add_cos_sq θ

theorem Ca1_zero (θ : ℝ) : Ca1 θ 0 = 1 / sin θ := by
  simp only [Ca1, sub_zero, G, m, cos_zero, mul_one]
  ring

theorem Ca2_zero {θ : ℝ} (hs : sin θ ≠ 0) : Ca2 θ 0 = 0 := by
  simp [Ca2, div_self hs]

theorem Ca1_self {θ : ℝ} (hc : cos θ ≠ 0) : Ca1 θ θ = m θ + 1 / sin θ := by
  simp [Ca1, G_self, F_zero hc]

theorem Ca2_self {θ : ℝ} (hc : cos θ ≠ 0) : Ca2 θ θ = 1 := by
  simp [Ca2, G_self, F_zero hc]

theorem Y1_sub (θ t : ℝ) : Y1 θ (θ - t) = 2 * m θ - Y1 θ t := by
  simp only [Y1, F_sub, G_sub, sub_sub_cancel]
  ring

theorem Y2_sub (θ t : ℝ) : Y2 θ (θ - t) = Y2 θ t := by
  simp only [Y2, F_sub, G_sub, sub_sub_cancel]
  ring

theorem Q1_sub {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) : Q1 θ (θ - t) = 2 * m θ - Q1 θ t := by
  rw [Q1, Q1, Y1_sub, tan_half_eq hs]
  simp only [sin_sub, cos_sub]
  field_simp
  linear_combination cos t * sin_sq_add_cos_sq θ

theorem Q2_sub {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) : Q2 θ (θ - t) = Q2 θ t := by
  rw [Q2, Q2, Y2_sub, tan_half_eq hs]
  simp only [sin_sub, cos_sub]
  field_simp
  linear_combination (-sin t) * sin_sq_add_cos_sq θ

theorem Cb1_sub (θ t : ℝ) : Cb1 θ (θ - t) = 2 * m θ - Ca1 θ t := by
  simp only [Cb1, Ca1, F_sub, sub_sub_cancel]
  ring

theorem Cb2_sub (θ t : ℝ) : Cb2 θ (θ - t) = Ca2 θ t := by
  simp only [Cb2, Ca2, F_sub, sub_sub_cancel]
  ring

/-- Reflection in the axis `x = m` exchanges the two outer walls at times `t` and `θ - t`. -/
theorem bval_eq_aval (θ t x y : ℝ) : bval θ t x y = aval θ (θ - t) (2 * m θ - x) y := by
  simp only [bval, aval, Y1_sub, Y2_sub, sub_sub_cancel]
  ring

theorem aval_eq_bval (θ t x y : ℝ) : aval θ t x y = bval θ (θ - t) (2 * m θ - x) y := by
  rw [bval_eq_aval, sub_sub_cancel]
  ring_nf

/-! ## The sofa in coordinates -/

/-- The cap `K_θ` (translated): inside every outer wall, between the floor and the ceiling. -/
def InCap (θ x y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ 1 ∧ ∀ t ∈ Icc 0 θ, aval θ t x y ≤ 0 ∧ bval θ t x y ≤ 0

/-- The open wedge behind the two inner walls at time `t`. -/
def InWedge (θ t x y : ℝ) : Prop := aval θ t x y < -1 ∧ bval θ t x y < -1

/-- **The one-phase sofa is the cap minus the wedges** (`K_θ \ N(K_θ)`). -/
theorem mem_onePhaseSofa_iff {θ : ℝ} (h0 : 0 < θ) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ onePhaseSofa θ ↔ InCap θ (p 0) (p 1) ∧ ∀ t ∈ Icc 0 θ, ¬ InWedge θ t (p 0) (p 1) := by
  rw [onePhaseSofa, mem_sofaOfArm_iff hs, mem_firstArm]
  simp only [outerCorner_eq hs hc, Y2_self hc]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have ha0 : ∀ x y, aval θ 0 x y = x * sin θ + y * cos θ - 1 := fun x y => by
    rw [aval, Y1_zero hs hc, Y2_zero hc, sub_zero]
    linear_combination -(tan_half_mul_sin_add_cos hs)
  have hmem0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, h0.le⟩
  have hmemθ : θ ∈ Icc 0 θ := ⟨h0.le, le_rfl⟩
  constructor
  · rintro ⟨⟨_, hy0, hy1⟩, ⟨_, _, _⟩, h⟩
    refine ⟨⟨hy0, hy1, fun t ht => ⟨(h t ht).1, ?_⟩⟩, fun t ht hw => ?_⟩
    · have := (h t ht).2.1
      simpa [bval] using this
    · rcases (h t ht).2.2 with h' | h'
      · exact absurd hw.2 (by simp only [bval]; linarith)
      · exact absurd hw.1 (by simp only [aval]; linarith)
  · rintro ⟨⟨hy0, hy1, h⟩, hw⟩
    refine ⟨⟨?_, hy0, hy1⟩, ⟨by linarith, by linarith, ?_⟩, fun t ht => ⟨(h t ht).1, ?_, ?_⟩⟩
    · have := (h 0 hmem0).1
      rw [ha0] at this
      linarith
    · have := (h θ hmemθ).2
      simpa [bval, Y2_self hc] using this
    · have := (h t ht).2
      simpa [bval] using this
    · have := hw t ht
      simp only [InWedge, not_and_or, not_lt] at this
      rcases this with h' | h'
      · exact Or.inr (by simpa [aval] using h')
      · exact Or.inl (by simpa [bval] using h')

end OnePhase

end AngledSofa
