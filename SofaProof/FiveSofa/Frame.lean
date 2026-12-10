import SofaStatement.Tests

/-!
# The moving frame of a symmetric cap with an arbitrary arm length

Fix `θ` and a continuous arm length `f`, with `g(t) = f(θ - t)`.  Write `s = sin θ`,
`c = cos θ`, `τ = tan (θ / 2)`, `F = (f - τ) / s`, `G = (g - τ) / s` (Section 10.1).  The wall
frames are

  `u_α = (sin (θ - t), cos (θ - t))`, `v_α = (-cos (θ - t), sin (θ - t))`,
  `u_β = (-sin t, cos t)`, `v_β = (-cos t, -sin t)`.

In coordinates we use the outer corner `y = outerCorner θ f` (`Y1`, `Y2`), the inner corner
`q = y - w` (`Q1`, `Q2`), the contact points `c_α = y - f v_α` (`Ca1`, `Ca2`) and
`c_β = y + g v_β` (`Cb1`, `Cb2`), and the offset curves `E_B = c_α - u_α` (`EB1`, `EB2`) and
`E_D = c_β - u_β` (`ED1`, `ED2`) of Definition 10.2.3.  The signed distances to the two outer
walls at time `t` are `aval` and `bval`; the cap is `InCap` and the open wedge behind the inner
walls is `InWedge`.

Everything here holds for every continuous `f`: the identities `q' = G v_α + F v_β`
(equation (10.1)), the values of the walls at the curves, the reflection symmetry
`t ↦ θ - t`, `x ↦ M - x`, and the description of `sofaOfArm θ f` as the cap minus the wedges.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set MeasureTheory

section Defs

variable (θ : ℝ) (f : ℝ → ℝ)

/-- The abscissa of the outer corner. -/
def Y1 (t : ℝ) : ℝ := outerCorner θ f t 0

/-- The height of the outer corner. -/
def Y2 (t : ℝ) : ℝ := outerCorner θ f t 1

/-- The inner corner `q = y - w`, `w = (τ cos t - sin t, cos t + τ sin t)`. -/
def Q1 (t : ℝ) : ℝ := Y1 θ f t - (tan (θ / 2) * cos t - sin t)

def Q2 (t : ℝ) : ℝ := Y2 θ f t - (cos t + tan (θ / 2) * sin t)

/-- The contact point `c_α = y - f v_α`. -/
def Ca1 (t : ℝ) : ℝ := Y1 θ f t + f t * cos (θ - t)

def Ca2 (t : ℝ) : ℝ := Y2 θ f t - f t * sin (θ - t)

/-- The contact point `c_β = y + g v_β`. -/
def Cb1 (t : ℝ) : ℝ := Y1 θ f t - f (θ - t) * cos t

def Cb2 (t : ℝ) : ℝ := Y2 θ f t - f (θ - t) * sin t

/-- The offset curve `E_B = c_α - u_α` (Definition 10.2.3). -/
def EB1 (t : ℝ) : ℝ := Ca1 θ f t - sin (θ - t)

def EB2 (t : ℝ) : ℝ := Ca2 θ f t - cos (θ - t)

/-- The offset curve `E_D = c_β - u_β` (Definition 10.2.3). -/
def ED1 (t : ℝ) : ℝ := Cb1 θ f t + sin t

def ED2 (t : ℝ) : ℝ := Cb2 θ f t - cos t

/-- `(p - y(t)) · u_α(t)`. -/
def aval (t x y : ℝ) : ℝ := (x - Y1 θ f t) * sin (θ - t) + (y - Y2 θ f t) * cos (θ - t)

/-- `(p - y(t)) · u_β(t)`. -/
def bval (t x y : ℝ) : ℝ := -((x - Y1 θ f t) * sin t) + (y - Y2 θ f t) * cos t

/-- The cap: between floor and ceiling and inside every outer wall. -/
def InCap (x y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ 1 ∧ ∀ t ∈ Icc 0 θ, aval θ f t x y ≤ 0 ∧ bval θ f t x y ≤ 0

/-- The open wedge behind the two inner walls at time `t`. -/
def InWedge (t x y : ℝ) : Prop := aval θ f t x y < -1 ∧ bval θ f t x y < -1

/-- `F = (f - τ) / s`. -/
def Fa (t : ℝ) : ℝ := (f t - tan (θ / 2)) / sin θ

/-- `G = (g - τ) / s`. -/
def Ga (t : ℝ) : ℝ := (f (θ - t) - tan (θ / 2)) / sin θ

/-- The reflection constant `M = y₁(0) + y₁(θ)`: the axis of symmetry is `x = M / 2`. -/
def Mid : ℝ := Y1 θ f 0 + Y1 θ f θ

/-- The cap as a set. -/
def cap : Set (EuclideanSpace ℝ (Fin 2)) := {p | InCap θ f (p 0) (p 1)}

end Defs

section General

variable {θ : ℝ} {f : ℝ → ℝ}

theorem Ga_eq (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : Ga θ f t = Fa θ f (θ - t) := rfl

theorem tau_eq (hs : sin θ ≠ 0) : tan (θ / 2) * sin θ = 1 - cos θ := by
  rw [tan_half_eq hs]; field_simp

theorem tau_one_add (hs : sin θ ≠ 0) : tan (θ / 2) * (1 + cos θ) = sin θ := by
  rw [tan_half_eq hs]; field_simp
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq θ

theorem Y1_zero (θ : ℝ) (f : ℝ → ℝ) : Y1 θ f 0 = tan (θ / 2) := by
  simp [Y1, outerCorner_zero]

theorem Y2_zero (θ : ℝ) (f : ℝ → ℝ) : Y2 θ f 0 = 1 := by
  simp [Y2, outerCorner_zero]

theorem Y2_self (hf : Continuous f) : Y2 θ f θ = 1 :=
  outerCorner_self_apply_one (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem hasDerivAt_Y1 (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Y1 θ f) (-(f (θ - t) * cos (θ - t) + f t * cos t) / sin θ) t :=
  hasDerivAt_outerCorner_fst θ hf t

theorem hasDerivAt_Y2 (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Y2 θ f) ((f (θ - t) * sin (θ - t) - f t * sin t) / sin θ) t :=
  hasDerivAt_outerCorner_snd θ hf t

theorem continuous_Y1 (hf : Continuous f) : Continuous (Y1 θ f) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Y1 hf t).continuousAt

theorem continuous_Y2 (hf : Continuous f) : Continuous (Y2 θ f) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Y2 hf t).continuousAt

theorem continuous_Q1 (hf : Continuous f) : Continuous (Q1 θ f) := by
  have := continuous_Y1 (θ := θ) hf; unfold Q1; fun_prop

theorem continuous_Q2 (hf : Continuous f) : Continuous (Q2 θ f) := by
  have := continuous_Y2 (θ := θ) hf; unfold Q2; fun_prop

theorem continuous_Ca1 (hf : Continuous f) : Continuous (Ca1 θ f) := by
  have := continuous_Y1 (θ := θ) hf; unfold Ca1; fun_prop

theorem continuous_Ca2 (hf : Continuous f) : Continuous (Ca2 θ f) := by
  have := continuous_Y2 (θ := θ) hf; unfold Ca2; fun_prop

theorem continuous_Cb1 (hf : Continuous f) : Continuous (Cb1 θ f) := by
  have := continuous_Y1 (θ := θ) hf; unfold Cb1; fun_prop

theorem continuous_Cb2 (hf : Continuous f) : Continuous (Cb2 θ f) := by
  have := continuous_Y2 (θ := θ) hf; unfold Cb2; fun_prop

theorem continuous_EB1 (hf : Continuous f) : Continuous (EB1 θ f) := by
  have := continuous_Ca1 (θ := θ) hf; unfold EB1; fun_prop

theorem continuous_EB2 (hf : Continuous f) : Continuous (EB2 θ f) := by
  have := continuous_Ca2 (θ := θ) hf; unfold EB2; fun_prop

theorem continuous_ED1 (hf : Continuous f) : Continuous (ED1 θ f) := by
  have := continuous_Cb1 (θ := θ) hf; unfold ED1; fun_prop

theorem continuous_ED2 (hf : Continuous f) : Continuous (ED2 θ f) := by
  have := continuous_Cb2 (θ := θ) hf; unfold ED2; fun_prop

theorem continuous_Fa (hf : Continuous f) : Continuous (Fa θ f) := by
  unfold Fa; fun_prop

theorem continuous_Ga (hf : Continuous f) : Continuous (Ga θ f) := by
  unfold Ga; fun_prop

/-- **The velocity of the inner corner**, `q' = G v_α + F v_β` (equation (10.1)). -/
theorem hasDerivAt_Q1 (hs : sin θ ≠ 0) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Q1 θ f) (-(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t) t := by
  have h := (hasDerivAt_Y1 (θ := θ) hf t).sub
    (((hasDerivAt_cos t).const_mul (tan (θ / 2))).sub (hasDerivAt_sin t))
  refine h.congr_deriv ?_
  simp only [Ga, Fa, cos_sub, tan_half_eq hs]
  field_simp
  linear_combination (cos t) * sin_sq_add_cos_sq θ

theorem hasDerivAt_Q2 (hs : sin θ ≠ 0) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Q2 θ f) (Ga θ f t * sin (θ - t) - Fa θ f t * sin t) t := by
  have h := (hasDerivAt_Y2 (θ := θ) hf t).sub
    ((hasDerivAt_cos t).add ((hasDerivAt_sin t).const_mul (tan (θ / 2))))
  refine h.congr_deriv ?_
  simp only [Ga, Fa, sin_sub, tan_half_eq hs]
  field_simp
  linear_combination (sin t) * sin_sq_add_cos_sq θ

/-! ### The walls at the curves -/

theorem aval_sub (θ : ℝ) (f : ℝ → ℝ) (t x y x' y' : ℝ) :
    aval θ f t x y = aval θ f t x' y' + (x - x') * sin (θ - t) + (y - y') * cos (θ - t) := by
  simp only [aval]; ring

theorem bval_sub (θ : ℝ) (f : ℝ → ℝ) (t x y x' y' : ℝ) :
    bval θ f t x y = bval θ f t x' y' - (x - x') * sin t + (y - y') * cos t := by
  simp only [bval]; ring

theorem aval_Q_self (hs : sin θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    aval θ f t (Q1 θ f t) (Q2 θ f t) = -1 := by
  have h := tau_eq hs
  simp only [aval, Q1, Q2, sin_sub, cos_sub]
  linear_combination (-1 : ℝ) * h + (-cos θ - tan (θ / 2) * sin θ) * sin_sq_add_cos_sq t

theorem bval_Q_self (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : bval θ f t (Q1 θ f t) (Q2 θ f t) = -1 := by
  simp only [bval, Q1, Q2]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq t

theorem aval_Ca_self (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : aval θ f t (Ca1 θ f t) (Ca2 θ f t) = 0 := by
  simp only [aval, Ca1, Ca2]; ring

theorem bval_Cb_self (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : bval θ f t (Cb1 θ f t) (Cb2 θ f t) = 0 := by
  simp only [bval, Cb1, Cb2]; ring

theorem aval_EB_self (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    aval θ f t (EB1 θ f t) (EB2 θ f t) = -1 := by
  simp only [aval, EB1, EB2, Ca1, Ca2]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq (θ - t)

theorem bval_ED_self (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    bval θ f t (ED1 θ f t) (ED2 θ f t) = -1 := by
  simp only [bval, ED1, ED2, Cb1, Cb2]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq t

/-- `E_D = q + s G v_β`, so the `α`-wall value at `E_D(t)` is `-1 - s² G(t)`. -/
theorem aval_ED_self (hs : sin θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    aval θ f t (ED1 θ f t) (ED2 θ f t) = -1 - (f (θ - t) - tan (θ / 2)) * sin θ := by
  have h := tau_eq hs
  simp only [aval, ED1, ED2, Cb1, Cb2, sin_sub, cos_sub]
  linear_combination (-1 : ℝ) * h + (-cos θ - f (θ - t) * sin θ) * sin_sq_add_cos_sq t

/-- `E_B = q - s F v_α`, so the `β`-wall value at `E_B(t)` is `-1 - s² F(t)`. -/
theorem bval_EB_self (hs : sin θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    bval θ f t (EB1 θ f t) (EB2 θ f t) = -1 - (f t - tan (θ / 2)) * sin θ := by
  have h := tau_eq hs
  simp only [bval, EB1, EB2, Ca1, Ca2, sin_sub, cos_sub]
  linear_combination (-1 : ℝ) * h + (-cos θ - f t * sin θ) * sin_sq_add_cos_sq t

/-! ### Reflection symmetry -/

theorem Y1_sub (hf : Continuous f) (t : ℝ) : Y1 θ f (θ - t) = Mid θ f - Y1 θ f t := by
  have key : ∀ t, HasDerivAt (fun t => Y1 θ f (θ - t) + Y1 θ f t) 0 t := fun t => by
    have h := ((hasDerivAt_Y1 (θ := θ) hf (θ - t)).comp_const_sub θ t).add
      (hasDerivAt_Y1 (θ := θ) hf t)
    refine h.congr_deriv ?_
    rw [sub_sub_cancel]; ring
  have := is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt)
    (fun t => (key t).deriv) t 0
  simp only [sub_zero] at this
  rw [Mid]; linarith

theorem Y2_sub (hf : Continuous f) (t : ℝ) : Y2 θ f (θ - t) = Y2 θ f t := by
  have key : ∀ t, HasDerivAt (fun t => Y2 θ f (θ - t) - Y2 θ f t) 0 t := fun t => by
    have h := ((hasDerivAt_Y2 (θ := θ) hf (θ - t)).comp_const_sub θ t).sub
      (hasDerivAt_Y2 (θ := θ) hf t)
    refine h.congr_deriv ?_
    rw [sub_sub_cancel]; ring
  have := is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt)
    (fun t => (key t).deriv) t 0
  simp only [sub_zero, Y2_self hf, Y2_zero] at this
  linarith

theorem Q1_sub (hs : sin θ ≠ 0) (hf : Continuous f) (t : ℝ) :
    Q1 θ f (θ - t) = Mid θ f - Q1 θ f t := by
  have h := tau_eq hs
  have h2 := tau_one_add hs
  simp only [Q1, Y1_sub hf, cos_sub, sin_sub]
  linear_combination (-cos t) * h2 - sin t * h

theorem Q2_sub (hs : sin θ ≠ 0) (hf : Continuous f) (t : ℝ) : Q2 θ f (θ - t) = Q2 θ f t := by
  have h := tau_eq hs
  have h2 := tau_one_add hs
  simp only [Q2, Y2_sub hf, cos_sub, sin_sub]
  linear_combination (-cos t) * h + sin t * h2

theorem Cb1_eq (hf : Continuous f) (t : ℝ) : Cb1 θ f t = Mid θ f - Ca1 θ f (θ - t) := by
  simp only [Cb1, Ca1, Y1_sub hf, sub_sub_cancel]; ring

theorem Cb2_eq (hf : Continuous f) (t : ℝ) : Cb2 θ f t = Ca2 θ f (θ - t) := by
  simp only [Cb2, Ca2, Y2_sub hf, sub_sub_cancel]

theorem ED1_eq (hf : Continuous f) (t : ℝ) : ED1 θ f t = Mid θ f - EB1 θ f (θ - t) := by
  simp only [ED1, EB1, Cb1_eq hf, sub_sub_cancel]; ring

theorem ED2_eq (hf : Continuous f) (t : ℝ) : ED2 θ f t = EB2 θ f (θ - t) := by
  simp only [ED2, EB2, Cb2_eq hf, sub_sub_cancel]

/-- The reflection exchanges the two walls. -/
theorem bval_eq_aval (hf : Continuous f) (t x y : ℝ) :
    bval θ f t x y = aval θ f (θ - t) (Mid θ f - x) y := by
  simp only [bval, aval, Y1_sub hf, Y2_sub hf, sub_sub_cancel]; ring

theorem aval_eq_bval (hf : Continuous f) (t x y : ℝ) :
    aval θ f t x y = bval θ f (θ - t) (Mid θ f - x) y := by
  rw [bval_eq_aval hf, sub_sub_cancel, sub_sub_cancel]

/-! ### The sofa as the cap minus the wedges -/

/-- **The sofa with arm length `f` is the cap minus the wedges** (`K \ N(K)`), for every
continuous `f`. -/
theorem mem_sofaOfArm_iff' (h0 : 0 < θ) (hs : sin θ ≠ 0) (hf : Continuous f)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sofaOfArm θ f ↔ InCap θ f (p 0) (p 1) ∧ ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t (p 0) (p 1) := by
  have e1 : outerCorner θ f θ 1 = 1 := Y2_self hf
  rw [mem_sofaOfArm_iff hs, mem_firstArm, e1]
  have ha0 : ∀ x y, aval θ f 0 x y = x * sin θ + y * cos θ - 1 := fun x y => by
    rw [aval, Y1_zero, Y2_zero, sub_zero]
    linear_combination -(tan_half_mul_sin_add_cos hs)
  have hmem0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, h0.le⟩
  have hmemθ : θ ∈ Icc 0 θ := ⟨h0.le, le_rfl⟩
  constructor
  · rintro ⟨⟨_, hy0, hy1⟩, ⟨_, _, _⟩, h⟩
    refine ⟨⟨hy0, hy1, fun t ht => ⟨(h t ht).1, (h t ht).2.1⟩⟩, fun t ht hw => ?_⟩
    rcases (h t ht).2.2 with h' | h'
    · exact absurd hw.2 (not_lt.mpr h')
    · exact absurd hw.1 (not_lt.mpr h')
  · rintro ⟨⟨hy0, hy1, h⟩, hw⟩
    refine ⟨⟨?_, hy0, hy1⟩, ⟨by linarith, by linarith, ?_⟩, fun t ht => ⟨(h t ht).1, (h t ht).2, ?_⟩⟩
    · have := (h 0 hmem0).1
      rw [ha0] at this
      linarith
    · have := (h θ hmemθ).2
      simp only [bval, Y1, Y2, e1] at this
      exact this
    · have := hw t ht
      simp only [InWedge, not_and_or, not_lt] at this
      rcases this with h' | h'
      · exact Or.inr h'
      · exact Or.inl h'

/-! ### The cap is convex -/

theorem aval_combo (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) {a b : ℝ} (hab : a + b = 1) (x y x' y' : ℝ) :
    aval θ f t (a * x + b * x') (a * y + b * y') = a * aval θ f t x y + b * aval θ f t x' y' := by
  simp only [aval]
  linear_combination (sin (θ - t) * Y1 θ f t + cos (θ - t) * Y2 θ f t) * hab

theorem bval_combo (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) {a b : ℝ} (hab : a + b = 1) (x y x' y' : ℝ) :
    bval θ f t (a * x + b * x') (a * y + b * y') = a * bval θ f t x y + b * bval θ f t x' y' := by
  simp only [bval]
  linear_combination (-(sin t * Y1 θ f t) + cos t * Y2 θ f t) * hab

theorem inCap_combo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {x y x' y' : ℝ}
    (h : InCap θ f x y) (h' : InCap θ f x' y') : InCap θ f (a * x + b * x') (a * y + b * y') := by
  obtain ⟨hy0, hy1, hw⟩ := h
  obtain ⟨hy0', hy1', hw'⟩ := h'
  refine ⟨by positivity, by nlinarith, fun t ht => ⟨?_, ?_⟩⟩
  · rw [aval_combo θ f t hab]
    nlinarith [mul_nonneg ha (neg_nonneg.mpr (hw t ht).1),
      mul_nonneg hb (neg_nonneg.mpr (hw' t ht).1)]
  · rw [bval_combo θ f t hab]
    nlinarith [mul_nonneg ha (neg_nonneg.mpr (hw t ht).2),
      mul_nonneg hb (neg_nonneg.mpr (hw' t ht).2)]

theorem convex_cap (θ : ℝ) (f : ℝ → ℝ) : Convex ℝ (cap θ f) := by
  intro p hp p' hp' a b ha hb hab
  simp only [cap, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hp' ⊢
  exact inCap_combo ha hb hab hp hp'

theorem isClosed_cap (θ : ℝ) (f : ℝ → ℝ) : IsClosed (cap θ f) := by
  have : cap θ f = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1} ∩ {p | p 1 ≤ 1} ∩
      ⋂ t ∈ Icc 0 θ, ({p | aval θ f t (p 0) (p 1) ≤ 0} ∩ {p | bval θ f t (p 0) (p 1) ≤ 0}) := by
    ext p; simp [cap, InCap, and_assoc]
  rw [this]
  refine ((isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_biInter fun t _ => (isClosed_le ?_ continuous_const).inter
      (isClosed_le ?_ continuous_const))
  · unfold aval; fun_prop
  · unfold bval; fun_prop

theorem trig_sep₁ (θ p r : ℝ) :
    sin (θ - r) * sin (p + r) - sin r * sin (θ - (p + r)) = sin θ * sin p := by
  simp only [sin_sub, sin_add, cos_add]
  linear_combination (sin θ * sin p) * sin_sq_add_cos_sq r

theorem trig_sep₂ (θ p r : ℝ) :
    sin (θ - r) * cos (p + r) + sin r * cos (θ - (p + r)) = sin θ * cos p := by
  simp only [sin_sub, sin_add, cos_add, cos_sub]
  linear_combination (sin θ * cos p) * sin_sq_add_cos_sq r

/-! ### Wedges in the acute range -/

section Acute

variable (h0 : 0 < θ) (h1 : θ < π / 2)
include h0 h1

theorem sin_pos' : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])

theorem cos_pos' : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩

theorem cos_pos_of_mem {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩

theorem cos_sub_pos_of_mem {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 < cos (θ - t) :=
  cos_pos_of_mem_Ioo ⟨by linarith [ht.2, pi_pos], by linarith [ht.1]⟩

theorem sin_nonneg_of_mem {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ sin t :=
  sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])

theorem sin_sub_nonneg_of_mem {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ sin (θ - t) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1, pi_pos])

/-- Moving a point up never moves it into a wedge. -/
theorem not_inWedge_up {t x y h : ℝ} (ht : t ∈ Icc 0 θ) (hh : 0 ≤ h)
    (hw : ¬ InWedge θ f t x y) : ¬ InWedge θ f t x (y + h) := by
  rintro ⟨ha, hb⟩
  apply hw
  have h2 := (cos_sub_pos_of_mem h0 h1 ht).le
  have h3 := (cos_pos_of_mem h0 h1 ht).le
  have e1 := aval_sub θ f t x (y + h) x y
  have e2 := bval_sub θ f t x (y + h) x y
  constructor <;> nlinarith [mul_nonneg hh h2, mul_nonneg hh h3]

/-- Moving a point of the cap down, above the floor, keeps it in the cap. -/
theorem inCap_down {x y y' : ℝ} (hy' : 0 ≤ y') (hyy : y' ≤ y) (hc : InCap θ f x y) :
    InCap θ f x y' := by
  obtain ⟨-, hy1, hw⟩ := hc
  refine ⟨hy', hyy.trans hy1, fun t ht => ⟨?_, ?_⟩⟩
  · have := (hw t ht).1
    have e := aval_sub θ f t x y' x y
    nlinarith [mul_nonneg (sub_nonneg.mpr hyy) (cos_sub_pos_of_mem h0 h1 ht).le]
  · have := (hw t ht).2
    have e := bval_sub θ f t x y' x y
    nlinarith [mul_nonneg (sub_nonneg.mpr hyy) (cos_pos_of_mem h0 h1 ht).le]

theorem aval_le_aval {t x y x' y' : ℝ} (ht : t ∈ Icc 0 θ) (hx : x ≤ x') (hy : y ≤ y') :
    aval θ f t x y ≤ aval θ f t x' y' := by
  have e := aval_sub θ f t x' y' x y
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sin_sub_nonneg_of_mem h0 h1 ht),
    mul_nonneg (sub_nonneg.mpr hy) (cos_sub_pos_of_mem h0 h1 ht).le]

theorem bval_le_bval {t x y x' y' : ℝ} (ht : t ∈ Icc 0 θ) (hx : x' ≤ x) (hy : y ≤ y') :
    bval θ f t x y ≤ bval θ f t x' y' := by
  have e := bval_sub θ f t x' y' x y
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sin_nonneg_of_mem h0 h1 ht),
    mul_nonneg (sub_nonneg.mpr hy) (cos_pos_of_mem h0 h1 ht).le]

/-- A point directly below the apex `q(t)` lies in the open wedge. -/
theorem inWedge_below_Q {t y : ℝ} (ht : t ∈ Icc 0 θ) (hy : y < Q2 θ f t) :
    InWedge θ f t (Q1 θ f t) y := by
  have hs := (sin_pos' h0 h1).ne'
  have e1 := aval_sub θ f t (Q1 θ f t) y (Q1 θ f t) (Q2 θ f t)
  have e2 := bval_sub θ f t (Q1 θ f t) y (Q1 θ f t) (Q2 θ f t)
  rw [aval_Q_self hs] at e1
  rw [bval_Q_self] at e2
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hy) (cos_sub_pos_of_mem h0 h1 ht)]
  · nlinarith [mul_pos (sub_pos.mpr hy) (cos_pos_of_mem h0 h1 ht)]

/-- A point directly below `E_D(t)` lies in the open wedge at `t` when `g(t) > τ`. -/
theorem inWedge_below_ED {t y : ℝ} (ht : t ∈ Icc 0 θ) (hg : tan (θ / 2) < f (θ - t))
    (hy : y < ED2 θ f t) : InWedge θ f t (ED1 θ f t) y := by
  have hs := sin_pos' h0 h1
  have e1 := aval_sub θ f t (ED1 θ f t) y (ED1 θ f t) (ED2 θ f t)
  have e2 := bval_sub θ f t (ED1 θ f t) y (ED1 θ f t) (ED2 θ f t)
  rw [aval_ED_self hs.ne'] at e1
  rw [bval_ED_self] at e2
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hy) (cos_sub_pos_of_mem h0 h1 ht),
      mul_pos (sub_pos.mpr hg) hs]
  · nlinarith [mul_pos (sub_pos.mpr hy) (cos_pos_of_mem h0 h1 ht)]

/-- A point directly below `E_B(t)` lies in the open wedge at `t` when `f(t) > τ`. -/
theorem inWedge_below_EB {t y : ℝ} (ht : t ∈ Icc 0 θ) (hg : tan (θ / 2) < f t)
    (hy : y < EB2 θ f t) : InWedge θ f t (EB1 θ f t) y := by
  have hs := sin_pos' h0 h1
  have e1 := aval_sub θ f t (EB1 θ f t) y (EB1 θ f t) (EB2 θ f t)
  have e2 := bval_sub θ f t (EB1 θ f t) y (EB1 θ f t) (EB2 θ f t)
  rw [aval_EB_self] at e1
  rw [bval_EB_self hs.ne'] at e2
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hy) (cos_sub_pos_of_mem h0 h1 ht)]
  · nlinarith [mul_pos (sub_pos.mpr hy) (cos_pos_of_mem h0 h1 ht),
      mul_pos (sub_pos.mpr hg) hs]

/-- **A wall normal between the two wall normals separates the wedge from its apex**: for
`t ≤ t' ≤ θ`, `u_α(t')` is a positive combination of `u_α(t)` and `u_β(t)`, so every point
of the open wedge at `t` has smaller projection on `u_α(t')` than the apex `q(t)`. -/
theorem inWedge_sep {t t' x y : ℝ} (ht : t ∈ Icc 0 θ) (ht' : t' ∈ Icc t θ)
    (hw : InWedge θ f t x y) :
    (x - Q1 θ f t) * sin (θ - t') + (y - Q2 θ f t) * cos (θ - t') < 0 := by
  have hs := sin_pos' h0 h1
  obtain ⟨ha, hb⟩ := hw
  have e1 := aval_sub θ f t x y (Q1 θ f t) (Q2 θ f t)
  have e2 := bval_sub θ f t x y (Q1 θ f t) (Q2 θ f t)
  rw [aval_Q_self hs.ne'] at e1
  rw [bval_Q_self] at e2
  set A := (x - Q1 θ f t) * sin (θ - t) + (y - Q2 θ f t) * cos (θ - t)
  set B := -((x - Q1 θ f t) * sin t) + (y - Q2 θ f t) * cos t
  have hA : A < 0 := by linarith
  have hB : B < 0 := by linarith
  have key : sin θ * ((x - Q1 θ f t) * sin (θ - t') + (y - Q2 θ f t) * cos (θ - t')) =
      sin (θ - t' + t) * A + sin (t' - t) * B := by
    have i1 := trig_sep₁ θ (θ - t') (t' - t)
    have i2 := trig_sep₂ θ (θ - t') (t' - t)
    rw [show θ - (t' - t) = θ - t' + t by ring, show θ - t' + (t' - t) = θ - t by ring,
      show θ - (θ - t) = t by ring] at i1 i2
    simp only [A, B]
    linear_combination (-(x - Q1 θ f t)) * i1 - (y - Q2 θ f t) * i2
  have hl : 0 ≤ sin (θ - t' + t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht'.2, ht.1]) (by linarith [ht'.1, ht.2, pi_pos])
  rcases eq_or_lt_of_le ht'.1 with e | e
  · rw [← e]; exact hA
  · have hm : 0 < sin (t' - t) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht'.2, ht.1, pi_pos])
    have : sin θ * ((x - Q1 θ f t) * sin (θ - t') + (y - Q2 θ f t) * cos (θ - t')) < 0 := by
      rw [key]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hl hA.le, mul_neg_of_pos_of_neg hm hB]
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hs.le hc]

end Acute

end General

end FiveSofa

end AngledSofa
