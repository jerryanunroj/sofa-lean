import SofaProof.Obtuse.PatternII.Caps
import SofaProof.Acute.Interfaces

/-!
# Lemma 17.5.2 (The contribution of the tip)

Homogeneous `C²` data `d = (a, b)` on `[0, b*]` (Section 17.5) give the outer corner
`y = (a v₂ − b v₁)/s`, the contacts `A = a e₁ + a′ v₁ = y + f v₁` and `C = b e₂ + b′ v₂ = y − g v₂`,
and the arm lengths `f = e₁ · y′`, `g = −e₂ · y′`. Here `γ = π − θ`, `s = sin θ`, and the
frames `e1`, `e2`, `v1`, `v2` are those of Section 17.1.

**Lemma 17.5.2.** Suppose `b(0) = a(b*) = 0`. Join `C(b*)` to `A(0)` through the intersection
`V` of their supporting lines `{e₂(b*) · z = b(b*)}` and `{e₁(0) · z = a(0)}`. Close the other
ends through the origin, so that the three arcs `y`, `C` and `A` are traversed in increasing
time. Their total signed area, joins included, is
`3 J(y) − ½ ∫₀^{b*} (f² + g²) dt + ½ V × (y(0) − y(b*))`.

Here `J(x) = ½ ∫ x × x′` (`curveJ`, Definition 8.1.1). A straight join from `p` to `q` has
signed area `½ p × q` (`segJ`; see `curveJ_segment`).

## Conventions

* The data are taken to be `C²` on all of `ℝ` (`ContDiff ℝ 2`). A `C²` function on `[0, b*]`
  extends to a `C²` function on `ℝ`, and both sides of the identity depend only on the values
  of `a, a′, a″, b, b′, b″` on `[0, b*]`. So this costs nothing.
* The identity holds for every `b*` and every `θ` with `sin θ ≠ 0`. The paper's restriction
  `0 < b* ≤ γ` is not needed. `V` is any point on both supporting lines. When the two lines
  are not parallel, this is their intersection.

## Main results

* `AngledSofa.Obtuse.Tip.lem1752`: **Lemma 17.5.2**.
* `AngledSofa.Obtuse.Tip.curveJ_segment`: a straight segment from `p` to `q` has
  `J = ½ p × q`.
-/

noncomputable section

namespace AngledSofa.Obtuse.Tip

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace

/-! ## The curves of homogeneous data -/

/-- The outer corner `y = (a v₂ − b v₁)/s`, from values. -/
def yv (θ t A0 B0 : ℝ) : ℝ² := (sin θ)⁻¹ • (A0 • v2 t - B0 • v1 θ t)

/-- The contact `A = a e₁ + a′ v₁`, from values. -/
def Av (θ t A0 A1 : ℝ) : ℝ² := A0 • e1 θ t + A1 • v1 θ t

/-- The contact `C = b e₂ + b′ v₂`, from values. -/
def Cv (t B0 B1 : ℝ) : ℝ² := B0 • e2 t + B1 • v2 t

/-- The velocity of `y`, from values. -/
def Dyv (θ t A0 A1 B0 B1 : ℝ) : ℝ² :=
  (sin θ)⁻¹ • ((A0 • -e2 t + A1 • v2 t) - (B0 • -e1 θ t + B1 • v1 θ t))

/-- The velocity `A′ = (a + a″) v₁` of `A`, from values. -/
def DAv (θ t A0 A1 A2 : ℝ) : ℝ² := (A0 • v1 θ t + A1 • e1 θ t) + (A1 • -e1 θ t + A2 • v1 θ t)

/-- The velocity `C′ = (b + b″) v₂` of `C`, from values. -/
def DCv (t B0 B1 B2 : ℝ) : ℝ² := (B0 • v2 t + B1 • e2 t) + (B1 • -e2 t + B2 • v2 t)

variable (θ : ℝ) (a b : ℝ → ℝ)

/-- The outer corner `y(t) = (a(t) v₂(t) − b(t) v₁(t))/s` of homogeneous data. -/
def yH (t : ℝ) : ℝ² := yv θ t (a t) (b t)

/-- The contact `A(t) = a(t) e₁(t) + a′(t) v₁(t)` on wall 1. -/
def AH (t : ℝ) : ℝ² := Av θ t (a t) (deriv a t)

/-- The contact `C(t) = b(t) e₂(t) + b′(t) v₂(t)` on wall 2. -/
def CH (t : ℝ) : ℝ² := Cv t (b t) (deriv b t)

/-- The arm length `f = e₁ · y′` (17.2). -/
def fH (t : ℝ) : ℝ := ⟪deriv (yH θ a b) t, e1 θ t⟫

/-- The arm length `g = −e₂ · y′` (17.2). -/
def gH (t : ℝ) : ℝ := -⟪deriv (yH θ a b) t, e2 t⟫

/-- The signed area `½ p × q` of the straight join from `p` to `q`. -/
def segJ (p q : ℝ²) : ℝ := (1 / 2) * cross p q

/-! ## Frames -/

theorem e1_zero (θ t : ℝ) : e1 θ t 0 = sin θ * cos t + cos θ * sin t := by
  simp only [e1, u, vec_coord_zero]
  rw [show π / 2 - (π - θ) + t = θ + t - π / 2 by ring, cos_sub_pi_div_two, sin_add]

theorem e1_one (θ t : ℝ) : e1 θ t 1 = -(cos θ * cos t - sin θ * sin t) := by
  simp only [e1, u, vec_coord_one]
  rw [show π / 2 - (π - θ) + t = θ + t - π / 2 by ring, sin_sub_pi_div_two, cos_add]

theorem v1_zero (θ t : ℝ) : v1 θ t 0 = cos θ * cos t - sin θ * sin t := by
  simp only [v1, u, vec_coord_zero, cos_add]

theorem v1_one (θ t : ℝ) : v1 θ t 1 = sin θ * cos t + cos θ * sin t := by
  simp only [v1, u, vec_coord_one, sin_add]

theorem e2_zero (t : ℝ) : e2 t 0 = sin t := by
  simp only [e2, u, vec_coord_zero, cos_sub_pi_div_two]

theorem e2_one (t : ℝ) : e2 t 1 = -cos t := by
  simp only [e2, u, vec_coord_one, sin_sub_pi_div_two]

theorem v2_zero (t : ℝ) : v2 t 0 = cos t := by simp only [v2, u, vec_coord_zero]

theorem v2_one (t : ℝ) : v2 t 1 = sin t := by simp only [v2, u, vec_coord_one]

theorem hasDerivAt_e1 (θ t : ℝ) : HasDerivAt (e1 θ) (v1 θ t) t := by
  have h := (hasDerivAt_u (π / 2 - (π - θ) + t)).scomp t
    ((hasDerivAt_id' t).const_add (π / 2 - (π - θ)))
  have e : (1 : ℝ) • v (π / 2 - (π - θ) + t) = v1 θ t := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, v1_zero, PiLp.smul_apply, v_coord_zero, smul_eq_mul,
        one_mul]
      rw [show π / 2 - (π - θ) + t = θ + t - π / 2 by ring, sin_sub_pi_div_two, cos_add]; ring
    · simp only [Fin.mk_one, Fin.isValue, v1_one, PiLp.smul_apply, v_coord_one, smul_eq_mul,
        one_mul]
      rw [show π / 2 - (π - θ) + t = θ + t - π / 2 by ring, cos_sub_pi_div_two, sin_add]
  rw [e] at h
  exact h

theorem hasDerivAt_v1 (θ t : ℝ) : HasDerivAt (v1 θ) (-e1 θ t) t := by
  have h := (hasDerivAt_u (θ + t)).scomp t ((hasDerivAt_id' t).const_add θ)
  have e : (1 : ℝ) • v (θ + t) = -e1 θ t := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.neg_apply, e1_zero, PiLp.smul_apply,
        v_coord_zero, smul_eq_mul, one_mul, sin_add]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.neg_apply, e1_one, PiLp.smul_apply, v_coord_one,
        smul_eq_mul, one_mul, cos_add]; ring
  rw [e] at h
  exact h

theorem hasDerivAt_e2 (t : ℝ) : HasDerivAt e2 (v2 t) t := by
  have h := (hasDerivAt_u (t - π / 2)).scomp t ((hasDerivAt_id' t).sub_const (π / 2))
  have e : (1 : ℝ) • v (t - π / 2) = v2 t := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, v2_zero, PiLp.smul_apply, v_coord_zero, smul_eq_mul,
        one_mul, sin_sub_pi_div_two]; ring
    · simp only [Fin.mk_one, Fin.isValue, v2_one, PiLp.smul_apply, v_coord_one, smul_eq_mul,
        one_mul, cos_sub_pi_div_two]
  rw [e] at h
  exact h

theorem hasDerivAt_v2 (t : ℝ) : HasDerivAt v2 (-e2 t) t := by
  have h := hasDerivAt_u t
  have e : v t = -e2 t := by
    ext i; fin_cases i
    · simp [e2, u, cos_sub_pi_div_two]
    · simp [e2, u, sin_sub_pi_div_two]
  rw [e] at h
  exact h

theorem continuous_e1 (θ : ℝ) : Continuous (e1 θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_e1 θ t).continuousAt

theorem continuous_v1 (θ : ℝ) : Continuous (v1 θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_v1 θ t).continuousAt

theorem continuous_e2 : Continuous e2 :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_e2 t).continuousAt

theorem continuous_v2 : Continuous v2 :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_v2 t).continuousAt

/-! ## The cross product along curves -/

theorem continuous_coord {x : ℝ → ℝ²} (hx : Continuous x) (i : Fin 2) :
    Continuous (fun s => x s i) :=
  (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp hx

theorem hasDerivAt_coord {x : ℝ → ℝ²} {x' : ℝ²} {t : ℝ} (hx : HasDerivAt x x' t) (i : Fin 2) :
    HasDerivAt (fun s => x s i) (x' i) t :=
  (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx

theorem continuous_cross {x z : ℝ → ℝ²} (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun t => cross (x t) (z t)) := by
  simp only [cross]
  exact ((continuous_coord hx 0).mul (continuous_coord hz 1)).sub
    ((continuous_coord hx 1).mul (continuous_coord hz 0))

theorem hasDerivAt_cross {x z : ℝ → ℝ²} {x' z' : ℝ²} {t : ℝ} (hx : HasDerivAt x x' t)
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun t => cross (x t) (z t)) (cross x' (z t) + cross (x t) z') t := by
  have h := ((hasDerivAt_coord hx 0).mul (hasDerivAt_coord hz 1)).sub
    ((hasDerivAt_coord hx 1).mul (hasDerivAt_coord hz 0))
  exact h.congr_deriv (by simp only [cross]; ring)

/-- A straight join from `p` to `q`, parametrized on `[0, 1]`, has signed area `½ p × q`. -/
theorem curveJ_segment (p q : ℝ²) : curveJ (fun r => p + r • (q - p)) 0 1 = segJ p q := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => p + r • (q - p)) (q - p) r := fun r => by
    simpa using ((hasDerivAt_id' r).smul_const (q - p)).const_add p
  have : (fun r => cross ((fun r : ℝ => p + r • (q - p)) r)
      (deriv (fun r : ℝ => p + r • (q - p)) r)) = fun _ => cross p q := by
    funext r
    rw [(hd r).deriv]
    show cross (p + r • (q - p)) (q - p) = cross p q
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [curveJ, this, segJ]
  simp

/-! ## The algebraic identities -/

/-- The pointwise identity behind Lemma 17.5.2: `C × C′ + A × A′ + y × y′` equals
`3 y × y′ − (f² + g²) + (y × C + y × A)′`. -/
theorem key_val {θ : ℝ} (hs : sin θ ≠ 0) (t A0 A1 A2 B0 B1 B2 : ℝ) :
    cross (Cv t B0 B1) (DCv t B0 B1 B2) + cross (Av θ t A0 A1) (DAv θ t A0 A1 A2) +
        cross (yv θ t A0 B0) (Dyv θ t A0 A1 B0 B1) =
      3 * cross (yv θ t A0 B0) (Dyv θ t A0 A1 B0 B1) -
        (⟪Dyv θ t A0 A1 B0 B1, e1 θ t⟫ ^ 2 + (-⟪Dyv θ t A0 A1 B0 B1, e2 t⟫) ^ 2) +
        (cross (Dyv θ t A0 A1 B0 B1) (Cv t B0 B1) + cross (yv θ t A0 B0) (DCv t B0 B1 B2) +
          (cross (Dyv θ t A0 A1 B0 B1) (Av θ t A0 A1) +
            cross (yv θ t A0 B0) (DAv θ t A0 A1 A2))) := by
  have hk : (sin θ)⁻¹ * sin θ = 1 := inv_mul_cancel₀ hs
  have h1 : cos θ ^ 2 + sin θ ^ 2 = 1 := cos_sq_add_sin_sq θ
  have h2 : cos t ^ 2 + sin t ^ 2 = 1 := cos_sq_add_sin_sq t
  simp only [cross, inner_eq, yv, Av, Cv, Dyv, DAv, DCv, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, e1_zero, e1_one, v1_zero, v1_one, e2_zero,
    e2_one, v2_zero, v2_one]
  linear_combination (-A0^2*(cos t)^4*(sin θ)⁻¹*(sin θ) - A0^2*(cos t)^4
      - 2*A0^2*(cos t)^2*(sin θ)⁻¹*(sin θ)*(sin t)^2 - 2*A0^2*(cos t)^2*(sin t)^2
      - A0^2*(sin θ)⁻¹*(sin θ)*(sin t)^4 - A0^2*(sin t)^4 - 2*A0*A1*(cos θ)*(cos t)^4*(sin θ)⁻¹
      - 4*A0*A1*(cos θ)*(cos t)^2*(sin θ)⁻¹*(sin t)^2 - 2*A0*A1*(cos θ)*(sin θ)⁻¹*(sin t)^4
      - A0*A2*(cos t)^2 - A0*A2*(sin t)^2 - 2*A0*B1*(cos t)^4*(sin θ)⁻¹
      - 4*A0*B1*(cos t)^2*(sin θ)⁻¹*(sin t)^2 + 2*A0*B1*(cos t)^2*(sin θ)⁻¹
      - 2*A0*B1*(sin θ)⁻¹*(sin t)^4 + 2*A0*B1*(sin θ)⁻¹*(sin t)^2
      + A1^2*(cos t)^4*(sin θ)⁻¹*(sin θ) + A1^2*(cos t)^4
      + 2*A1^2*(cos t)^2*(sin θ)⁻¹*(sin θ)*(sin t)^2 + 2*A1^2*(cos t)^2*(sin t)^2 - A1^2*(cos t)^2
      + A1^2*(sin θ)⁻¹*(sin θ)*(sin t)^4 + A1^2*(sin t)^4 - A1^2*(sin t)^2
      + 2*A1*B0*(cos θ)^2*(cos t)^4*(sin θ)⁻¹ + 4*A1*B0*(cos θ)^2*(cos t)^2*(sin θ)⁻¹*(sin t)^2
      + 2*A1*B0*(cos θ)^2*(sin θ)⁻¹*(sin t)^4 + 2*A1*B0*(cos t)^4*(sin θ)⁻¹*(sin θ)^2
      + 4*A1*B0*(cos t)^2*(sin θ)⁻¹*(sin θ)^2*(sin t)^2 - 2*A1*B0*(cos t)^2*(sin θ)⁻¹
      + 2*A1*B0*(sin θ)⁻¹*(sin θ)^2*(sin t)^4 - 2*A1*B0*(sin θ)⁻¹*(sin t)^2
      + B0^2*(cos θ)^2*(cos t)^4*(sin θ)⁻¹*(sin θ) + B0^2*(cos θ)^2*(cos t)^4
      + 2*B0^2*(cos θ)^2*(cos t)^2*(sin θ)⁻¹*(sin θ)*(sin t)^2
      + 2*B0^2*(cos θ)^2*(cos t)^2*(sin t)^2 + B0^2*(cos θ)^2*(sin θ)⁻¹*(sin θ)*(sin t)^4
      + B0^2*(cos θ)^2*(sin t)^4 + B0^2*(cos t)^4*(sin θ)⁻¹*(sin θ)^3
      - 2*B0^2*(cos t)^4*(sin θ)⁻¹*(sin θ) + B0^2*(cos t)^4*(sin θ)^2 - 2*B0^2*(cos t)^4
      + 2*B0^2*(cos t)^2*(sin θ)⁻¹*(sin θ)^3*(sin t)^2
      - 4*B0^2*(cos t)^2*(sin θ)⁻¹*(sin θ)*(sin t)^2 + 2*B0^2*(cos t)^2*(sin θ)^2*(sin t)^2
      - 4*B0^2*(cos t)^2*(sin t)^2 + B0^2*(sin θ)⁻¹*(sin θ)^3*(sin t)^4
      - 2*B0^2*(sin θ)⁻¹*(sin θ)*(sin t)^4 + B0^2*(sin θ)^2*(sin t)^4 - 2*B0^2*(sin t)^4
      + 2*B0*B1*(cos θ)*(cos t)^4*(sin θ)⁻¹ + 4*B0*B1*(cos θ)*(cos t)^2*(sin θ)⁻¹*(sin t)^2
      + 2*B0*B1*(cos θ)*(sin θ)⁻¹*(sin t)^4 - B0*B2*(cos t)^2 - B0*B2*(sin t)^2
      + B1^2*(cos t)^4*(sin θ)⁻¹*(sin θ) + B1^2*(cos t)^4
      + 2*B1^2*(cos t)^2*(sin θ)⁻¹*(sin θ)*(sin t)^2 + 2*B1^2*(cos t)^2*(sin t)^2 - B1^2*(cos t)^2
      + B1^2*(sin θ)⁻¹*(sin θ)*(sin t)^4 + B1^2*(sin t)^4 - B1^2*(sin t)^2) * hk
      + (A0^2*(cos t)^4*(sin θ)⁻¹^2 + 2*A0^2*(cos t)^2*(sin θ)⁻¹^2*(sin t)^2 + A0^2*(cos t)^2
      + A0^2*(sin θ)⁻¹^2*(sin t)^4 + A0^2*(sin t)^2 + A0*A2*(cos t)^2 + A0*A2*(sin t)^2
      - 2*A0*B0*(cos θ)*(cos t)^4*(sin θ)⁻¹^2 - 4*A0*B0*(cos θ)*(cos t)^2*(sin θ)⁻¹^2*(sin t)^2
      - 2*A0*B0*(cos θ)*(sin θ)⁻¹^2*(sin t)^4 - A0*B1*(cos t)^2*(sin θ)⁻¹
      - A0*B1*(sin θ)⁻¹*(sin t)^2 + 2*A1*B0*(cos t)^4*(sin θ)⁻¹
      + 4*A1*B0*(cos t)^2*(sin θ)⁻¹*(sin t)^2 - A1*B0*(cos t)^2*(sin θ)⁻¹
      + 2*A1*B0*(sin θ)⁻¹*(sin t)^4 - A1*B0*(sin θ)⁻¹*(sin t)^2
      + B0^2*(cos θ)^2*(cos t)^4*(sin θ)⁻¹^2 + 2*B0^2*(cos θ)^2*(cos t)^2*(sin θ)⁻¹^2*(sin t)^2
      + B0^2*(cos θ)^2*(sin θ)⁻¹^2*(sin t)^4 + 2*B0^2*(cos t)^4*(sin θ)⁻¹^2 + B0^2*(cos t)^4
      + 4*B0^2*(cos t)^2*(sin θ)⁻¹^2*(sin t)^2 - 2*B0^2*(cos t)^2*(sin θ)⁻¹^2
      + 2*B0^2*(cos t)^2*(sin t)^2 + 2*B0^2*(sin θ)⁻¹^2*(sin t)^4 - 2*B0^2*(sin θ)⁻¹^2*(sin t)^2
      + B0^2*(sin t)^4) * h1 + (2*A0^2*(cos t)^2*(sin θ)⁻¹^2 - A0^2*(cos t)^2
      + 2*A0^2*(sin θ)⁻¹^2*(sin t)^2 - A0^2*(sin t)^2 - 2*A0*A1*(cos θ)*(cos t)^2*(sin θ)⁻¹
      - 2*A0*A1*(cos θ)*(sin θ)⁻¹*(sin t)^2 - 4*A0*B0*(cos θ)*(cos t)^2*(sin θ)⁻¹^2
      - 4*A0*B0*(cos θ)*(sin θ)⁻¹^2*(sin t)^2 - 2*A0*B1*(cos t)^2*(sin θ)⁻¹
      - 2*A0*B1*(sin θ)⁻¹*(sin t)^2 + A1^2*(cos t)^2 + A1^2*(sin t)^2
      + 2*A1*B0*(cos t)^2*(sin θ)⁻¹ + 2*A1*B0*(sin θ)⁻¹*(sin t)^2 + 2*B0^2*(cos t)^2*(sin θ)⁻¹^2
      - B0^2*(cos t)^2 + 2*B0^2*(sin θ)⁻¹^2*(sin t)^2 - B0^2*(sin t)^2
      + 2*B0*B1*(cos θ)*(cos t)^2*(sin θ)⁻¹ + 2*B0*B1*(cos θ)*(sin θ)⁻¹*(sin t)^2 + B1^2*(cos t)^2
      + B1^2*(sin t)^2) * h2

/-- The endpoint identity at `t = b*`, where `a = 0` and `V` lies on the line `e₂ · z = b`. -/
theorem endB_val {θ : ℝ} (hs : sin θ ≠ 0) (t A0 A1 B0 B1 : ℝ) (hA0 : A0 = 0) (V : ℝ²)
    (hV : ⟪V, e2 t⟫ = B0) :
    cross (yv θ t A0 B0) (Cv t B0 B1) + cross (yv θ t A0 B0) (Av θ t A0 A1) +
      cross (Cv t B0 B1) V + cross V (yv θ t A0 B0) = 0 := by
  subst hA0
  have hk : (sin θ)⁻¹ * sin θ = 1 := inv_mul_cancel₀ hs
  have h1 : cos θ ^ 2 + sin θ ^ 2 = 1 := cos_sq_add_sin_sq θ
  have h2 : cos t ^ 2 + sin t ^ 2 = 1 := cos_sq_add_sin_sq t
  simp only [inner_eq, e2_zero, e2_one] at hV
  simp only [cross, yv, Av, Cv, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    e1_zero, e1_one, v1_zero, v1_one, e2_zero, e2_one, v2_zero, v2_one]
  linear_combination (-(V 0)*B0*(cos t) - (V 1)*B0*(sin t) + B0*B1*(cos t)^2
      + B0*B1*(sin t)^2) * hk + (-B0*(cos θ)*(sin θ)⁻¹ - B1) * hV + (0) * h1
      + (B0^2*(cos θ)*(sin θ)⁻¹ + B0*B1) * h2

/-- The endpoint identity at `t = 0`, where `b = 0` and `V` lies on the line `e₁ · z = a`. -/
theorem endA_val {θ : ℝ} (hs : sin θ ≠ 0) (t A0 A1 B0 B1 : ℝ) (hB0 : B0 = 0) (V : ℝ²)
    (hV : ⟪V, e1 θ t⟫ = A0) :
    -cross (yv θ t A0 B0) (Cv t B0 B1) - cross (yv θ t A0 B0) (Av θ t A0 A1) +
      cross V (Av θ t A0 A1) - cross V (yv θ t A0 B0) = 0 := by
  subst hB0
  have hk : (sin θ)⁻¹ * sin θ = 1 := inv_mul_cancel₀ hs
  have h1 : cos θ ^ 2 + sin θ ^ 2 = 1 := cos_sq_add_sin_sq θ
  have h2 : cos t ^ 2 + sin t ^ 2 = 1 := cos_sq_add_sin_sq t
  simp only [inner_eq, e1_zero, e1_one] at hV
  simp only [cross, yv, Av, Cv, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    e1_zero, e1_one, v1_zero, v1_one, e2_zero, e2_one, v2_zero, v2_one]
  linear_combination ((V 0)^2*(cos θ)^2*(cos t)^3*(sin t) + (V 0)^2*(cos θ)^2*(cos t)*(sin t)^3
      - (V 0)^2*(cos θ)*(cos t)^2*(sin θ)*(sin t)^2 - (V 0)^2*(cos θ)*(sin θ)*(sin t)^4
      - (V 0)^2*(cos t)*(sin t) - (V 0)*(V 1)*(cos θ)^2*(cos t)^4
      + (V 0)*(V 1)*(cos θ)^2*(sin t)^4 + 2*(V 0)*(V 1)*(cos θ)*(cos t)^3*(sin θ)*(sin t)
      + 2*(V 0)*(V 1)*(cos θ)*(cos t)*(sin θ)*(sin t)^3 + (V 0)*(V 1)*(cos t)^2
      - (V 0)*(V 1)*(sin t)^2 + (V 0)*A0*(cos θ)*(cos t)^3 + (V 0)*A0*(cos θ)*(cos t)*(sin t)^2
      - (V 1)^2*(cos θ)^2*(cos t)^3*(sin t) - (V 1)^2*(cos θ)^2*(cos t)*(sin t)^3
      - (V 1)^2*(cos θ)*(cos t)^4*(sin θ) - (V 1)^2*(cos θ)*(cos t)^2*(sin θ)*(sin t)^2
      + (V 1)^2*(cos t)*(sin t) + (V 1)*A0*(cos θ)*(cos t)^2*(sin t) + (V 1)*A0*(cos θ)*(sin t)^3
      - A0*A1*(cos t)^2 - A0*A1*(sin t)^2) * hk + (-(V 0)*(cos θ)^2*(cos t)^2*(sin θ)⁻¹*(sin t)
      - (V 0)*(cos θ)^2*(sin θ)⁻¹*(sin t)^3 - (V 0)*(cos θ)*(cos t)^3
      - (V 0)*(cos θ)*(cos t)*(sin t)^2 + (V 0)*(cos θ)*(cos t) + (V 0)*(sin θ)⁻¹*(sin t)
      - (V 0)*(sin θ)*(sin t) + (V 1)*(cos θ)^2*(cos t)^3*(sin θ)⁻¹
      + (V 1)*(cos θ)^2*(cos t)*(sin θ)⁻¹*(sin t)^2 - (V 1)*(cos θ)*(cos t)^2*(sin t)
      - (V 1)*(cos θ)*(sin t)^3 + (V 1)*(cos θ)*(sin t) - (V 1)*(cos t)*(sin θ)⁻¹
      + (V 1)*(cos t)*(sin θ) - A0*(cos θ)*(cos t)^2*(sin θ)⁻¹ - A0*(cos θ)*(sin θ)⁻¹*(sin t)^2
      + A1*(cos t)^2 + A1*(sin t)^2) * hV + ((V 0)^2*(cos θ)*(cos t)^2*(sin θ)⁻¹*(sin t)^2
      + (V 0)^2*(cos θ)*(sin θ)⁻¹*(sin t)^4 + 2*(V 0)^2*(cos t)^3*(sin t)
      + 2*(V 0)^2*(cos t)*(sin t)^3 - (V 0)^2*(cos t)*(sin t)
      - 2*(V 0)*(V 1)*(cos θ)*(cos t)^3*(sin θ)⁻¹*(sin t)
      - 2*(V 0)*(V 1)*(cos θ)*(cos t)*(sin θ)⁻¹*(sin t)^3 - 2*(V 0)*(V 1)*(cos t)^4
      + (V 0)*(V 1)*(cos t)^2 + 2*(V 0)*(V 1)*(sin t)^4 - (V 0)*(V 1)*(sin t)^2
      + (V 1)^2*(cos θ)*(cos t)^4*(sin θ)⁻¹ + (V 1)^2*(cos θ)*(cos t)^2*(sin θ)⁻¹*(sin t)^2
      - 2*(V 1)^2*(cos t)^3*(sin t) - 2*(V 1)^2*(cos t)*(sin t)^3 + (V 1)^2*(cos t)*(sin t)) * h1
      + ((V 0)^2*(cos θ)*(cos t)^2*(sin θ) + (V 0)^2*(cos θ)*(sin θ)⁻¹*(sin t)^2
      - (V 0)^2*(cos θ)*(sin θ)*(sin t)^2 - 2*(V 0)^2*(cos t)*(sin θ)^2*(sin t)
      + 2*(V 0)^2*(cos t)*(sin t) - 2*(V 0)*(V 1)*(cos θ)*(cos t)*(sin θ)⁻¹*(sin t)
      + 4*(V 0)*(V 1)*(cos θ)*(cos t)*(sin θ)*(sin t) + 2*(V 0)*(V 1)*(cos t)^2*(sin θ)^2
      - 2*(V 0)*(V 1)*(cos t)^2 - 2*(V 0)*(V 1)*(sin θ)^2*(sin t)^2 + 2*(V 0)*(V 1)*(sin t)^2
      - (V 0)*A1*(cos θ)*(sin t) - (V 0)*A1*(cos t)*(sin θ) + (V 1)^2*(cos θ)*(cos t)^2*(sin θ)⁻¹
      - (V 1)^2*(cos θ)*(cos t)^2*(sin θ) + (V 1)^2*(cos θ)*(sin θ)*(sin t)^2
      + 2*(V 1)^2*(cos t)*(sin θ)^2*(sin t) - 2*(V 1)^2*(cos t)*(sin t) + (V 1)*A1*(cos θ)*(cos t)
      - (V 1)*A1*(sin θ)*(sin t)) * h2

/-! ## The velocities -/

/-- The velocity of `y`. -/
def DyH (t : ℝ) : ℝ² := Dyv θ t (a t) (deriv a t) (b t) (deriv b t)

/-- The velocity of `A`. -/
def DAH (t : ℝ) : ℝ² := DAv θ t (a t) (deriv a t) (deriv (deriv a) t)

/-- The velocity of `C`. -/
def DCH (t : ℝ) : ℝ² := DCv t (b t) (deriv b t) (deriv (deriv b) t)

variable {θ a b}

theorem hasDerivAt_yH (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (t : ℝ) :
    HasDerivAt (yH θ a b) (DyH θ a b t) t :=
  ((((ha t).hasDerivAt.smul (hasDerivAt_v2 t)).sub
    ((hb t).hasDerivAt.smul (hasDerivAt_v1 θ t))).const_smul (sin θ)⁻¹ :)

theorem hasDerivAt_AH (ha : Differentiable ℝ a) (ha' : Differentiable ℝ (deriv a)) (t : ℝ) :
    HasDerivAt (AH θ a) (DAH θ a t) t :=
  (((ha t).hasDerivAt.smul (hasDerivAt_e1 θ t)).add
    ((ha' t).hasDerivAt.smul (hasDerivAt_v1 θ t)) :)

theorem hasDerivAt_CH (hb : Differentiable ℝ b) (hb' : Differentiable ℝ (deriv b)) (t : ℝ) :
    HasDerivAt (CH b) (DCH b t) t :=
  (((hb t).hasDerivAt.smul (hasDerivAt_e2 t)).add
    ((hb' t).hasDerivAt.smul (hasDerivAt_v2 t)) :)

/-- **Lemma 17.5.2 (The contribution of the tip).** Let `d = (a, b)` be homogeneous `C²` data
with `b(0) = a(b*) = 0`, and let `V` lie on the supporting lines `{e₂(b*) · z = b(b*)}` and
`{e₁(0) · z = a(0)}`. Join `C(b*)` to `A(0)` through `V`, and close the other ends through the
origin, so that the arcs `y`, `C`, `A` are traversed in increasing time. Their total signed
area, joins included, is `3 J(y) − ½ ∫₀^{b*} (f² + g²) dt + ½ V × (y(0) − y(b*))`. -/
theorem lem1752 (hθ0 : 0 < θ) (hθ1 : θ < π) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    {bs : ℝ} (hb0 : b 0 = 0) (habs : a bs = 0) (V : ℝ²) (hV1 : ⟪V, e1 θ 0⟫ = a 0)
    (hV2 : ⟪V, e2 bs⟫ = b bs) :
    (curveJ (CH b) 0 bs + segJ (CH b bs) V + segJ V (AH θ a 0) + curveJ (AH θ a) 0 bs +
        segJ (AH θ a bs) 0 + segJ 0 (CH b 0)) +
      (curveJ (yH θ a b) 0 bs + segJ (yH θ a b bs) 0 + segJ 0 (yH θ a b 0)) =
    3 * curveJ (yH θ a b) 0 bs - (1 / 2) * (∫ t in (0 : ℝ)..bs, (fH θ a b t ^ 2 + gH θ a b t ^ 2)) +
      (1 / 2) * cross V (yH θ a b 0 - yH θ a b bs) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθ1).ne'
  -- regularity
  have ha1 : ContDiff ℝ 1 (deriv a) := ha.deriv'
  have hb1 : ContDiff ℝ 1 (deriv b) := hb.deriv'
  have hda : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hdb : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hda' : Differentiable ℝ (deriv a) := ha1.differentiable (by norm_num)
  have hdb' : Differentiable ℝ (deriv b) := hb1.differentiable (by norm_num)
  have hca := hda.continuous
  have hcb := hdb.continuous
  have hca' := hda'.continuous
  have hcb' := hdb'.continuous
  have hca'' : Continuous (deriv (deriv a)) := ha1.continuous_deriv le_rfl
  have hcb'' : Continuous (deriv (deriv b)) := hb1.continuous_deriv le_rfl
  have he1 := continuous_e1 θ
  have hv1 := continuous_v1 θ
  have he2 := continuous_e2
  have hv2 := continuous_v2
  have cy : Continuous (yH θ a b) := by unfold yH yv; fun_prop
  have cA : Continuous (AH θ a) := by unfold AH Av; fun_prop
  have cC : Continuous (CH b) := by unfold CH Cv; fun_prop
  have cDy : Continuous (DyH θ a b) := by unfold DyH Dyv; fun_prop
  have cDA : Continuous (DAH θ a) := by unfold DAH DAv; fun_prop
  have cDC : Continuous (DCH b) := by unfold DCH DCv; fun_prop
  have hy := hasDerivAt_yH (θ := θ) hda hdb
  have hA := hasDerivAt_AH (θ := θ) hda hda'
  have hC := hasDerivAt_CH hdb hdb'
  -- the curve integrals with explicit velocities
  have eJy : curveJ (yH θ a b) 0 bs =
      (1 / 2) * ∫ t in (0 : ℝ)..bs, cross (yH θ a b t) (DyH θ a b t) := by
    rw [curveJ]; congr 1
    exact intervalIntegral.integral_congr fun t _ => by simp only [(hy t).deriv]
  have eJA : curveJ (AH θ a) 0 bs =
      (1 / 2) * ∫ t in (0 : ℝ)..bs, cross (AH θ a t) (DAH θ a t) := by
    rw [curveJ]; congr 1
    exact intervalIntegral.integral_congr fun t _ => by simp only [(hA t).deriv]
  have eJC : curveJ (CH b) 0 bs =
      (1 / 2) * ∫ t in (0 : ℝ)..bs, cross (CH b t) (DCH b t) := by
    rw [curveJ]; congr 1
    exact intervalIntegral.integral_congr fun t _ => by simp only [(hC t).deriv]
  have efg : ∫ t in (0 : ℝ)..bs, (fH θ a b t ^ 2 + gH θ a b t ^ 2) =
      ∫ t in (0 : ℝ)..bs, (⟪DyH θ a b t, e1 θ t⟫ ^ 2 + (-⟪DyH θ a b t, e2 t⟫) ^ 2) :=
    intervalIntegral.integral_congr fun t _ => by simp only [fH, gH, (hy t).deriv]
  -- the boundary term
  set W : ℝ → ℝ := fun t => cross (yH θ a b t) (CH b t) + cross (yH θ a b t) (AH θ a t)
    with hW
  set DW : ℝ → ℝ := fun t =>
    (cross (DyH θ a b t) (CH b t) + cross (yH θ a b t) (DCH b t)) +
      (cross (DyH θ a b t) (AH θ a t) + cross (yH θ a b t) (DAH θ a t)) with hDW
  have hWd : ∀ t, HasDerivAt W (DW t) t := fun t =>
    (hasDerivAt_cross (hy t) (hC t)).add (hasDerivAt_cross (hy t) (hA t))
  have cDW : Continuous DW :=
    ((continuous_cross cDy cC).add (continuous_cross cy cDC)).add
      ((continuous_cross cDy cA).add (continuous_cross cy cDA))
  have iW : ∫ t in (0 : ℝ)..bs, DW t = W bs - W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hWd t) (cDW.intervalIntegrable _ _)
  -- the pointwise identity, integrated
  have cFC := continuous_cross cC cDC
  have cFA := continuous_cross cA cDA
  have cFy := continuous_cross cy cDy
  have cFf : Continuous fun t => ⟪DyH θ a b t, e1 θ t⟫ ^ 2 + (-⟪DyH θ a b t, e2 t⟫) ^ 2 := by
    fun_prop
  have hkey : ∫ t in (0 : ℝ)..bs, (cross (CH b t) (DCH b t) + cross (AH θ a t) (DAH θ a t) +
        cross (yH θ a b t) (DyH θ a b t)) =
      ∫ t in (0 : ℝ)..bs, (3 * cross (yH θ a b t) (DyH θ a b t) -
        (⟪DyH θ a b t, e1 θ t⟫ ^ 2 + (-⟪DyH θ a b t, e2 t⟫) ^ 2) + DW t) :=
    intervalIntegral.integral_congr fun t _ =>
      key_val hs t (a t) (deriv a t) (deriv (deriv a) t) (b t) (deriv b t) (deriv (deriv b) t)
  have iFC : IntervalIntegrable (fun t => cross (CH b t) (DCH b t)) volume 0 bs :=
    cFC.intervalIntegrable _ _
  have iFA : IntervalIntegrable (fun t => cross (AH θ a t) (DAH θ a t)) volume 0 bs :=
    cFA.intervalIntegrable _ _
  have iFy : IntervalIntegrable (fun t => cross (yH θ a b t) (DyH θ a b t)) volume 0 bs :=
    cFy.intervalIntegrable _ _
  have iFf : IntervalIntegrable
      (fun t => ⟪DyH θ a b t, e1 θ t⟫ ^ 2 + (-⟪DyH θ a b t, e2 t⟫) ^ 2) volume 0 bs :=
    cFf.intervalIntegrable _ _
  have iDW : IntervalIntegrable DW volume 0 bs := cDW.intervalIntegrable _ _
  have I1 := intervalIntegral.integral_add iFC iFA
  have I2 := intervalIntegral.integral_add (iFC.add iFA) iFy
  have I3 := intervalIntegral.integral_sub (iFy.const_mul 3) iFf
  have I4 := intervalIntegral.integral_add ((iFy.const_mul 3).sub iFf) iDW
  have I5 := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := bs) 3
    (fun t => cross (yH θ a b t) (DyH θ a b t))
  try simp only at I1 I2 I3 I4 I5
  -- the endpoint identities
  have eB : cross (yH θ a b bs) (CH b bs) + cross (yH θ a b bs) (AH θ a bs) +
      cross (CH b bs) V + cross V (yH θ a b bs) = 0 :=
    endB_val hs bs (a bs) (deriv a bs) (b bs) (deriv b bs) habs V hV2
  have eA : -cross (yH θ a b 0) (CH b 0) - cross (yH θ a b 0) (AH θ a 0) +
      cross V (AH θ a 0) - cross V (yH θ a b 0) = 0 :=
    endA_val hs 0 (a 0) (deriv a 0) (b 0) (deriv b 0) hb0 V hV1
  have hz1 : ∀ p : ℝ², segJ p 0 = 0 := fun p => by simp [segJ, cross]
  have hz2 : ∀ p : ℝ², segJ 0 p = 0 := fun p => by simp [segJ, cross]
  have hVs : cross V (yH θ a b 0 - yH θ a b bs) = cross V (yH θ a b 0) - cross V (yH θ a b bs) := by
    simp only [cross, PiLp.sub_apply]; ring
  rw [hz1, hz2, hz1, hz2, eJy, eJA, eJC, efg, hVs]
  simp only [segJ]
  simp only [hW] at iW
  linarith

end AngledSofa.Obtuse.Tip
