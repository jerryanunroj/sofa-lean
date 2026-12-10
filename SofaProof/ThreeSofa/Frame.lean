import SofaStatement.TestsObtuse

/-!
# The frame of a symmetric sofa cut out by a moving hallway (Section 13.2)

For a continuous arm length `f` and `0 ≤ θ`, `sin θ ≠ 0`, write `y(t) = outerCorner θ f t` for
the outer corner (Definition 13.2.3) and, for a point `p = (x, y)`,

* `aW θ f t x y = (p - y(t)) · u_α(t)`, `u_α(t) = (sin (θ - t), cos (θ - t))`,
* `bW θ f t x y = (p - y(t)) · u_β(t)`, `u_β(t) = (-sin t, cos t)`.

The hallway at time `t` is `aW ≤ 0`, `bW ≤ 0`, and not both `aW < -1` and `bW < -1`; the last
pair of inequalities is the open wedge `W(t)` behind the inner corner (Section 13.2).

## Main statements

* `mem_sofaOfArm_iff'`: the sofa of `Challenge.lean` is the set of points of the strip
  `0 ≤ y ≤ 1` that lie in every hallway `L_t(y(t))`, `0 ≤ t ≤ θ` (the remark after
  Definition 13.2.1: the endpoint heights put the sofa in the two arms).
* Lemma 13.2.4(e) (symmetry): `Y0_sub`, `Y1_sub`, and `mem_sofaOfArm_reflect`: the sofa is
  symmetric under `σ(x, y) = (2 x₀ - x, y)`, with `x₀ = mid θ f = y₁(θ / 2)`.
* `aW_eq_Q`, `bW_eq_Q`: the wedge coordinates `A_p(t) = aW + 1`, `B_p(t) = bW + 1` measured
  from the inner corner `q(t) = y(t) - w(t)`.
* `not_convex_of_floor`: if the sofa contains a point of the floor `y = 0` and the inner corner
  is above the floor at `t = θ / 2`, the sofa is not convex: the floor segment between that
  point and its mirror image passes through the wedge `W(θ / 2)` (Lemma 13.2.6, used at the
  end of the proof of Theorem 21.2.1).
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

/-- First coordinate of the outer corner. -/
def Y0 (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := outerCorner θ f t 0

/-- Second coordinate of the outer corner. -/
def Y1 (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := outerCorner θ f t 1

/-- `(p - y(t)) · u_α(t)`. -/
def aW (θ : ℝ) (f : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  (x - Y0 θ f t) * sin (θ - t) + (y - Y1 θ f t) * cos (θ - t)

/-- `(p - y(t)) · u_β(t)`. -/
def bW (θ : ℝ) (f : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  -((x - Y0 θ f t) * sin t) + (y - Y1 θ f t) * cos t

/-- First coordinate of the inner corner `q(t) = y(t) - w(t)`. -/
def Q0 (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := Y0 θ f t - (tan (θ / 2) * cos t - sin t)

/-- Second coordinate of the inner corner. -/
def Q1 (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := Y1 θ f t - (cos t + tan (θ / 2) * sin t)

/-- The axis of symmetry `x₀`. -/
def mid (θ : ℝ) (f : ℝ → ℝ) : ℝ := (Y0 θ f 0 + Y0 θ f θ) / 2

theorem Y0_eq (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Y0 θ f t = tan (θ / 2) -
      (∫ x in (0 : ℝ)..t, (f (θ - x) * cos (θ - x) + f x * cos x)) / sin θ := by
  simp [Y0, outerCorner]

theorem Y1_eq (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Y1 θ f t = 1 + (∫ x in (0 : ℝ)..t, (f (θ - x) * sin (θ - x) - f x * sin x)) / sin θ := by
  simp [Y1, outerCorner]

theorem Y0_zero (θ : ℝ) (f : ℝ → ℝ) : Y0 θ f 0 = tan (θ / 2) := by simp [Y0_eq]

theorem Y1_zero (θ : ℝ) (f : ℝ → ℝ) : Y1 θ f 0 = 1 := by simp [Y1_eq]

theorem Y1_self {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : Y1 θ f θ = 1 :=
  outerCorner_self_apply_one ((hf.mul continuous_sin).intervalIntegrable _ _)

/-! ## Symmetry (Lemma 13.2.4(e)) -/

theorem integral_sym {h : ℝ → ℝ} (hc : Continuous h) (θ t : ℝ) :
    ∫ x in (0 : ℝ)..(θ - t), h (θ - x) = (∫ x in (0 : ℝ)..θ, h x) - ∫ x in (0 : ℝ)..t, h x := by
  rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t θ)]
  ring

theorem Y0_sub {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    Y0 θ f (θ - t) = 2 * mid θ f - Y0 θ f t := by
  have hc : Continuous fun x => f (θ - x) * cos (θ - x) + f x * cos x := by fun_prop
  have e : ∫ x in (0 : ℝ)..(θ - t), (f (θ - x) * cos (θ - x) + f x * cos x) =
      ∫ x in (0 : ℝ)..(θ - t), (fun x => f (θ - x) * cos (θ - x) + f x * cos x) (θ - x) := by
    congr 1; funext x; simp only [sub_sub_cancel]; ring
  rw [mid, Y0_zero, Y0_eq, Y0_eq θ f θ, Y0_eq θ f t, e, integral_sym hc]
  ring

theorem integral_odd {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x in (0 : ℝ)..θ, (f (θ - x) * sin (θ - x) - f x * sin x) = 0 := by
  have hc : Continuous fun x => f (θ - x) * sin (θ - x) - f x * sin x := by fun_prop
  have h := integral_sym hc θ 0
  simp only [sub_zero, intervalIntegral.integral_same] at h
  have e : ∫ x in (0 : ℝ)..θ, (fun x => f (θ - x) * sin (θ - x) - f x * sin x) (θ - x) =
      -∫ x in (0 : ℝ)..θ, (f (θ - x) * sin (θ - x) - f x * sin x) := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext x; simp only [sub_sub_cancel]; ring
  linarith

theorem Y1_sub {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    Y1 θ f (θ - t) = Y1 θ f t := by
  have hc : Continuous fun x => f (θ - x) * sin (θ - x) - f x * sin x := by fun_prop
  have e : ∫ x in (0 : ℝ)..(θ - t), (f (θ - x) * sin (θ - x) - f x * sin x) =
      -∫ x in (0 : ℝ)..(θ - t), (fun x => f (θ - x) * sin (θ - x) - f x * sin x) (θ - x) := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext x; simp only [sub_sub_cancel]; ring
  rw [Y1_eq, Y1_eq, e, integral_sym hc, integral_odd hf]
  ring

theorem Y0_half {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : Y0 θ f (θ / 2) = mid θ f := by
  have := Y0_sub hf (θ := θ) (θ / 2)
  rw [show θ - θ / 2 = θ / 2 by ring] at this
  linarith

theorem aW_reflect {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (t x y : ℝ) :
    aW θ f (θ - t) (2 * mid θ f - x) y = bW θ f t x y := by
  rw [aW, bW, Y0_sub hf, Y1_sub hf, sub_sub_cancel]
  ring

theorem bW_reflect {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (t x y : ℝ) :
    bW θ f (θ - t) (2 * mid θ f - x) y = aW θ f t x y := by
  rw [aW, bW, Y0_sub hf, Y1_sub hf]
  ring

/-! ## Membership -/

/-- **The sofa is the part of the strip that lies in every hallway** (the remark after
Definition 13.2.1). -/
theorem mem_sofaOfArm_iff' {θ : ℝ} (hθ : 0 ≤ θ) (hs : sin θ ≠ 0) {f : ℝ → ℝ}
    (hf : Continuous f) (x y : ℝ) :
    !₂[x, y] ∈ sofaOfArm θ f ↔ (0 ≤ y ∧ y ≤ 1) ∧
      ∀ t ∈ Icc 0 θ, aW θ f t x y ≤ 0 ∧ bW θ f t x y ≤ 0 ∧
        (-1 ≤ bW θ f t x y ∨ -1 ≤ aW θ f t x y) := by
  rw [mem_sofaOfArm_iff hs, mk_mem_firstArm]
  have h0 : (!₂[x, y] : ℝ²) 0 = x := by simp
  have h1 : (!₂[x, y] : ℝ²) 1 = y := by simp
  rw [h0, h1]
  have hY := Y1_self hf (θ := θ)
  have hτ := tan_half_mul_sin_add_cos hs
  have hY0 := Y0_zero θ f
  have hY1 := Y1_zero θ f
  simp only [Y0, Y1, aW, bW] at hY hY0 hY1 ⊢
  constructor
  · rintro ⟨⟨-, hy0, hy1⟩, -, hall⟩
    exact ⟨⟨hy0, hy1⟩, hall⟩
  · rintro ⟨⟨hy0, hy1⟩, hall⟩
    have ha := (hall 0 ⟨le_rfl, hθ⟩).1
    have hb := (hall θ ⟨hθ, le_rfl⟩).2.1
    rw [hY0, hY1, sub_zero] at ha
    refine ⟨⟨by linarith, hy0, hy1⟩, ⟨by rw [hY]; linarith, by rw [hY]; linarith, hb⟩, hall⟩

/-- **The sofa is symmetric** (Lemma 13.2.4(e)). -/
theorem mem_sofaOfArm_reflect {θ : ℝ} (hθ : 0 ≤ θ) (hs : sin θ ≠ 0) {f : ℝ → ℝ}
    (hf : Continuous f) {x y : ℝ} (h : !₂[x, y] ∈ sofaOfArm θ f) :
    !₂[2 * mid θ f - x, y] ∈ sofaOfArm θ f := by
  rw [mem_sofaOfArm_iff' hθ hs hf] at h ⊢
  refine ⟨h.1, fun t ht => ?_⟩
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨ha, hb, hw⟩ := h.2 (θ - t) ht'
  have e1 := aW_reflect (θ := θ) hf (θ - t) x y
  have e2 := bW_reflect (θ := θ) hf (θ - t) x y
  rw [sub_sub_cancel] at e1 e2
  rw [e1, e2]
  exact ⟨hb, ha, hw.symm⟩

/-! ## The inner corner and the wedge -/

theorem aW_eq_Q {θ : ℝ} (hs : sin θ ≠ 0) (f : ℝ → ℝ) (t x y : ℝ) :
    aW θ f t x y = (x - Q0 θ f t) * sin (θ - t) + (y - Q1 θ f t) * cos (θ - t) - 1 := by
  have hτ := tan_half_mul_sin_add_cos hs
  have e1 : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by rw [← sin_add]; ring_nf
  have e2 : cos θ = cos (θ - t) * cos t - sin (θ - t) * sin t := by rw [← cos_add]; ring_nf
  rw [aW, Q0, Q1]
  rw [e1, e2] at hτ
  linear_combination -hτ

theorem bW_eq_Q (θ : ℝ) (f : ℝ → ℝ) (t x y : ℝ) :
    bW θ f t x y = -((x - Q0 θ f t) * sin t) + (y - Q1 θ f t) * cos t - 1 := by
  rw [bW, Q0, Q1]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq t

theorem not_mem_of_wedge {θ : ℝ} (hθ : 0 ≤ θ) (hs : sin θ ≠ 0) {f : ℝ → ℝ}
    (hf : Continuous f) {x y t : ℝ} (ht : t ∈ Icc 0 θ) (ha : aW θ f t x y < -1)
    (hb : bW θ f t x y < -1) : !₂[x, y] ∉ sofaOfArm θ f := by
  rw [mem_sofaOfArm_iff' hθ hs hf]
  rintro ⟨-, h⟩
  rcases (h t ht).2.2 with h' | h' <;> linarith

/-- **The floor below the inner corner at `θ / 2` lies in the wedge `W(θ / 2)`.** -/
theorem not_mem_mid {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < π) {f : ℝ → ℝ} (hf : Continuous f)
    (hq : 0 < Q1 θ f (θ / 2)) : !₂[mid θ f, 0] ∉ sofaOfArm θ f := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ hθπ).ne'
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hQ0 : Q0 θ f (θ / 2) = mid θ f := by
    rw [Q0, Y0_half hf, tan_eq_sin_div_cos, div_mul_cancel₀ _ hc.ne']
    ring
  have ht : θ / 2 ∈ Icc 0 θ := ⟨by linarith, by linarith⟩
  refine not_mem_of_wedge hθ.le hs hf ht ?_ ?_
  · rw [aW_eq_Q hs, hQ0, show θ - θ / 2 = θ / 2 by ring]
    nlinarith
  · rw [bW_eq_Q, hQ0]
    nlinarith

/-- **A symmetric sofa that touches the floor away from the wedge `W(θ / 2)` is not
convex.** -/
theorem not_convex_of_floor {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < π) {f : ℝ → ℝ}
    (hf : Continuous f) (hq : 0 < Q1 θ f (θ / 2)) {x : ℝ} (hx : !₂[x, 0] ∈ sofaOfArm θ f) :
    ¬ Convex ℝ (sofaOfArm θ f) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ hθπ).ne'
  intro hconv
  have hx' := mem_sofaOfArm_reflect hθ.le hs hf hx
  have hm := hconv hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : (1 / 2 : ℝ) • !₂[x, 0] + (1 / 2 : ℝ) • !₂[2 * mid θ f - x, 0] =
      (!₂[mid θ f, 0] : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp
    ring
  rw [e] at hm
  exact not_mem_mid hθ hθπ hf hq hm

end AngledSofa.ThreeSofa
