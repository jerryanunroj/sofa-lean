import SofaStatement.Tests
import Sofa.Injective

/-!
# Part II: standing hypotheses, the two wall normals and the constants

This is the first module of the θ-parametric port of Baek's right-angle framework
(sofa-formal, namespace `Sofa`) to a hallway that turns by `θ ∈ (0, π/2]`, following Part II of
the paper (printed Chapters 2–12). See `docs/PART2_PLAN.md`, §2.

## Conventions (Section 2.1 of the paper)

* `al θ t = α(t) = π/2 − θ + t` and `be t = β(t) = π/2 + t` are the outer normals of the
  hallway after it has turned by `t`. Thus `u_α = (sin (θ − t), cos (θ − t))` and
  `u_β = (−sin t, cos t)` (`u_al`, `u_be`). At `θ = π/2`, `al (π/2) t = t` (`al_pi_div_two`), so
  every definition of Part II reduces to Baek's, whose normals are `t` and `t + π/2`.
* `Λ`, `kθ`, `mθ` are the functions of Lemma 7.2.2 and Proposition 7.2.3; at `θ = π/2`,
  `kθ` and `mθ` are Baek's `k0` and `m0` (`kθ_pi_div_two`, `mθ_pi_div_two`).
* `hammersleyH θ = H(θ)` is the area of the θ-Hammersley sofa (Lemma 5.6.1).

## Main statements

* Lemma 2.1.1: `inner_u_al_u_be`, `inner_v_al_v_be`, `inner_v_al_u_be`, `inner_u_al_v_be`,
  `cross_u_al_u_be`, `cross_v_al_v_be`, and the angle bounds `Setup.al_mem`, `Setup.be_mem`,
  `Setup.u_al_one_nonneg`, `Setup.u_be_one_nonneg`, `v_zero_neg`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa
open scoped RealInnerProductSpace

/-- The standing hypotheses of Part II: `0 < ω ≤ θ ≤ π/2` (Section 2.1 and Chapter 5). Here
`θ` is the angle of the hallway and `ω` the rotation of the sofa; `ε = θ − ω`. -/
structure Setup (θ ω : ℝ) : Prop where
  θ_pos : 0 < θ
  θ_le : θ ≤ π / 2
  ω_pos : 0 < ω
  ω_le : ω ≤ θ

/-- The outer normal angle `α(t) = π/2 − θ + t` of the second arm's wall (Section 2.1). -/
def al (θ t : ℝ) : ℝ := t + (π / 2 - θ)

/-- The outer normal angle `β(t) = π/2 + t` of the first arm's wall (Section 2.1). -/
def be (t : ℝ) : ℝ := t + π / 2

/-- `Λ(x) = max(|x|, (1 + |x|)/2)` (Lemma 7.2.2). -/
def Λ (x : ℝ) : ℝ := max |x| ((1 + |x|) / 2)

/-- `k_θ(x) = Λ((x − τ)/s)` (Proposition 7.2.3). -/
def kθ (θ x : ℝ) : ℝ := Λ ((x - tan (θ / 2)) / sin θ)

/-- `m_θ(x) = x/s − k_θ(x)` (Proposition 7.3.2). -/
def mθ (θ x : ℝ) : ℝ := x / sin θ - kθ θ x

/-- `H(θ) = θ + cot θ + sin² θ / (θ − sin θ cos θ)`, the area of the θ-Hammersley sofa
(Lemma 5.6.1). -/
def hammersleyH (θ : ℝ) : ℝ := θ + cos θ / sin θ + sin θ ^ 2 / (θ - sin θ * cos θ)

/-- The cross product `p × q = p₁ q₂ − p₂ q₁` (Section 2.1). -/
def cross (p q : ℝ²) : ℝ := p 0 * q 1 - p 1 * q 0

/-! ## The angles -/

@[simp] theorem al_pi_div_two (t : ℝ) : al (π / 2) t = t := by simp [al]

theorem al_pi_div_two_eq : al (π / 2) = id := funext al_pi_div_two

@[simp] theorem al_zero (θ : ℝ) : al θ 0 = π / 2 - θ := by simp [al]

@[simp] theorem al_self (θ : ℝ) : al θ θ = π / 2 := by simp [al]

@[simp] theorem be_zero : be 0 = π / 2 := by simp [be]

theorem be_sub_al (θ t : ℝ) : be t - al θ t = θ := by simp only [be, al]; ring

theorem al_add (θ s t : ℝ) : al θ (s + t) = al θ s + t := by simp only [al]; ring

theorem be_add (s t : ℝ) : be (s + t) = be s + t := by simp only [be]; ring

theorem al_sub_al (θ s t : ℝ) : al θ s - al θ t = s - t := by simp only [al]; ring

theorem be_eq_al_add (θ t : ℝ) : be t = al θ t + θ := by simp only [be, al]; ring

/-- At a full turn the end normal `α(θ)` is the vertical `π/2 = β(0)`. -/
theorem al_self_eq_be_zero (θ : ℝ) : al θ θ = be 0 := by simp

/-- `α(ω) = π/2 − ε` with `ε = θ − ω`. -/
theorem al_eq_pi_div_two_sub (θ ω : ℝ) : al θ ω = π / 2 - (θ - ω) := by simp only [al]; ring

/-! ## The unit vectors (Section 2.1) -/

@[simp] theorem cos_al (θ t : ℝ) : cos (al θ t) = sin (θ - t) := by
  rw [al, show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, cos_pi_div_two_sub]

@[simp] theorem sin_al (θ t : ℝ) : sin (al θ t) = cos (θ - t) := by
  rw [al, show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, sin_pi_div_two_sub]

@[simp] theorem cos_be (t : ℝ) : cos (be t) = -sin t := by rw [be, cos_add_pi_div_two]

@[simp] theorem sin_be (t : ℝ) : sin (be t) = cos t := by rw [be, sin_add_pi_div_two]

@[simp] theorem u_al_zero (θ t : ℝ) : u (al θ t) 0 = sin (θ - t) := by
  simp only [u_coord_zero, al]
  rw [show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, cos_pi_div_two_sub]

@[simp] theorem u_al_one (θ t : ℝ) : u (al θ t) 1 = cos (θ - t) := by
  simp only [u_coord_one, al]
  rw [show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, sin_pi_div_two_sub]

@[simp] theorem v_al_zero (θ t : ℝ) : v (al θ t) 0 = -cos (θ - t) := by
  simp only [v_coord_zero, al]
  rw [show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, sin_pi_div_two_sub]

@[simp] theorem v_al_one (θ t : ℝ) : v (al θ t) 1 = sin (θ - t) := by
  simp only [v_coord_one, al]
  rw [show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, cos_pi_div_two_sub]

@[simp] theorem u_be_zero (t : ℝ) : u (be t) 0 = -sin t := by
  simp only [u_coord_zero, be, cos_add_pi_div_two]

@[simp] theorem u_be_one (t : ℝ) : u (be t) 1 = cos t := by
  simp only [u_coord_one, be, sin_add_pi_div_two]

@[simp] theorem v_be_zero (t : ℝ) : v (be t) 0 = -cos t := by
  simp only [v_coord_zero, be, sin_add_pi_div_two]

@[simp] theorem v_be_one (t : ℝ) : v (be t) 1 = -sin t := by
  simp only [v_coord_one, be, cos_add_pi_div_two]

/-- `u_α = (sin (θ − t), cos (θ − t))`. -/
theorem u_al (θ t : ℝ) : u (al θ t) = !₂[sin (θ - t), cos (θ - t)] :=
  ext_two (by rw [u_al_zero]; simp) (by rw [u_al_one]; simp)

/-- `v_α = (−cos (θ − t), sin (θ − t))`. -/
theorem v_al (θ t : ℝ) : v (al θ t) = !₂[-cos (θ - t), sin (θ - t)] :=
  ext_two (by rw [v_al_zero]; simp) (by rw [v_al_one]; simp)

/-- `u_β = (−sin t, cos t)`. -/
theorem u_be (t : ℝ) : u (be t) = !₂[-sin t, cos t] :=
  ext_two (by rw [u_be_zero]; simp) (by rw [u_be_one]; simp)

/-- `v_β = (−cos t, −sin t)`. -/
theorem v_be (t : ℝ) : v (be t) = !₂[-cos t, -sin t] :=
  ext_two (by rw [v_be_zero]; simp) (by rw [v_be_one]; simp)

theorem inner_u_al (θ t : ℝ) (p : ℝ²) :
    ⟪p, u (al θ t)⟫ = p 0 * sin (θ - t) + p 1 * cos (θ - t) := by
  rw [inner_eq, u_al_zero, u_al_one]

theorem inner_u_be (t : ℝ) (p : ℝ²) : ⟪p, u (be t)⟫ = -(p 0 * sin t) + p 1 * cos t := by
  rw [inner_eq, u_be_zero, u_be_one]; ring

/-- The upward normal: `⟪p, u (π/2)⟫ = p₁`. -/
theorem inner_u_be_zero (p : ℝ²) : ⟪p, u (be 0)⟫ = p 1 := by
  rw [be_zero, inner_u_pi_div_two]

/-! ## Lemma 2.1.1 -/

/-- **Lemma 2.1.1**: `u_α · u_β = c`. -/
theorem inner_u_al_u_be (θ t : ℝ) : ⟪u (al θ t), u (be t)⟫ = cos θ := by
  rw [inner_u_u_eq_cos, show al θ t - be t = -θ by simp only [al, be]; ring, cos_neg]

/-- **Lemma 2.1.1**: `v_α · v_β = c`. -/
theorem inner_v_al_v_be (θ t : ℝ) : ⟪v (al θ t), v (be t)⟫ = cos θ := by
  rw [inner_v_v_eq_cos, be_sub_al]

/-- **Lemma 2.1.1**: `v_α · u_β = s`. -/
theorem inner_v_al_u_be (θ t : ℝ) : ⟪v (al θ t), u (be t)⟫ = sin θ := by
  rw [inner_v_u_eq_sin, be_sub_al]

/-- **Lemma 2.1.1**: `u_α · v_β = −s`. -/
theorem inner_u_al_v_be (θ t : ℝ) : ⟪u (al θ t), v (be t)⟫ = -sin θ := by
  rw [inner_u_v_eq_neg_sin, be_sub_al]

theorem inner_u_be_u_al (θ t : ℝ) : ⟪u (be t), u (al θ t)⟫ = cos θ := by
  rw [real_inner_comm, inner_u_al_u_be]

theorem inner_u_be_v_al (θ t : ℝ) : ⟪u (be t), v (al θ t)⟫ = sin θ := by
  rw [real_inner_comm, inner_v_al_u_be]

theorem inner_v_be_u_al (θ t : ℝ) : ⟪v (be t), u (al θ t)⟫ = -sin θ := by
  rw [real_inner_comm, inner_u_al_v_be]

theorem inner_v_be_v_al (θ t : ℝ) : ⟪v (be t), v (al θ t)⟫ = cos θ := by
  rw [real_inner_comm, inner_v_al_v_be]

theorem cross_u_u (φ ψ : ℝ) : cross (u φ) (u ψ) = sin (ψ - φ) := by
  simp only [cross, u_coord_zero, u_coord_one, sin_sub]; ring

theorem cross_v_v (φ ψ : ℝ) : cross (v φ) (v ψ) = sin (ψ - φ) := by
  simp only [cross, v_coord_zero, v_coord_one, sin_sub]; ring

/-- **Lemma 2.1.1**: `u_α × u_β = s`. -/
theorem cross_u_al_u_be (θ t : ℝ) : cross (u (al θ t)) (u (be t)) = sin θ := by
  rw [cross_u_u, be_sub_al]

/-- **Lemma 2.1.1**: `v_α × v_β = s`. -/
theorem cross_v_al_v_be (θ t : ℝ) : cross (v (al θ t)) (v (be t)) = sin θ := by
  rw [cross_v_v, be_sub_al]

/-- `p × v_ψ = p · u_ψ` (Section 9.2). -/
theorem cross_v (p : ℝ²) (ψ : ℝ) : cross p (v ψ) = ⟪p, u ψ⟫ := by
  rw [inner_eq]; simp only [cross, v_coord_zero, v_coord_one, u_coord_zero, u_coord_one]; ring

namespace Setup

variable {θ ω : ℝ}

theorem θ_lt_pi (h : Setup θ ω) : θ < π := by linarith [h.θ_le, pi_pos]

theorem ω_le_pi_div_two (h : Setup θ ω) : ω ≤ π / 2 := h.ω_le.trans h.θ_le

theorem sin_pos (h : Setup θ ω) : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi h.θ_pos h.θ_lt_pi

theorem sin_ne_zero (h : Setup θ ω) : sin θ ≠ 0 := h.sin_pos.ne'

theorem cos_nonneg (h : Setup θ ω) : 0 ≤ cos θ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.θ_pos, pi_pos], h.θ_le⟩

theorem one_add_cos_pos (h : Setup θ ω) : 0 < 1 + cos θ := by linarith [h.cos_nonneg]

/-- The angle `ε = θ − ω` lies in `[0, π/2)`. -/
theorem eps_mem (h : Setup θ ω) : θ - ω ∈ Ico 0 (π / 2) :=
  ⟨by linarith [h.ω_le], by linarith [h.θ_le, h.ω_pos]⟩

/-- **Lemma 2.1.1**: for `0 ≤ t ≤ ω`, `α(t) ∈ [π/2 − θ, π/2 + ω] ⊆ [0, π − ε]`. -/
theorem al_mem (h : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    al θ t ∈ Icc (π / 2 - θ) (π / 2 + ω) ∧ al θ t ∈ Icc 0 (π - (θ - ω)) := by
  obtain ⟨h0, h1⟩ := ht
  simp only [al, mem_Icc]
  refine ⟨⟨by linarith, by linarith [h.θ_pos]⟩, ⟨by linarith [h.θ_le], ?_⟩⟩
  linarith [h.θ_le, h.ω_le]

/-- **Lemma 2.1.1**: for `0 ≤ t ≤ ω`, `β(t) ∈ [π/2 − θ, π/2 + ω] ⊆ [0, π − ε]`. -/
theorem be_mem (h : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    be t ∈ Icc (π / 2 - θ) (π / 2 + ω) ∧ be t ∈ Icc 0 (π - (θ - ω)) := by
  obtain ⟨h0, h1⟩ := ht
  simp only [be, mem_Icc]
  refine ⟨⟨by linarith [h.θ_pos], by linarith⟩, ⟨by linarith [pi_pos], ?_⟩⟩
  linarith [h.θ_le, h.ω_le]

/-- **Lemma 2.1.1**: `u_α` has nonnegative second component on `[0, ω]`. -/
theorem u_al_one_nonneg (h : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) : 0 ≤ u (al θ t) 1 := by
  rw [u_al_one]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.2, h.ω_le, pi_pos],
    by linarith [ht.1, h.θ_le]⟩

/-- **Lemma 2.1.1**: `u_β` has nonnegative second component on `[0, ω]`. -/
theorem u_be_one_nonneg (h : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) : 0 ≤ u (be t) 1 := by
  rw [u_be_one]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos],
    by linarith [ht.2, h.ω_le_pi_div_two]⟩

end Setup

/-- **Lemma 2.1.1**: for `φ ∈ (0, π)` the first component of `v_φ` is `−sin φ < 0`. -/
theorem v_zero_neg {φ : ℝ} (hφ : φ ∈ Ioo 0 π) : v φ 0 < 0 := by
  rw [v_coord_zero, neg_lt_zero]; exact Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2

/-! ## The constants -/

theorem tan_pi_div_two_div_two : tan (π / 2 / 2) = 1 := by
  rw [show π / 2 / 2 = π / 4 by ring, tan_pi_div_four]

/-- `τ = tan (θ/2) = (1 − c)/s`. -/
theorem tan_half_eq_of_sin_ne_zero {θ : ℝ} (hθ : sin θ ≠ 0) :
    tan (θ / 2) = (1 - cos θ) / sin θ := tan_half_eq hθ

/-- `τ s + c = 1`. -/
theorem tan_half_mul_sin_add_cos' {θ : ℝ} (hθ : sin θ ≠ 0) :
    tan (θ / 2) * sin θ + cos θ = 1 := by
  simpa using tan_half_mul_sin_add_cos hθ

/-- `1/s = τ + c/s` (Theorem 7.4.3). -/
theorem one_div_sin_eq {θ : ℝ} (hθ : sin θ ≠ 0) : 1 / sin θ = tan (θ / 2) + cos θ / sin θ := by
  rw [tan_half_eq hθ]; field_simp; ring

/-- `τ (1 + c) = s`. -/
theorem tan_half_mul_one_add_cos {θ : ℝ} (hθ : sin θ ≠ 0) :
    tan (θ / 2) * (1 + cos θ) = sin θ := by
  rw [tan_half_eq hθ]
  field_simp
  nlinarith [sin_sq_add_cos_sq θ]

theorem abs_le_Λ (x : ℝ) : |x| ≤ Λ x := le_max_left _ _

theorem half_le_Λ (x : ℝ) : (1 + |x|) / 2 ≤ Λ x := le_max_right _ _

theorem Λ_pos (x : ℝ) : 0 < Λ x := lt_of_lt_of_le (by positivity) (half_le_Λ x)

theorem continuous_Λ : Continuous Λ := by unfold Λ; fun_prop

/-- At `θ = π/2`, `k_θ` is Baek's `k₀` (Definition 6.3.4 of sofa-formal). -/
theorem kθ_pi_div_two (x : ℝ) : kθ (π / 2) x = k0 x := by
  simp only [kθ, Λ, k0, tan_pi_div_two_div_two, sin_pi_div_two, div_one]
  rw [add_comm (1 : ℝ)]

/-- At `θ = π/2`, `m_θ` is Baek's `m₀`. -/
theorem mθ_pi_div_two (x : ℝ) : mθ (π / 2) x = m0 x := by
  simp only [mθ, kθ_pi_div_two, sin_pi_div_two, div_one, m0]

/-- `k_θ(τ + s X) = Λ(X)` (proof of Theorem 7.4.3). -/
theorem kθ_tan_half_add {θ : ℝ} (hθ : sin θ ≠ 0) (X : ℝ) :
    kθ θ (tan (θ / 2) + sin θ * X) = Λ X := by
  simp only [kθ]; congr 1; field_simp; ring

end AngledSofa.Acute
