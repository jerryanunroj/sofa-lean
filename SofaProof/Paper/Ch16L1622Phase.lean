import Mathlib

/-!
# Lemma 16.2.2, part 3: the phase angle of (16.4)

The phase equations (16.4) determine the angle `Φ ∈ [0, π/2)` with `A cos Φ - B sin Φ = 1/2`.

* `phiOf_spec`: for `A ≥ 1/2` and `B > 0` the closed form
  `Φ = arccos (1/(2√(A² + B²))) - arctan (B/A)` solves it in `[0, π/2)`.
* `phase_unique`: for `A, B > 0` the solution in `[0, π/2]` is unique, because
  `A cos Φ - B sin Φ` decreases strictly there.
* `differentiableAt_phiOf`: the closed form is differentiable in `(A, B)`.
-/

noncomputable section

namespace AngledSofa.Paper.L1622

open Real Set

/-- The phase angle of (16.4): `Φ = arccos (1/(2ρ)) - arctan (B/A)`, `ρ = √(A² + B²)`. -/
def phiOf (A B : ℝ) : ℝ := arccos (1 / (2 * √(A ^ 2 + B ^ 2))) - arctan (B / A)

/-- **The phase angle exists** (Section 16.1.1): for `A ≥ 1/2` and `B > 0`, `Φ = phiOf A B`
lies in `[0, π/2)` and solves `A cos Φ - B sin Φ = 1/2`. -/
theorem phiOf_spec {A B : ℝ} (hA : 1 / 2 ≤ A) (hB : 0 < B) :
    phiOf A B ∈ Ico 0 (π / 2) ∧ A * cos (phiOf A B) - B * sin (phiOf A B) = 1 / 2 := by
  have hA0 : 0 < A := by linarith
  set ρ := √(A ^ 2 + B ^ 2) with hρ
  have hρ2 : ρ ^ 2 = A ^ 2 + B ^ 2 := sq_sqrt (by positivity)
  have hρ0 : 0 < ρ := sqrt_pos.mpr (by positivity)
  have hρA : A < ρ := by nlinarith
  have h1 : √(1 + (B / A) ^ 2) = ρ / A := by
    have e : 1 + (B / A) ^ 2 = (ρ / A) ^ 2 := by rw [div_pow, div_pow, hρ2]; field_simp
    rw [e, sqrt_sq (by positivity)]
  have hcb : cos (arctan (B / A)) = A / ρ := by
    rw [cos_arctan, h1]; field_simp
  have hsb : sin (arctan (B / A)) = B / ρ := by
    rw [sin_arctan, h1]; field_simp
  set α := arccos (1 / (2 * ρ)) with hα
  have hx0 : 0 ≤ 1 / (2 * ρ) := by positivity
  have hx1 : 1 / (2 * ρ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hca : cos α = 1 / (2 * ρ) := cos_arccos (by linarith) hx1
  have hsa : sin α = √(1 - (1 / (2 * ρ)) ^ 2) := sin_arccos _
  have hβ0 : 0 < arctan (B / A) := arctan_pos.mpr (div_pos hB hA0)
  have hβ1 : arctan (B / A) < π / 2 := arctan_lt_pi_div_two _
  have hα2 : α ≤ π / 2 := arccos_le_pi_div_two.mpr hx0
  have hβα : arctan (B / A) ≤ α := by
    have e : arctan (B / A) = arccos (A / ρ) := by
      rw [← hcb, arccos_cos (by linarith) (by linarith [pi_pos])]
    rw [e, hα]
    apply arccos_le_arccos
    rw [div_le_div_iff₀ (by positivity) hρ0]
    nlinarith
  refine ⟨⟨by unfold phiOf; rw [← hρ]; linarith, by unfold phiOf; rw [← hρ]; linarith⟩, ?_⟩
  unfold phiOf
  rw [← hρ, ← hα, cos_sub, sin_sub, hcb, hsb, hca]
  field_simp
  nlinarith

/-- **The phase angle is unique** in `[0, π/2)` (indeed in `[0, π/2]`), for `A, B > 0`. -/
theorem phase_unique {A B Φ₁ Φ₂ : ℝ} (hA : 0 < A) (hB : 0 < B) (h₁ : Φ₁ ∈ Icc 0 (π / 2))
    (h₂ : Φ₂ ∈ Icc 0 (π / 2)) (e₁ : A * cos Φ₁ - B * sin Φ₁ = 1 / 2)
    (e₂ : A * cos Φ₂ - B * sin Φ₂ = 1 / 2) : Φ₁ = Φ₂ := by
  have key : ∀ x y : ℝ, x ∈ Icc 0 (π / 2) → y ∈ Icc 0 (π / 2) → x < y →
      A * cos y - B * sin y < A * cos x - B * sin x := by
    intro x y hx hy hxy
    have hc := cos_lt_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2, pi_pos]) hxy
    have hs := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, pi_pos]) hy.2 hxy
    nlinarith
  rcases lt_trichotomy Φ₁ Φ₂ with h | h | h
  · have := key _ _ h₁ h₂ h; linarith
  · exact h
  · have := key _ _ h₂ h₁ h; linarith

/-- The phase angle is differentiable in the data. -/
theorem differentiableAt_phiOf {A B : ℝ → ℝ} {d : ℝ} (hA : DifferentiableAt ℝ A d)
    (hB : DifferentiableAt ℝ B d) (hA1 : 1 / 2 ≤ A d) (hB0 : 0 < B d) :
    DifferentiableAt ℝ (fun d => phiOf (A d) (B d)) d := by
  have hA0 : A d ≠ 0 := by intro h; rw [h] at hA1; linarith
  have hq : 0 < A d ^ 2 + B d ^ 2 := by positivity
  have hρ : A d < √(A d ^ 2 + B d ^ 2) := by
    rw [lt_sqrt (by linarith)]; nlinarith
  have hsq : DifferentiableAt ℝ (fun d => √(A d ^ 2 + B d ^ 2)) d :=
    ((hA.pow 2).add (hB.pow 2)).sqrt hq.ne'
  have hin : DifferentiableAt ℝ (fun d => 1 / (2 * √(A d ^ 2 + B d ^ 2))) d :=
    (hsq.const_mul 2).inv (by positivity) |>.const_mul 1 |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv])
  have harc : DifferentiableAt ℝ arccos (1 / (2 * √(A d ^ 2 + B d ^ 2))) := by
    rw [differentiableAt_arccos]
    constructor
    · have : 0 < 1 / (2 * √(A d ^ 2 + B d ^ 2)) := by positivity
      linarith
    · have : 1 / (2 * √(A d ^ 2 + B d ^ 2)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      exact this.ne
  have h1 := DifferentiableAt.comp (g := arccos) (f := fun d => 1 / (2 * √(A d ^ 2 + B d ^ 2))) d
    harc hin
  have h2 := (differentiable_arctan _).comp d (hB.div hA hA0)
  exact h1.sub h2

end AngledSofa.Paper.L1622
