import SofaProof.Obtuse.PatternII.Caps
import Sofa.ArmLength

/-!
# Lemma 14.1.5 (Contact vectors)

**Lemma 14.1.5.** On any interval suppose
`s ϱ_A' = 2 ϱ_C + c ϱ_A − 1`, `s ϱ_C' = 1 − 2 ϱ_A − c ϱ_C` (14.2)
and `A' = ϱ_A v₁`, `C' = ϱ_C v₂`, `q' = −A' − C'`. Put
`R₁ = e₁ − s ϱ_C v₁`, `R₂ = e₂ + s ϱ_A v₂`.
Then `A − q − R₁` and `C − q − R₂` are constant vectors. If `C(b) = A(a)`, the total
displacement along the two arcs is `3 (A(b) − C(a)) = [R₁ + R₂]_a^b` (14.3).

Notation (Section 14.1.1): `c = cos θ`, `s = sin θ`, `e₁(t) = u_{π/2 − γ + t}` (`Obtuse.e1`),
`e₂(t) = u_{−π/2 + t}` (`Obtuse.e2`), `v₁(t) = u_{π − γ + t} = u_{θ + t}` (`Obtuse.v1`),
`v₂(t) = u_t` (`Obtuse.v2`), with `γ = π − θ`.

"On any interval" is formalized as: on any convex set `I ⊆ ℝ`, with derivatives taken within
`I` (one-sided at the end points that belong to `I`). The radii, arcs and corner path are
arbitrary functions with these derivatives; nothing else is assumed, and `θ` is arbitrary. The
teardrop instance is `Teardrop.three_Ax` … `Teardrop.three_Cy` (`Teardrop/Contact.lean`).

## Main statements

* `contactR1`, `contactR2`: the contact vectors `R₁`, `R₂`.
* `hasDerivWithinAt_contactR1`, `hasDerivWithinAt_contactR2`: `R₁' = 2A' + C'`,
  `R₂' = A' + 2C'` (the proof of Lemma 14.1.5).
* `lemma_14_1_5`: the lemma, in full.
-/

noncomputable section

namespace AngledSofa.Paper.L1415

open Real Set Sofa AngledSofa.Obtuse
open scoped RealInnerProductSpace

/-- The contact vector `R₁ = e₁ − s ϱ_C v₁` (Lemma 14.1.5). -/
def contactR1 (θ : ℝ) (ρC : ℝ → ℝ) (t : ℝ) : ℝ² := e1 θ t - (sin θ * ρC t) • v1 θ t

/-- The contact vector `R₂ = e₂ + s ϱ_A v₂` (Lemma 14.1.5). -/
def contactR2 (θ : ℝ) (ρA : ℝ → ℝ) (t : ℝ) : ℝ² := e2 t + (sin θ * ρA t) • v2 t

theorem e1_eq (θ t : ℝ) : e1 θ t = !₂[sin (θ + t), -cos (θ + t)] := by
  ext i; fin_cases i <;> simp

theorem e2_eq (t : ℝ) : e2 t = !₂[sin t, -cos t] := by
  ext i; fin_cases i <;> simp

theorem v1_eq (θ t : ℝ) : v1 θ t = !₂[cos (θ + t), sin (θ + t)] := rfl

theorem v2_eq (t : ℝ) : v2 t = !₂[cos t, sin t] := rfl

/-- `e₁' = v₁`. -/
theorem hasDerivAt_e1 (θ t : ℝ) : HasDerivAt (fun t => e1 θ t) (v1 θ t) t := by
  have h : HasDerivAt (fun x : ℝ => π / 2 - (π - θ) + x) 1 t := by
    simpa using (hasDerivAt_id t).const_add (π / 2 - (π - θ))
  have := (hasDerivAt_u (π / 2 - (π - θ) + t)).scomp t h
  simp only [one_smul] at this
  refine this.congr_deriv ?_
  rw [v1_eq, v, show π / 2 - (π - θ) + t = θ + t - π / 2 by ring, sin_sub_pi_div_two,
    cos_sub_pi_div_two]
  simp

/-- `v₁' = −e₁`. -/
theorem hasDerivAt_v1 (θ t : ℝ) : HasDerivAt (fun t => v1 θ t) (-e1 θ t) t := by
  have h : HasDerivAt (fun x : ℝ => θ + x) 1 t := by
    simpa using (hasDerivAt_id t).const_add θ
  have := (hasDerivAt_u (θ + t)).scomp t h
  simp only [one_smul] at this
  refine this.congr_deriv ?_
  rw [e1_eq, v]
  ext i; fin_cases i <;> simp

/-- `e₂' = v₂`. -/
theorem hasDerivAt_e2 (t : ℝ) : HasDerivAt (fun t => e2 t) (v2 t) t := by
  have h : HasDerivAt (fun x : ℝ => x - π / 2) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (π / 2)
  have := (hasDerivAt_u (t - π / 2)).scomp t h
  simp only [one_smul] at this
  refine this.congr_deriv ?_
  rw [v2_eq, v, sin_sub_pi_div_two, cos_sub_pi_div_two]
  simp

/-- `v₂' = −e₂`. -/
theorem hasDerivAt_v2 (t : ℝ) : HasDerivAt (fun t => v2 t) (-e2 t) t := by
  refine (hasDerivAt_u t).congr_deriv ?_
  rw [e2_eq, v]
  ext i; fin_cases i <;> simp

/-- `v₂ = s e₁ + c v₁` (proof of Lemma 14.1.5). -/
theorem v2_eq_comb (θ t : ℝ) : v2 t = sin θ • e1 θ t + cos θ • v1 θ t := by
  rw [v2_eq, e1_eq, v1_eq]
  ext i; fin_cases i
  · simp [sin_add, cos_add]; linear_combination cos t * (sin_sq_add_cos_sq θ).symm
  · simp [sin_add, cos_add]; linear_combination sin t * (sin_sq_add_cos_sq θ).symm

/-- `v₁ = −s e₂ + c v₂` (proof of Lemma 14.1.5). -/
theorem v1_eq_comb (θ t : ℝ) : v1 θ t = (-sin θ) • e2 t + cos θ • v2 t := by
  rw [v2_eq, e2_eq, v1_eq]
  ext i; fin_cases i
  · simp [sin_add, cos_add]; ring
  · simp [sin_add, cos_add]

variable {θ : ℝ} {I : Set ℝ} {ρA ρC dA dC : ℝ → ℝ} {t : ℝ}

/-- **Proof of Lemma 14.1.5**: `R₁' = 2A' + C' = 2 ϱ_A v₁ + ϱ_C v₂`. -/
theorem hasDerivWithinAt_contactR1 (hρC : HasDerivWithinAt ρC (dC t) I t)
    (hC : sin θ * dC t = 1 - 2 * ρA t - cos θ * ρC t) :
    HasDerivWithinAt (contactR1 θ ρC) ((2 * ρA t) • v1 θ t + ρC t • v2 t) I t := by
  have h : HasDerivWithinAt (fun t => e1 θ t - (sin θ * ρC t) • v1 θ t) _ I t :=
    (hasDerivAt_e1 θ t).hasDerivWithinAt.sub
      ((hρC.const_mul (sin θ)).smul (hasDerivAt_v1 θ t).hasDerivWithinAt)
  refine h.congr_deriv ?_
  rw [v2_eq_comb θ t, smul_neg, hC]
  module

/-- **Proof of Lemma 14.1.5**: `R₂' = A' + 2C' = ϱ_A v₁ + 2 ϱ_C v₂`. -/
theorem hasDerivWithinAt_contactR2 (hρA : HasDerivWithinAt ρA (dA t) I t)
    (hA : sin θ * dA t = 2 * ρC t + cos θ * ρA t - 1) :
    HasDerivWithinAt (contactR2 θ ρA) (ρA t • v1 θ t + (2 * ρC t) • v2 t) I t := by
  have h : HasDerivWithinAt (fun t => e2 t + (sin θ * ρA t) • v2 t) _ I t :=
    (hasDerivAt_e2 t).hasDerivWithinAt.add
      ((hρA.const_mul (sin θ)).smul (hasDerivAt_v2 t).hasDerivWithinAt)
  refine h.congr_deriv ?_
  rw [v1_eq_comb θ t, smul_neg, hA]
  module

/-- A function with zero derivative within a convex set is constant there. -/
theorem eq_of_hasDerivWithinAt_zero {F : ℝ → ℝ²} (hI : Convex ℝ I)
    (hF : ∀ t ∈ I, HasDerivWithinAt F 0 I t) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    F x = F y := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : ℝ²)) (C := 0) hF
    (fun _ _ => by simp) hI hy hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

/-- **Lemma 14.1.5** (Contact vectors). On a convex set `I ⊆ ℝ` let `ϱ_A`, `ϱ_C` solve (14.2)
and let `A' = ϱ_A v₁`, `C' = ϱ_C v₂`, `q' = −A' − C'` (derivatives within `I`). Then
`A − q − R₁` and `C − q − R₂` are constant on `I`, and if `a, b ∈ I` with `C(b) = A(a)`, then
`3 (A(b) − C(a)) = [R₁ + R₂]_a^b` (14.3). -/
theorem lemma_14_1_5 (hI : Convex ℝ I) {A C q : ℝ → ℝ²}
    (hρA : ∀ t ∈ I, HasDerivWithinAt ρA (dA t) I t)
    (hρC : ∀ t ∈ I, HasDerivWithinAt ρC (dC t) I t)
    (h142A : ∀ t ∈ I, sin θ * dA t = 2 * ρC t + cos θ * ρA t - 1)
    (h142C : ∀ t ∈ I, sin θ * dC t = 1 - 2 * ρA t - cos θ * ρC t)
    (hA : ∀ t ∈ I, HasDerivWithinAt A (ρA t • v1 θ t) I t)
    (hC : ∀ t ∈ I, HasDerivWithinAt C (ρC t • v2 t) I t)
    (hq : ∀ t ∈ I, HasDerivWithinAt q (-(ρA t • v1 θ t) - ρC t • v2 t) I t) :
    (∀ x ∈ I, ∀ y ∈ I, A x - q x - contactR1 θ ρC x = A y - q y - contactR1 θ ρC y) ∧
    (∀ x ∈ I, ∀ y ∈ I, C x - q x - contactR2 θ ρA x = C y - q y - contactR2 θ ρA y) ∧
    (∀ a ∈ I, ∀ b ∈ I, C b = A a →
      (3 : ℝ) • (A b - C a) =
        (contactR1 θ ρC b + contactR2 θ ρA b) - (contactR1 θ ρC a + contactR2 θ ρA a)) := by
  have h1 : ∀ x ∈ I, ∀ y ∈ I, A x - q x - contactR1 θ ρC x = A y - q y - contactR1 θ ρC y := by
    intro x hx y hy
    refine eq_of_hasDerivWithinAt_zero (F := fun t => A t - q t - contactR1 θ ρC t) hI
      (fun t ht => ?_) hx hy
    have := ((hA t ht).sub (hq t ht)).sub (hasDerivWithinAt_contactR1 (hρC t ht) (h142C t ht))
    refine this.congr_deriv ?_
    module
  have h2 : ∀ x ∈ I, ∀ y ∈ I, C x - q x - contactR2 θ ρA x = C y - q y - contactR2 θ ρA y := by
    intro x hx y hy
    refine eq_of_hasDerivWithinAt_zero (F := fun t => C t - q t - contactR2 θ ρA t) hI
      (fun t ht => ?_) hx hy
    have := ((hC t ht).sub (hq t ht)).sub (hasDerivWithinAt_contactR2 (hρA t ht) (h142A t ht))
    refine this.congr_deriv ?_
    module
  refine ⟨h1, h2, fun a ha b hb hCA => ?_⟩
  -- `q' = −A' − C'` integrates to `q(b) − q(a) = −(A(b) − A(a)) − (C(b) − C(a))`.
  have h3 : A b + C b + q b = A a + C a + q a := by
    refine eq_of_hasDerivWithinAt_zero (F := fun t => A t + C t + q t) hI (fun t ht => ?_) hb ha
    have := ((hA t ht).add (hC t ht)).add (hq t ht)
    refine this.congr_deriv ?_
    module
  have e1 := h1 a ha b hb
  have e2 := h2 a ha b hb
  have hr1 : contactR1 θ ρC b = A b - q b - (A a - q a - contactR1 θ ρC a) := by
    rw [e1]; abel
  have hr2 : contactR2 θ ρA b = C b - q b - (C a - q a - contactR2 θ ρA a) := by
    rw [e2]; abel
  have hqb : q b = A a + C a + q a - A b - C b := by rw [← h3]; abel
  rw [hr1, hr2, hqb, hCA]
  module

end AngledSofa.Paper.L1415
