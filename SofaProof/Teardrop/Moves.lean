import SofaProof.Teardrop.SupportCorner
import SofaProof.Teardrop.HullCompact

/-!
# The teardrop is a moving sofa (Theorem 14.1.3, Lemma 14.1.1)

We prove the field `tearMoves` of `AngledSofa.ObtuseBounds`: for `π / 2 ≤ θ < π`, the
translate `placedTeardrop θ = teardrop θ + (0, 1/2)` is a moving sofa in the hallway turning by
`θ`.

1. For every `t ∈ [0, γ]` the teardrop lies in the closed convex set `fits θ t`: the two
   outer-wall half-planes of `L(t, q(t))`, the supporting half-plane at `q(t)`, and the strip
   `H`.  By `convexHull_min` it suffices to check the points of the three boundary curves,
   which is done in `Support.lean` and `SupportCorner.lean`.  This is the "Admissibility"
   part of the proof of Theorem 14.1.3.
2. `fits θ t` is carried into the hallway by the rigid motion `z ↦ R_{γ - t}(z - q(t))`
   (Section 14.1.1: `L(t, q) = q + R_{t-γ}(hallway)`).
3. The motion (Lemma 14.1.1): first slide the placed teardrop to the right by `-q₀ₓ`, which
   keeps it in the first arm, until it is in the copy `L(γ, q(γ))`; then run `t` from `γ` down
   to `0`.  At `t = 0` the teardrop lies in the second arm, since the hallway lies below
   `y = 1` and the strip `H` puts it between the two walls of the second arm.  The sofa turns
   counterclockwise by `π - θ`, as in `isMovingSofa_outerNeedle`.
-/

noncomputable section

namespace AngledSofa.Teardrop

open Real Set EuclideanGeometry
open scoped unitInterval

set_option linter.unusedSectionVars false

/-! ## Half-planes -/

/-- The closed half-plane `α x + β y ≤ c`. -/
def half (α β c : ℝ) : Set ℝ² := {z | α * z 0 + β * z 1 ≤ c}

theorem convex_half (α β c : ℝ) : Convex ℝ (half α β c) := by
  refine convex_halfSpace_le ⟨fun x y => ?_, fun r x => ?_⟩ c
  · simp only [PiLp.add_apply]; ring
  · simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- The constraints that put a point of the teardrop's frame into `L(t, q(t)) ∩ H`. -/
def fits (θ t : ℝ) : Set ℝ² :=
  half (sin (θ + t)) (-cos (θ + t)) (1 + sin (θ + t) * qx θ t - cos (θ + t) * qy θ t) ∩
  half (sin t) (-cos t) (1 + sin t * qx θ t - cos t * qy θ t) ∩
  half (Qy θ t) (-Qx θ t) (Qy θ t * qx θ t - Qx θ t * qy θ t) ∩
  half 0 (-1) (1 / 2) ∩ half 0 1 (1 / 2)

theorem convex_fits (θ t : ℝ) : Convex ℝ (fits θ t) :=
  ((((convex_half _ _ _).inter (convex_half _ _ _)).inter (convex_half _ _ _)).inter
    (convex_half _ _ _)).inter (convex_half _ _ _)

theorem mem_fits {θ t : ℝ} {z : ℝ²} :
    z ∈ fits θ t ↔ W1 θ t (z 0) (z 1) ≤ 1 ∧ W2 θ t (z 0) (z 1) ≤ 1 ∧
      0 ≤ NQ θ t (z 0) (z 1) ∧ -1 / 2 ≤ z 1 ∧ z 1 ≤ 1 / 2 := by
  simp only [fits, half, mem_inter_iff, mem_ofPred_eq, W1, W2, NQ]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩

/-- The three boundary curves of the teardrop. -/
def curves (θ : ℝ) : Set ℝ² :=
  A θ '' Icc 0 (π - θ) ∪ C θ '' Icc 0 (π - θ) ∪ q θ '' Icc 0 (π - θ)

theorem teardrop_eq (θ : ℝ) : teardrop θ = convexHull ℝ (curves θ) := rfl

theorem continuous_A (θ : ℝ) : Continuous (A θ) := by
  have h1 : Continuous (Ax θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_Ax θ t).continuousAt
  have h2 : Continuous (Ay θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_Ay θ t).continuousAt
  have : A θ = fun t => !₂[Ax θ t, Ay θ t] := funext (A_eq θ)
  rw [this]
  fun_prop

theorem continuous_C (θ : ℝ) : Continuous (C θ) := by
  have h1 : Continuous (Cx θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_Cx θ t).continuousAt
  have h2 : Continuous (Cy θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_Cy θ t).continuousAt
  have : C θ = fun t => !₂[Cx θ t, Cy θ t] := funext (C_eq θ)
  rw [this]
  fun_prop

theorem continuous_q (θ : ℝ) : Continuous (q θ) := by
  have h1 : Continuous (qx θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_qx θ t).continuousAt
  have h2 : Continuous (qy θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_qy θ t).continuousAt
  have : q θ = fun t => !₂[qx θ t, qy θ t] := funext (q_eq θ)
  rw [this]
  fun_prop

theorem isCompact_curves (θ : ℝ) : IsCompact (curves θ) :=
  ((isCompact_Icc.image (continuous_A θ)).union (isCompact_Icc.image (continuous_C θ))).union
    (isCompact_Icc.image (continuous_q θ))

theorem isCompact_teardrop (θ : ℝ) : IsCompact (teardrop θ) :=
  isCompact_convexHull (isCompact_curves θ)

theorem zero_mem_teardrop {θ : ℝ} (h : 0 ≤ π - θ) : (0 : ℝ²) ∈ teardrop θ := by
  refine subset_convexHull ℝ _ (Or.inl (Or.inl ⟨0, ⟨le_rfl, h⟩, ?_⟩))
  exact A_zero θ

namespace Angle

variable {θ : ℝ} (h : Angle θ)
include h

/-- **The teardrop lies in every hallway copy `L(t, q(t))` and in the strip `H`**
("Admissibility in Theorem 14.1.3"). -/
theorem teardrop_subset_fits {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : teardrop θ ⊆ fits θ t := by
  refine convexHull_min ?_ (convex_fits θ t)
  rintro z ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
  · rw [mem_fits]
    simp only [A_eq, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have := h.Ay_mem hu
    exact ⟨h.W1_A_le ht hu, h.W2_A_le ht hu, h.NQ_A_nonneg ht hu, by linarith, by linarith⟩
  · rw [mem_fits]
    simp only [C_eq, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have := h.Cy_mem hu
    exact ⟨h.W1_C_le ht hu, h.W2_C_le ht hu, h.NQ_C_nonneg ht hu, by linarith, by linarith⟩
  · rw [mem_fits]
    simp only [q_eq, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have := h.qy_mem hu
    exact ⟨h.W1_q_le ht hu, h.W2_q_le ht hu, h.NQ_q_nonneg ht hu, by linarith, by linarith⟩

end Angle

/-! ## The motion -/

/-- The parameter `t` of the hallway copy at time `τ`: `γ` on `[0, 1/2]`, then down to `0`. -/
def Tm (θ τ : ℝ) : ℝ := (π - θ) * min 1 (2 - 2 * τ)

/-- The fraction of the initial slide done at time `τ`. -/
def lam (τ : ℝ) : ℝ := min 1 (2 * τ)

/-- The translation part of the motion. -/
def shift (θ τ : ℝ) : ℝ² :=
  !₂[-qx θ (Tm θ τ) + (lam τ - 1) * -q0x θ, -1 / 2 - qy θ (Tm θ τ)]

/-- **The motion of the teardrop against the corner** (Lemma 14.1.1): the sofa point `p` goes
to `R_{γ - T}(p + shift)`. -/
def motion (θ : ℝ) (τ : I) : E(2) :=
  rotateTranslate (↑(π - θ - Tm θ τ)) (shift θ τ)

theorem Tm_mem {θ : ℝ} (h : 0 ≤ π - θ) (τ : I) : Tm θ τ ∈ Icc 0 (π - θ) := by
  have h0 : (0 : ℝ) ≤ τ := τ.2.1
  have h1 : (τ : ℝ) ≤ 1 := τ.2.2
  constructor
  · exact mul_nonneg h (le_min zero_le_one (by linarith))
  · exact mul_le_of_le_one_right h (min_le_left _ _)

theorem motion_apply (θ : ℝ) (τ : I) (x y : ℝ) :
    motion θ τ !₂[x, y + 1 / 2] =
      !₂[(x - qx θ (Tm θ τ) + (lam τ - 1) * -q0x θ) * cos (π - θ - Tm θ τ) -
          (y - qy θ (Tm θ τ)) * sin (π - θ - Tm θ τ),
        (x - qx θ (Tm θ τ) + (lam τ - 1) * -q0x θ) * sin (π - θ - Tm θ τ) +
          (y - qy θ (Tm θ τ)) * cos (π - θ - Tm θ τ)] := by
  rw [motion, rotateTranslate_apply]
  have : (!₂[x, y + 1 / 2] : ℝ²) + shift θ τ =
      !₂[x - qx θ (Tm θ τ) + (lam τ - 1) * -q0x θ, y - qy θ (Tm θ τ)] := by
    ext i
    fin_cases i <;> simp [shift] <;> ring
  rw [this, rotation_apply_coord, Real.Angle.cos_coe, Real.Angle.sin_coe]

theorem continuous_motion (θ : ℝ) : Continuous (motion θ) := by
  have hT : Continuous fun τ : I => Tm θ τ := by unfold Tm; fun_prop
  have hl : Continuous fun τ : I => lam τ := by unfold lam; fun_prop
  have hqx : Continuous (qx θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_qx θ t).continuousAt
  have hqy : Continuous (qy θ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_qy θ t).continuousAt
  have hs : Continuous fun τ : I => shift θ τ := by
    unfold shift
    have := hqx.comp hT
    have := hqy.comp hT
    fun_prop
  refine continuous_E2 fun x => ?_
  simp only [motion, rotateTranslate_apply, map_add, Orientation.rotation_apply,
    Real.Angle.cos_coe, Real.Angle.sin_coe]
  fun_prop

theorem motion_zero {θ : ℝ} (h : Angle θ) : motion θ 0 = .refl ℝ ℝ² := by
  have hT : Tm θ ((0 : I) : ℝ) = π - θ := by simp [Tm]
  have hl : lam ((0 : I) : ℝ) = 0 := by simp [lam]
  have hs : shift θ ((0 : I) : ℝ) = 0 := by
    rw [shift, hT, hl, h.qx_end, h.qy_end]
    ext i
    fin_cases i <;> simp
  rw [motion, hs, hT, sub_self, Real.Angle.coe_zero, rotateTranslate_zero_zero]

namespace Angle

variable {θ : ℝ} (h : Angle θ)
include h

/-- The coordinates of the moved point in terms of the support quantities. -/
theorem motion_coords {τ : I} {x y : ℝ} :
    let w := motion θ τ !₂[x, y + 1 / 2]
    w 1 = W1 θ (Tm θ τ) x y + (lam τ - 1) * -q0x θ * sin (θ + Tm θ τ) ∧
    w 0 * sin θ + w 1 * cos θ =
      W2 θ (Tm θ τ) x y + (lam τ - 1) * -q0x θ * sin (Tm θ τ) := by
  intro w
  have e1 : sin (π - θ - Tm θ τ) = sin (θ + Tm θ τ) := by
    rw [show π - θ - Tm θ τ = π - (θ + Tm θ τ) by ring, sin_pi_sub]
  have e2 : cos (π - θ - Tm θ τ) = -cos (θ + Tm θ τ) := by
    rw [show π - θ - Tm θ τ = π - (θ + Tm θ τ) by ring, cos_pi_sub]
  have e3 : cos (π - θ - Tm θ τ) * sin θ + sin (π - θ - Tm θ τ) * cos θ = sin (Tm θ τ) := by
    rw [show cos (π - θ - Tm θ τ) * sin θ + sin (π - θ - Tm θ τ) * cos θ =
      sin (π - θ - Tm θ τ + θ) by rw [sin_add]; ring,
      show π - θ - Tm θ τ + θ = π - Tm θ τ by ring, sin_pi_sub]
  have e4 : -sin (π - θ - Tm θ τ) * sin θ + cos (π - θ - Tm θ τ) * cos θ = -cos (Tm θ τ) := by
    rw [show -sin (π - θ - Tm θ τ) * sin θ + cos (π - θ - Tm θ τ) * cos θ =
      cos (π - θ - Tm θ τ + θ) by rw [cos_add]; ring,
      show π - θ - Tm θ τ + θ = π - Tm θ τ by ring, cos_pi_sub]
  simp only [w, motion_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor
  · rw [e1, e2]; unfold W1; ring
  · unfold W2
    linear_combination (x - qx θ (Tm θ τ) + (lam τ - 1) * -q0x θ) * e3 +
      (y - qy θ (Tm θ τ)) * e4

theorem q0x_neg : q0x θ < 0 := by
  unfold q0x
  have := two_sub_cos_pos θ
  have := h.sin_pos
  rw [neg_div]
  exact neg_neg_of_pos (by positivity)

/-- **The key step**: the moved sofa stays in the hallway, starts in the first arm and ends in
the second arm. -/
theorem motion_mem {τ : I} {x y : ℝ} (hz : !₂[x, y] ∈ teardrop θ) :
    let w := motion θ τ !₂[x, y + 1 / 2]
    w 0 * sin θ + w 1 * cos θ ≤ 1 ∧ w 1 ≤ 1 ∧ (0 ≤ w 1 ∨ 0 ≤ w 0 * sin θ + w 1 * cos θ) ∧
      ((τ : ℝ) ≤ 1 / 2 → 0 ≤ w 1) ∧ ((τ : ℝ) = 1 → 0 ≤ w 0 * sin θ + w 1 * cos θ) := by
  intro w
  obtain ⟨hw1, hw2⟩ := h.motion_coords (τ := τ) (x := x) (y := y)
  replace hw1 : w 1 = _ := hw1
  replace hw2 : w 0 * sin θ + w 1 * cos θ = _ := hw2
  have hT := Tm_mem h.gamma_pos.le τ
  have hf := h.teardrop_subset_fits hT hz
  rw [mem_fits] at hf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hf
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  have hd : 0 < -q0x θ := by linarith [h.q0x_neg]
  have hl1 : lam τ ≤ 1 := min_le_left _ _
  have hsT : 0 ≤ sin (θ + Tm θ τ) := h.sin_theta_add_nonneg (by linarith [hT.1, h.gamma_pos]) hT.2
  have hsT' : 0 ≤ sin (Tm θ τ) := h.sin_nonneg' hT
  have c1 : (lam τ - 1) * -q0x θ * sin (θ + Tm θ τ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd.le) hsT
  have c2 : (lam τ - 1) * -q0x θ * sin (Tm θ τ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd.le) hsT'
  have τ0 : (0 : ℝ) ≤ τ := τ.2.1
  have τ1 : (τ : ℝ) ≤ 1 := τ.2.2
  -- In the first half the hallway copy is `L(γ, q(γ))`, whose wall `e₁` is horizontal.
  have first : (τ : ℝ) ≤ 1 / 2 → 0 ≤ w 1 := by
    intro hτ
    have hTγ : Tm θ τ = π - θ := by
      rw [Tm, min_eq_left (by linarith), mul_one]
    rw [hw1, hTγ, show θ + (π - θ) = π by ring, sin_pi, mul_zero, add_zero]
    unfold W1
    rw [show θ + (π - θ) = π by ring, sin_pi, cos_pi, h.qy_end]
    linarith
  refine ⟨by rw [hw2]; linarith, by rw [hw1]; linarith, ?_, first, ?_⟩
  · rcases le_total (τ : ℝ) (1 / 2) with hτ | hτ
    · exact Or.inl (first hτ)
    · -- In the second half `λ = 1` and the supporting half-plane at `q(t)` excludes the wedge.
      have hl : lam τ = 1 := min_eq_left (by linarith)
      rw [hw2, hw1, hl]
      simp only [sub_self, zero_mul, add_zero]
      rw [NQ_eq] at f3
      have := h.ρA_pos hT.1 hT.2
      have := h.ρC_pos hT.1 hT.2
      by_contra hc
      push Not at hc
      nlinarith
  · intro hτ
    have hTz : Tm θ τ = 0 := by rw [Tm, hτ]; simp
    rw [hw2, hTz]
    simp only [sin_zero, mul_zero, add_zero]
    unfold W2
    rw [sin_zero, cos_zero, qy_zero]
    linarith

end Angle

theorem mem_placedTeardrop {θ : ℝ} {p : ℝ²} :
    p ∈ placedTeardrop θ ↔ !₂[p 0, p 1 - 1 / 2] ∈ teardrop θ := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    convert hz using 1
    ext i; fin_cases i <;> simp
  · intro hp
    refine ⟨_, hp, ?_⟩
    ext i; fin_cases i <;> simp

theorem eq_mk_add (p : ℝ²) : p = !₂[p 0, p 1 - 1 / 2 + 1 / 2] := by
  ext i; fin_cases i <;> simp

/-- **`tearMoves`** (Theorem 14.1.3, the moving-sofa part): for `π / 2 ≤ θ < π` the placed
teardrop is a moving sofa in the hallway turning by `θ`. -/
theorem isMovingSofa_placedTeardrop {θ : ℝ} (h₀ : π / 2 ≤ θ) (h₁ : θ < π) :
    IsMovingSofa θ (placedTeardrop θ) (motion θ) := by
  have h : Angle θ := ⟨h₀, h₁⟩
  have hplace : placedTeardrop θ = (fun z : ℝ² => z + !₂[0, 1 / 2]) '' teardrop θ := rfl
  have hcont : Continuous fun z : ℝ² => z + !₂[0, 1 / 2] := by fun_prop
  -- Every point of the placed teardrop, written as `(x, y + 1/2)`.
  have hmem : ∀ p ∈ placedTeardrop θ, ∀ τ : I,
      let w := motion θ τ p
      w 0 * sin θ + w 1 * cos θ ≤ 1 ∧ w 1 ≤ 1 ∧ (0 ≤ w 1 ∨ 0 ≤ w 0 * sin θ + w 1 * cos θ) ∧
        ((τ : ℝ) ≤ 1 / 2 → 0 ≤ w 1) ∧ ((τ : ℝ) = 1 → 0 ≤ w 0 * sin θ + w 1 * cos θ) := by
    intro p hp τ
    rw [mem_placedTeardrop] at hp
    rw [eq_mk_add p]
    exact h.motion_mem hp
  refine ⟨?_, ?_, continuous_motion θ, motion_zero h, ?_, ?_, ?_⟩
  · rw [hplace]
    exact ((convex_convexHull ℝ _).isConnected ⟨0, zero_mem_teardrop h.gamma_pos.le⟩).image _
      hcont.continuousOn
  · rw [hplace]
    exact ((isCompact_teardrop θ).image hcont).isClosed
  · intro p hp
    obtain ⟨m1, m2, -, m4, -⟩ := hmem p hp 0
    rw [motion_zero h] at m1 m2 m4
    rw [mem_firstArm]
    exact ⟨m1, m4 (by simp), m2⟩
  · rintro τ _ ⟨p, hp, rfl⟩
    obtain ⟨m1, m2, m3, -, -⟩ := hmem p hp τ
    rw [mem_hallway]
    exact ⟨m1, m2, m3⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨m1, m2, -, -, m5⟩ := hmem p hp 1
    rw [mem_secondArm]
    exact ⟨m5 (by simp), m1, m2⟩

/-- The field `tearMoves` of `ObtuseBounds`. -/
theorem tearMoves : ∀ θ : ℝ, π / 2 ≤ θ → θ < π → ∃ m, IsMovingSofa θ (placedTeardrop θ) m :=
  fun _ h₀ h₁ => ⟨_, isMovingSofa_placedTeardrop h₀ h₁⟩

end AngledSofa.Teardrop
