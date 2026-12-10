import SofaProof.Paper.Ch18AttainRadii
import SofaProof.Teardrop.Support

/-!
# Corollary 18.7.1, part 3: the outer walls, the strip and the last strip

Fix `t ∈ [0, ϰ]` and the hallway copy `L(t, q(t))` with outer normals
`e₁(t) = (sin(θ + t), −cos(θ + t))` and `e₂(t) = (sin t, −cos t)`. Every point `z` of the
generators of the body bounded by `Γ_{d*}` (the arcs `A`, `C`, `q` on `[0, ϰ]` and the two
vertices `P⁺ = (0, ½)`, `P⁻ = (−tan(ε/2), −½)`) satisfies

* `e_i(t) · (z − q(t)) ≤ 1` (`W1_*_le`, `W2_*_le`): `S` lies behind the two outer walls
  (Proposition 18.5.1(c) and the proof of Corollary 18.7.1);
* `|z₂| ≤ ½` (`*_mem_H`): `S ⊆ H`, with the two horizontal segments on the edges of `H`;
* `a₀ − 1 ≤ n · z ≤ a₀` with `n = (sin ε, cos ε)` and `a₀ = ½ cos ε` (`*_mem_strip`): `S` lies
  in the last strip, bounded by the lines `Π±` through `P±`.

As in the teardrop (`Teardrop/Support.lean`), each inequality is proved by integrating the sign
of the tangent along the boundary from the contact point, in the direction in which the tangent
turns by at most `π`. The two inclined segments and the two horizontal segments enter through
their end points: `P⁺ = A(ϰ) + ℓ_ε v = q(0) + (ℓ_ε, 0)` and
`P⁻ = q(ϰ) − ℓ_ε v = C(0) − (ℓ_ε, 0)` with `v = (−cos ε, sin ε)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.Attain

open Real Set PartialQ
open Teardrop (le_of_hasDerivAt_nonneg le_of_hasDerivAt_nonpos le_of_deriv_sign trig1 trig2 trig3 trig4)

set_option linter.unusedSectionVars false

/-! ## Linear functionals along the three arcs -/

/-- `p A(u)₁ + r A(u)₂`. -/
def LA (θ ε p r u : ℝ) : ℝ := p * Ax θ ε u + r * Ay θ ε u
/-- `p C(u)₁ + r C(u)₂`. -/
def LC (θ ε p r u : ℝ) : ℝ := p * Cx θ ε u + r * Cy θ ε u
/-- `p q(u)₁ + r q(u)₂`. -/
def Lq (θ ε p r u : ℝ) : ℝ := p * qsx θ ε u + r * qsy θ ε u

/-- `e₁(t) · (z − q(t))`. -/
def W1 (θ ε t zx zy : ℝ) : ℝ :=
  sin (θ + t) * (zx - qsx θ ε t) - cos (θ + t) * (zy - qsy θ ε t)

/-- `e₂(t) · (z − q(t))`. -/
def W2 (θ ε t zx zy : ℝ) : ℝ := sin t * (zx - qsx θ ε t) - cos t * (zy - qsy θ ε t)

/-- `n · z` with `n = e₁(ϰ) = (sin ε, cos ε)`. -/
def Nz (ε zx zy : ℝ) : ℝ := sin ε * zx + cos ε * zy

variable {θ ε : ℝ}

namespace Std

variable (h : Std θ ε)
include h

theorem hasDerivAt_LA (p r u : ℝ) :
    HasDerivAt (LA θ ε p r) (rhoAK θ ε u * (p * cos (θ + u) + r * sin (θ + u))) u := by
  have := ((h.hasDerivAt_Ax u).const_mul p).add ((h.hasDerivAt_Ay u).const_mul r)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_LC (p r u : ℝ) :
    HasDerivAt (LC θ ε p r) (rhoCK θ ε u * (p * cos u + r * sin u)) u := by
  have := ((h.hasDerivAt_Cx u).const_mul p).add ((h.hasDerivAt_Cy u).const_mul r)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_Lq (p r u : ℝ) :
    HasDerivAt (Lq θ ε p r)
      (-(rhoAK θ ε u * (p * cos (θ + u) + r * sin (θ + u))) -
        rhoCK θ ε u * (p * cos u + r * sin u)) u := by
  have := ((hasDerivAt_qsx ε h.angle u).const_mul p).add ((hasDerivAt_qsy ε h.angle u).const_mul r)
  exact this.congr_deriv (by ring)

theorem LC_kap (p r : ℝ) : LC θ ε p r (kap θ ε) = LA θ ε p r 0 := by
  unfold LC LA; rw [h.Cx_kap, h.Cy_kap]

/-! ## Trigonometric signs on `[0, ϰ]` -/

theorem zero_mem : (0 : ℝ) ∈ Icc 0 (kap θ ε) := ⟨le_rfl, h.kap_pos.le⟩
theorem kap_mem : kap θ ε ∈ Icc 0 (kap θ ε) := ⟨h.kap_pos.le, le_rfl⟩

theorem sin_sub_nonneg {x t : ℝ} (hx : x ∈ Icc 0 (kap θ ε)) (ht : t ∈ Icc 0 (kap θ ε))
    (hxt : t ≤ x) : 0 ≤ sin (x - t) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx.2, ht.1, h.kap_lt, pi_pos])

theorem sin_sub_nonpos {x t : ℝ} (hx : x ∈ Icc 0 (kap θ ε)) (ht : t ∈ Icc 0 (kap θ ε))
    (hxt : x ≤ t) : sin (x - t) ≤ 0 := by
  have := h.sin_sub_nonneg ht hx hxt
  rw [← neg_sub, sin_neg]; linarith

/-- `sin (θ + y) ≥ 0` for `−ϰ ≤ y ≤ ϰ + ε`. -/
theorem sin_theta_add_nonneg {y : ℝ} (hy₀ : -kap θ ε ≤ y) (hy₁ : y ≤ kap θ ε + ε) :
    0 ≤ sin (θ + y) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [h.kap_le_theta])
    (by have := h.theta_add_kap; linarith)

theorem sin_theta_add_pos {x : ℝ} (hx : x ∈ Icc 0 (kap θ ε)) : 0 < sin (θ + x) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hx.1, h.h0, pi_pos])
    (by have := h.theta_add_kap; linarith [hx.2, h.hε0])

theorem cos_theta_add_nonpos {x : ℝ} (hx : x ∈ Icc 0 (kap θ ε)) : cos (θ + x) ≤ 0 :=
  cos_nonpos_of_pi_div_two_le_of_le (by linarith [h.h0, hx.1])
    (by have := h.theta_add_kap; linarith [hx.2, pi_pos, h.hε0])

theorem sin_nonneg' {x : ℝ} (hx : x ∈ Icc 0 (kap θ ε)) : 0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, h.kap_lt, pi_pos])

theorem cos_nonneg' {x : ℝ} (hx : x ∈ Icc 0 (kap θ ε)) : 0 ≤ cos x :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1, pi_pos]) (by linarith [hx.2, h.kap_lt])

theorem cos_sub_nonneg {x t : ℝ} (hx : x ∈ Icc 0 (kap θ ε)) (ht : t ∈ Icc 0 (kap θ ε)) :
    0 ≤ cos (x - t) :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1, ht.2, h.kap_lt])
    (by linarith [hx.2, ht.1, h.kap_lt])

/-- `sin (t + ε) ≥ 0` on `[0, ϰ]`. -/
theorem sin_add_eps_nonneg {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : 0 ≤ sin (t + ε) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, h.hε0])
    (by unfold kap at ht; linarith [ht.2, h.h0, pi_pos])

/-- `sin (θ + t + ε) ≥ 0` on `[0, ϰ]`. -/
theorem sin_theta_add_eps_nonneg {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : 0 ≤ sin (θ + t + ε) := by
  have := h.sin_theta_add_nonneg (y := t + ε) (by linarith [ht.1, h.hε0, h.kap_pos])
    (by linarith [ht.2])
  rwa [← add_assoc] at this

/-! ## Contact points -/

theorem W1_A_self (t : ℝ) : W1 θ ε t (Ax θ ε t) (Ay θ ε t) = 1 := by
  unfold W1 Ax Ay R1x R1y
  linear_combination sin_sq_add_cos_sq (θ + t)

theorem W2_C_self (t : ℝ) : W2 θ ε t (Cx θ ε t) (Cy θ ε t) = 1 := by
  unfold W2 Cx Cy R2x R2y
  linear_combination sin_sq_add_cos_sq t

/-! ## The outer wall `e₁` -/

/-- Along `A`, the projection on `e₁(t)` is largest at `A(t)`. -/
theorem LA_e1_le {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    LA θ ε (sin (θ + t)) (-cos (θ + t)) u ≤ LA θ ε (sin (θ + t)) (-cos (θ + t)) t := by
  refine le_of_deriv_sign ht hu (fun x _ => h.hasDerivAt_LA _ _ x) ?_ ?_
  · intro x hx hxt
    rw [trig1]
    have := h.rhoAK_pos hx
    have := h.sin_sub_nonneg ht hx hxt
    positivity
  · intro x hx htx
    rw [trig1]
    exact mul_nonpos_of_nonneg_of_nonpos (h.rhoAK_pos hx).le (h.sin_sub_nonpos ht hx htx)

/-- Along `C`, the projection on `e₁(t)` increases up to the tip `C(ϰ) = A(0)`. -/
theorem LC_e1_le {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    LC θ ε (sin (θ + t)) (-cos (θ + t)) u ≤ LA θ ε (sin (θ + t)) (-cos (θ + t)) 0 := by
  rw [← h.LC_kap]
  refine le_of_hasDerivAt_nonneg hu.2 (fun x _ => h.hasDerivAt_LC _ _ x) fun x hx => ?_
  rw [trig2]
  have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hu.1.trans hx.1, hx.2⟩
  have := h.rhoCK_pos hx'
  have := h.sin_theta_add_nonneg (y := t - x) (by linarith [ht.1, hx'.2])
    (by linarith [ht.2, hx'.1, h.hε0])
  rw [← add_sub_assoc] at this
  positivity

theorem W1_A_le {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    W1 θ ε t (Ax θ ε u) (Ay θ ε u) ≤ 1 := by
  have e : W1 θ ε t (Ax θ ε u) (Ay θ ε u) = W1 θ ε t (Ax θ ε t) (Ay θ ε t) +
      (LA θ ε (sin (θ + t)) (-cos (θ + t)) u - LA θ ε (sin (θ + t)) (-cos (θ + t)) t) := by
    unfold W1 LA; ring
  rw [e, h.W1_A_self]
  linarith [h.LA_e1_le ht hu]

theorem W1_C_le {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    W1 θ ε t (Cx θ ε u) (Cy θ ε u) ≤ 1 := by
  have e : W1 θ ε t (Cx θ ε u) (Cy θ ε u) = W1 θ ε t (Ax θ ε t) (Ay θ ε t) +
      (LC θ ε (sin (θ + t)) (-cos (θ + t)) u - LA θ ε (sin (θ + t)) (-cos (θ + t)) t) := by
    unfold W1 LA LC; ring
  rw [e, h.W1_A_self]
  linarith [h.LC_e1_le ht hu, h.LA_e1_le ht h.zero_mem]

/-- `e₁(t) · (P⁺ − A(ϰ)) = −ℓ_ε sin(θ + t + ε) ≤ 0`. -/
theorem W1_Pp_le {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : W1 θ ε t 0 (1 / 2) ≤ 1 := by
  have h1 := h.W1_A_le ht h.kap_mem
  rw [h.Ax_kap, h.Ay_kap] at h1
  have e : W1 θ ε t 0 (1 / 2) = W1 θ ε t (ellII θ ε * cos ε) (1 / 2 - ellII θ ε * sin ε) -
      ellII θ ε * sin (θ + t + ε) := by
    unfold W1; rw [sin_add (θ + t)]; ring
  have := mul_nonneg h.ell_pos.le (h.sin_theta_add_eps_nonneg ht)
  linarith

/-- `e₁(t) · (P⁻ − C(0)) = −ℓ_ε sin(θ + t) ≤ 0`. -/
theorem W1_Pm_le {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    W1 θ ε t (-tan (ε / 2)) (-(1 / 2)) ≤ 1 := by
  have h1 := h.W1_C_le ht h.zero_mem
  rw [h.Cx_zero, h.Cy_zero] at h1
  have e : W1 θ ε t (-tan (ε / 2)) (-(1 / 2)) =
      W1 θ ε t (-tan (ε / 2) + ellII θ ε) (-(1 / 2)) - ellII θ ε * sin (θ + t) := by
    unfold W1; ring
  have := mul_nonneg h.ell_pos.le (h.sin_theta_add_pos ht).le
  linarith

theorem W1_q_le {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    W1 θ ε t (qsx θ ε u) (qsy θ ε u) ≤ 1 := by
  rcases le_total t u with htu | hut
  · -- `q(u) = A(u) − R₁(u)` and `e₁(t) · R₁(u) ≥ 0`.
    have e : W1 θ ε t (qsx θ ε u) (qsy θ ε u) = W1 θ ε t (Ax θ ε u) (Ay θ ε u) -
        (cos (u - t) - sin θ * rhoCK θ ε u * sin (t - u)) := by
      have : cos (u - t) - sin θ * rhoCK θ ε u * sin (t - u) =
          sin (θ + t) * R1x θ ε u - cos (θ + t) * R1y θ ε u := by
        rw [R1x, R1y, show u - t = (θ + u) - (θ + t) by ring,
          show t - u = (θ + t) - (θ + u) by ring, cos_sub, sin_sub]
        ring
      rw [this]; unfold W1 Ax Ay; ring
    have h3 := h.cos_sub_nonneg hu ht
    have h4 : 0 ≤ sin θ * rhoCK θ ε u * -sin (t - u) := by
      have := h.sin_sub_nonpos ht hu htu
      have := h.rhoCK_pos hu
      have := h.sin_pos
      have : 0 ≤ -sin (t - u) := by linarith
      positivity
    rw [e]
    linarith [h.W1_A_le ht hu]
  · -- Along `q` the projection decreases on `[0, t]`; compare with `q(0)`, `P⁺` and `A(ϰ)`.
    have hq : Lq θ ε (sin (θ + t)) (-cos (θ + t)) u ≤ Lq θ ε (sin (θ + t)) (-cos (θ + t)) 0 := by
      refine le_of_hasDerivAt_nonpos hu.1 (fun x _ => h.hasDerivAt_Lq _ _ x) fun x hx => ?_
      rw [trig1, trig2]
      have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hx.1, hx.2.trans hu.2⟩
      have h5 : 0 ≤ sin (t - x) := h.sin_sub_nonneg ht hx' (hx.2.trans hut)
      have h6 : 0 ≤ sin (θ + t - x) := by
        have := h.sin_theta_add_nonneg (y := t - x) (by linarith [ht.1, hx'.2])
          (by linarith [ht.2, hx'.1, h.hε0])
        rwa [← add_sub_assoc] at this
      nlinarith [mul_nonneg (h.rhoAK_pos hx').le h5, mul_nonneg (h.rhoCK_pos hx').le h6]
    have hedge : W1 θ ε t (qsx θ ε 0) (qsy θ ε 0) =
        W1 θ ε t 0 (1 / 2) - ellII θ ε * sin (θ + t) := by
      rw [qsx_zero, qsy_zero]; unfold W1; ring
    have h7 := mul_nonneg h.ell_pos.le (h.sin_theta_add_pos ht).le
    have h8 := h.W1_Pp_le ht
    have e : W1 θ ε t (qsx θ ε u) (qsy θ ε u) - W1 θ ε t (qsx θ ε 0) (qsy θ ε 0) =
        Lq θ ε (sin (θ + t)) (-cos (θ + t)) u - Lq θ ε (sin (θ + t)) (-cos (θ + t)) 0 := by
      unfold W1 Lq; ring
    linarith

/-! ## The outer wall `e₂` -/

theorem LC_e2_le {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    LC θ ε (sin t) (-cos t) u ≤ LC θ ε (sin t) (-cos t) t := by
  refine le_of_deriv_sign ht hu (fun x _ => h.hasDerivAt_LC _ _ x) ?_ ?_
  · intro x hx hxt
    rw [trig3]
    have := h.rhoCK_pos hx
    have := h.sin_sub_nonneg ht hx hxt
    positivity
  · intro x hx htx
    rw [trig3]
    exact mul_nonpos_of_nonneg_of_nonpos (h.rhoCK_pos hx).le (h.sin_sub_nonpos ht hx htx)

/-- Along `A`, the projection on `e₂(t)` decreases from the tip `A(0) = C(ϰ)`. -/
theorem LA_e2_le {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    LA θ ε (sin t) (-cos t) u ≤ LC θ ε (sin t) (-cos t) (kap θ ε) := by
  rw [h.LC_kap]
  refine le_of_hasDerivAt_nonpos hu.1 (fun x _ => h.hasDerivAt_LA _ _ x) fun x hx => ?_
  rw [trig4]
  have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hx.1, hx.2.trans hu.2⟩
  have := h.rhoAK_pos hx'
  have : 0 ≤ sin (θ + x - t) := by
    have := h.sin_theta_add_nonneg (y := x - t) (by linarith [ht.2, hx'.1])
      (by linarith [ht.1, hx'.2, h.hε0])
    rwa [← add_sub_assoc] at this
  nlinarith

theorem W2_C_le {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    W2 θ ε t (Cx θ ε u) (Cy θ ε u) ≤ 1 := by
  have e : W2 θ ε t (Cx θ ε u) (Cy θ ε u) = W2 θ ε t (Cx θ ε t) (Cy θ ε t) +
      (LC θ ε (sin t) (-cos t) u - LC θ ε (sin t) (-cos t) t) := by
    unfold W2 LC; ring
  rw [e, h.W2_C_self]
  linarith [h.LC_e2_le ht hu]

theorem W2_A_le {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    W2 θ ε t (Ax θ ε u) (Ay θ ε u) ≤ 1 := by
  have e : W2 θ ε t (Ax θ ε u) (Ay θ ε u) = W2 θ ε t (Cx θ ε t) (Cy θ ε t) +
      (LA θ ε (sin t) (-cos t) u - LC θ ε (sin t) (-cos t) t) := by
    unfold W2 LA LC; ring
  rw [e, h.W2_C_self]
  linarith [h.LA_e2_le ht hu, h.LC_e2_le ht h.kap_mem]

/-- `e₂(t) · (P⁺ − A(ϰ)) = −ℓ_ε sin(t + ε) ≤ 0`. -/
theorem W2_Pp_le {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : W2 θ ε t 0 (1 / 2) ≤ 1 := by
  have h1 := h.W2_A_le ht h.kap_mem
  rw [h.Ax_kap, h.Ay_kap] at h1
  have e : W2 θ ε t 0 (1 / 2) = W2 θ ε t (ellII θ ε * cos ε) (1 / 2 - ellII θ ε * sin ε) -
      ellII θ ε * sin (t + ε) := by
    unfold W2; rw [sin_add t]; ring
  have := mul_nonneg h.ell_pos.le (h.sin_add_eps_nonneg ht)
  linarith

/-- `e₂(t) · (P⁻ − C(0)) = −ℓ_ε sin t ≤ 0`. -/
theorem W2_Pm_le {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    W2 θ ε t (-tan (ε / 2)) (-(1 / 2)) ≤ 1 := by
  have h1 := h.W2_C_le ht h.zero_mem
  rw [h.Cx_zero, h.Cy_zero] at h1
  have e : W2 θ ε t (-tan (ε / 2)) (-(1 / 2)) =
      W2 θ ε t (-tan (ε / 2) + ellII θ ε) (-(1 / 2)) - ellII θ ε * sin t := by
    unfold W2; ring
  have := mul_nonneg h.ell_pos.le (h.sin_nonneg' ht)
  linarith

theorem W2_q_le {t u : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) (hu : u ∈ Icc 0 (kap θ ε)) :
    W2 θ ε t (qsx θ ε u) (qsy θ ε u) ≤ 1 := by
  rcases le_total u t with hut | htu
  · -- `q(u) = C(u) − R₂(u)` and `e₂(t) · R₂(u) ≥ 0`.
    have e : W2 θ ε t (qsx θ ε u) (qsy θ ε u) = W2 θ ε t (Cx θ ε u) (Cy θ ε u) -
        (cos (t - u) + sin θ * rhoAK θ ε u * sin (t - u)) := by
      have : cos (t - u) + sin θ * rhoAK θ ε u * sin (t - u) =
          sin t * R2x θ ε u - cos t * R2y θ ε u := by
        rw [R2x, R2y, cos_sub, sin_sub]
        ring
      rw [this]; unfold W2 Cx Cy; ring
    have h3 := h.cos_sub_nonneg ht hu
    have h4 : 0 ≤ sin θ * rhoAK θ ε u * sin (t - u) := by
      have := h.sin_sub_nonneg ht hu hut
      have := h.rhoAK_pos hu
      have := h.sin_pos
      positivity
    rw [e]
    linarith [h.W2_C_le ht hu]
  · have hq : Lq θ ε (sin t) (-cos t) u ≤ Lq θ ε (sin t) (-cos t) (kap θ ε) := by
      refine le_of_hasDerivAt_nonneg hu.2 (fun x _ => h.hasDerivAt_Lq _ _ x) fun x hx => ?_
      rw [trig4, trig3]
      have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hu.1.trans hx.1, hx.2⟩
      have h5 : sin (t - x) ≤ 0 := h.sin_sub_nonpos ht hx' (htu.trans hx.1)
      have h6 : 0 ≤ sin (θ + x - t) := by
        have := h.sin_theta_add_nonneg (y := x - t) (by linarith [ht.2, hx'.1])
          (by linarith [ht.1, hx'.2, h.hε0])
        rwa [← add_sub_assoc] at this
      nlinarith [mul_nonneg (h.rhoAK_pos hx').le h6,
        mul_nonpos_of_nonneg_of_nonpos (h.rhoCK_pos hx').le h5]
    -- `q(ϰ) − C(0) = (−ℓ(1 + cos ε), ℓ sin ε)`.
    have hedge : W2 θ ε t (qsx θ ε (kap θ ε)) (qsy θ ε (kap θ ε)) =
        W2 θ ε t (Cx θ ε 0) (Cy θ ε 0) - ellII θ ε * (sin t + sin (t + ε)) := by
      rw [h.Cx_zero, h.Cy_zero, h.qsx_kap, h.qsy_kap]; unfold W2; rw [sin_add t]; ring
    have h7 : 0 ≤ ellII θ ε * (sin t + sin (t + ε)) :=
      mul_nonneg h.ell_pos.le (add_nonneg (h.sin_nonneg' ht) (h.sin_add_eps_nonneg ht))
    have h8 := h.W2_C_le ht h.zero_mem
    have e : W2 θ ε t (qsx θ ε u) (qsy θ ε u) -
        W2 θ ε t (qsx θ ε (kap θ ε)) (qsy θ ε (kap θ ε)) =
        Lq θ ε (sin t) (-cos t) u - Lq θ ε (sin t) (-cos t) (kap θ ε) := by
      unfold W2 Lq; ring
    linarith

/-! ## The strip `H = {|z₂| ≤ ½}` -/

theorem Ay_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ kap θ ε) :
    Ay θ ε a ≤ Ay θ ε b :=
  le_of_hasDerivAt_nonneg hab (fun x _ => h.hasDerivAt_Ay x) fun _ hx =>
    mul_nonneg (h.rhoAK_pos ⟨ha.trans hx.1, hx.2.trans hb⟩).le
      (h.sin_theta_add_pos ⟨ha.trans hx.1, hx.2.trans hb⟩).le

theorem Cy_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ kap θ ε) :
    Cy θ ε a ≤ Cy θ ε b :=
  le_of_hasDerivAt_nonneg hab (fun x _ => h.hasDerivAt_Cy x) fun _ hx =>
    mul_nonneg (h.rhoCK_pos ⟨ha.trans hx.1, hx.2.trans hb⟩).le
      (h.sin_nonneg' ⟨ha.trans hx.1, hx.2.trans hb⟩)

/-- `q'₂ = −(ϱ_A sin(θ + x) + ϱ_C sin x) < 0`. -/
theorem Qy_neg {x : ℝ} (hx : x ∈ Icc 0 (kap θ ε)) :
    -(rhoAK θ ε x * sin (θ + x)) - rhoCK θ ε x * sin x < 0 := by
  have := mul_pos (h.rhoAK_pos hx) (h.sin_theta_add_pos hx)
  have := mul_nonneg (h.rhoCK_pos hx).le (h.sin_nonneg' hx)
  linarith

theorem qsy_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ kap θ ε) :
    qsy θ ε b ≤ qsy θ ε a :=
  le_of_hasDerivAt_nonpos hab (fun x _ => hasDerivAt_qsy ε h.angle x) fun _ hx =>
    (h.Qy_neg ⟨ha.trans hx.1, hx.2.trans hb⟩).le

theorem ell_sin_nonneg : 0 ≤ ellII θ ε * sin ε :=
  mul_nonneg h.ell_pos.le (sin_nonneg_of_nonneg_of_le_pi h.hε0.le
    (by linarith [h.hε1, h.h0, pi_pos]))

theorem Ay_mem_H {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) :
    -(1 / 2) ≤ Ay θ ε u ∧ Ay θ ε u ≤ 1 / 2 := by
  have h1 := h.Ay_mono hu.1 hu.2 le_rfl
  have h2 := h.Ay_mono le_rfl hu.1 hu.2
  have h3 := h.Cy_mono le_rfl h.kap_pos.le le_rfl
  rw [h.Ay_kap] at h1
  rw [h.Cy_kap, h.Cy_zero] at h3
  have := h.ell_sin_nonneg
  constructor <;> linarith

theorem Cy_mem_H {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) :
    -(1 / 2) ≤ Cy θ ε u ∧ Cy θ ε u ≤ 1 / 2 := by
  have h1 := h.Cy_mono hu.1 hu.2 le_rfl
  have h2 := h.Cy_mono le_rfl hu.1 hu.2
  have h3 := h.Ay_mono le_rfl h.kap_pos.le le_rfl
  rw [h.Cy_kap] at h1
  rw [h.Cy_zero] at h2
  rw [h.Ay_kap] at h3
  have := h.ell_sin_nonneg
  constructor <;> linarith

theorem qsy_mem_H {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) :
    -(1 / 2) ≤ qsy θ ε u ∧ qsy θ ε u ≤ 1 / 2 := by
  have h1 := h.qsy_anti hu.1 hu.2 le_rfl
  have h2 := h.qsy_anti le_rfl hu.1 hu.2
  rw [h.qsy_kap] at h1
  rw [qsy_zero] at h2
  have := h.ell_sin_nonneg
  constructor <;> linarith

/-! ## The last strip `a₀ − 1 ≤ n · z ≤ a₀` -/

/-- `n · z − (a₀ − 1) = e₁(ϰ) · (z − q(ϰ))`, `a₀ = ½ cos ε`. -/
theorem Nz_eq_W1 (zx zy : ℝ) : Nz ε zx zy = cos ε / 2 - 1 + W1 θ ε (kap θ ε) zx zy := by
  have h2 := h.tan_half_mul'
  unfold Nz W1
  rw [h.theta_add_kap, sin_pi_sub, cos_pi_sub, h.qsx_kap, h.qsy_kap]
  linear_combination -h2

theorem Nz_le_of_W1 {zx zy : ℝ} (hz : W1 θ ε (kap θ ε) zx zy ≤ 1) :
    Nz ε zx zy ≤ cos ε / 2 := by
  rw [h.Nz_eq_W1]; linarith

theorem Nz_Pm : Nz ε (-tan (ε / 2)) (-(1 / 2)) = cos ε / 2 - 1 := by
  have h2 := h.tan_half_mul'
  unfold Nz; linear_combination -h2

theorem Nz_Pp : Nz ε 0 (1 / 2) = cos ε / 2 := by unfold Nz; ring

theorem hasDerivAt_Nq (x : ℝ) : HasDerivAt (fun u => Nz ε (qsx θ ε u) (qsy θ ε u))
    (-(rhoAK θ ε x * sin (θ + x + ε)) - rhoCK θ ε x * sin (x + ε)) x := by
  have := ((hasDerivAt_qsx ε h.angle x).const_mul (sin ε)).add
    ((hasDerivAt_qsy ε h.angle x).const_mul (cos ε))
  refine this.congr_deriv ?_
  rw [sin_add (θ + x), sin_add x]; ring

theorem Nq_ge {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) :
    cos ε / 2 - 1 ≤ Nz ε (qsx θ ε u) (qsy θ ε u) := by
  have hk : Nz ε (qsx θ ε (kap θ ε)) (qsy θ ε (kap θ ε)) = cos ε / 2 - 1 := by
    rw [h.Nz_eq_W1]; unfold W1; ring
  rw [← hk]
  refine le_of_hasDerivAt_nonpos (f := fun u => Nz ε (qsx θ ε u) (qsy θ ε u)) hu.2
    (fun x _ => h.hasDerivAt_Nq x) fun x hx => ?_
  have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hu.1.trans hx.1, hx.2⟩
  have := mul_nonneg (h.rhoAK_pos hx').le (h.sin_theta_add_eps_nonneg hx')
  have := mul_nonneg (h.rhoCK_pos hx').le (h.sin_add_eps_nonneg hx')
  linarith

theorem NC_ge {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) :
    cos ε / 2 - 1 ≤ Nz ε (Cx θ ε u) (Cy θ ε u) := by
  have h0 : Nz ε (Cx θ ε 0) (Cy θ ε 0) = cos ε / 2 - 1 + ellII θ ε * sin ε := by
    rw [h.Cx_zero, h.Cy_zero, ← h.Nz_Pm]; unfold Nz; ring
  have hm : Nz ε (Cx θ ε 0) (Cy θ ε 0) ≤ Nz ε (Cx θ ε u) (Cy θ ε u) := by
    refine le_of_hasDerivAt_nonneg (f := fun u => Nz ε (Cx θ ε u) (Cy θ ε u))
      (f' := fun x => sin ε * (rhoCK θ ε x * cos x) + cos ε * (rhoCK θ ε x * sin x)) hu.1
      (fun x _ => ?_) fun x hx => ?_
    · exact ((h.hasDerivAt_Cx x).const_mul (sin ε)).add ((h.hasDerivAt_Cy x).const_mul (cos ε))
    · have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hx.1, hx.2.trans hu.2⟩
      have := mul_nonneg (h.rhoCK_pos hx').le (h.sin_add_eps_nonneg hx')
      rw [sin_add] at this
      nlinarith
  have := h.ell_sin_nonneg
  linarith

theorem NA_ge {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) :
    cos ε / 2 - 1 ≤ Nz ε (Ax θ ε u) (Ay θ ε u) := by
  have h0 := h.NC_ge h.kap_mem
  rw [h.Cx_kap, h.Cy_kap] at h0
  have hm : Nz ε (Ax θ ε 0) (Ay θ ε 0) ≤ Nz ε (Ax θ ε u) (Ay θ ε u) := by
    refine le_of_hasDerivAt_nonneg (f := fun u => Nz ε (Ax θ ε u) (Ay θ ε u))
      (f' := fun x => sin ε * (rhoAK θ ε x * cos (θ + x)) + cos ε * (rhoAK θ ε x * sin (θ + x)))
      hu.1 (fun x _ => ?_) fun x hx => ?_
    · exact ((h.hasDerivAt_Ax x).const_mul (sin ε)).add ((h.hasDerivAt_Ay x).const_mul (cos ε))
    · have hx' : x ∈ Icc 0 (kap θ ε) := ⟨hx.1, hx.2.trans hu.2⟩
      have := mul_nonneg (h.rhoAK_pos hx').le (h.sin_theta_add_eps_nonneg hx')
      rw [sin_add] at this
      nlinarith
  linarith

end Std

end AngledSofa.Obtuse.Attain
