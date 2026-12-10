import SofaProof.Teardrop.Contact

/-!
# Why the teardrop fits: the support inequalities (Section 14.2)

Fix `t ∈ [0, γ]` and consider the hallway copy `L(t, q(t))` of Section 14.1.1, with outer-wall
normals `e₁(t) = (sin(θ + t), -cos(θ + t))` and `e₂(t) = (sin t, -cos t)`.  We prove that every
point of the three boundary curves `A`, `C`, `q` of the teardrop

* lies on the inner side of both outer walls: `e_i(t) · (z - q(t)) ≤ 1`;
* lies in the closed half-plane `N(t) · (z - q(t)) ≥ 0`, `N = ρA e₁ + ρC e₂`, which is the
  supporting half-plane at `q(t)` of the proof of Theorem 14.1.3 ("Admissibility");
* lies in the strip `H = {|y| ≤ 1/2}`.

The paper derives these from the convexity of the teardrop (Lemmas 14.2.4 and 14.2.5): each
tangent line is a supporting line. Here each inequality is proved directly, by integrating the
sign of the tangent along the boundary from the contact point, in the direction in which the
tangent turns by at most `π`. The only inputs are the contact relations (Lemma 14.1.7), the
positivity of the radii (Lemma 14.2.3), and, for the curve `q`, the monotone turning of its
tangent (the computation in the proof of Lemma 14.2.4).
-/

noncomputable section

namespace AngledSofa.Teardrop

open Real Set

set_option linter.unusedSectionVars false

/-! ## Calculus helpers -/

theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Icc a b, 0 ≤ f' x) : f a ≤ f b := by
  have := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact h x (interior_subset hx))
  exact this ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Icc a b, f' x ≤ 0) : f b ≤ f a := by
  have := le_of_hasDerivAt_nonneg (f := fun x => -f x) (f' := fun x => -f' x) hab
    (fun x hx => (hf x hx).neg) (fun x hx => by linarith [h x hx])
  linarith

/-- If `f'` is `≥ 0` left of `t` and `≤ 0` right of `t`, then `f` is largest at `t`. -/
theorem le_of_deriv_sign {f f' : ℝ → ℝ} {a b t u : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Icc a b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h₁ : ∀ x ∈ Icc a b, x ≤ t → 0 ≤ f' x) (h₂ : ∀ x ∈ Icc a b, t ≤ x → f' x ≤ 0) :
    f u ≤ f t := by
  rcases le_total u t with hut | htu
  · exact le_of_hasDerivAt_nonneg hut
      (fun x hx => hf x ⟨hu.1.trans hx.1, hx.2.trans ht.2⟩)
      (fun x hx => h₁ x ⟨hu.1.trans hx.1, hx.2.trans ht.2⟩ hx.2)
  · exact le_of_hasDerivAt_nonpos htu
      (fun x hx => hf x ⟨ht.1.trans hx.1, hx.2.trans hu.2⟩)
      (fun x hx => h₂ x ⟨ht.1.trans hx.1, hx.2.trans hu.2⟩ hx.1)

/-! ## Linear functionals along the three curves -/

/-- `p A(u)ₓ + r A(u)_y`. -/
def LA (θ p r u : ℝ) : ℝ := p * Ax θ u + r * Ay θ u
/-- `p C(u)ₓ + r C(u)_y`. -/
def LC (θ p r u : ℝ) : ℝ := p * Cx θ u + r * Cy θ u
/-- `p q(u)ₓ + r q(u)_y`. -/
def Lq (θ p r u : ℝ) : ℝ := p * qx θ u + r * qy θ u

theorem hasDerivAt_LA (θ p r u : ℝ) :
    HasDerivAt (LA θ p r) (ρA θ u * (p * cos (θ + u) + r * sin (θ + u))) u := by
  have := ((hasDerivAt_Ax θ u).const_mul p).add ((hasDerivAt_Ay θ u).const_mul r)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_LC (θ p r u : ℝ) :
    HasDerivAt (LC θ p r) (ρC θ u * (p * cos u + r * sin u)) u := by
  have := ((hasDerivAt_Cx θ u).const_mul p).add ((hasDerivAt_Cy θ u).const_mul r)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_Lq (θ p r u : ℝ) :
    HasDerivAt (Lq θ p r)
      (-(ρA θ u * (p * cos (θ + u) + r * sin (θ + u))) - ρC θ u * (p * cos u + r * sin u)) u := by
  have := ((hasDerivAt_qx θ u).const_mul p).add ((hasDerivAt_qy θ u).const_mul r)
  exact this.congr_deriv (by ring)

theorem LA_zero (θ p r : ℝ) : LA θ p r 0 = 0 := by simp [LA, Ax_zero, Ay_zero]
theorem LC_end (θ p r : ℝ) : LC θ p r (π - θ) = 0 := by simp [LC, Cx_end, Cy_end]

/-! ## Trigonometric identities -/

theorem trig1 (θ t u : ℝ) : sin (θ + t) * cos (θ + u) + -cos (θ + t) * sin (θ + u) = sin (t - u) := by
  rw [show t - u = (θ + t) - (θ + u) by ring, sin_sub]; ring

theorem trig2 (θ t u : ℝ) : sin (θ + t) * cos u + -cos (θ + t) * sin u = sin (θ + t - u) := by
  rw [sin_sub]; ring

theorem trig3 (t u : ℝ) : sin t * cos u + -cos t * sin u = sin (t - u) := by
  rw [sin_sub]; ring

theorem trig4 (θ t u : ℝ) : sin t * cos (θ + u) + -cos t * sin (θ + u) = -sin (θ + u - t) := by
  rw [sin_sub]; ring

/-! ## The three quantities -/

/-- `e₁(t) · (z - q(t))`: the outer wall `e₁` of `L(t, q(t))` is `{· = 1}`. -/
def W1 (θ t zx zy : ℝ) : ℝ := sin (θ + t) * (zx - qx θ t) - cos (θ + t) * (zy - qy θ t)

/-- `e₂(t) · (z - q(t))`: the outer wall `e₂` of `L(t, q(t))` is `{· = 1}`. -/
def W2 (θ t zx zy : ℝ) : ℝ := sin t * (zx - qx θ t) - cos t * (zy - qy θ t)

/-- `q'(t) = (Qx, Qy) = -(ρA v₁ + ρC v₂)`. -/
def Qx (θ t : ℝ) : ℝ := -(ρA θ t * cos (θ + t)) - ρC θ t * cos t
/-- `q'(t) = (Qx, Qy) = -(ρA v₁ + ρC v₂)`. -/
def Qy (θ t : ℝ) : ℝ := -(ρA θ t * sin (θ + t)) - ρC θ t * sin t

/-- `N(t) · (z - q(t))` with `N = ρA e₁ + ρC e₂ = J q'`, i.e. the cross product
`q'(t) × (z - q(t))`. -/
def NQ (θ t zx zy : ℝ) : ℝ := Qx θ t * (zy - qy θ t) - Qy θ t * (zx - qx θ t)

theorem NQ_eq (θ t zx zy : ℝ) :
    NQ θ t zx zy = ρA θ t * W1 θ t zx zy + ρC θ t * W2 θ t zx zy := by
  unfold NQ W1 W2 Qx Qy; ring

namespace Angle

variable {θ : ℝ} (h : Angle θ)
include h

/-! ## Trigonometric signs on `[0, γ]` -/

theorem sin_sub_nonneg {x t : ℝ} (hx : x ∈ Icc 0 (π - θ)) (ht : t ∈ Icc 0 (π - θ))
    (hxt : t ≤ x) : 0 ≤ sin (x - t) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx.2, ht.1, h.ge, pi_pos])

theorem sin_sub_nonpos {x t : ℝ} (hx : x ∈ Icc 0 (π - θ)) (ht : t ∈ Icc 0 (π - θ))
    (hxt : x ≤ t) : sin (x - t) ≤ 0 := by
  have := h.sin_sub_nonneg ht hx hxt
  rw [← neg_sub, sin_neg]; linarith

theorem sin_theta_add_nonneg {y : ℝ} (hy₀ : -(π - θ) ≤ y) (hy₁ : y ≤ π - θ) :
    0 ≤ sin (θ + y) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [h.ge]) (by linarith)

theorem sin_theta_add_pos {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < π - θ) : 0 < sin (θ + x) :=
  sin_pos_of_pos_of_lt_pi (by linarith [h.ge, pi_pos]) (by linarith)

theorem cos_theta_add_nonpos {x : ℝ} (hx : x ∈ Icc 0 (π - θ)) : cos (θ + x) ≤ 0 :=
  cos_nonpos_of_pi_div_two_le_of_le (by linarith [h.ge, hx.1]) (by linarith [hx.2, pi_pos])

theorem sin_nonneg' {x : ℝ} (hx : x ∈ Icc 0 (π - θ)) : 0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, h.ge, pi_pos])

theorem sin_pos' {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ π - θ) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx₀ (by linarith [h.ge, pi_pos])

theorem cos_nonneg' {x : ℝ} (hx : x ∈ Icc 0 (π - θ)) : 0 ≤ cos x :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1, pi_pos]) (by linarith [hx.2, h.ge])

theorem cos_sub_nonneg {x t : ℝ} (hx : x ∈ Icc 0 (π - θ)) (ht : t ∈ Icc 0 (π - θ)) :
    0 ≤ cos (x - t) :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1, ht.2, h.ge])
    (by linarith [hx.2, ht.1, h.ge])

theorem gamma_mem_Icc : π - θ ∈ Icc 0 (π - θ) := ⟨h.gamma_pos.le, le_rfl⟩

theorem zero_mem_Icc : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, h.gamma_pos.le⟩

/-! ## Contact points -/

theorem W1_A_self (t : ℝ) : W1 θ t (Ax θ t) (Ay θ t) = 1 := by
  unfold W1
  rw [h.Ax_sub_qx, h.Ay_sub_qy, R1x, R1y]
  linear_combination sin_sq_add_cos_sq (θ + t)

theorem W2_C_self (t : ℝ) : W2 θ t (Cx θ t) (Cy θ t) = 1 := by
  unfold W2
  rw [h.Cx_sub_qx, h.Cy_sub_qy, R2x, R2y]
  linear_combination sin_sq_add_cos_sq t

/-! ## The outer wall `e₁` -/

/-- Along `A`, the projection on `e₁(t)` is largest at `A(t)`. -/
theorem LA_e1_le {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    LA θ (sin (θ + t)) (-cos (θ + t)) u ≤ LA θ (sin (θ + t)) (-cos (θ + t)) t := by
  refine le_of_deriv_sign ht hu (fun x _ => hasDerivAt_LA θ _ _ x) ?_ ?_
  · intro x hx hxt
    rw [trig1]
    have := h.ρA_pos hx.1 hx.2
    have := h.sin_sub_nonneg ht hx hxt
    positivity
  · intro x hx htx
    rw [trig1]
    exact mul_nonpos_of_nonneg_of_nonpos (h.ρA_pos hx.1 hx.2).le (h.sin_sub_nonpos ht hx htx)

theorem LA_e1_nonneg {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    0 ≤ LA θ (sin (θ + t)) (-cos (θ + t)) t := by
  have := h.LA_e1_le ht h.zero_mem_Icc
  rwa [LA_zero] at this

/-- Along `C`, the projection on `e₁(t)` increases. -/
theorem LC_e1_le {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    LC θ (sin (θ + t)) (-cos (θ + t)) u ≤ 0 := by
  rw [← LC_end θ (sin (θ + t)) (-cos (θ + t))]
  refine le_of_hasDerivAt_nonneg hu.2 (fun x _ => hasDerivAt_LC θ _ _ x) fun x hx => ?_
  rw [trig2]
  have := h.ρC_pos (hu.1.trans hx.1) hx.2
  have := h.sin_theta_add_nonneg (y := t - x) (by linarith [ht.1, hx.2]) (by linarith [ht.2, hu.1, hx.1])
  rw [← add_sub_assoc] at this
  positivity

theorem W1_A_le {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    W1 θ t (Ax θ u) (Ay θ u) ≤ 1 := by
  have e : W1 θ t (Ax θ u) (Ay θ u) = W1 θ t (Ax θ t) (Ay θ t) +
      (LA θ (sin (θ + t)) (-cos (θ + t)) u - LA θ (sin (θ + t)) (-cos (θ + t)) t) := by
    unfold W1 LA; ring
  rw [e, h.W1_A_self]
  linarith [h.LA_e1_le ht hu]

theorem W1_C_le {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    W1 θ t (Cx θ u) (Cy θ u) ≤ 1 := by
  have e : W1 θ t (Cx θ u) (Cy θ u) = W1 θ t (Ax θ t) (Ay θ t) +
      (LC θ (sin (θ + t)) (-cos (θ + t)) u - LA θ (sin (θ + t)) (-cos (θ + t)) t) := by
    unfold W1 LA LC; ring
  rw [e, h.W1_A_self]
  linarith [h.LC_e1_le ht hu, h.LA_e1_nonneg ht]

theorem W1_q_le {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    W1 θ t (qx θ u) (qy θ u) ≤ 1 := by
  rcases le_total t u with htu | hut
  · -- `q(u) = A(u) - R₁(u)` and `e₁(t) · R₁(u) ≥ 0`.
    have e : W1 θ t (qx θ u) (qy θ u) = W1 θ t (Ax θ u) (Ay θ u) -
        (cos (u - t) - sin θ * ρC θ u * sin (t - u)) := by
      have h1 := h.Ax_sub_qx u
      have h2 := h.Ay_sub_qy u
      rw [R1x] at h1; rw [R1y] at h2
      have : cos (u - t) - sin θ * ρC θ u * sin (t - u) =
          sin (θ + t) * (Ax θ u - qx θ u) - cos (θ + t) * (Ay θ u - qy θ u) := by
        rw [h1, h2, show u - t = (θ + u) - (θ + t) by ring, show t - u = (θ + t) - (θ + u) by ring,
          cos_sub, sin_sub]
        ring
      rw [this]; unfold W1; ring
    have h3 := h.cos_sub_nonneg hu ht
    have h4 : 0 ≤ sin θ * ρC θ u * -sin (t - u) := by
      have := h.sin_sub_nonpos ht hu htu
      have := h.ρC_pos hu.1 hu.2
      have := h.sin_pos
      have : 0 ≤ -sin (t - u) := by linarith
      positivity
    rw [e]
    linarith [h.W1_A_le ht hu]
  · -- Along `q` the projection decreases on `[0, t]`; compare with `q(0)` and the edge.
    have hq : Lq θ (sin (θ + t)) (-cos (θ + t)) u ≤ Lq θ (sin (θ + t)) (-cos (θ + t)) 0 := by
      refine le_of_hasDerivAt_nonpos hu.1 (fun x _ => hasDerivAt_Lq θ _ _ x) fun x hx => ?_
      rw [trig1, trig2]
      have hx' : x ∈ Icc 0 (π - θ) := ⟨hx.1, hx.2.trans hu.2⟩
      have := h.ρA_pos hx'.1 hx'.2
      have := h.ρC_pos hx'.1 hx'.2
      have h5 : 0 ≤ sin (t - x) := h.sin_sub_nonneg ht hx' (hx.2.trans hut)
      have h6 : 0 ≤ sin (θ + t - x) := by
        have := h.sin_theta_add_nonneg (y := t - x) (by linarith [ht.1, hx'.2])
          (by linarith [ht.2, hx'.1])
        rwa [← add_sub_assoc] at this
      nlinarith [mul_nonneg (h.ρA_pos hx'.1 hx'.2).le h5, mul_nonneg (h.ρC_pos hx'.1 hx'.2).le h6]
    have hedge : W1 θ t (qx θ 0) (qy θ 0) =
        W1 θ t (Ax θ (π - θ)) (Ay θ (π - θ)) - sin (θ + t) * (sin θ * ρA θ 0) := by
      rw [h.Ax_end, h.Ay_end, qx_zero, qy_zero]; unfold W1; ring
    have h7 : 0 ≤ sin (θ + t) * (sin θ * ρA θ 0) := by
      have := h.sin_theta_add_nonneg (y := t) (by linarith [ht.1, h.gamma_pos]) ht.2
      have := h.edge_length.2.2
      positivity
    have h8 := h.W1_A_le ht h.gamma_mem_Icc
    have e : W1 θ t (qx θ u) (qy θ u) - W1 θ t (qx θ 0) (qy θ 0) =
        Lq θ (sin (θ + t)) (-cos (θ + t)) u - Lq θ (sin (θ + t)) (-cos (θ + t)) 0 := by
      unfold W1 Lq; ring
    linarith

/-! ## The outer wall `e₂` -/

theorem LC_e2_le {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    LC θ (sin t) (-cos t) u ≤ LC θ (sin t) (-cos t) t := by
  refine le_of_deriv_sign ht hu (fun x _ => hasDerivAt_LC θ _ _ x) ?_ ?_
  · intro x hx hxt
    rw [trig3]
    have := h.ρC_pos hx.1 hx.2
    have := h.sin_sub_nonneg ht hx hxt
    positivity
  · intro x hx htx
    rw [trig3]
    exact mul_nonpos_of_nonneg_of_nonpos (h.ρC_pos hx.1 hx.2).le (h.sin_sub_nonpos ht hx htx)

theorem LC_e2_nonneg {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : 0 ≤ LC θ (sin t) (-cos t) t := by
  have := h.LC_e2_le ht h.gamma_mem_Icc
  rwa [LC_end] at this

theorem LA_e2_le {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    LA θ (sin t) (-cos t) u ≤ 0 := by
  rw [← LA_zero θ (sin t) (-cos t)]
  refine le_of_hasDerivAt_nonpos hu.1 (fun x _ => hasDerivAt_LA θ _ _ x) fun x hx => ?_
  rw [trig4]
  have := h.ρA_pos hx.1 (hx.2.trans hu.2)
  have : 0 ≤ sin (θ + x - t) := by
    have := h.sin_theta_add_nonneg (y := x - t) (by linarith [ht.2, hx.1])
      (by linarith [ht.1, hx.2, hu.2])
    rwa [← add_sub_assoc] at this
  nlinarith

theorem W2_C_le {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    W2 θ t (Cx θ u) (Cy θ u) ≤ 1 := by
  have e : W2 θ t (Cx θ u) (Cy θ u) = W2 θ t (Cx θ t) (Cy θ t) +
      (LC θ (sin t) (-cos t) u - LC θ (sin t) (-cos t) t) := by
    unfold W2 LC; ring
  rw [e, h.W2_C_self]
  linarith [h.LC_e2_le ht hu]

theorem W2_A_le {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    W2 θ t (Ax θ u) (Ay θ u) ≤ 1 := by
  have e : W2 θ t (Ax θ u) (Ay θ u) = W2 θ t (Cx θ t) (Cy θ t) +
      (LA θ (sin t) (-cos t) u - LC θ (sin t) (-cos t) t) := by
    unfold W2 LA LC; ring
  rw [e, h.W2_C_self]
  linarith [h.LA_e2_le ht hu, h.LC_e2_nonneg ht]

theorem W2_q_le {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    W2 θ t (qx θ u) (qy θ u) ≤ 1 := by
  rcases le_total u t with hut | htu
  · -- `q(u) = C(u) - R₂(u)` and `e₂(t) · R₂(u) ≥ 0`.
    have e : W2 θ t (qx θ u) (qy θ u) = W2 θ t (Cx θ u) (Cy θ u) -
        (cos (t - u) + sin θ * ρA θ u * sin (t - u)) := by
      have h1 := h.Cx_sub_qx u
      have h2 := h.Cy_sub_qy u
      rw [R2x] at h1; rw [R2y] at h2
      have : cos (t - u) + sin θ * ρA θ u * sin (t - u) =
          sin t * (Cx θ u - qx θ u) - cos t * (Cy θ u - qy θ u) := by
        rw [h1, h2, cos_sub, sin_sub]
        ring
      rw [this]; unfold W2; ring
    have h3 := h.cos_sub_nonneg ht hu
    have h4 : 0 ≤ sin θ * ρA θ u * sin (t - u) := by
      have := h.sin_sub_nonneg ht hu hut
      have := h.ρA_pos hu.1 hu.2
      have := h.sin_pos
      positivity
    rw [e]
    linarith [h.W2_C_le ht hu]
  · have hq : Lq θ (sin t) (-cos t) u ≤ Lq θ (sin t) (-cos t) (π - θ) := by
      refine le_of_hasDerivAt_nonneg hu.2 (fun x _ => hasDerivAt_Lq θ _ _ x) fun x hx => ?_
      rw [trig4, trig3]
      have hx' : x ∈ Icc 0 (π - θ) := ⟨hu.1.trans hx.1, hx.2⟩
      have h5 : sin (t - x) ≤ 0 := by
        have := h.sin_sub_nonpos ht hx' (htu.trans hx.1); exact this
      have h6 : 0 ≤ sin (θ + x - t) := by
        have := h.sin_theta_add_nonneg (y := x - t) (by linarith [ht.2, hx'.1])
          (by linarith [ht.1, hx'.2])
        rwa [← add_sub_assoc] at this
      nlinarith [mul_nonneg (h.ρA_pos hx'.1 hx'.2).le h6,
        mul_nonpos_of_nonneg_of_nonpos (h.ρC_pos hx'.1 hx'.2).le h5]
    have hedge : W2 θ t (qx θ (π - θ)) (qy θ (π - θ)) =
        W2 θ t (Cx θ 0) (Cy θ 0) - sin t * (sin θ * ρA θ 0) := by
      rw [h.Cx_zero, h.Cy_zero, h.qx_end, h.qy_end]; unfold W2; ring
    have h7 : 0 ≤ sin t * (sin θ * ρA θ 0) := by
      have := h.sin_nonneg' ht
      have := h.edge_length.2.2
      positivity
    have h8 := h.W2_C_le ht h.zero_mem_Icc
    have e : W2 θ t (qx θ u) (qy θ u) - W2 θ t (qx θ (π - θ)) (qy θ (π - θ)) =
        Lq θ (sin t) (-cos t) u - Lq θ (sin t) (-cos t) (π - θ) := by
      unfold W2 Lq; ring
    linarith

/-! ## The strip `|y| ≤ 1/2` -/

theorem Ay_mem {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : 0 ≤ Ay θ u ∧ Ay θ u ≤ 1 / 2 := by
  have hd : ∀ x ∈ Icc 0 (π - θ), 0 ≤ ρA θ x * sin (θ + x) := fun x hx =>
    mul_nonneg (h.ρA_pos hx.1 hx.2).le (h.sin_theta_add_nonneg (by linarith [hx.1, h.gamma_pos]) hx.2)
  constructor
  · have := le_of_hasDerivAt_nonneg hu.1 (fun x _ => hasDerivAt_Ay θ x)
      (fun x hx => hd x ⟨hx.1, hx.2.trans hu.2⟩)
    rwa [Ay_zero] at this
  · have := le_of_hasDerivAt_nonneg hu.2 (fun x _ => hasDerivAt_Ay θ x)
      (fun x hx => hd x ⟨hu.1.trans hx.1, hx.2⟩)
    rwa [h.Ay_end] at this

theorem Cy_mem {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : -1 / 2 ≤ Cy θ u ∧ Cy θ u ≤ 0 := by
  have hd : ∀ x ∈ Icc 0 (π - θ), 0 ≤ ρC θ x * sin x := fun x hx =>
    mul_nonneg (h.ρC_pos hx.1 hx.2).le (h.sin_nonneg' hx)
  constructor
  · have := le_of_hasDerivAt_nonneg hu.1 (fun x _ => hasDerivAt_Cy θ x)
      (fun x hx => hd x ⟨hx.1, hx.2.trans hu.2⟩)
    rwa [h.Cy_zero] at this
  · have := le_of_hasDerivAt_nonneg hu.2 (fun x _ => hasDerivAt_Cy θ x)
      (fun x hx => hd x ⟨hu.1.trans hx.1, hx.2⟩)
    rwa [Cy_end] at this

theorem Qy_neg {x : ℝ} (hx : x ∈ Icc 0 (π - θ)) : Qy θ x < 0 := by
  unfold Qy
  have h1 := h.ρA_pos hx.1 hx.2
  have h2 := h.ρC_pos hx.1 hx.2
  have h3 := h.sin_theta_add_nonneg (y := x) (by linarith [hx.1, h.gamma_pos]) hx.2
  have h4 := h.sin_nonneg' hx
  rcases hx.1.eq_or_lt with h0 | h0
  · subst h0
    simp only [add_zero, sin_zero, mul_zero, sub_zero]
    have := h.sin_pos
    nlinarith
  · have := h.sin_pos' h0 hx.2
    nlinarith [mul_nonneg h1.le h3]

theorem qy_mem {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : -1 / 2 ≤ qy θ u ∧ qy θ u ≤ 1 / 2 := by
  have hd : ∀ x ∈ Icc 0 (π - θ), -(ρA θ x * sin (θ + x)) - ρC θ x * sin x ≤ 0 :=
    fun x hx => (h.Qy_neg hx).le
  constructor
  · have := le_of_hasDerivAt_nonpos hu.2 (fun x _ => hasDerivAt_qy θ x)
      (fun x hx => hd x ⟨hu.1.trans hx.1, hx.2⟩)
    rwa [h.qy_end] at this
  · have := le_of_hasDerivAt_nonpos hu.1 (fun x _ => hasDerivAt_qy θ x)
      (fun x hx => hd x ⟨hx.1, hx.2.trans hu.2⟩)
    rwa [qy_zero] at this

end Angle

end AngledSofa.Teardrop
