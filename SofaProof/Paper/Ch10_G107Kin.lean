import SofaProof.Paper.Ch10_G107Defs

/-!
# Lemma 10.7.2: Kinematics of a corner path

**Lemma 10.7.2 (Kinematics of a corner path), Section 10.7.** Let `q` be `C¹` on an
interval and `C²` off a finite set, and put `ρ_α = 1 + u_α·q'' + 2 v_α·q'`,
`ρ_β = 1 + u_β·q'' + 2 v_β·q'`. Then:
(a) `q' = G v_α + F v_β`;
(b) `f' = (g + cf)/s − ρ_α` and `g' = ρ_β − (f + cg)/s`, so (10.1) holds with these `ρ`;
(c) `c_α = q + u_α + (q'·u_α) v_α` and `c_β = q + u_β + (q'·u_β) v_β`; moreover
`c_α' = ρ_α v_α` and `c_β' = ρ_β v_β`.
Conversely, continuous piecewise `C¹` arms `(f, g)` and a starting point determine the path
`q = q(0) + ∫₀ᵗ (G v_α + F v_β)`, and the construction above returns `(f, g)`.

## Conventions

* The angle is `0 < θ < π` (this contains the range `0 < θ ≤ π/2` of the section); we use only
  `s ≠ 0` and `τ (1 + c) = s`.
* The path is `C¹` on a set `I` (`ContDiffOn ℝ 1 q I`; in the lemma `I` is an interval, but the
  proofs do not need this) and `C²` on `I ∖ Z` with `Z` finite. The velocity is
  `q' = derivWithin q I` (see `Ch10_G107Defs.lean`), and `q'' = deriv (derivWithin q I)`.
* (a) and the closed forms in (c) are identities at every `t ∈ I`. The derivative statements of
  (b) and (c) hold at every `t ∈ interior I ∖ Z`, where `q` is twice differentiable; they are
  two-sided derivatives (`HasDerivAt`). The remaining equations of (10.1), `y' = (g v_α + f v_β)/s`
  and `q' = ((g − τ) v_α + (f − τ) v_β)/s`, hold within `I` at every `t ∈ I`.
* The converse is stated on a closed interval `[a, b]` (`a < b`), with the starting point `q(a)`
  (`pathOfArms`). It needs only continuous arms; "piecewise `C¹`" is not used. It also proves that
  the path is unique: every `C¹` path with these arms and this starting point is `pathOfArms`.

## Main statements

* `vel_eq_bigG_bigF` (a); `hasDerivAt_armF`, `hasDerivAt_armG` (b); `cAl_eq`, `cBe_eq`,
  `hasDerivAt_cAl`, `hasDerivAt_cBe` (c); `hasDerivAt_tailEB`, `hasDerivAt_tailED` (the
  velocities `(ρ_α − 1) v_α`, `(ρ_β − 1) v_β` of the offset curves, Definition 10.2.3).
* `lemma_10_7_2`: the lemma, (a)–(c) with (10.1), under the printed hypotheses.
* `pathOfArms`, `lemma_10_7_2_converse`: the converse.
-/

noncomputable section

namespace AngledSofa.Paper.G107

open Real Set Sofa AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-! ## Trigonometric facts for `0 < θ < π` -/

theorem sin_pos_of (h0 : 0 < θ) (h1 : θ < π) : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 h1

theorem cos_half_pos_of (h0 : 0 < θ) (h1 : θ < π) : 0 < cos (θ / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

theorem cos_eq_two_cos_half_sq (θ : ℝ) : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
  rw [← cos_two_mul]; ring_nf

theorem one_add_cos_pos_of (h0 : 0 < θ) (h1 : θ < π) : 0 < 1 + cos θ := by
  rw [cos_eq_two_cos_half_sq θ]
  have := cos_half_pos_of h0 h1
  nlinarith

/-- `τ (1 + c) = s`. -/
theorem tan_half_mul_one_add_cos (h0 : 0 < θ) (h1 : θ < π) :
    tan (θ / 2) * (1 + cos θ) = sin θ := by
  have hc := cos_half_pos_of h0 h1
  have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  rw [tan_eq_sin_div_cos, h2, cos_eq_two_cos_half_sq θ]
  field_simp
  ring

/-! ## The two orthonormal frames -/

/-- `u_β = c u_α + s v_α`. -/
theorem u_be_eq_frame (θ t : ℝ) : u (be t) = cos θ • u (al θ t) + sin θ • v (al θ t) := by
  have h := decomp_u_v (al θ t) (u (be t))
  rwa [inner_u_be_u_al, real_inner_comm, inner_v_al_u_be] at h

/-- `u_α = c u_β − s v_β`. -/
theorem u_al_eq_frame (θ t : ℝ) : u (al θ t) = cos θ • u (be t) + (-sin θ) • v (be t) := by
  have h := decomp_u_v (be t) (u (al θ t))
  rwa [inner_u_al_u_be, inner_u_al_v_be] at h

theorem inner_u_be_frame (θ t : ℝ) (p : ℝ²) :
    ⟪p, u (be t)⟫ = cos θ * ⟪p, u (al θ t)⟫ + sin θ * ⟪p, v (al θ t)⟫ := by
  rw [u_be_eq_frame θ t, inner_add_right, real_inner_smul_right, real_inner_smul_right]

theorem inner_u_al_frame (θ t : ℝ) (p : ℝ²) :
    ⟪p, u (al θ t)⟫ = cos θ * ⟪p, u (be t)⟫ - sin θ * ⟪p, v (be t)⟫ := by
  rw [u_al_eq_frame θ t, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring

theorem hasDerivAt_uAl (θ t : ℝ) : HasDerivAt (fun s => u (al θ s)) (v (al θ t)) t :=
  (hasDerivAt_u (al θ t)).comp_add_const t (π / 2 - θ)

theorem hasDerivAt_uBe (t : ℝ) : HasDerivAt (fun s => u (be s)) (v (be t)) t :=
  (hasDerivAt_u (be t)).comp_add_const t (π / 2)

theorem hasDerivAt_vAl (θ t : ℝ) : HasDerivAt (fun s => v (al θ s)) (-u (al θ t)) t :=
  (hasDerivAt_v (al θ t)).comp_add_const t (π / 2 - θ)

theorem hasDerivAt_vBe (t : ℝ) : HasDerivAt (fun s => v (be s)) (-u (be t)) t :=
  (hasDerivAt_v (be t)).comp_add_const t (π / 2)

/-! ## (a) The velocity -/

/-- **Lemma 10.7.2(a)**, pointwise: every vector `p` is
`(p·u_β/s) v_α + (−p·u_α/s) v_β` (both sides have projections `p·u_α` on `u_α` and `p·u_β` on
`u_β`, by Lemma 2.1.1). -/
theorem vec_eq_frame (h0 : 0 < θ) (h1 : θ < π) (t : ℝ) (p : ℝ²) :
    p = (⟪p, u (be t)⟫ / sin θ) • v (al θ t) + (-⟪p, u (al θ t)⟫ / sin θ) • v (be t) := by
  have hs := (sin_pos_of h0 h1).ne'
  refine (eq_of_inner_u_al_u_be (t := t) hs ?_ ?_).symm
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_v_u, inner_v_be_u_al]
    field_simp; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_v_al_u_be, inner_v_u]
    field_simp; ring

/-- **Lemma 10.7.2(a)**: `q' = G v_α + F v_β`, at every time (an identity in the
velocity `q' = derivWithin q D`). -/
theorem vel_eq_bigG_bigF (h0 : 0 < θ) (h1 : θ < π) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) :
    derivWithin q D t = bigG θ D q t • v (al θ t) + bigF θ D q t • v (be t) := by
  have := vec_eq_frame h0 h1 t (derivWithin q D t)
  simp only [bigG, bigF, armF, armG]
  conv_lhs => rw [this]
  congr 2 <;> ring

/-- `q'·u_α = −sF`. -/
theorem inner_vel_u_al (h0 : 0 < θ) (h1 : θ < π) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) :
    ⟪derivWithin q D t, u (al θ t)⟫ = -(sin θ * bigF θ D q t) := by
  have hs := (sin_pos_of h0 h1).ne'
  simp only [bigF, armF]; field_simp; ring

/-- `q'·u_β = sG`. -/
theorem inner_vel_u_be (h0 : 0 < θ) (h1 : θ < π) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) :
    ⟪derivWithin q D t, u (be t)⟫ = sin θ * bigG θ D q t := by
  have hs := (sin_pos_of h0 h1).ne'
  simp only [bigG, armG]; field_simp; ring

/-! ## (b) The arm equations -/

/-- `(g + cf)/s = 1 + v_α·q'`. -/
theorem armG_add_cos_mul_armF (h0 : 0 < θ) (h1 : θ < π) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) :
    (armG θ D q t + cos θ * armF θ D q t) / sin θ = 1 + ⟪v (al θ t), derivWithin q D t⟫ := by
  have hs := (sin_pos_of h0 h1).ne'
  have hτ := tan_half_mul_one_add_cos h0 h1
  simp only [armF, armG]
  rw [inner_u_be_frame θ t, real_inner_comm (v (al θ t))]
  field_simp
  linear_combination hτ

/-- `(f + cg)/s = 1 + v_β·q'`. -/
theorem armF_add_cos_mul_armG (h0 : 0 < θ) (h1 : θ < π) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) :
    (armF θ D q t + cos θ * armG θ D q t) / sin θ = 1 + ⟪v (be t), derivWithin q D t⟫ := by
  have hs := (sin_pos_of h0 h1).ne'
  have hτ := tan_half_mul_one_add_cos h0 h1
  simp only [armF, armG]
  rw [inner_u_al_frame θ t, real_inner_comm (v (be t))]
  field_simp
  linear_combination hτ

/-- **Lemma 10.7.2(b)**, first identity: `f' = (g + cf)/s − ρ_α`, at a time where the
velocity `q' = derivWithin q D` is differentiable. -/
theorem hasDerivAt_armF (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {q : ℝ → ℝ²} {t : ℝ}
    (h2 : DifferentiableAt ℝ (derivWithin q D) t) :
    HasDerivAt (armF θ D q)
      ((armG θ D q t + cos θ * armF θ D q t) / sin θ - rhoAl θ D q t) t := by
  have H := (h2.hasDerivAt.inner ℝ (hasDerivAt_uAl θ t)).const_sub (tan (θ / 2))
  refine H.congr_deriv ?_
  rw [armG_add_cos_mul_armF h0 h1, rhoAl, real_inner_comm (u (al θ t)),
    real_inner_comm (v (al θ t))]
  ring

/-- **Lemma 10.7.2(b)**, second identity: `g' = ρ_β − (f + cg)/s`, at a time where
the velocity `q' = derivWithin q D` is differentiable. -/
theorem hasDerivAt_armG (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {q : ℝ → ℝ²} {t : ℝ}
    (h2 : DifferentiableAt ℝ (derivWithin q D) t) :
    HasDerivAt (armG θ D q)
      (rhoBe θ D q t - (armF θ D q t + cos θ * armG θ D q t) / sin θ) t := by
  have H := (h2.hasDerivAt.inner ℝ (hasDerivAt_uBe t)).const_add (tan (θ / 2))
  refine H.congr_deriv ?_
  rw [armF_add_cos_mul_armG h0 h1, rhoBe, real_inner_comm (u (be t)),
    real_inner_comm (v (be t))]
  ring

/-- **(10.1)**, the equation for `q'` (Lemma 10.7.2(b)):
`q' = ((g − τ) v_α + (f − τ) v_β)/s`. -/
theorem hasDerivWithinAt_q (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {q : ℝ → ℝ²} {t : ℝ}
    (hq : DifferentiableWithinAt ℝ q D t) :
    HasDerivWithinAt q ((sin θ)⁻¹ • ((armG θ D q t - tan (θ / 2)) • v (al θ t) +
      (armF θ D q t - tan (θ / 2)) • v (be t))) D t := by
  refine hq.hasDerivWithinAt.congr_deriv ?_
  rw [vel_eq_bigG_bigF h0 h1 D q t, bigG, bigF, smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

theorem hasDerivAt_wθ (θ t : ℝ) :
    HasDerivAt (wθ θ) ((1 + cos θ)⁻¹ • (v (al θ t) + v (be t))) t := by
  have H := ((hasDerivAt_uAl θ t).add (hasDerivAt_uBe t)).const_smul ((1 + cos θ)⁻¹)
  exact H

/-- **(10.1)**, the equation for `y` (Lemma 10.7.2(b)): `y' = (g v_α + f v_β)/s`. -/
theorem hasDerivWithinAt_cornerY (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {q : ℝ → ℝ²} {t : ℝ}
    (hq : DifferentiableWithinAt ℝ q D t) :
    HasDerivWithinAt (cornerY θ q)
      ((sin θ)⁻¹ • (armG θ D q t • v (al θ t) + armF θ D q t • v (be t))) D t := by
  have hs := (sin_pos_of h0 h1).ne'
  have hc := (one_add_cos_pos_of h0 h1).ne'
  have hτ := tan_half_mul_one_add_cos h0 h1
  have H := (hasDerivWithinAt_q h0 h1 hq).add (hasDerivAt_wθ θ t).hasDerivWithinAt
  refine H.congr_deriv ?_
  have e : (1 + cos θ)⁻¹ = tan (θ / 2) / sin θ := by
    rw [eq_div_iff hs, ← hτ]; field_simp
  rw [e]
  module

/-! ## (c) The contact points -/

/-- **Lemma 10.7.2(c)**: `c_α = q + u_α + (q'·u_α) v_α`. -/
theorem cAl_eq (h0 : 0 < θ) (h1 : θ < π) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) :
    cAl θ D q t = q t + u (al θ t) + ⟪derivWithin q D t, u (al θ t)⟫ • v (al θ t) := by
  have hs := (sin_pos_of h0 h1).ne'
  have hc := (one_add_cos_pos_of h0 h1).ne'
  simp only [cAl, cornerY, armF, wθ_eq_u_al_add hs hc t, sub_smul]
  abel

/-- **Lemma 10.7.2(c)**: `c_β = q + u_β + (q'·u_β) v_β`. -/
theorem cBe_eq (h0 : 0 < θ) (h1 : θ < π) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) :
    cBe θ D q t = q t + u (be t) + ⟪derivWithin q D t, u (be t)⟫ • v (be t) := by
  have hs := (sin_pos_of h0 h1).ne'
  have hc := (one_add_cos_pos_of h0 h1).ne'
  simp only [cBe, cornerY, armG, wθ_eq_u_be_sub hs hc t, add_smul]
  abel

theorem kin_alg (p X : ℝ²) (φ : ℝ) :
    p + v φ + (⟪p, u φ⟫ • -u φ + (⟪p, v φ⟫ + ⟪X, u φ⟫) • v φ) =
      (1 + ⟪u φ, X⟫ + 2 * ⟪v φ, p⟫) • v φ := by
  rw [real_inner_comm X (u φ), real_inner_comm p (v φ)]
  have hd := decomp_u_v φ p
  generalize ⟪p, u φ⟫ = A at hd ⊢
  generalize ⟪p, v φ⟫ = B at hd ⊢
  subst hd
  module

/-- **Lemma 10.7.2(c)**: `c_α' = ρ_α v_α`, at a time where `q` and its velocity are
differentiable. -/
theorem hasDerivAt_cAl (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {q : ℝ → ℝ²} {t : ℝ}
    (hq : HasDerivAt q (derivWithin q D t) t) (h2 : DifferentiableAt ℝ (derivWithin q D) t) :
    HasDerivAt (cAl θ D q) (rhoAl θ D q t • v (al θ t)) t := by
  rw [show cAl θ D q = fun s => q s + u (al θ s) + ⟪derivWithin q D s, u (al θ s)⟫ • v (al θ s)
    from funext (cAl_eq h0 h1 D q)]
  have H := (hq.add (hasDerivAt_uAl θ t)).add
    ((h2.hasDerivAt.inner ℝ (hasDerivAt_uAl θ t)).smul (hasDerivAt_vAl θ t))
  refine H.congr_deriv ?_
  rw [rhoAl]
  exact kin_alg (derivWithin q D t) (deriv (derivWithin q D) t) (al θ t)

/-- **Lemma 10.7.2(c)**: `c_β' = ρ_β v_β`, at a time where `q` and its velocity are
differentiable. -/
theorem hasDerivAt_cBe (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {q : ℝ → ℝ²} {t : ℝ}
    (hq : HasDerivAt q (derivWithin q D t) t) (h2 : DifferentiableAt ℝ (derivWithin q D) t) :
    HasDerivAt (cBe θ D q) (rhoBe θ D q t • v (be t)) t := by
  rw [show cBe θ D q = fun s => q s + u (be s) + ⟪derivWithin q D s, u (be s)⟫ • v (be s)
    from funext (cBe_eq h0 h1 D q)]
  have H := (hq.add (hasDerivAt_uBe t)).add
    ((h2.hasDerivAt.inner ℝ (hasDerivAt_uBe t)).smul (hasDerivAt_vBe t))
  refine H.congr_deriv ?_
  rw [rhoBe]
  exact kin_alg (derivWithin q D t) (deriv (derivWithin q D) t) (be t)

/-- The offset curve `E_B = c_α − u_α` has velocity `(ρ_α − 1) v_α` (Definition 10.2.3). -/
theorem hasDerivAt_tailEB (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {q : ℝ → ℝ²} {t : ℝ}
    (hq : HasDerivAt q (derivWithin q D t) t) (h2 : DifferentiableAt ℝ (derivWithin q D) t) :
    HasDerivAt (tailEB θ D q) ((rhoAl θ D q t - 1) • v (al θ t)) t := by
  have H := (hasDerivAt_cAl h0 h1 hq h2).sub (hasDerivAt_uAl θ t)
  refine H.congr_deriv ?_
  rw [sub_smul, one_smul]

/-- The offset curve `E_D = c_β − u_β` has velocity `(ρ_β − 1) v_β` (Definition 10.2.3). -/
theorem hasDerivAt_tailED (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {q : ℝ → ℝ²} {t : ℝ}
    (hq : HasDerivAt q (derivWithin q D t) t) (h2 : DifferentiableAt ℝ (derivWithin q D) t) :
    HasDerivAt (tailED θ D q) ((rhoBe θ D q t - 1) • v (be t)) t := by
  have H := (hasDerivAt_cBe h0 h1 hq h2).sub (hasDerivAt_uBe t)
  refine H.congr_deriv ?_
  rw [sub_smul, one_smul]

/-! ## Regularity off a finite set -/

/-- If `q` is `C²` on `I ∖ Z` with `Z` finite, then at every `t ∈ interior I ∖ Z` the path is
differentiable with derivative `derivWithin q I t`, the velocity `derivWithin q I` is
differentiable, and `q'' = deriv (derivWithin q I) t` is the ordinary second derivative. -/
theorem c2_point {I Z : Set ℝ} (hZ : Z.Finite) {q : ℝ → ℝ²} (hq2 : ContDiffOn ℝ 2 q (I \ Z))
    {t : ℝ} (ht : t ∈ interior I \ Z) :
    HasDerivAt q (derivWithin q I t) t ∧ DifferentiableAt ℝ (derivWithin q I) t ∧
      deriv (derivWithin q I) t = deriv (deriv q) t := by
  have hU : interior I \ Z ∈ 𝓝 t :=
    (isOpen_interior.sdiff hZ.isClosed).mem_nhds ht
  obtain ⟨U, hUs, hUo, htU⟩ := mem_nhds_iff.mp hU
  have hUI : U ⊆ I \ Z := fun x hx => ⟨interior_subset (hUs hx).1, (hUs hx).2⟩
  have hc : ContDiffOn ℝ (1 + 1) q U := by
    rw [one_add_one_eq_two]; exact hq2.mono hUI
  rw [contDiffOn_succ_iff_deriv_of_isOpen hUo] at hc
  have hd1 : DifferentiableAt ℝ q t := (hc.1 t htU).differentiableAt (hUo.mem_nhds htU)
  have hd2 : DifferentiableAt ℝ (deriv q) t :=
    ((hc.2.2.differentiableOn one_ne_zero) t htU).differentiableAt (hUo.mem_nhds htU)
  have heq : derivWithin q I =ᶠ[𝓝 t] deriv q := by
    filter_upwards [isOpen_interior.mem_nhds ht.1] with x hx
    exact derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨?_, hd2.congr_of_eventuallyEq heq, heq.deriv_eq⟩
  rw [heq.eq_of_nhds]
  exact hd1.hasDerivAt

/-! ## The lemma -/

/-- **Lemma 10.7.2 (Kinematics of a corner path)**, Section 10.7. Let `q` be `C¹` on
`I` (an interval) and `C²` on `I ∖ Z` with `Z` finite, with velocity `q' = derivWithin q I`, and
let `ρ_α = 1 + u_α·q'' + 2 v_α·q'`, `ρ_β = 1 + u_β·q'' + 2 v_β·q'` (`rhoAl`, `rhoBe`). Then
(a) `q' = G v_α + F v_β` on `I`;
(b) `f' = (g + cf)/s − ρ_α` and `g' = ρ_β − (f + cg)/s` at every `t ∈ interior I ∖ Z`, and the
other two equations of (10.1), `y' = (g v_α + f v_β)/s` and `q' = ((g − τ) v_α + (f − τ) v_β)/s`,
hold within `I` on `I`;
(c) `c_α = q + u_α + (q'·u_α) v_α` and `c_β = q + u_β + (q'·u_β) v_β` on `I`, and
`c_α' = ρ_α v_α`, `c_β' = ρ_β v_β` at every `t ∈ interior I ∖ Z`. -/
theorem lemma_10_7_2 (h0 : 0 < θ) (h1 : θ < π) {I Z : Set ℝ} (hZ : Z.Finite) {q : ℝ → ℝ²}
    (hq1 : ContDiffOn ℝ 1 q I) (hq2 : ContDiffOn ℝ 2 q (I \ Z)) :
    (∀ t ∈ I, derivWithin q I t = bigG θ I q t • v (al θ t) + bigF θ I q t • v (be t)) ∧
    ((∀ t ∈ interior I \ Z,
        HasDerivAt (armF θ I q) ((armG θ I q t + cos θ * armF θ I q t) / sin θ - rhoAl θ I q t) t ∧
        HasDerivAt (armG θ I q) (rhoBe θ I q t - (armF θ I q t + cos θ * armG θ I q t) / sin θ) t) ∧
      (∀ t ∈ I,
        HasDerivWithinAt (cornerY θ q)
          ((sin θ)⁻¹ • (armG θ I q t • v (al θ t) + armF θ I q t • v (be t))) I t ∧
        HasDerivWithinAt q ((sin θ)⁻¹ • ((armG θ I q t - tan (θ / 2)) • v (al θ t) +
          (armF θ I q t - tan (θ / 2)) • v (be t))) I t)) ∧
    ((∀ t ∈ I, cAl θ I q t = q t + u (al θ t) + ⟪derivWithin q I t, u (al θ t)⟫ • v (al θ t) ∧
        cBe θ I q t = q t + u (be t) + ⟪derivWithin q I t, u (be t)⟫ • v (be t)) ∧
      (∀ t ∈ interior I \ Z, HasDerivAt (cAl θ I q) (rhoAl θ I q t • v (al θ t)) t ∧
        HasDerivAt (cBe θ I q) (rhoBe θ I q t • v (be t)) t)) := by
  have hdiff : ∀ t ∈ I, DifferentiableWithinAt ℝ q I t :=
    fun t ht => (hq1.differentiableOn one_ne_zero) t ht
  refine ⟨fun t _ => vel_eq_bigG_bigF h0 h1 I q t, ⟨fun t ht => ?_, fun t ht => ?_⟩,
    fun t _ => ⟨cAl_eq h0 h1 I q t, cBe_eq h0 h1 I q t⟩, fun t ht => ?_⟩
  · obtain ⟨-, h2, -⟩ := c2_point hZ hq2 ht
    exact ⟨hasDerivAt_armF h0 h1 h2, hasDerivAt_armG h0 h1 h2⟩
  · exact ⟨hasDerivWithinAt_cornerY h0 h1 (hdiff t ht), hasDerivWithinAt_q h0 h1 (hdiff t ht)⟩
  · obtain ⟨hq, h2, -⟩ := c2_point hZ hq2 ht
    exact ⟨hasDerivAt_cAl h0 h1 hq h2, hasDerivAt_cBe h0 h1 hq h2⟩

/-! ## The converse -/

/-- The velocity field `G v_α + F v_β` of arms `(f, g)`, with `F = (f − τ)/s`, `G = (g − τ)/s`. -/
def armsVel (θ : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ² :=
  ((g x - tan (θ / 2)) / sin θ) • v (al θ x) + ((f x - tan (θ / 2)) / sin θ) • v (be x)

/-- The path with arms `(f, g)` and starting point `q(a) = p`:
`q(t) = p + ∫ₐᵗ (G v_α + F v_β)` (Lemma 10.7.2, converse). -/
def pathOfArms (θ a : ℝ) (p : ℝ²) (f g : ℝ → ℝ) (t : ℝ) : ℝ² :=
  p + ∫ x in a..t, armsVel θ f g x

theorem continuousOn_armsVel {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (armsVel θ f g) s := by
  have hvA : ContinuousOn (fun x => v (al θ x)) s :=
    (continuous_v.comp (by unfold al; fun_prop)).continuousOn
  have hvB : ContinuousOn (fun x => v (be x)) s :=
    (continuous_v.comp (by unfold be; fun_prop)).continuousOn
  exact (((hg.sub continuousOn_const).div_const _).smul hvA).add
    (((hf.sub continuousOn_const).div_const _).smul hvB)

/-- The arms of a path whose velocity is `G v_α + F v_β` are `(f, g)`. -/
theorem arms_of_vel (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {q : ℝ → ℝ²} {f g : ℝ → ℝ} {t : ℝ}
    (h : derivWithin q D t = armsVel θ f g t) :
    armF θ D q t = f t ∧ armG θ D q t = g t := by
  have hs := (sin_pos_of h0 h1).ne'
  simp only [armF, armG, h, armsVel, inner_add_left, real_inner_smul_left, inner_v_u,
    inner_v_be_u_al, inner_v_al_u_be]
  constructor <;> field_simp <;> ring

/-- **Lemma 10.7.2, converse**. Continuous arms `(f, g)` on `[a, b]` and a starting
point `p` determine the path `q = p + ∫ₐᵗ (G v_α + F v_β)` (`pathOfArms`): it starts at `p`, is
`C¹` on `[a, b]`, and the construction of Section 10.7 returns `(f, g)`. Moreover it is the only
`C¹` path on `[a, b]` with these arms and this starting point. -/
theorem lemma_10_7_2_converse (h0 : 0 < θ) (h1 : θ < π) {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (p : ℝ²) :
    pathOfArms θ a p f g a = p ∧ ContDiffOn ℝ 1 (pathOfArms θ a p f g) (Icc a b) ∧
    (∀ t ∈ Icc a b, armF θ (Icc a b) (pathOfArms θ a p f g) t = f t ∧
      armG θ (Icc a b) (pathOfArms θ a p f g) t = g t) ∧
    (∀ q : ℝ → ℝ², ContDiffOn ℝ 1 q (Icc a b) → q a = p →
      (∀ t ∈ Icc a b, armF θ (Icc a b) q t = f t ∧ armG θ (Icc a b) q t = g t) →
      ∀ t ∈ Icc a b, q t = pathOfArms θ a p f g t) := by
  set h := armsVel θ f g with hh
  have hc : ContinuousOn h (Icc a b) := continuousOn_armsVel hf hg
  set hb : ℝ → ℝ² := fun x => h ↑(projIcc a b hab.le x) with hhb
  have hbc : Continuous hb :=
    hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => Subtype.mem _)
  have hbe : ∀ x ∈ Icc a b, hb x = h x := fun x hx => by
    simp [hhb, projIcc_of_mem hab.le hx]
  have hint : ∀ t ∈ Icc a b, pathOfArms θ a p f g t = p + ∫ x in a..t, hb x := by
    intro t ht
    simp only [pathOfArms]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ht.1] at hx
    exact (hbe x ⟨hx.1, hx.2.trans ht.2⟩).symm
  have hD : ∀ t ∈ Icc a b, HasDerivWithinAt (pathOfArms θ a p f g) (h t) (Icc a b) t := by
    intro t ht
    have H : HasDerivAt (fun t => p + ∫ x in a..t, hb x) (hb t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hbc.intervalIntegrable a t)
        (hbc.stronglyMeasurableAtFilter _ _) hbc.continuousAt).const_add p
    rw [← hbe t ht]
    exact H.hasDerivWithinAt.congr hint (hint t ht)
  have hU := uniqueDiffOn_Icc hab
  have hdw : ∀ t ∈ Icc a b, derivWithin (pathOfArms θ a p f g) (Icc a b) t = h t :=
    fun t ht => (hD t ht).derivWithin (hU t ht)
  refine ⟨by simp [pathOfArms], ?_, fun t ht => arms_of_vel h0 h1 (hdw t ht), ?_⟩
  · rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_derivWithin hU]
    refine ⟨fun t ht => (hD t ht).differentiableWithinAt, fun h => by simp at h, ?_⟩
    rw [contDiffOn_zero]
    exact hc.congr hdw
  · intro q hq hqa harms t ht
    have hqv : ∀ x ∈ Icc a b, derivWithin q (Icc a b) x = h x := by
      intro x hx
      rw [vel_eq_bigG_bigF h0 h1, bigG, bigF, (harms x hx).1, (harms x hx).2, hh]; rfl
    have hqD : ∀ x ∈ Icc a b, HasDerivWithinAt q (h x) (Icc a b) x := fun x hx =>
      hqv x hx ▸ ((hq.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
    refine eq_of_has_deriv_right_eq (f' := h) (fun x hx => ?_) (fun x hx => ?_)
      hq.continuousOn (fun x hx => (hD x hx).continuousWithinAt) (by rw [hqa]; simp [pathOfArms])
      t ht
    · exact (hqD x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    · exact (hD x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)

end AngledSofa.Paper.G107
