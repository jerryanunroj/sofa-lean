import SofaProof.Paper.Ch10_G107Defs
import SofaProof.FiveSofa.Frame

/-!
# Section 10.7: corner paths, arms and the shooting conditions

Helpers for the proof of Theorem 10.7.1, `Ch10_G107Thm.lean`.

For a continuous arm `f` with `g(t) = f(θ − t)`, the specification's inner corner
`innerCorner θ f` (`SofaStatement/Challenge.lean`) is the path with `q(0) = 0` and velocity
`q' = G v_α + F v_β` (`FiveSofa.hasDerivAt_Q1`, `hasDerivAt_Q2`). Its Guttesen arms
(`G107.armF`, `G107.armG`) are `f` and `g` (`g107_armF_innerCorner`, `g107_armG_innerCorner`).

* `g107_eq_of_arms`, `g107_eqOn_of_arms`: a velocity is determined by the two arms, and a `C¹`
  path on `[a, b]` by its arms and its starting point.
* `g107_eqOn_of_hasDerivWithinAt`: two paths with the same velocity on `[a, b]` and the same
  starting point agree on `[a, b]`.
* `g107_lin_unique`: uniqueness for `u' = k u + r` on `[a, b]` with the value prescribed at any
  point of `[a, b]`.
* `g107_ode_iff`: (g:ode) at one time is the balance condition (the computation of Lemma 10.7.3); `g107_phase_arms`: hence the arm equations in a phase; `g107_ode_of_arms`: the
  converse.
* `g107_contDiffOn_two_innerCorner`: the corner path of an arm is `C²` where the arm is `C¹`.
* `g107_shootC1_iff`, `g107_shootC2_iff`: (C1) is `f(0) = 1/s` and (C2) is `f(θ/2) = g(θ/2)`;
  `g107_shootC1_innerCorner`, `g107_shootC2_innerCorner`, `g107_shootC3_innerCorner`: (C1)–(C3)
  for the corner path of an arm, (C3) being the matching equation (10.3);
  `g107_mirror_innerCorner`: the corner path of an arm is symmetric, `q(θ − t) = 𝓡 q(t)`.
-/

noncomputable section

namespace AngledSofa.Paper.G107

open Real Set Sofa Filter Topology AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-! ## Planar curves in coordinates -/

theorem g107_hasDerivAt_vec2 {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) : HasDerivAt (fun s => (!₂[x s, y s] : ℝ²)) (!₂[x', y']) t := by
  have := (hx.smul_const (!₂[1, 0] : ℝ²)).add (hy.smul_const (!₂[0, 1] : ℝ²))
  have hfun : (fun s => (!₂[x s, y s] : ℝ²)) =
      (fun s => x s • (!₂[1, 0] : ℝ²)) + fun s => y s • (!₂[0, 1] : ℝ²) := by
    funext s; ext i; fin_cases i <;> simp
  have hval : (!₂[x', y'] : ℝ²) = x' • (!₂[1, 0] : ℝ²) + y' • (!₂[0, 1] : ℝ²) := by
    ext i; fin_cases i <;> simp
  rw [hfun, hval]; exact this

theorem g107_eta (p : ℝ²) : p = !₂[p 0, p 1] := by
  ext i; fin_cases i <;> simp

/-! ## The corner path of a symmetric arm -/

/-- The velocity `G v_α + F v_β` of the corner path of the symmetric arm `f`, `g(t) = f(θ − t)`,
`G = (f(θ − t) − τ)/s`, `F = (f(t) − τ)/s`. -/
def symVel (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ² :=
  FiveSofa.Ga θ f t • v (al θ t) + FiveSofa.Fa θ f t • v (be t)

theorem g107_symVel_eq (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    symVel θ f t = !₂[-(FiveSofa.Ga θ f t * cos (θ - t)) - FiveSofa.Fa θ f t * cos t,
      FiveSofa.Ga θ f t * sin (θ - t) - FiveSofa.Fa θ f t * sin t] := by
  ext i; fin_cases i <;> simp [symVel, v_al, v_be] <;> ring

theorem g107_continuous_symVel {f : ℝ → ℝ} (hf : Continuous f) : Continuous (symVel θ f) := by
  unfold symVel FiveSofa.Ga FiveSofa.Fa
  have h1 : Continuous fun t => v (al θ t) := continuous_v.comp (by unfold al; fun_prop)
  have h2 : Continuous fun t => v (be t) := continuous_v.comp (by unfold be; fun_prop)
  exact (((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).div_const _).smul
    h1 |>.add (((hf.sub continuous_const).div_const _).smul h2)

theorem g107_innerCorner_eq (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    innerCorner θ f t = !₂[FiveSofa.Q1 θ f t, FiveSofa.Q2 θ f t] := by
  ext i; fin_cases i <;> simp [innerCorner, FiveSofa.Q1, FiveSofa.Q2, FiveSofa.Y1, FiveSofa.Y2]

theorem g107_hasDerivAt_innerCorner (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (innerCorner θ f) (symVel θ f t) t := by
  have e : innerCorner θ f = fun s => !₂[FiveSofa.Q1 θ f s, FiveSofa.Q2 θ f s] :=
    funext (g107_innerCorner_eq θ f)
  rw [e, g107_symVel_eq]
  exact g107_hasDerivAt_vec2 (FiveSofa.hasDerivAt_Q1 hs hf t) (FiveSofa.hasDerivAt_Q2 hs hf t)

theorem g107_deriv_innerCorner (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (innerCorner θ f) = symVel θ f :=
  funext fun t => (g107_hasDerivAt_innerCorner hs hf t).deriv

theorem g107_contDiff_innerCorner (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 1 (innerCorner θ f) := by
  rw [contDiff_one_iff_deriv, g107_deriv_innerCorner hs hf]
  exact ⟨fun t => (g107_hasDerivAt_innerCorner hs hf t).differentiableAt,
    g107_continuous_symVel hf⟩

theorem g107_innerCorner_zero (θ : ℝ) (f : ℝ → ℝ) : innerCorner θ f 0 = 0 :=
  innerCorner_zero θ f

theorem g107_inner_symVel_u_al (hs : sin θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    ⟪symVel θ f t, u (al θ t)⟫ = -(f t - tan (θ / 2)) := by
  simp only [symVel, inner_add_left, real_inner_smul_left, inner_v_u, inner_v_be_u_al,
    FiveSofa.Fa]
  field_simp; ring

theorem g107_inner_symVel_u_be (hs : sin θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    ⟪symVel θ f t, u (be t)⟫ = f (θ - t) - tan (θ / 2) := by
  simp only [symVel, inner_add_left, real_inner_smul_left, inner_v_u, inner_v_al_u_be,
    FiveSofa.Ga]
  field_simp; ring

theorem g107_derivWithin_innerCorner (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f)
    {D : Set ℝ} {t : ℝ} (hD : UniqueDiffWithinAt ℝ D t) :
    derivWithin (innerCorner θ f) D t = symVel θ f t :=
  (g107_hasDerivAt_innerCorner hs hf t).hasDerivWithinAt.derivWithin hD

/-- The Guttesen arm `f = τ − q'·u_α` of the corner path of `f` is `f`. -/
theorem g107_armF_innerCorner (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f)
    {D : Set ℝ} {t : ℝ} (hD : UniqueDiffWithinAt ℝ D t) :
    armF θ D (innerCorner θ f) t = f t := by
  rw [armF, g107_derivWithin_innerCorner hs hf hD, g107_inner_symVel_u_al hs]; ring

/-- The Guttesen arm `g = τ + q'·u_β` of the corner path of `f` is `f(θ − ·)`. -/
theorem g107_armG_innerCorner (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f)
    {D : Set ℝ} {t : ℝ} (hD : UniqueDiffWithinAt ℝ D t) :
    armG θ D (innerCorner θ f) t = f (θ - t) := by
  rw [armG, g107_derivWithin_innerCorner hs hf hD, g107_inner_symVel_u_be hs]; ring

/-! ## A velocity is determined by the two arms -/

theorem g107_eq_of_arms (hs : sin θ ≠ 0) {D D' : Set ℝ} {q p : ℝ → ℝ²} {t : ℝ}
    (hf : armF θ D q t = armF θ D' p t) (hg : armG θ D q t = armG θ D' p t) :
    derivWithin q D t = derivWithin p D' t := by
  refine eq_of_inner_u_al_u_be (t := t) hs ?_ ?_
  · simp only [armF] at hf; linarith
  · simp only [armG] at hg; linarith

/-! ## Paths with the same velocity -/

/-- Two paths, differentiable within `[a, b]` with the same velocity there and with the same
starting point, agree on `[a, b]`. -/
theorem g107_eqOn_of_hasDerivWithinAt {a b : ℝ} {q p V : ℝ → ℝ²}
    (hq : ∀ t ∈ Icc a b, HasDerivWithinAt q (V t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (V t) (Icc a b) t) (h0 : q a = p a) :
    ∀ t ∈ Icc a b, q t = p t := by
  have cq : ContinuousOn q (Icc a b) := fun t ht => (hq t ht).continuousWithinAt
  have cp : ContinuousOn p (Icc a b) := fun t ht => (hp t ht).continuousWithinAt
  refine eq_of_has_deriv_right_eq (f' := V) (fun t ht => ?_) (fun t ht => ?_) cq cp h0
  · exact (hq t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · exact (hp t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-! ## The linear equation `u' = k u + r` -/

/-- Uniqueness for `u' = k u + r` on `[a, b]`, with the value prescribed at a point `x₀` of
`[a, b]`. -/
theorem g107_lin_unique {k a b x₀ : ℝ} {r u v : ℝ → ℝ}
    (cu : ContinuousOn u (Icc a b)) (cv : ContinuousOn v (Icc a b))
    (du : ∀ t ∈ Ioo a b, HasDerivAt u (k * u t + r t) t)
    (dv : ∀ t ∈ Ioo a b, HasDerivAt v (k * v t + r t) t) (hx₀ : x₀ ∈ Icc a b)
    (h0 : u x₀ = v x₀) : ∀ t ∈ Icc a b, u t = v t := by
  set P : ℝ → ℝ := fun t => (u t - v t) * exp (-(k * t)) with hPdef
  have hexp : ∀ t, HasDerivAt (fun t => exp (-(k * t))) (exp (-(k * t)) * -k) t := fun t => by
    simpa using (((hasDerivAt_id' t).const_mul k).neg).exp
  have hP : ∀ t ∈ Ioo a b, HasDerivAt P 0 t := fun t ht =>
    (((du t ht).sub (dv t ht)).mul (hexp t)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have cP : ContinuousOn P (Icc a b) := (cu.sub cv).mul (by fun_prop)
  have hconst : ∀ x ∈ Icc a b, P x = P a := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [h]
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope P (fun _ => (0 : ℝ)) h
      (cP.mono (Icc_subset_Icc le_rfl hx.2))
      (fun t ht => hP t ⟨ht.1, ht.2.trans_le hx.2⟩)
    have hne : x - a ≠ 0 := sub_ne_zero.2 h.ne'
    rw [eq_div_iff hne, zero_mul] at hc'
    linarith
  have hPa : P a = 0 := by
    rw [← hconst x₀ hx₀]; simp only [P, h0, sub_self, zero_mul]
  intro t ht
  have := (hconst t ht).trans hPa
  simp only [P] at this
  have := (mul_eq_zero.1 this).resolve_right (exp_pos _).ne'
  linarith

/-! ## Equation (g:ode) at one time, in the frame `u_β, u_α` -/

/-- `(p·u_α) u_β − (p·u_β) u_α = s J p`. -/
theorem g107_rotJ_frame (θ t : ℝ) (p : ℝ²) :
    ⟪p, u (al θ t)⟫ • u (be t) - ⟪p, u (be t)⟫ • u (al θ t) = sin θ • rotJ p := by
  obtain ⟨φ, rfl⟩ : ∃ φ, θ = φ + t := ⟨θ - t, by ring⟩
  ext i
  fin_cases i <;>
  · simp [inner_u_al, inner_u_be, sin_add]
    ring

/-- The left side of (g:ode) in the frame `u_β, u_α`:
`((1 + δ_D)(1 + u_β·q'' + 2 v_β·q') − δ_D + δ_q (q'·u_α)/s) u_β +
 ((1 + δ_B)(1 + u_α·q'' + 2 v_α·q') − δ_B − δ_q (q'·u_β)/s) u_α`. -/
theorem g107_odeLHS_eq (hs : sin θ ≠ 0) (P : GPhase) (t : ℝ) (q1 q2 : ℝ²) :
    odeLHS θ P t q1 q2 =
      ((1 + ind P.dD) * (1 + ⟪u (be t), q2⟫ + 2 * ⟪v (be t), q1⟫) - ind P.dD +
          ind P.dq * ⟪q1, u (al θ t)⟫ / sin θ) • u (be t) +
        ((1 + ind P.dB) * (1 + ⟪u (al θ t), q2⟫ + 2 * ⟪v (al θ t), q1⟫) - ind P.dB -
          ind P.dq * ⟪q1, u (be t)⟫ / sin θ) • u (al θ t) := by
  have hJ : rotJ q1 = (⟪q1, u (al θ t)⟫ / sin θ) • u (be t) -
      (⟪q1, u (be t)⟫ / sin θ) • u (al θ t) := by
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_sub, g107_rotJ_frame,
      smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hJ2 : matM θ P t (rotJ q1) = ((1 + ind P.dD) * ⟪u (be t), rotJ q1⟫) • u (be t) +
      ((1 + ind P.dB) * ⟪u (al θ t), rotJ q1⟫) • u (al θ t) := rfl
  have hvb : ⟪u (be t), rotJ q1⟫ = -⟪v (be t), q1⟫ := by
    simp only [Sofa.inner_eq, rotJ_coord_zero, rotJ_coord_one, v_be_zero, v_be_one, u_be_zero,
      u_be_one]; ring
  have hva : ⟪u (al θ t), rotJ q1⟫ = -⟪v (al θ t), q1⟫ := by
    simp only [Sofa.inner_eq, rotJ_coord_zero, rotJ_coord_one, v_al_zero, v_al_one, u_al_zero,
      u_al_one]; ring
  rw [odeLHS, hJ2, hvb, hva, matM]
  nth_rewrite 1 [hJ]
  module

/-- `X u_β + Y u_α = 0` only for `X = Y = 0` (`u_α`, `u_β` are independent for `sin θ ≠ 0`). -/
theorem g107_indep (hs : sin θ ≠ 0) {t X Y : ℝ} :
    X • u (be t) + Y • u (al θ t) = 0 ↔ X = 0 ∧ Y = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun p : ℝ² => p 0) h
    have h1 := congrArg (fun p : ℝ² => p 1) h
    simp [u_al, u_be] at h0 h1
    have hsθ : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
      rw [← sin_add]; ring_nf
    constructor
    · have : X * sin θ = 0 := by
        rw [hsθ]; linear_combination (-cos (θ - t)) * h0 + sin (θ - t) * h1
      exact (mul_eq_zero.1 this).resolve_right hs
    · have : Y * sin θ = 0 := by
        rw [hsθ]; linear_combination cos t * h0 + sin t * h1
      exact (mul_eq_zero.1 this).resolve_right hs
  · rintro ⟨rfl, rfl⟩; simp

/-- **Equation (g:ode) at one time is the balance condition** (the computation of Lemma 10.7.3): with `ρ_β = 1 + u_β·q'' + 2 v_β·q'`, `ρ_α = 1 + u_α·q'' + 2 v_α·q'`,
`F = −(q'·u_α)/s`, `G = (q'·u_β)/s`, (g:ode) with phase `(δ_D, δ_B; δ_q)` holds if and only if
`(1 + δ_D) ρ_β = δ_q F + δ_D` and `(1 + δ_B) ρ_α = δ_q G + δ_B`. -/
theorem g107_ode_iff (hs : sin θ ≠ 0) (P : GPhase) (t : ℝ) (q1 q2 : ℝ²) :
    odeLHS θ P t q1 q2 = 0 ↔
      (1 + ind P.dD) * (1 + ⟪u (be t), q2⟫ + 2 * ⟪v (be t), q1⟫) =
          ind P.dq * (-⟪q1, u (al θ t)⟫ / sin θ) + ind P.dD ∧
        (1 + ind P.dB) * (1 + ⟪u (al θ t), q2⟫ + 2 * ⟪v (al θ t), q1⟫) =
          ind P.dq * (⟪q1, u (be t)⟫ / sin θ) + ind P.dB := by
  rw [g107_odeLHS_eq hs, g107_indep hs]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> [linear_combination h1; linear_combination h2]
  · rintro ⟨h1, h2⟩; constructor <;> [linear_combination h1; linear_combination h2]

/-! ## The arms on an open phase -/

theorem g107_ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> simp

theorem g107_derivWithin_eq_deriv {D : Set ℝ} {q : ℝ → ℝ²} {a b t : ℝ} (hD : Ioo a b ⊆ D)
    (ht : t ∈ Ioo a b) : derivWithin q D t = deriv q t :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hD)

theorem g107_hasDerivAt_deriv {q : ℝ → ℝ²} {a b t : ℝ} (hq : ContDiffOn ℝ 2 q (Ioo a b))
    (ht : t ∈ Ioo a b) : HasDerivAt (deriv q) (deriv (deriv q) t) t := by
  have hc : ContDiffOn ℝ (1 + 1) q (Ioo a b) := by rw [one_add_one_eq_two]; exact hq
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hc
  exact (((hc.2.2.differentiableOn one_ne_zero) t ht).differentiableAt
    (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt

theorem g107_hasDerivAt_q {q : ℝ → ℝ²} {a b t : ℝ} (hq : ContDiffOn ℝ 2 q (Ioo a b))
    (ht : t ∈ Ioo a b) : HasDerivAt q (deriv q t) t :=
  (((hq.differentiableOn (by norm_num)) t ht).differentiableAt
    (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt

theorem g107_hasDerivAt_uAl (θ t : ℝ) : HasDerivAt (fun s => u (al θ s)) (v (al θ t)) t :=
  (hasDerivAt_u (al θ t)).comp_add_const t (π / 2 - θ)

theorem g107_hasDerivAt_uBe (t : ℝ) : HasDerivAt (fun s => u (be s)) (v (be t)) t :=
  (hasDerivAt_u (be t)).comp_add_const t (π / 2)

/-- On an open interval where `q` is `C²`, `f' = −(q'·v_α + q''·u_α)`. -/
theorem g107_hasDerivAt_armF_open {D : Set ℝ} {q : ℝ → ℝ²} {a b t : ℝ}
    (hq : ContDiffOn ℝ 2 q (Ioo a b)) (hD : Ioo a b ⊆ D) (ht : t ∈ Ioo a b) :
    HasDerivAt (armF θ D q)
      (-(⟪deriv q t, v (al θ t)⟫ + ⟪deriv (deriv q) t, u (al θ t)⟫)) t := by
  have e : armF θ D q =ᶠ[𝓝 t] fun s => tan (θ / 2) - ⟪deriv q s, u (al θ s)⟫ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [armF, g107_derivWithin_eq_deriv hD hs]
  exact (((g107_hasDerivAt_deriv hq ht).inner ℝ (g107_hasDerivAt_uAl θ t)).const_sub
    _).congr_of_eventuallyEq e

/-- On an open interval where `q` is `C²`, `g' = q'·v_β + q''·u_β`. -/
theorem g107_hasDerivAt_armG_open {D : Set ℝ} {q : ℝ → ℝ²} {a b t : ℝ}
    (hq : ContDiffOn ℝ 2 q (Ioo a b)) (hD : Ioo a b ⊆ D) (ht : t ∈ Ioo a b) :
    HasDerivAt (armG θ D q)
      (⟪deriv q t, v (be t)⟫ + ⟪deriv (deriv q) t, u (be t)⟫) t := by
  have e : armG θ D q =ᶠ[𝓝 t] fun s => tan (θ / 2) + ⟪deriv q s, u (be s)⟫ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [armG, g107_derivWithin_eq_deriv hD hs]
  exact (((g107_hasDerivAt_deriv hq ht).inner ℝ (g107_hasDerivAt_uBe t)).const_add
    _).congr_of_eventuallyEq e

/-- `u_β·p − c u_α·p = s v_α·p`. -/
theorem g107_frame_al (θ t : ℝ) (p : ℝ²) :
    ⟪p, u (be t)⟫ - cos θ * ⟪p, u (al θ t)⟫ = sin θ * ⟪p, v (al θ t)⟫ := by
  obtain ⟨φ, rfl⟩ : ∃ φ, t = θ - φ := ⟨θ - t, by ring⟩
  simp only [inner_u_be, inner_u_al]
  rw [inner_eq, v_al_zero, v_al_one]
  simp only [sub_sub_cancel, sin_sub, cos_sub]
  ring

/-- `−u_α·p + c u_β·p = s v_β·p`. -/
theorem g107_frame_be (θ t : ℝ) (p : ℝ²) :
    -⟪p, u (al θ t)⟫ + cos θ * ⟪p, u (be t)⟫ = sin θ * ⟪p, v (be t)⟫ := by
  obtain ⟨φ, rfl⟩ : ∃ φ, t = θ - φ := ⟨θ - t, by ring⟩
  simp only [inner_u_be, inner_u_al]
  rw [inner_eq, v_be_zero, v_be_one]
  simp only [sub_sub_cancel, sin_sub, cos_sub]
  linear_combination (p 0 * sin φ + p 1 * cos φ) * sin_sq_add_cos_sq θ

/-- `(g + cf)/s = 1 + v_α·q'` for `f = τ − q'·u_α`, `g = τ + q'·u_β`. -/
theorem g107_id_al (hs : sin θ ≠ 0) (t : ℝ) (p : ℝ²) :
    ((tan (θ / 2) + ⟪p, u (be t)⟫) + cos θ * (tan (θ / 2) - ⟪p, u (al θ t)⟫)) / sin θ =
      1 + ⟪p, v (al θ t)⟫ := by
  have h1 := g107_frame_al θ t p
  have h2 := FiveSofa.tau_one_add hs
  field_simp
  linear_combination h1 + h2

/-- `(f + cg)/s = 1 + v_β·q'` for `f = τ − q'·u_α`, `g = τ + q'·u_β`. -/
theorem g107_id_be (hs : sin θ ≠ 0) (t : ℝ) (p : ℝ²) :
    ((tan (θ / 2) - ⟪p, u (al θ t)⟫) + cos θ * (tan (θ / 2) + ⟪p, u (be t)⟫)) / sin θ =
      1 + ⟪p, v (be t)⟫ := by
  have h1 := g107_frame_be θ t p
  have h2 := FiveSofa.tau_one_add hs
  field_simp
  linear_combination h1 + h2

/-- **Guttesen's equation in a phase gives the arm equations** (Lemmas 10.7.2(b) and 10.7.3): on an open interval where (g:ode) holds with phase `(δ_D, δ_B; δ_q)`,
`f' = (g + cf)/s − ρ_α` and `g' = ρ_β − (f + cg)/s` with the balanced radii
`ρ_α = (δ_q G + δ_B)/(1 + δ_B)`, `ρ_β = (δ_q F + δ_D)/(1 + δ_D)`. -/
theorem g107_phase_arms (hs : sin θ ≠ 0) {P : GPhase} {q : ℝ → ℝ²} {a b : ℝ} {D : Set ℝ}
    (hq : PhaseODE θ P q a b) (hD : Ioo a b ⊆ D) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (armF θ D q) ((armG θ D q t + cos θ * armF θ D q t) / sin θ -
      (ind P.dq * bigG θ D q t + ind P.dB) / (1 + ind P.dB)) t ∧
    HasDerivAt (armG θ D q) ((ind P.dq * bigF θ D q t + ind P.dD) / (1 + ind P.dD) -
      (armF θ D q t + cos θ * armG θ D q t) / sin θ) t := by
  have hw := g107_derivWithin_eq_deriv (q := q) hD ht
  have hbal := (g107_ode_iff hs P t (deriv q t) (deriv (deriv q) t)).1 (hq.2 t ht)
  have hB : 1 + ind P.dB ≠ 0 := by linarith [g107_ind_nonneg P.dB]
  have hDd : 1 + ind P.dD ≠ 0 := by linarith [g107_ind_nonneg P.dD]
  have hF : armF θ D q t = tan (θ / 2) - ⟪deriv q t, u (al θ t)⟫ := by simp only [armF, hw]
  have hG : armG θ D q t = tan (θ / 2) + ⟪deriv q t, u (be t)⟫ := by simp only [armG, hw]
  have hbF : bigF θ D q t = -⟪deriv q t, u (al θ t)⟫ / sin θ := by
    simp only [bigF, hF]; ring
  have hbG : bigG θ D q t = ⟪deriv q t, u (be t)⟫ / sin θ := by
    simp only [bigG, hG]; ring
  constructor
  · refine (g107_hasDerivAt_armF_open hq.1 hD ht).congr_deriv ?_
    rw [hF, hG, hbG, g107_id_al hs]
    rw [eq_sub_iff_add_eq, ← hbal.2, real_inner_comm (u (al θ t)), real_inner_comm (v (al θ t))]
    field_simp
    ring
  · refine (g107_hasDerivAt_armG_open hq.1 hD ht).congr_deriv ?_
    rw [hF, hG, hbF, g107_id_be hs]
    rw [← hbal.1, real_inner_comm (u (be t)), real_inner_comm (v (be t))]
    field_simp
    ring

/-! ## Smoothness of the corner path on an open phase -/

/-- A function with a continuous derivative on an open set is `C¹` there. -/
theorem g107_contDiffOn_one_of_hasDerivAt {f F' : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hd : ∀ t ∈ U, HasDerivAt f (F' t) t) (hc : ContinuousOn F' U) : ContDiffOn ℝ 1 f U := by
  have : ContDiffOn ℝ (0 + 1) f U := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hc.congr fun t ht => (hd t ht).deriv
  simpa using this

/-- The corner path of an arm `f` is `C²` on an open set where `f` and `f(θ − ·)` are `C¹`. -/
theorem g107_contDiffOn_two_innerCorner (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f)
    {U : Set ℝ} (hU : IsOpen U) (h1 : ContDiffOn ℝ 1 f U)
    (h2 : ContDiffOn ℝ 1 (fun t => f (θ - t)) U) : ContDiffOn ℝ 2 (innerCorner θ f) U := by
  have hv : ContDiffOn ℝ 1 (symVel θ f) U := by
    have e : symVel θ f = fun t => !₂[-(FiveSofa.Ga θ f t * cos (θ - t)) - FiveSofa.Fa θ f t * cos t,
        FiveSofa.Ga θ f t * sin (θ - t) - FiveSofa.Fa θ f t * sin t] :=
      funext (g107_symVel_eq θ f)
    have hG : ContDiffOn ℝ 1 (FiveSofa.Ga θ f) U := by
      unfold FiveSofa.Ga; exact (h2.sub contDiffOn_const).div_const _
    have hF : ContDiffOn ℝ 1 (FiveSofa.Fa θ f) U := by
      unfold FiveSofa.Fa; exact (h1.sub contDiffOn_const).div_const _
    have cs : ContDiffOn ℝ 1 (fun t => cos (θ - t)) U :=
      (contDiff_cos.comp (contDiff_const.sub contDiff_id)).contDiffOn
    have sn : ContDiffOn ℝ 1 (fun t => sin (θ - t)) U :=
      (contDiff_sin.comp (contDiff_const.sub contDiff_id)).contDiffOn
    rw [e, contDiffOn_piLp]
    intro i
    fin_cases i
    · simpa using ((hG.mul cs).neg.sub (hF.mul contDiff_cos.contDiffOn))
    · simpa using ((hG.mul sn).sub (hF.mul contDiff_sin.contDiffOn))
  have : ContDiffOn ℝ (1 + 1) (innerCorner θ f) U := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen hU, g107_deriv_innerCorner hs hf]
    exact ⟨fun t _ => (g107_hasDerivAt_innerCorner hs hf t).differentiableAt.differentiableWithinAt,
      by simp, hv⟩
  simpa [one_add_one_eq_two] using this

/-! ## Guttesen's equation from the arm equations -/

/-- **The arm equations give Guttesen's equation** (the converse direction of Lemmas 10.7.2(b)
and 10.7.3): if `q` is `C²` on `(a, b)`, its arms there are `f` and `g`, and these
satisfy `f' = (g + cf)/s − (δ_q G + δ_B)/(1 + δ_B)` and
`g' = (δ_q F + δ_D)/(1 + δ_D) − (f + cg)/s`, then (g:ode) holds with phase `P` on `(a, b)`. -/
theorem g107_ode_of_arms (hs : sin θ ≠ 0) (P : GPhase) {q : ℝ → ℝ²} {a b : ℝ}
    (hq : ContDiffOn ℝ 2 q (Ioo a b)) {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo a b, tan (θ / 2) - ⟪deriv q t, u (al θ t)⟫ = f t)
    (hg : ∀ t ∈ Ioo a b, tan (θ / 2) + ⟪deriv q t, u (be t)⟫ = g t)
    (df : ∀ t ∈ Ioo a b, HasDerivAt f ((g t + cos θ * f t) / sin θ -
      (ind P.dq * ((g t - tan (θ / 2)) / sin θ) + ind P.dB) / (1 + ind P.dB)) t)
    (dg : ∀ t ∈ Ioo a b, HasDerivAt g ((ind P.dq * ((f t - tan (θ / 2)) / sin θ) + ind P.dD) /
      (1 + ind P.dD) - (f t + cos θ * g t) / sin θ) t) :
    PhaseODE θ P q a b := by
  refine ⟨hq, fun t ht => ?_⟩
  have hB : 1 + ind P.dB ≠ 0 := by linarith [g107_ind_nonneg P.dB]
  have hDd : 1 + ind P.dD ≠ 0 := by linarith [g107_ind_nonneg P.dD]
  have eF : armF θ (Ioo a b) q =ᶠ[𝓝 t] f := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    rw [armF, g107_derivWithin_eq_deriv subset_rfl hs', hf s hs']
  have eG : armG θ (Ioo a b) q =ᶠ[𝓝 t] g := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    rw [armG, g107_derivWithin_eq_deriv subset_rfl hs', hg s hs']
  have E1 := (g107_hasDerivAt_armF_open (θ := θ) hq subset_rfl ht).unique
    ((df t ht).congr_of_eventuallyEq eF)
  have E2 := (g107_hasDerivAt_armG_open (θ := θ) hq subset_rfl ht).unique
    ((dg t ht).congr_of_eventuallyEq eG)
  have ia := g107_id_al hs t (deriv q t)
  have ib := g107_id_be hs t (deriv q t)
  rw [← hf t ht, ← hg t ht] at E1 E2
  rw [ia] at E1
  rw [ib] at E2
  rw [g107_ode_iff hs, real_inner_comm (deriv (deriv q) t) (u (be t)),
    real_inner_comm (deriv q t) (v (be t)), real_inner_comm (deriv (deriv q) t) (u (al θ t)),
    real_inner_comm (deriv q t) (v (al θ t))]
  constructor
  · field_simp at E2 ⊢
    linear_combination E2
  · field_simp at E1 ⊢
    linear_combination -E1

/-! ## The shooting conditions for the corner path of an arm -/

theorem g107_uniqueDiffWithinAt_half (h0 : 0 < θ) {t : ℝ} (ht : t ∈ Icc 0 (θ / 2)) :
    UniqueDiffWithinAt ℝ (Icc 0 (θ / 2)) t :=
  uniqueDiffOn_Icc (by linarith) t ht

/-- **(C1)** for the corner path of an arm `f` is `f(0) = 1/s`. -/
theorem g107_shootC1_innerCorner (h0 : 0 < θ) (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ShootC1 θ (innerCorner θ f) ↔ f 0 = 1 / sin θ := by
  have hD := g107_uniqueDiffWithinAt_half h0 ⟨le_rfl, by linarith⟩
  rw [ShootC1, cAl, g107_armF_innerCorner hs hf hD, cornerY, innerCorner_zero,
    wθ_eq_coord hs hc]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_al_one]
  simp
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- **(C2)** holds for the corner path of every arm `f` (with `g(t) = f(θ − t)`): at `θ/2` the two
arms are equal, so the velocity `G v_α + F v_β` is horizontal. -/
theorem g107_shootC2_innerCorner (h0 : 0 < θ) (hs : sin θ ≠ 0) {f : ℝ → ℝ}
    (hf : Continuous f) : ShootC2 θ (innerCorner θ f) := by
  have hD := g107_uniqueDiffWithinAt_half h0 ⟨by linarith, le_rfl⟩
  rw [ShootC2, g107_derivWithin_innerCorner hs hf hD, g107_symVel_eq]
  simp only [FiveSofa.Ga, FiveSofa.Fa, show θ - θ / 2 = θ / 2 by ring]
  simp

/-- `2 q_x(θ/2) = Mid` for the corner path of a continuous arm. -/
theorem g107_two_Q1_half (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) :
    2 * FiveSofa.Q1 θ f (θ / 2) = FiveSofa.Mid θ f := by
  have := FiveSofa.Q1_sub hs hf (θ / 2)
  rw [show θ - θ / 2 = θ / 2 by ring] at this
  linarith

/-- The corner path of an arm (with `g(t) = f(θ − t)`) is symmetric: `q(θ − t) = 𝓡 q(t)`. -/
theorem g107_mirror_innerCorner (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    innerCorner θ f (θ - t) = mirrorR θ (innerCorner θ f) (innerCorner θ f t) := by
  rw [g107_innerCorner_eq, g107_innerCorner_eq, mirrorR, g107_innerCorner_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [FiveSofa.Q1_sub hs hf, FiveSofa.Q2_sub hs hf, g107_two_Q1_half hs hf]

/-- The tail point `E_D(t) = c_β(t) − u_β(t)` of the corner path of an arm, in the frame of
`FiveSofa.Frame`. -/
theorem g107_tailED_innerCorner (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) {f : ℝ → ℝ}
    (hf : Continuous f) {D : Set ℝ} {t : ℝ} (hD : UniqueDiffWithinAt ℝ D t) :
    tailED θ D (innerCorner θ f) t = !₂[FiveSofa.ED1 θ f t, FiveSofa.ED2 θ f t] := by
  rw [tailED, cBe, g107_armG_innerCorner hs hf hD, cornerY, innerCorner_eq_sub_wθ hs hc,
    sub_add_cancel]
  ext i
  fin_cases i <;>
  simp [FiveSofa.ED1, FiveSofa.ED2, FiveSofa.Cb1, FiveSofa.Cb2, FiveSofa.Y1, FiveSofa.Y2] <;>
  ring

/-- **(C3)** for the corner path of a continuous arm is the matching equation (10.3),
`q(φ) = E_B(θ − ψ)` (in the frame of the specification). -/
theorem g107_shootC3_innerCorner (h0 : 0 < θ) (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0)
    {f : ℝ → ℝ} (hf : Continuous f) {φ ψ : ℝ} (hψ : ψ ∈ Icc 0 (θ / 2)) :
    ShootC3 θ φ ψ (innerCorner θ f) ↔ innerCorner θ f φ = tailB θ f (θ - ψ) := by
  rw [ShootC3, g107_tailED_innerCorner hs hc hf (g107_uniqueDiffWithinAt_half h0 hψ)]
  have e : mirrorR θ (innerCorner θ f) !₂[FiveSofa.ED1 θ f ψ, FiveSofa.ED2 θ f ψ] =
      tailB θ f (θ - ψ) := by
    rw [mirrorR, g107_innerCorner_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [g107_two_Q1_half hs hf, FiveSofa.ED1_eq hf, FiveSofa.ED2_eq hf]
    ext i
    fin_cases i <;>
    simp [FiveSofa.EB1, FiveSofa.EB2, FiveSofa.Ca1, FiveSofa.Ca2, FiveSofa.Y1, FiveSofa.Y2,
      tailB, sub_sub_cancel] <;> ring
  rw [e]

/-! ## The shooting conditions (C1), (C2) for any path -/

/-- On `[0, θ/2]`, the velocity of the half path is the velocity within a longer interval. -/
theorem g107_derivWithin_half (h0 : 0 < θ) {b : ℝ} (hb : θ / 2 ≤ b) {q : ℝ → ℝ²}
    (hq : DifferentiableOn ℝ q (Icc 0 b)) {t : ℝ} (ht : t ∈ Icc 0 (θ / 2)) :
    derivWithin q (Icc 0 (θ / 2)) t = derivWithin q (Icc 0 b) t :=
  ((hq t ⟨ht.1, ht.2.trans hb⟩).hasDerivWithinAt.mono (Icc_subset_Icc le_rfl hb)).derivWithin
    (g107_uniqueDiffWithinAt_half h0 ht)

/-- **(C1)** for a path with `q(0) = 0` is `f(0) = 1/s`. -/
theorem g107_shootC1_iff (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) {q : ℝ → ℝ²} (hq0 : q 0 = 0) :
    ShootC1 θ q ↔ armF θ (Icc 0 (θ / 2)) q 0 = 1 / sin θ := by
  rw [ShootC1, cAl, cornerY, hq0, wθ_eq_coord hs hc]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_al_one]
  simp
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- `g(θ/2) − f(θ/2) = 2 cos(θ/2) [q'(θ/2)]_y`. -/
theorem g107_armG_sub_armF_half (D : Set ℝ) (q : ℝ → ℝ²) :
    armG θ D q (θ / 2) - armF θ D q (θ / 2) = 2 * cos (θ / 2) * derivWithin q D (θ / 2) 1 := by
  simp only [armG, armF, inner_u_be, inner_u_al, show θ - θ / 2 = θ / 2 by ring]
  ring

/-- **(C2)** is `f(θ/2) = g(θ/2)` (for `cos(θ/2) ≠ 0`). -/
theorem g107_shootC2_iff (hc2 : cos (θ / 2) ≠ 0) {q : ℝ → ℝ²} :
    ShootC2 θ q ↔ armF θ (Icc 0 (θ / 2)) q (θ / 2) = armG θ (Icc 0 (θ / 2)) q (θ / 2) := by
  have := g107_armG_sub_armF_half (θ := θ) (Icc 0 (θ / 2)) q
  rw [ShootC2]
  constructor
  · intro h; rw [h, mul_zero] at this; linarith
  · intro h
    rw [h, sub_self] at this
    exact ((mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero two_ne_zero hc2))

/-- The arm `f` of a `C¹` path on `[a, b]` is continuous there. -/
theorem g107_continuousOn_armF {a b : ℝ} (hab : a < b) {q : ℝ → ℝ²}
    (hq : ContDiffOn ℝ 1 q (Icc a b)) : ContinuousOn (armF θ (Icc a b) q) (Icc a b) := by
  have h := hq.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hu : Continuous fun t => u (al θ t) :=
    (continuous_iff_continuousAt.2 fun t => (g107_hasDerivAt_uAl θ t).continuousAt)
  exact continuousOn_const.sub (h.inner hu.continuousOn)

/-- The arm `g` of a `C¹` path on `[a, b]` is continuous there. -/
theorem g107_continuousOn_armG {a b : ℝ} (hab : a < b) {q : ℝ → ℝ²}
    (hq : ContDiffOn ℝ 1 q (Icc a b)) : ContinuousOn (armG θ (Icc a b) q) (Icc a b) := by
  have h := hq.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hu : Continuous fun t => u (be t) :=
    (continuous_iff_continuousAt.2 fun t => (g107_hasDerivAt_uBe t).continuousAt)
  exact continuousOn_const.add (h.inner hu.continuousOn)

/-- **Uniqueness of a path from its arms**: two `C¹` paths on `[a, b]` with the same starting
point and the same arms on `[a, b]` agree on `[a, b]`. -/
theorem g107_eqOn_of_arms (hs : sin θ ≠ 0) {a b : ℝ} {q p : ℝ → ℝ²}
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hp : ContDiffOn ℝ 1 p (Icc a b))
    (hf : ∀ t ∈ Icc a b, armF θ (Icc a b) q t = armF θ (Icc a b) p t)
    (hg : ∀ t ∈ Icc a b, armG θ (Icc a b) q t = armG θ (Icc a b) p t) (h0 : q a = p a) :
    ∀ t ∈ Icc a b, q t = p t := by
  refine g107_eqOn_of_hasDerivWithinAt (V := derivWithin p (Icc a b)) (fun t ht => ?_)
    (fun t ht => ((hp.differentiableOn one_ne_zero) t ht).hasDerivWithinAt) h0
  rw [← g107_eq_of_arms hs (hf t ht) (hg t ht)]
  exact ((hq.differentiableOn one_ne_zero) t ht).hasDerivWithinAt

end AngledSofa.Paper.G107
