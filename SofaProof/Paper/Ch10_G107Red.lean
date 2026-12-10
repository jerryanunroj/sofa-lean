import SofaProof.Paper.Ch10_G107Path
import SofaProof.Paper.Ch10_G107S
import SofaProof.Paper.Ch08_T813Cap
import SofaProof.Paper.Ch08_T845

/-!
# Theorem 10.7.1(a): Guttesen's reduced branch

For `0 < θ < π/2` (in particular for `θ ≤ φ*`), Guttesen's reduced branch is the corner path
`redPath θ = innerCorner θ f_θ` of the one-phase arm `f_θ = onePhaseArm θ` (in the frame of the
specification, `q(0) = 0` and `y(0) = (τ, 1)`).

* `g107_redPath_isReducedBranch`: it is a reduced branch in the sense of `IsReducedBranch`: phase
  `(0,0;1)` on `[0, θ]`, `q(0) = 0`, and Guttesen's closed-form initial velocity
  `q'(0) = (−(c/s + v₀c)/s, v₀)`, `v₀ = (e^{θk} − s²)/(sc)`;
* `g107_redPath_shooting`: it satisfies (C1) and (C2);
* `g107_red_unique`: it is the only `C¹` path on `[0, θ]` with `q(0) = 0` in phase `(0,0;1)`
  satisfying (C1) and (C2) (the initial velocity is not assumed);
* `g107_redPath_eq_innerC`: `q = q_{K_θ} + (τ, 0)` on `[0, θ]`, `K_θ = cap841K θ θ` the cap of
  Proposition 8.4.1 (with `y(0) = (0, 1)`);
* `g107_red_sofa`: `S(q) = S_θ + (τ, 0)`, i.e. `S(q) = (K_θ ∖ N(K_θ)) + (τ, 0)`, which is the
  specification's one-phase sofa `onePhaseSofa θ`.
-/

noncomputable section

namespace AngledSofa.Paper.G107

open Real Set Sofa Filter Topology AngledSofa.Acute AngledSofa.Paper
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-- Guttesen's reduced branch: the corner path of the one-phase arm `f_θ`. -/
def redPath (θ : ℝ) : ℝ → ℝ² := innerCorner θ (onePhaseArm θ)

theorem g107_tau_eq (hs : sin θ ≠ 0) : tan (θ / 2) = (1 - cos θ) / sin θ := by
  rw [eq_div_iff hs]; exact FiveSofa.tau_eq hs

/-- `f_θ' = k f_θ + τ/s`. -/
theorem g107_hasDerivAt_onePhaseArm (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (onePhaseArm θ) (cos θ / sin θ * onePhaseArm θ t + tan (θ / 2) / sin θ) t := by
  have h := ((((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp.sub_const 1).add_const
    (cos θ)).div_const (sin θ * cos θ)
  refine h.congr_deriv ?_
  rw [g107_tau_eq hs, onePhaseArm]
  simp only [id]
  field_simp
  ring

/-- `(f_θ(θ − ·))' = −(k f_θ(θ − t) + τ/s)`. -/
theorem g107_hasDerivAt_onePhaseArm_refl (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => onePhaseArm θ (θ - t))
      (-(cos θ / sin θ) * onePhaseArm θ (θ - t) + -(tan (θ / 2) / sin θ)) t :=
  ((g107_hasDerivAt_onePhaseArm hs hc (θ - t)).comp_const_sub θ t).congr_deriv (by ring)

theorem g107_contDiff_onePhaseArm (θ : ℝ) : ContDiff ℝ 1 (onePhaseArm θ) := by
  unfold onePhaseArm; fun_prop

theorem g107_onePhaseArm_zero (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) :
    onePhaseArm θ 0 = 1 / sin θ := by
  rw [onePhaseArm]; simp; field_simp

/-! ## The reduced branch is Guttesen's branch -/

theorem g107_redVel0 (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : symVel θ (onePhaseArm θ) 0 = redVel0 θ := by
  have hτ := g107_tau_eq hs
  rw [g107_symVel_eq, redVel0, redV0]
  simp only [FiveSofa.Ga, FiveSofa.Fa, sub_zero, cos_zero, sin_zero, onePhaseArm, hτ]
  have e : cos θ / sin θ * θ = θ * (cos θ / sin θ) := mul_comm _ _
  rw [e]
  have hsq := sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · simp
    field_simp
    linear_combination (-1 : ℝ) * hsq
  · simp
    field_simp
    linear_combination hsq

theorem g107_redPath_hasDerivAt (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (redPath θ) (symVel θ (onePhaseArm θ) t) t :=
  g107_hasDerivAt_innerCorner hs (OnePhase.continuous_onePhaseArm θ) t

/-- The reduced branch solves (g:ode) in the phase `(0,0;1)` on `(0, θ)`. -/
theorem g107_redPath_ode (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) :
    PhaseODE θ GPhase.p001 (redPath θ) 0 θ := by
  have hf := OnePhase.continuous_onePhaseArm θ
  have hC : ContDiffOn ℝ 2 (redPath θ) (Ioo 0 θ) :=
    g107_contDiffOn_two_innerCorner hs hf isOpen_Ioo (g107_contDiff_onePhaseArm θ).contDiffOn
      ((g107_contDiff_onePhaseArm θ).comp (contDiff_const.sub contDiff_id)).contDiffOn
  have hd : deriv (redPath θ) = symVel θ (onePhaseArm θ) := g107_deriv_innerCorner hs hf
  have hτ := g107_tau_eq hs
  refine g107_ode_of_arms hs GPhase.p001 hC (f := onePhaseArm θ)
    (g := fun t => onePhaseArm θ (θ - t)) (fun t _ => ?_) (fun t _ => ?_) (fun t _ => ?_)
    (fun t _ => ?_)
  · rw [hd, g107_inner_symVel_u_al hs]; ring
  · rw [hd, g107_inner_symVel_u_be hs]; ring
  · refine (g107_hasDerivAt_onePhaseArm hs hc t).congr_deriv ?_
    simp only [GPhase.p001, ind_true, ind_false]
    field_simp
    ring
  · refine (g107_hasDerivAt_onePhaseArm_refl hs hc t).congr_deriv ?_
    simp only [GPhase.p001, ind_true, ind_false]
    field_simp
    ring

/-- **The reduced branch** (Theorem 10.7.1(a)): for `0 < θ < π/2` the corner path of
`f_θ` is a reduced branch: `q(0) = 0`, `C¹` on `[0, θ]`, Guttesen's initial velocity
`q'(0) = (−(c/s + v₀c)/s, v₀)`, and the phase `(0,0;1)` on `(0, θ)`. -/
theorem g107_redPath_isReducedBranch (h0 : 0 < θ) (h1 : θ < π / 2) :
    IsReducedBranch θ (redPath θ) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  refine ⟨innerCorner_zero θ _, (g107_contDiff_innerCorner hs (OnePhase.continuous_onePhaseArm θ)).contDiffOn,
    ?_, g107_redPath_ode hs hc⟩
  rw [← g107_redVel0 hs hc]
  exact (g107_redPath_hasDerivAt hs 0).hasDerivWithinAt

/-- The reduced branch satisfies (C1) and (C2). -/
theorem g107_redPath_shooting (h0 : 0 < θ) (h1 : θ < π / 2) :
    ShootC1 θ (redPath θ) ∧ ShootC2 θ (redPath θ) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  have hc1 : 1 + cos θ ≠ 0 := by linarith [cos_pos_of_mem_Ioo ⟨(by linarith : -(π / 2) < θ), h1⟩]
  exact ⟨(g107_shootC1_innerCorner h0 hs hc1 (OnePhase.continuous_onePhaseArm θ)).2
    (g107_onePhaseArm_zero hs hc), g107_shootC2_innerCorner h0 hs (OnePhase.continuous_onePhaseArm θ)⟩

/-! ## Uniqueness -/

/-- **Uniqueness of the reduced branch** (Theorem 10.7.1(a)): for `0 < θ < π/2`, every
`C¹` path on `[0, θ]` with `q(0) = 0` that solves (g:ode) in the phase `(0,0;1)` on `(0, θ)` and
satisfies (C1) and (C2) is the reduced branch `redPath θ` on `[0, θ]`. The initial velocity is
not assumed: (C1) and (C2) determine it. -/
theorem g107_red_unique (h0 : 0 < θ) (h1 : θ < π / 2) {q : ℝ → ℝ²} (hq0 : q 0 = 0)
    (hq : ContDiffOn ℝ 1 q (Icc 0 θ)) (hode : PhaseODE θ GPhase.p001 q 0 θ)
    (hC1 : ShootC1 θ q) (hC2 : ShootC2 θ q) : ∀ t ∈ Icc 0 θ, q t = redPath θ t := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  have hc1 : 1 + cos θ ≠ 0 := by linarith [cos_pos_of_mem_Ioo ⟨(by linarith : -(π / 2) < θ), h1⟩]
  have hc2 : cos (θ / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hτ := g107_tau_eq hs
  set D := Icc (0 : ℝ) θ
  have hdq : DifferentiableOn ℝ q D := hq.differentiableOn one_ne_zero
  have hP : ContDiffOn ℝ 1 (redPath θ) D :=
    (g107_contDiff_innerCorner hs (OnePhase.continuous_onePhaseArm θ)).contDiffOn
  have hDu : ∀ t ∈ D, UniqueDiffWithinAt ℝ D t := fun t ht => uniqueDiffOn_Icc h0 t ht
  have hhalf : ∀ t ∈ Icc 0 (θ / 2), derivWithin q (Icc 0 (θ / 2)) t = derivWithin q D t :=
    fun t ht => g107_derivWithin_half h0 (by linarith) hdq ht
  -- (C1): `f(0) = 1/s`; (C2): `f(θ/2) = g(θ/2)`.
  have hf0 : armF θ D q 0 = 1 / sin θ := by
    have := (g107_shootC1_iff hs hc1 hq0).1 hC1
    rwa [armF, hhalf 0 ⟨le_rfl, by linarith⟩] at this
  have hfg : armF θ D q (θ / 2) = armG θ D q (θ / 2) := by
    have := (g107_shootC2_iff hc2).1 hC2
    rwa [armF, armG, hhalf (θ / 2) ⟨by linarith, le_rfl⟩] at this
  -- The arm equations on `(0, θ)`.
  have hd := fun t (ht : t ∈ Ioo 0 θ) => g107_phase_arms hs hode Ioo_subset_Icc_self ht
  have dF : ∀ t ∈ Ioo 0 θ, HasDerivAt (armF θ D q)
      (cos θ / sin θ * armF θ D q t + tan (θ / 2) / sin θ) t := fun t ht =>
    (hd t ht).1.congr_deriv (by
      simp only [GPhase.p001, ind_true, ind_false, bigG]; field_simp; ring)
  have dG : ∀ t ∈ Ioo 0 θ, HasDerivAt (armG θ D q)
      (-(cos θ / sin θ) * armG θ D q t + -(tan (θ / 2) / sin θ)) t := fun t ht =>
    (hd t ht).2.congr_deriv (by
      simp only [GPhase.p001, ind_true, ind_false, bigF]; field_simp; ring)
  have eF : ∀ t ∈ D, armF θ D q t = onePhaseArm θ t :=
    g107_lin_unique (g107_continuousOn_armF h0 hq) (OnePhase.continuous_onePhaseArm θ).continuousOn dF
      (fun t _ => g107_hasDerivAt_onePhaseArm hs hc t) ⟨le_rfl, h0.le⟩
      (hf0.trans (g107_onePhaseArm_zero hs hc).symm)
  have eG : ∀ t ∈ D, armG θ D q t = onePhaseArm θ (θ - t) :=
    g107_lin_unique (x₀ := θ / 2) (g107_continuousOn_armG h0 hq)
      ((OnePhase.continuous_onePhaseArm θ).comp (continuous_const.sub continuous_id)).continuousOn dG
      (fun t _ => g107_hasDerivAt_onePhaseArm_refl hs hc t) ⟨by linarith, by linarith⟩
      (by rw [← hfg, eF _ ⟨by linarith, by linarith⟩, show θ - θ / 2 = θ / 2 by ring])
  refine g107_eqOn_of_arms hs hq hP (fun t ht => ?_) (fun t ht => ?_)
    (hq0.trans (innerCorner_zero θ _).symm)
  · rw [eF t ht, redPath, g107_armF_innerCorner hs (OnePhase.continuous_onePhaseArm θ) (hDu t ht)]
  · rw [eG t ht, redPath, g107_armG_innerCorner hs (OnePhase.continuous_onePhaseArm θ) (hDu t ht)]

/-- **Guttesen's closed form is the reduced branch** (Theorem 10.7.1(a)): for
`0 < θ < π/2`, every reduced branch (`q(0) = 0`, `C¹` on `[0, θ]`, the closed-form initial velocity
`redVel0 θ`, phase `(0,0;1)` on `(0, θ)`) is `redPath θ` on `[0, θ]`. -/
theorem g107_red_unique_vel0 (h0 : 0 < θ) (h1 : θ < π / 2) {q : ℝ → ℝ²}
    (hB : IsReducedBranch θ q) : ∀ t ∈ Icc 0 θ, q t = redPath θ t := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  obtain ⟨hq0, hq, hv, hode⟩ := hB
  set D := Icc (0 : ℝ) θ
  have hP : ContDiffOn ℝ 1 (redPath θ) D :=
    (g107_contDiff_innerCorner hs (OnePhase.continuous_onePhaseArm θ)).contDiffOn
  have hDu : ∀ t ∈ D, UniqueDiffWithinAt ℝ D t := fun t ht => uniqueDiffOn_Icc h0 t ht
  have hv0 : derivWithin q D 0 = derivWithin (redPath θ) D 0 := by
    rw [hv.derivWithin (hDu 0 ⟨le_rfl, h0.le⟩), redPath,
      g107_derivWithin_innerCorner hs (OnePhase.continuous_onePhaseArm θ)
        (hDu 0 ⟨le_rfl, h0.le⟩), g107_redVel0 hs hc]
  have hd := fun t (ht : t ∈ Ioo 0 θ) => g107_phase_arms hs hode Ioo_subset_Icc_self ht
  have dF : ∀ t ∈ Ioo 0 θ, HasDerivAt (armF θ D q)
      (cos θ / sin θ * armF θ D q t + tan (θ / 2) / sin θ) t := fun t ht =>
    (hd t ht).1.congr_deriv (by
      simp only [GPhase.p001, ind_true, ind_false, bigG]; field_simp; ring)
  have dG : ∀ t ∈ Ioo 0 θ, HasDerivAt (armG θ D q)
      (-(cos θ / sin θ) * armG θ D q t + -(tan (θ / 2) / sin θ)) t := fun t ht =>
    (hd t ht).2.congr_deriv (by
      simp only [GPhase.p001, ind_true, ind_false, bigF]; field_simp; ring)
  have eF : ∀ t ∈ D, armF θ D q t = onePhaseArm θ t :=
    g107_lin_unique (g107_continuousOn_armF h0 hq)
      (OnePhase.continuous_onePhaseArm θ).continuousOn dF
      (fun t _ => g107_hasDerivAt_onePhaseArm hs hc t) ⟨le_rfl, h0.le⟩
      (by rw [armF, hv0, ← armF, redPath,
        g107_armF_innerCorner hs (OnePhase.continuous_onePhaseArm θ) (hDu 0 ⟨le_rfl, h0.le⟩)])
  have eG : ∀ t ∈ D, armG θ D q t = onePhaseArm θ (θ - t) :=
    g107_lin_unique (x₀ := 0) (g107_continuousOn_armG h0 hq)
      ((OnePhase.continuous_onePhaseArm θ).comp (continuous_const.sub continuous_id)).continuousOn
      dG (fun t _ => g107_hasDerivAt_onePhaseArm_refl hs hc t) ⟨le_rfl, h0.le⟩
      (by rw [armG, hv0, ← armG, redPath,
        g107_armG_innerCorner hs (OnePhase.continuous_onePhaseArm θ) (hDu 0 ⟨le_rfl, h0.le⟩)])
  refine g107_eqOn_of_arms hs hq hP (fun t ht => ?_) (fun t ht => ?_)
    (hq0.trans (innerCorner_zero θ _).symm)
  · rw [eF t ht, redPath, g107_armF_innerCorner hs (OnePhase.continuous_onePhaseArm θ) (hDu t ht)]
  · rw [eG t ht, redPath, g107_armG_innerCorner hs (OnePhase.continuous_onePhaseArm θ) (hDu t ht)]

/-- (C1) and (C2) only depend on the values of `q` on `[0, θ/2]`. -/
theorem g107_shootC12_congr (h0 : 0 < θ) {q p : ℝ → ℝ²}
    (hqp : ∀ t ∈ Icc 0 (θ / 2), q t = p t) :
    (ShootC1 θ q ↔ ShootC1 θ p) ∧ (ShootC2 θ q ↔ ShootC2 θ p) := by
  have m0 : (0 : ℝ) ∈ Icc 0 (θ / 2) := ⟨le_rfl, by linarith⟩
  have mh : θ / 2 ∈ Icc 0 (θ / 2) := ⟨by linarith, le_rfl⟩
  have d0 : derivWithin q (Icc 0 (θ / 2)) 0 = derivWithin p (Icc 0 (θ / 2)) 0 :=
    derivWithin_congr (fun t ht => hqp t ht) (hqp 0 m0)
  have dh : derivWithin q (Icc 0 (θ / 2)) (θ / 2) = derivWithin p (Icc 0 (θ / 2)) (θ / 2) :=
    derivWithin_congr (fun t ht => hqp t ht) (hqp _ mh)
  constructor
  · simp only [ShootC1, cAl, cornerY, armF, d0, hqp 0 m0]
  · simp only [ShootC2, dh]

/-! ## Identification with the cap `K_θ` -/

/-- **`q = q_{K_θ} + (τ, 0)`** on `[0, θ]` (Theorem 10.7.1(a)), with `K_θ` the cap of
Proposition 8.4.1 at `ω = θ` (normalized by `y(0) = (0, 1)`). -/
theorem g107_redPath_eq_innerC (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    redPath θ t = innerC θ (cap841K θ θ) t + !₂[tan (θ / 2), 0] := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  rw [redPath, OnePhase.innerCorner_eq hs hc, ← thm813_innerC h0 h1 ht, t813cap_eq h0 h1, innerC,
    innerC, t813cap_outerC_translate (cap841_isCompact h1 h0 le_rfl) (cap841_nonempty h1 h0 le_rfl)
      hs]
  abel

/-- The corner path of `OnePhase.cap θ = K_θ + (τ, 0)` is the reduced branch. -/
theorem g107_redPath_eq_innerC_cap (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    redPath θ t = innerC θ (OnePhase.cap θ) t := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  rw [redPath, OnePhase.innerCorner_eq hs hc, ← thm813_innerC h0 h1 ht]

/-- **`S(q) = S_θ + (τ, 0)`** (Theorem 10.7.1(a)): for every path that equals the reduced
branch on `[0, θ]`, `S(q) = (K_θ ∖ N(K_θ)) + (τ, 0)`, which is the specification's one-phase
sofa `onePhaseSofa θ` (the paper's `S_θ` in the frame `y(0) = (τ, 1)`). By Lemma 10.7.4. -/
theorem g107_red_sofa (h0 : 0 < θ) (h1 : θ < π / 2) {q : ℝ → ℝ²}
    (hq : ∀ t ∈ Icc 0 θ, q t = redPath θ t) :
    sofa θ q = (· + !₂[tan (θ / 2), 0]) '' (cap841K θ θ \ nicheθ θ θ (cap841K θ θ)) ∧
      sofa θ q = onePhaseSofa θ := by
  have hK : IsCapθ θ θ (OnePhase.cap θ) := by
    rw [t813cap_eq h0 h1]
    exact t845_isCapθ_translate (cap841_isCapθ h1 h0 le_rfl) _
  have e := (lemma1074_capθ h0 h1.le hK fun t ht =>
    (hq t ht).trans (g107_redPath_eq_innerC_cap h0 h1 ht)).2
  have e2 : sofa θ q = onePhaseSofa θ := e.trans (thm813_onePhaseSofa_eq h0 h1).symm
  exact ⟨e2.trans (t813cap_onePhaseSofa_eq h0 h1), e2⟩

end AngledSofa.Paper.G107
