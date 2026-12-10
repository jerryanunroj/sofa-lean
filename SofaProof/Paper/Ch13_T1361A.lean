import SofaProof.ThreePhase.G3Mono
import SofaProof.Paper.ParamIntegralAnalytic

/-!
# Theorem 13.6.1(a): the matching root is a simple zero and is real analytic in the angle

Theorem 13.6.1(a) reads: "For every θ ∈ I₃ the matching equation (13.11) has exactly one solution
t₁ = t₁(θ) in (0, θ/2). It is a simple zero, so t₁ is real-analytic in θ."

Existence and uniqueness is `ThreePhaseMatch.existsUnique_of_obtuse` (for all `θ ∈ (π/2, π)`).
This file adds the two remaining clauses.

* Simple zero (`hasDerivAt_Mres_of_spec`): the left side `M(t, θ)` of (13.11)
  (`ThreePhaseMatch.Mres`, written exactly as in `ThreePhaseSpec`) has negative `t`-derivative
  `Pd / sin t₁` at the root. Near the root `M = P / sin t` with the smooth residual `P = Pm`, and
  `P' < 0` at every zero (`ThreePhaseMatch.Pd_neg_of_zero`, the content of (15.13)).
* Analyticity (`analyticAt_threePhaseAngle`): `t₁ = threePhaseAngle` is real analytic at every
  `θ ∈ (π/2, π)`, in particular on `I₃`, including through `θ = 2π/3` (120°), where `κ₃² = 0` and
  the definition of `C₀` switches from `cos` to `cosh`. The key point is the single expression
  `C₀(θ, ξ) = Φ(κ₃²(θ) ξ²)` with the entire function `Φ(z) = ∑ zⁿ/(2n)!` (`C₀_eq_PhiC`), so `C₀`
  and `S₁ = ∫₀^ξ C₀` are jointly real analytic wherever `sin θ ≠ 0` (`analyticOnNhd_C₀`,
  `analyticOnNhd_S₁`, the latter by `ParamAnalytic.analyticOnNhd_integral_param`). The residual
  `P(θ, t)` is then jointly analytic (`analyticAt_Pm`), its `t`-derivative at the root is nonzero,
  and Mathlib's analytic implicit function theorem (`ContDiffAt.contDiffAt_implicitFunction` with
  `n = ω`) gives an analytic local solution, which agrees with `threePhaseAngle` near `θ` by
  continuity (`ThreePhaseMatch.continuousAt_threePhaseAngle`) and local uniqueness.

The combined printed statement is `theorem_13_6_1_a`.
-/

noncomputable section

namespace AngledSofa.Paper.T1361A

open Real Set Filter Topology AngledSofa.ThreePhaseMatch AngledSofa.Paper.ParamAnalytic
open scoped Nat ContDiff

/-! ## The entire function `Φ(z) = ∑ zⁿ / (2n)!` -/

/-- The coefficients `1 / (2n)!`. -/
def cC (n : ℕ) : ℝ := ((2 * n).factorial : ℝ)⁻¹

/-- The power series `∑ zⁿ / (2n)!`. -/
def serC : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ cC

/-- `Φ(z) = ∑ zⁿ / (2n)!`, so that `Φ(κ² ξ²) = cosh κξ` (`cos |κ|ξ` when `κ² < 0`). -/
def PhiC (z : ℝ) : ℝ := serC.sum z

theorem fact_two_succ (n : ℕ) :
    ((2 * (n + 1)).factorial : ℝ) = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

theorem serC_radius : serC.radius = ⊤ := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
  · exact Eventually.of_forall fun n => by unfold cC; positivity
  · have hr : ∀ n : ℕ, ‖cC n.succ‖ / ‖cC n‖ = 1 / ((2 * n + 2) * (2 * n + 1)) := by
      intro n
      have h0 : (0 : ℝ) < (2 * n).factorial := by positivity
      unfold cC
      rw [Nat.succ_eq_add_one, fact_two_succ, norm_inv, norm_inv, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg h0.le]
      field_simp
    simp_rw [hr]
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem analyticAt_PhiC (z : ℝ) : AnalyticAt ℝ PhiC z := by
  have h := serC.hasFPowerSeriesOnBall (by rw [serC_radius]; exact ENNReal.zero_lt_top)
  rw [serC_radius] at h
  exact h.analyticAt_of_mem (by simp)

theorem PhiC_eq (z : ℝ) : PhiC z = ∑' n, cC n * z ^ n := by
  have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℝ) cC z
  simpa [PhiC, serC, FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using this

/-- `C₀(θ, ξ) = Φ(κ₃² ξ²)` for all `θ`, `ξ`: one expression on both sides of `κ₃² = 0`. -/
theorem C₀_eq_PhiC (θ ξ : ℝ) : C₀ θ ξ = PhiC (kappa3Sq θ * ξ ^ 2) := by
  rw [PhiC_eq]
  unfold C₀
  split_ifs with h
  · rw [Real.cosh_eq_tsum]
    refine tsum_congr fun n => ?_
    unfold cC
    rw [pow_mul, mul_pow, sq_sqrt h]
    ring
  · push Not at h
    rw [Real.cos_eq_tsum]
    refine tsum_congr fun n => ?_
    unfold cC
    rw [pow_mul, mul_pow, sq_sqrt (by linarith), ← mul_pow,
      show -1 * (-kappa3Sq θ * ξ ^ 2) = kappa3Sq θ * ξ ^ 2 by ring]
    ring

/-! ## Joint analyticity of `C₀`, `S₁` and the matching residual, through `κ₃² = 0` -/

/-- The open set `sin θ ≠ 0` in the `(θ, ξ)` plane. -/
def Usin : Set (ℝ × ℝ) := {w | sin w.1 ≠ 0}

theorem isOpen_Usin : IsOpen Usin :=
  isOpen_ne_fun (continuous_sin.comp continuous_fst) continuous_const

theorem analyticAt_kappa3Sq {θ : ℝ} (hs : sin θ ≠ 0) : AnalyticAt ℝ kappa3Sq θ := by
  unfold kappa3Sq
  refine AnalyticAt.div ?_ ?_ (by positivity)
  · exact (analyticAt_const.mul (analyticAt_cos.pow 2)).sub analyticAt_const
  · exact analyticAt_const.mul (analyticAt_sin.pow 2)

/-- `(θ, ξ) ↦ C₀ θ ξ` is real analytic wherever `sin θ ≠ 0`, including where `κ₃² = 0`. -/
theorem analyticOnNhd_C₀ : AnalyticOnNhd ℝ (fun w : ℝ × ℝ => C₀ w.1 w.2) Usin := by
  intro w hw
  simp_rw [C₀_eq_PhiC]
  have hk : AnalyticAt ℝ (fun w : ℝ × ℝ => kappa3Sq w.1) w :=
    (analyticAt_kappa3Sq hw).comp analyticAt_fst
  exact (analyticAt_PhiC _).comp (hk.mul (analyticAt_snd.pow 2))

/-- `(θ, ξ) ↦ S₁ θ ξ = ∫₀^ξ C₀ θ` is real analytic wherever `sin θ ≠ 0`. -/
theorem analyticOnNhd_S₁ : AnalyticOnNhd ℝ (fun w : ℝ × ℝ => S₁ w.1 w.2) Usin := by
  have hF : AnalyticOnNhd ℝ (fun v : (ℝ × ℝ) × ℝ => C₀ v.1.1 v.2) (Usin ×ˢ univ) := by
    intro v hv
    have hm : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => ((v.1.1, v.2) : ℝ × ℝ)) v :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    exact (analyticOnNhd_C₀ (v.1.1, v.2) hv.1).comp
      (f := fun v : (ℝ × ℝ) × ℝ => ((v.1.1, v.2) : ℝ × ℝ)) hm
  have := analyticOnNhd_integral_param isOpen_Usin hF (a := fun _ => 0) (b := fun w => w.2)
    (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_snd)
  simpa [S₁] using this

/-- The smooth residual `P(θ, t) = sin t · M(t, θ)` (`ThreePhaseMatch.Pm`) is jointly real
analytic wherever `sin θ ≠ 0`. -/
theorem analyticAt_Pm {p : ℝ × ℝ} (hs : sin p.1 ≠ 0) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => Pm q.1 q.2) p := by
  have hm : AnalyticAt ℝ (fun q : ℝ × ℝ => ((q.1, q.1 / 2 - q.2) : ℝ × ℝ)) p :=
    analyticAt_fst.prod ((analyticAt_fst.div_const (c := (2 : ℝ))).sub analyticAt_snd)
  have hC : AnalyticAt ℝ (fun q : ℝ × ℝ => C₀ q.1 (q.1 / 2 - q.2)) p :=
    (analyticOnNhd_C₀ (p.1, p.1 / 2 - p.2) (show sin p.1 ≠ 0 from hs)).comp
      (f := fun q : ℝ × ℝ => ((q.1, q.1 / 2 - q.2) : ℝ × ℝ)) hm
  have hS : AnalyticAt ℝ (fun q : ℝ × ℝ => S₁ q.1 (q.1 / 2 - q.2)) p :=
    (analyticOnNhd_S₁ (p.1, p.1 / 2 - p.2) (show sin p.1 ≠ 0 from hs)).comp
      (f := fun q : ℝ × ℝ => ((q.1, q.1 / 2 - q.2) : ℝ × ℝ)) hm
  have s1 : AnalyticAt ℝ (fun q : ℝ × ℝ => sin q.1) p := analyticAt_sin.comp analyticAt_fst
  have c1 : AnalyticAt ℝ (fun q : ℝ × ℝ => cos q.1) p := analyticAt_cos.comp analyticAt_fst
  have s2 : AnalyticAt ℝ (fun q : ℝ × ℝ => sin q.2) p := analyticAt_sin.comp analyticAt_snd
  have c2 : AnalyticAt ℝ (fun q : ℝ × ℝ => cos q.2) p := analyticAt_cos.comp analyticAt_snd
  unfold Pm Dm bb dd
  exact ((((analyticAt_const.sub c1).mul c2).sub analyticAt_const).sub (s1.mul s2)).mul
    ((s1.mul hC).add ((c1.neg.sub analyticAt_const).mul hS)) |>.sub ((s1.mul s2).mul hS)

/-! ## The zero is simple -/

section Simple

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

omit hθ1 hθ2 in
/-- The matching equation (13.11) is `M(t, θ) = 0` with `M = ThreePhaseMatch.Mres`, the left side
of (13.11) written exactly as in `ThreePhaseSpec`. -/
theorem spec_iff_Mres {t : ℝ} : ThreePhaseSpec θ t ↔ t ∈ Ioo 0 (θ / 2) ∧ Mres θ t = 0 :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

omit hθ1 hθ2 in
/-- Near any `(θ', t)` with `θ' ∈ (π/2, π)`, `t ∈ (0, π)`: `M = P / sin t`. -/
theorem Mres_eq_Pm_div {θ' t : ℝ} (h1 : π / 2 < θ') (h2 : θ' < π) (ht : t ∈ Ioo 0 π) :
    Mres θ' t = Pm θ' t / sin t := by
  have hσ : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [eq_div_iff hσ.ne', mul_comm, sin_mul_Mres hσ.ne' (sin_pos' h1 h2).ne'
    (one_add_cos_pos h1 h2).ne' (tan_half_mul' h1 h2)]

omit hθ1 hθ2 in
theorem t_mem_Ioo_pi {t : ℝ} (ht : t ∈ Ioo 0 (θ / 2)) (h2 : θ < π) : t ∈ Ioo 0 π :=
  ⟨ht.1, by linarith [ht.2, pi_pos]⟩

/-- **Theorem 13.6.1(a), simple zero.** At its solution `t₁ ∈ (0, θ/2)` the left side `M(·, θ)`
of (13.11) has a nonzero (in fact negative) derivative in `t`. -/
theorem hasDerivAt_Mres_of_spec {t : ℝ} (h : ThreePhaseSpec θ t) :
    HasDerivAt (Mres θ) (Pd θ t / sin t) t ∧ Pd θ t / sin t < 0 := by
  obtain ⟨ht, hP⟩ := (spec_iff hθ1 hθ2).1 h
  have htπ := t_mem_Ioo_pi ht hθ2
  have hσ : 0 < sin t := sin_pos_of_pos_of_lt_pi htπ.1 htπ.2
  refine ⟨?_, div_neg_of_neg_of_pos (Pd_neg_of_zero hθ1 hθ2 ht hP) hσ⟩
  have hd := (hasDerivAt_Pm θ t).div (hasDerivAt_sin t) hσ.ne'
  rw [hP] at hd
  have hd' : HasDerivAt (fun x => Pm θ x / sin x) (Pd θ t / sin t) t := by
    exact hd.congr_deriv (by rw [zero_mul, sub_zero, pow_two, mul_div_mul_right _ _ hσ.ne'])
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds htπ] with x hx
  exact Mres_eq_Pm_div hθ1 hθ2 hx

/-- The left side `M` of (13.11) is jointly real analytic in `(θ, t)` at the solution. -/
theorem analyticAt_Mres_of_spec {t : ℝ} (h : ThreePhaseSpec θ t) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => Mres q.1 q.2) (θ, t) := by
  obtain ⟨ht, -⟩ := (spec_iff hθ1 hθ2).1 h
  have htπ := t_mem_Ioo_pi ht hθ2
  have hσ : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi htπ.1 htπ.2).ne'
  have hA : AnalyticAt ℝ (fun q : ℝ × ℝ => Pm q.1 q.2 / sin q.2) (θ, t) :=
    (analyticAt_Pm (p := (θ, t)) (sin_pos' hθ1 hθ2).ne').div
      (analyticAt_sin.comp analyticAt_snd) hσ
  refine hA.congr ?_
  have hU : Ioo (π / 2) π ×ˢ Ioo 0 π ∈ 𝓝 (θ, t) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hθ1, hθ2⟩, htπ⟩
  filter_upwards [hU] with q hq
  exact (Mres_eq_Pm_div hq.1.1 hq.1.2 hq.2).symm

end Simple

/-! ## Real analyticity of `t₁(θ)` -/

/-- A continuous linear endomorphism of `ℝ` with nonzero value at `1` is invertible. -/
theorem isInvertible_of_apply_one_ne {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have hinj : Function.Injective L := by
    intro x y hxy
    have hx : L x = x * L 1 := by rw [← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]
    have hy : L y = y * L 1 := by rw [← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]
    rw [hx, hy] at hxy
    exact mul_right_cancel₀ h hxy
  exact ⟨(LinearEquiv.ofInjectiveEndo (L : ℝ →ₗ[ℝ] ℝ) hinj).toContinuousLinearEquiv, by ext; rfl⟩

theorem omega_ne_zero' : (ω : WithTop ℕ∞) ≠ 0 := by decide

/-- **Theorem 13.6.1(a), analyticity.** The solution `t₁(θ) = threePhaseAngle θ` of (13.11) is
real analytic at every obtuse angle `θ ∈ (π/2, π)`, including `θ = 2π/3` where `κ₃² = 0`: the
residual is jointly analytic (`analyticAt_Pm`) with nonzero `t`-derivative at the root
(`Pd_neg_of_zero`), so the analytic implicit function theorem applies. -/
theorem analyticAt_threePhaseAngle {θ₀ : ℝ} (hθ1 : π / 2 < θ₀) (hθ2 : θ₀ < π) :
    AnalyticAt ℝ threePhaseAngle θ₀ := by
  set F : ℝ × ℝ → ℝ := fun q => Pm q.1 q.2 with hFdef
  set u : ℝ × ℝ := (θ₀, threePhaseAngle θ₀) with hu
  have hmem : θ₀ ∈ Ioo (π / 2) π := ⟨hθ1, hθ2⟩
  have hspec := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have hA : AnalyticAt ℝ F u := analyticAt_Pm (p := u) (sin_pos' hθ1 hθ2).ne'
  have cdf : ContDiffAt ℝ ω F u := hA.contDiffAt
  -- the partial derivative in `t` is `Pd ≠ 0`
  have hF' : HasFDerivAt F (fderiv ℝ F u) u := hA.differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun t => F (θ₀, t)) ((fderiv ℝ F u).comp (.inr ℝ ℝ ℝ))
      (threePhaseAngle θ₀) := hF'.comp _ (hasFDerivAt_prodMk_right θ₀ _)
  have h1 : ((fderiv ℝ F u).comp (.inr ℝ ℝ ℝ)) 1 = Pd θ₀ (threePhaseAngle θ₀) :=
    h2.hasDerivAt.unique (hasDerivAt_Pm θ₀ _)
  have if₂ : ((fderiv ℝ F u).comp (.inr ℝ ℝ ℝ)).IsInvertible :=
    isInvertible_of_apply_one_ne (by rw [h1]; exact (Pd_neg_of_zero hθ1 hθ2 hspec.1 hspec.2).ne)
  have hg := (cdf.contDiffAt_implicitFunction omega_ne_zero' if₂).analyticAt
  refine hg.congr ?_
  have hev := cdf.eventually_apply_eq_iff_implicitFunction omega_ne_zero' if₂
  have htend : Tendsto (fun θ => ((θ, threePhaseAngle θ) : ℝ × ℝ)) (𝓝 θ₀) (𝓝 u) :=
    (continuousAt_id.prodMk (continuousAt_threePhaseAngle hmem)).tendsto
  have hFu : F u = 0 := hspec.2
  filter_upwards [htend.eventually hev, isOpen_Ioo.mem_nhds hmem] with θ h hθ
  have hz : F (θ, threePhaseAngle θ) = F u := by
    rw [hFu]; exact ((spec_iff hθ.1 hθ.2).1 (threePhaseAngle_spec hθ.1 hθ.2)).2
  exact h.1 hz

/-- `t₁` is real analytic on the whole obtuse range `(π/2, π)`. -/
theorem analyticOnNhd_threePhaseAngle_obtuse :
    AnalyticOnNhd ℝ threePhaseAngle (Ioo (π / 2) π) :=
  fun _ h => analyticAt_threePhaseAngle h.1 h.2

theorem threePhaseRange_sub : threePhaseRange ⊆ Ioo (π / 2) π := by
  intro θ hθ
  have h1 : π / 2 < arccos (-(1 / 3)) := by
    by_contra h
    have := arccos_le_pi_div_two.1 (not_lt.1 h)
    linarith
  have h2 : arccos (-(4 / 5)) < π := arccos_lt_pi.2 (by norm_num)
  exact ⟨h1.trans_le hθ.1, hθ.2.trans_lt h2⟩

/-- `t₁` is real analytic on (a neighborhood of) the printed range `I₃`. -/
theorem analyticOnNhd_threePhaseAngle : AnalyticOnNhd ℝ threePhaseAngle threePhaseRange :=
  analyticOnNhd_threePhaseAngle_obtuse.mono threePhaseRange_sub

/-- **Theorem 13.6.1(a)** (the three-phase family), as printed: for every `θ ∈ I₃` the matching
equation (13.11) has exactly one solution `t₁ = t₁(θ)` in `(0, θ/2)` (and `t₁(θ)` is
`threePhaseAngle θ`); it is a simple zero: the left side `M(t, θ)` of (13.11) is jointly real
analytic in `(θ, t)` at `(θ, t₁)` and its `t`-derivative there is nonzero (indeed negative); and
`t₁` is real analytic in `θ` (an `AnalyticAt` at every point of `I₃`, so on an open neighborhood
of `I₃`). -/
theorem theorem_13_6_1_a : ∀ θ ∈ threePhaseRange,
    (∃! t₁, ThreePhaseSpec θ t₁) ∧ ThreePhaseSpec θ (threePhaseAngle θ) ∧
      AnalyticAt ℝ (fun q : ℝ × ℝ => Mres q.1 q.2) (θ, threePhaseAngle θ) ∧
      (∃ d : ℝ, HasDerivAt (Mres θ) d (threePhaseAngle θ) ∧ d ≠ 0 ∧ d < 0) ∧
      AnalyticAt ℝ threePhaseAngle θ := by
  intro θ hθ
  obtain ⟨h1, h2⟩ := threePhaseRange_sub hθ
  have hs := threePhaseAngle_spec h1 h2
  obtain ⟨hd, hneg⟩ := hasDerivAt_Mres_of_spec h1 h2 hs
  exact ⟨existsUnique_of_obtuse h1 h2, hs, analyticAt_Mres_of_spec h1 h2 hs,
    ⟨_, hd, hneg.ne, hneg⟩, analyticAt_threePhaseAngle h1 h2⟩

end AngledSofa.Paper.T1361A
