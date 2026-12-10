import SofaProof.AcuteMono.CutsZero
import SofaProof.Paper.ChA_P11An
import SofaProof.Paper.ChA_L12
import SofaProof.FivePhase.StepThree

/-!
# Remark A.3.2: the leading order of the cuts at `φ*`

Remark A.3.2 (Leading order) states: "Put `d = θ − φ*`. Write `Λ₁ = F₁(0) − 1 = (c − s²)/s² < 0`.
The affine equation (P) is nonsingular at the origin, so Proposition A.1.1 gives analytic
functions of both phases there. On `φ = 0`, `κ = 0` and `T(0, ψ) = ½ ∫₀^ψ (1 − F₁(t)) sin t dt`
by Step 4. [...] At the origin (A.2) gives `N_ψ = −Λ₁` and `T_φ = N₁ − sF₁(θ) = −2/s`, since
`V_T = 0`. Taylor expansion on `0 ≤ φ ≤ ψ` now gives
`N = N₁(θ) − Λ₁ψ + O(ψ² + φ)`, `T = −(Λ₁/4)ψ² − (2/s)φ + O(ψ³ + ψφ)`.
Along any solution approaching the origin, `T = 0` first gives `φ = O(ψ²)`. Substituting in
`N = 0` and using the simple zero of `N₁` gives the two limits
`ψ/d → N₁'(φ*)/Λ₁(φ*) ≈ 1.98`, `φ/ψ² → (s² − c)/(8s)|_{θ=φ*} ≈ 0.0684`."

Notation of the repository: `N`, `T` are `FivePhase.Nres`, `FivePhase.Tres`; their analytic
extensions of Proposition A.1.1 are `PA11.NanA`, `PA11.TanA` on the open set `PA11.UA`; the
origin of the remark is the point `pStar = (φ*, 0, 0)` of `(θ, φ, ψ)`-space; `N₁(θ) = N(θ, 0, 0)`;
`F₁ = FivePhase.F1`; the branch is `θ ↦ cuts θ = (φ, ψ)` for `φ* < θ ≤ π/2` (Theorem 10.5.1),
which tends to `(0, 0)` by `AcuteMono.cutsTendToZero`.

* `fderiv_NanA_theta`, `fderiv_NanA_psi`, `fderiv_TanA_phi`: at the origin,
  `N_θ = N₁'(φ*)`, `N_ψ = −Λ₁` and `T_φ = −2/s`.
* `tendsto_Tres_edge_div_sq`: `T(θ, 0, ψ)/ψ² → −Λ₁/4` along the branch.
* `tendsto_phi_div_psi`: `φ/ψ → 0` (the content of "`φ = O(ψ²)`" that is used).
* `tendsto_psi_div_d`, `tendsto_phi_div_psi_sq`: the two limits.
* `remarkA32`: everything in one statement, with the positivity of both limits.

Departures.
* The Taylor expansions with `O(·)` remainders are not stated as such. What the remark derives
  from them, the two limits, is proved, together with every coefficient the expansions display
  (`N_θ`, `N_ψ`, `T_φ` at the origin and the `ψ²`-coefficient `−Λ₁/4` of `T` on `φ = 0`). The
  proofs use the first-order Taylor expansion of `N` (its Fréchet derivative at the origin) and a
  mean-value argument for `T` in `φ`, both from the analyticity of Proposition A.1.1.
* The limits are proved along the branch of cuts of Theorem 10.5.1 (`θ ↓ φ*`), the solution the
  remark is applied to, not along "any solution approaching the origin".
* The numerical values `≈ 1.98` and `≈ 0.0684` are not formalized; only the closed forms and the
  positivity of both limits are.
-/

noncomputable section

namespace AngledSofa.Paper.RA32

open Real Set Filter Topology MeasureTheory FivePhase AcuteMono AngledSofa.Paper.PA11

/-- The base point `(φ*, 0, 0)`. -/
def pStar : ℝ × ℝ × ℝ := (φStar, 0, 0)

theorem pStar_mem_UA : pStar ∈ UA :=
  mem_UA_of_phi_zero φStar_pos' (by linarith [φStar_lt_pi_div_two', pi_pos])

/-- The difference quotient in the middle variable tends to the partial derivative, for a
function differentiable near the base point with continuous partial derivative. -/
theorem tendsto_slope_mid {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : U ∈ 𝓝 p) (hd : ∀ q ∈ U, DifferentiableAt ℝ f q)
    (hc : ContinuousAt (fun q => fderiv ℝ f q (0, 1, 0)) p)
    {ι : Type*} {l : Filter ι} {P : ι → ℝ × ℝ × ℝ} (hP : Tendsto P l (𝓝 p))
    (hpos : ∀ᶠ i in l, 0 < (P i).2.1) (hp0 : p.2.1 = 0) :
    Tendsto (fun i => (f (P i) - f ((P i).1, 0, (P i).2.2)) / (P i).2.1) l
      (𝓝 (fderiv ℝ f p (0, 1, 0))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hc' := Metric.continuousAt_iff.1 hc ε hε
  obtain ⟨δ, hδ, hδc⟩ := hc'
  have hP' := Metric.tendsto_nhds.1 hP (min r δ) (lt_min hr hδ)
  filter_upwards [hP', hpos] with i hi hφ
  set θ := (P i).1
  set φ := (P i).2.1
  set ψ := (P i).2.2
  have hPi : P i = (θ, φ, ψ) := rfl
  -- the segment `{(θ, x, ψ) : 0 ≤ x ≤ φ}` stays within `min r δ` of `p`
  have hseg : ∀ x ∈ Icc 0 φ, dist ((θ, x, ψ) : ℝ × ℝ × ℝ) p < min r δ := by
    intro x hx
    refine lt_of_le_of_lt ?_ hi
    rw [hPi]
    obtain ⟨p1, p2, p3⟩ := p
    simp only at hp0
    subst hp0
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    refine max_le_max le_rfl (max_le_max ?_ le_rfl)
    rw [abs_of_nonneg hx.1, abs_of_nonneg (hx.1.trans hx.2)]
    exact hx.2
  set g : ℝ → ℝ := fun x => f (θ, x, ψ) with hg
  have hgd : ∀ x ∈ Icc 0 φ, HasDerivAt g (fderiv ℝ f (θ, x, ψ) (0, 1, 0)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => ((θ, x, ψ) : ℝ × ℝ × ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_const x θ).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x ψ))
    have h2 := (hd _ (hball (lt_of_lt_of_le (hseg x hx) (min_le_left _ _)))).hasFDerivAt
    exact h2.comp_hasDerivAt x h1
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope g (fun x => fderiv ℝ f (θ, x, ψ) (0, 1, 0)) hφ
    (fun x hx => (hgd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hgd x (Ioo_subset_Icc_self hx))
  simp only [hg, sub_zero] at hξe
  rw [hPi, ← hξe]
  exact hδc (lt_of_lt_of_le (hseg ξ (Ioo_subset_Icc_self hξ)) (min_le_right _ _))


theorem sinS : 0 < sin φStar := sin_phiStar_pos

/-- The `φ`-derivative of `T` at `(φ*, 0, 0)` is `-2 / sin φ*`. -/
theorem hasDerivAt_TanA_phi :
    HasDerivAt (fun φ => TanA (φStar, φ, 0)) (-2 / sin φStar) 0 := by
  set θ := φStar
  have hs : sin θ ≠ 0 := sinS.ne'
  have hm : sin (θ - 0) - Bcoef θ 0 0 (θ - 0) * sin 0 ≠ 0 := by simpa using hs
  have hA := hasDerivAt_dOf (ψ := 0) (φ := 0) hs hm
  have hT := hasDerivAt_TC (θ := θ) (ψ := 0) (A := fun φ => dOf θ φ 0) hA
  refine hT.congr_deriv ?_
  have hb := TC_phi_bracket (θ := θ) (φ := 0) (ψ := 0) (A := dOf θ 0 0) hs
  have hN : NC θ 0 0 (dOf θ 0 0) = 0 := by
    have := Nres_eq_NanA (θ := θ) (φ := 0) (ψ := 0) hs le_rfl (by simp [θ, φStar_pos'.le])
    rw [Nres_origin_phiStar] at this
    exact this.symm
  have hB : Bcoef θ 0 0 (θ - 0) = Real.exp (cos θ / sin θ * θ) := by
    rw [Bcoef_chi]; simp
  have hC : Ccoef θ 0 0 (θ - 0) = F0 θ 0 θ := by
    rw [Ccoef_chi]; simp [F0_self]
  have hF := mul_F0 θ 0 θ
  have hO := Nres_origin (θ := θ) hs φStar_pos'.le
  rw [Nres_origin_phiStar] at hO
  rw [dOf_zero] at hb hN ⊢
  rw [hN, hB, hC] at hb
  simp only [sub_zero, sub_self, mul_zero, Real.exp_zero, one_mul, add_zero] at hb ⊢
  rw [show sin θ - sin θ / 2 - sin θ / 2 = 0 by ring, mul_zero, zero_add, hb]
  rw [sub_zero] at hF
  have he : rexp (cos θ / sin θ * θ) = 1 + cos θ / sin θ * F0 θ 0 θ := by linarith
  rw [he]
  field_simp at hO ⊢
  linear_combination hO + (-F0 θ 0 θ) * sin_sq_add_cos_sq θ

theorem hasFDerivAt_TanA (q : ℝ × ℝ × ℝ) (hq : q ∈ UA) :
    HasFDerivAt TanA (fderiv ℝ TanA q) q :=
  (analyticOnNhd_TanA q hq).differentiableAt.hasFDerivAt

theorem hasFDerivAt_NanA (q : ℝ × ℝ × ℝ) (hq : q ∈ UA) :
    HasFDerivAt NanA (fderiv ℝ NanA q) q :=
  (analyticOnNhd_NanA q hq).differentiableAt.hasFDerivAt

/-- `∂_φ T (φ*, 0, 0) = -2 / sin φ*`. -/
theorem fderiv_TanA_phi : fderiv ℝ TanA pStar (0, 1, 0) = -2 / sin φStar := by
  have hl : HasDerivAt (fun φ : ℝ => ((φStar, φ, 0) : ℝ × ℝ × ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_const _ φStar).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have h := (hasFDerivAt_TanA pStar pStar_mem_UA).comp_hasDerivAt (x := 0) hl
  exact h.unique hasDerivAt_TanA_phi

/-- `∂_θ N (φ*, 0, 0) = N₁'(φ*) = D'(φ*) / sin φ*`. -/
theorem fderiv_NanA_theta :
    fderiv ℝ NanA pStar (1, 0, 0) = PhiStar.D' φStar / sin φStar := by
  have hl : HasDerivAt (fun θ : ℝ => ((θ, 0, 0) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) φStar :=
    (hasDerivAt_id _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  have h := (hasFDerivAt_NanA pStar pStar_mem_UA).comp_hasDerivAt (x := φStar) hl
  have hev : (fun θ => Nres θ 0 0) =ᶠ[𝓝 φStar] (NanA ∘ fun θ : ℝ => ((θ, 0, 0) : ℝ × ℝ × ℝ)) := by
    filter_upwards [Ioo_mem_nhds φStar_pos' (by linarith [φStar_lt_pi_div_two', pi_pos] :
      φStar < π)] with θ hθ
    exact Nres_eq_NanA (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' le_rfl (by linarith [hθ.1])
  exact h.unique (LA12.hasDerivAt_Nres_origin_φStar.congr_of_eventuallyEq hev.symm)

theorem continuousAt_fderiv_apply {f : ℝ × ℝ × ℝ → ℝ} (hf : AnalyticOnNhd ℝ f UA)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ UA) (v : ℝ × ℝ × ℝ) :
    ContinuousAt (fun q => fderiv ℝ f q v) q :=
  ((hf.fderiv q hq).continuousAt).clm_apply continuousAt_const

/-- `∂_ψ N (φ*, 0, 0) = 1 - cos φ* / sin² φ* = -Λ₁(φ*)`. -/
theorem fderiv_NanA_psi : fderiv ℝ NanA pStar (0, 0, 1) = edgeDer 0 := by
  have hc := continuousAt_fderiv_apply analyticOnNhd_NanA pStar_mem_UA (0, 0, 1)
  have hl : Tendsto (fun ψ : ℝ => ((φStar, 0, ψ) : ℝ × ℝ × ℝ)) (𝓝[>] 0) (𝓝 pStar) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous (fun ψ : ℝ => ((φStar, 0, ψ) : ℝ × ℝ × ℝ)) := by fun_prop
    simpa [pStar] using this.tendsto 0
  have h1 := hc.tendsto.comp hl
  have h2 : Tendsto edgeDer (𝓝[>] 0) (𝓝 (edgeDer 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_edgeDer.tendsto 0)
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  have hpos : (0 : ℝ) < φStar / 2 := by linarith [φStar_pos']
  filter_upwards [Ioo_mem_nhdsGT hpos] with ψ hψ
  -- the derivative of `ψ ↦ N(φ*, 0, ψ)` computed in two ways
  have hl' : HasDerivAt (fun ψ : ℝ => ((φStar, 0, ψ) : ℝ × ℝ × ℝ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ψ :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hq : ((φStar, 0, ψ) : ℝ × ℝ × ℝ) ∈ UA :=
    mem_UA_of_phi_zero φStar_pos' (by linarith [φStar_lt_pi_div_two', pi_pos])
  have h := (hasFDerivAt_NanA _ hq).comp_hasDerivAt (x := ψ) hl'
  have hev : (fun ψ => Nres φStar 0 ψ) =ᶠ[𝓝 ψ]
      (NanA ∘ fun ψ : ℝ => ((φStar, 0, ψ) : ℝ × ℝ × ℝ)) := by
    filter_upwards [Ioo_mem_nhds hψ.1 (by linarith [hψ.2] : ψ < φStar / 2)] with x hx
    exact Nres_eq_NanA sinS.ne' hx.1.le (by linarith [hx.2])
  exact h.unique ((hasDerivAt_Nres_edge hψ.1 (by linarith [hψ.2])).congr_of_eventuallyEq hev.symm)

/-- `(1 - cos x) / x² → 1/2` along any filter on which `x → 0` with `x ≠ 0`. -/
theorem tendsto_one_sub_cos_div_sq {ι : Type*} {l : Filter ι} {Ψ : ι → ℝ}
    (hΨ : Tendsto Ψ l (𝓝 0)) (hne : ∀ᶠ i in l, Ψ i ≠ 0) :
    Tendsto (fun i => (1 - cos (Ψ i)) / Ψ i ^ 2) l (𝓝 (1 / 2)) := by
  have hsq : Tendsto (fun i => Ψ i ^ 2 * (5 / 96)) l (𝓝 0) := by
    simpa using (hΨ.pow 2).mul_const (5 / 96 : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsq
  have h1 : ∀ᶠ i in l, |Ψ i| ≤ 1 := by
    have := (hΨ.norm).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℝ)‖ < 1))
    filter_upwards [this] with i hi
    exact (Real.norm_eq_abs _ ▸ hi).le
  filter_upwards [h1, hne] with i hi hn
  have hb := Real.cos_bound hi
  have hp : 0 < Ψ i ^ 2 := by positivity
  rw [Real.norm_eq_abs]
  have e : (1 - cos (Ψ i)) / Ψ i ^ 2 - 1 / 2 = -(cos (Ψ i) - (1 - Ψ i ^ 2 / 2)) / Ψ i ^ 2 := by
    field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos hp, div_le_iff₀ hp]
  calc |cos (Ψ i) - (1 - Ψ i ^ 2 / 2)| ≤ |Ψ i| ^ 4 * (5 / 96) := hb
    _ = Ψ i ^ 2 * (5 / 96) * Ψ i ^ 2 := by
      rw [show |Ψ i| ^ 4 = (|Ψ i| ^ 2) ^ 2 by ring, sq_abs]; ring

theorem continuous_F1 (θ : ℝ) : Continuous (F1 θ) := by
  have := continuous_G1 θ
  unfold F1
  fun_prop

theorem continuous_exA : Continuous exA :=
  continuous_iff_continuousAt.2 fun z => (analyticAt_exA z).continuousAt

/-- `F₁` is jointly continuous in `(θ, y)` at `(φ*, 0)`. -/
theorem continuousAt_F1 : ContinuousAt (fun q : ℝ × ℝ => F1 q.1 q.2) (φStar, 0) := by
  have e : (fun q : ℝ × ℝ => F1 q.1 q.2) = fun q : ℝ × ℝ =>
      (Real.exp (Real.cos q.1 / Real.sin q.1 * (q.2 - 0)) * (Real.cos q.1 / Real.sin q.1) +
        (q.2 - 0) * exA (Real.cos q.1 / Real.sin q.1 * (q.2 - 0))) / Real.sin q.1 := by
    funext q
    rw [F1, G1, F0_eq_exA]
  rw [e]
  have hs : Real.sin (φStar, (0 : ℝ)).1 ≠ 0 := sinS.ne'
  have hc := continuous_exA
  fun_prop (disch := exact hs)

/-- **The averaged moment.** As `(θ, ψ) → (φ*, 0⁺)`,
`(∫_0^ψ (1 - F₁(θ, y)) sin y dy) / ψ² → (1 - F₁(φ*, 0)) / 2`. -/
theorem tendsto_avg {ι : Type*} {l : Filter ι} {Θ Ψ : ι → ℝ} (hΘ : Tendsto Θ l (𝓝 φStar))
    (hΨ : Tendsto Ψ l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < Ψ i) :
    Tendsto (fun i => (∫ y in (0 : ℝ)..Ψ i, (1 - F1 (Θ i) y) * sin y) / Ψ i ^ 2) l
      (𝓝 ((1 - F1 φStar 0) / 2)) := by
  set a := 1 - F1 φStar 0
  -- the remainder
  set R : ι → ℝ := fun i => ∫ y in (0 : ℝ)..Ψ i, (F1 φStar 0 - F1 (Θ i) y) * sin y
  have hsplit : ∀ i, (∫ y in (0 : ℝ)..Ψ i, (1 - F1 (Θ i) y) * sin y) =
      a * (1 - cos (Ψ i)) + R i := by
    intro i
    have h1 : IntervalIntegrable (fun y => a * sin y) volume 0 (Ψ i) :=
      (by fun_prop : Continuous fun y => a * sin y).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun y => (F1 φStar 0 - F1 (Θ i) y) * sin y) volume 0 (Ψ i) :=
      (by have := continuous_F1 (Θ i); fun_prop :
        Continuous fun y => (F1 φStar 0 - F1 (Θ i) y) * sin y).intervalIntegrable _ _
    have := intervalIntegral.integral_add h1 h2
    rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [a]; ring
  have hR : Tendsto (fun i => R i / Ψ i ^ 2) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 continuousAt_F1 ε hε
    have hΘ' := Metric.tendsto_nhds.1 hΘ δ hδ
    have hΨ' := Metric.tendsto_nhds.1 hΨ δ hδ
    filter_upwards [hΘ', hΨ', hpos] with i hθ hψ hp
    have hp2 : 0 < Ψ i ^ 2 := by positivity
    have hbound : ‖R i‖ ≤ ε / 2 * Ψ i ^ 2 := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun y => (F1 φStar 0 - F1 (Θ i) y) * sin y) (g := fun y => ε * y) hp.le
        (Eventually.of_forall fun y hy => ?_)
        ((by fun_prop : Continuous fun y : ℝ => ε * y).intervalIntegrable _ _)
      · rw [intervalIntegral.integral_const_mul, integral_id] at hle
        calc ‖R i‖ ≤ ε * ((Ψ i ^ 2 - 0 ^ 2) / 2) := hle
          _ = ε / 2 * Ψ i ^ 2 := by ring
      · have hy0 : 0 < y := hy.1
        have hd : dist ((Θ i, y) : ℝ × ℝ) (φStar, 0) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨hθ, ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_pos hy0]
          rw [Real.dist_eq, sub_zero, abs_of_pos hp] at hψ
          linarith [hy.2]
        have hF := hδc hd
        rw [Real.dist_eq] at hF
        simp only at hF
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
        calc |F1 (Θ i) y - F1 φStar 0| * |sin y| ≤ ε * y := by
              refine mul_le_mul hF.le ?_ (abs_nonneg _) hε.le
              have := Real.abs_sin_le_abs (x := y)
              rwa [abs_of_pos hy0] at this
          _ = ε * y := rfl
    rw [dist_zero_right, norm_div, norm_pow, Real.norm_of_nonneg hp.le, div_lt_iff₀ hp2]
    calc ‖R i‖ ≤ ε / 2 * Ψ i ^ 2 := hbound
      _ < ε * Ψ i ^ 2 := by nlinarith
  have hc := tendsto_one_sub_cos_div_sq hΨ (hpos.mono fun i h => h.ne')
  have hlim := (hc.const_mul a).add hR
  rw [show a * (1 / 2) + 0 = a / 2 by ring] at hlim
  refine hlim.congr fun i => ?_
  rw [hsplit, add_div, mul_div_assoc]

/-- `Λ₁ = F₁(0) − 1 = (c − s²)/s²` of Remark A.3.2. -/
def Lam1 (θ : ℝ) : ℝ := (cos θ - sin θ ^ 2) / sin θ ^ 2

theorem F1_zero (θ : ℝ) : F1 θ 0 = cos θ / sin θ ^ 2 := by
  rw [F1, G1_zero, pow_two, div_div]

theorem Lam1_eq (θ : ℝ) (hs : sin θ ≠ 0) : Lam1 θ = F1 θ 0 - 1 := by
  rw [F1_zero, Lam1]; field_simp

theorem Lam1_neg : Lam1 φStar < 0 :=
  div_neg_of_neg_of_pos (by linarith [cos_lt_sin_sq_phiStar]) (pow_pos sinS 2)

theorem edgeDer_zero_eq : edgeDer 0 = -Lam1 φStar := by
  have := sinS.ne'
  rw [edgeDer_zero, Lam1]; field_simp; ring

/-- The point `(θ, φ, ψ)` of the branch of cuts. -/
def P (θ : ℝ) : ℝ × ℝ × ℝ := (θ, cuts θ)

theorem tendsto_P : Tendsto P (𝓝[>] φStar) (𝓝 pStar) :=
  (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds cutsTendToZero

theorem eventually_cutRoot : ∀ᶠ θ in 𝓝[>] φStar, φStar < θ ∧ θ ≤ π / 2 ∧ CutRoot θ (cuts θ) := by
  filter_upwards [Ioc_mem_nhdsGT φStar_lt_pi_div_two'] with θ hθ
  exact ⟨hθ.1, hθ.2, cutRoot_cuts hθ.1 hθ.2⟩

theorem sin_ne_of {θ : ℝ} (h0 : φStar < θ) (h1 : θ ≤ π / 2) : sin θ ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi (φStar_pos'.trans h0) (by linarith [pi_pos])).ne'

theorem tendsto_snd : Tendsto (fun θ => (cuts θ).2) (𝓝[>] φStar) (𝓝 0) :=
  tendsto_cuts_snd

theorem tendsto_fst : Tendsto (fun θ => (cuts θ).1) (𝓝[>] φStar) (𝓝 0) := by
  exact (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))).comp cutsTendToZero

/-- **Remark A.3.2**, the second limit: along the branch of cuts,
`φ/ψ² → (s² − c)/(8s)` at `θ = φ*`. -/
theorem tendsto_phi_div_psi_sq :
    Tendsto (fun θ => (cuts θ).1 / (cuts θ).2 ^ 2) (𝓝[>] φStar)
      (𝓝 ((sin φStar ^ 2 - cos φStar) / (8 * sin φStar))) := by
  have hpos : ∀ᶠ θ in 𝓝[>] φStar, 0 < (P θ).2.1 :=
    eventually_cutRoot.mono fun θ h => h.2.2.1
  have hS := tendsto_slope_mid (f := TanA) (U := UA) (isOpen_UA.mem_nhds pStar_mem_UA)
    (fun q hq => (analyticOnNhd_TanA q hq).differentiableAt)
    (continuousAt_fderiv_apply analyticOnNhd_TanA pStar_mem_UA _) tendsto_P hpos rfl
  rw [fderiv_TanA_phi] at hS
  have hA := tendsto_avg (Θ := id) (Ψ := fun θ => (cuts θ).2)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_snd
    (eventually_cutRoot.mono fun θ h => h.2.2.1.trans h.2.2.2.1)
  have hs := sinS
  have hne : -2 / sin φStar ≠ 0 := div_ne_zero (by norm_num) hs.ne'
  have hlim := (hA.div_const 2).neg.div hS hne
  have hval : -((1 - F1 φStar 0) / 2 / 2) / (-2 / sin φStar) =
      (sin φStar ^ 2 - cos φStar) / (8 * sin φStar) := by
    rw [F1_zero]; field_simp; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_cutRoot, hS.eventually_ne hne] with θ hθ hSne
  obtain ⟨h0, h1, hφ, hφψ, hsum, -, hT⟩ := hθ
  have hsθ := sin_ne_of h0 h1
  set φ := (cuts θ).1
  set ψ := (cuts θ).2
  have hψ : 0 < ψ := hφ.trans hφψ
  have hTP : TanA (P θ) = 0 := by
    rw [← hT]; exact (Tres_eq_TanA hsθ hφψ.le (by linarith)).symm
  have hT0 : TanA (θ, 0, ψ) = (∫ y in (0 : ℝ)..ψ, (1 - F1 θ y) * sin y) / 2 := by
    rw [← Tres_zero_eq hsθ hψ.le (by linarith)]
    exact (Tres_eq_TanA hsθ hψ.le (by linarith)).symm
  simp only [id] at hSne ⊢
  change (TanA (P θ) - TanA (θ, 0, ψ)) / φ ≠ 0 at hSne
  change -((∫ y in (0 : ℝ)..ψ, (1 - F1 θ y) * sin y) / ψ ^ 2 / 2) /
    ((TanA (P θ) - TanA (θ, 0, ψ)) / φ) = φ / ψ ^ 2
  rw [hTP, hT0] at hSne ⊢
  have hI : (∫ y in (0 : ℝ)..ψ, (1 - F1 θ y) * sin y) ≠ 0 := by
    intro h; apply hSne; rw [h]; simp
  field_simp
  rw [mul_zero, zero_sub, div_neg, neg_neg, div_self hI]

/-- `φ/ψ → 0` along the branch (`φ = O(ψ²)`). -/
theorem tendsto_phi_div_psi :
    Tendsto (fun θ => (cuts θ).1 / (cuts θ).2) (𝓝[>] φStar) (𝓝 0) := by
  have h := tendsto_phi_div_psi_sq.mul tendsto_snd
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_cutRoot] with θ hθ
  have hψ : (cuts θ).2 ≠ 0 := (hθ.2.2.1.trans hθ.2.2.2.1).ne'
  field_simp

theorem vec_decomp (x y z : ℝ) : ((x, y, z) : ℝ × ℝ × ℝ) =
    x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      z • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  ext <;> simp

/-- `N₁'(φ*)`, the derivative of `N₁(θ) = N(θ, 0, 0)` at `φ*`. -/
theorem deriv_N1 : deriv (fun θ => Nres θ 0 0) φStar = PhiStar.D' φStar / sin φStar :=
  LA12.hasDerivAt_Nres_origin_φStar.deriv

/-- **Remark A.3.2**, the first limit: along the branch of cuts, with `d = θ − φ*`,
`ψ/d → N₁'(φ*)/Λ₁(φ*)`. -/
theorem tendsto_psi_div_d :
    Tendsto (fun θ => (cuts θ).2 / (θ - φStar)) (𝓝[>] φStar)
      (𝓝 (deriv (fun θ => Nres θ 0 0) φStar / Lam1 φStar)) := by
  set L := fderiv ℝ NanA pStar
  set a := L (1, 0, 0)
  set b := L (0, 1, 0)
  set e := L (0, 0, 1)
  have ha : a = deriv (fun θ => Nres θ 0 0) φStar := by rw [deriv_N1]; exact fderiv_NanA_theta
  have he : e = -Lam1 φStar := by rw [← edgeDer_zero_eq]; exact fderiv_NanA_psi
  have he0 : e ≠ 0 := by rw [he]; exact neg_ne_zero.2 Lam1_neg.ne
  have hN0 : NanA pStar = 0 := by
    rw [← Nres_origin_phiStar]
    exact (Nres_eq_NanA sinS.ne' le_rfl (by simp [φStar_pos'.le])).symm
  -- the linearization error, relative to `d + φ + ψ`
  set ε : ℝ → ℝ := fun θ => L (P θ - pStar) / ((θ - φStar) + (cuts θ).1 + (cuts θ).2)
  have hfd := (hasFDerivAt_iff_tendsto.1 (hasFDerivAt_NanA pStar pStar_mem_UA)).comp tendsto_P
  have hε : Tendsto ε (𝓝[>] φStar) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hfd
    filter_upwards [eventually_cutRoot] with θ hθ
    obtain ⟨h0, h1, hφ, hφψ, hφψθ, hN, -⟩ := hθ
    have hNP : NanA (P θ) = 0 := by
      rw [← hN]; exact (Nres_eq_NanA (sin_ne_of h0 h1) hφψ.le (by linarith)).symm
    have hsum : 0 < (θ - φStar) + (cuts θ).1 + (cuts θ).2 := by linarith
    have hnorm : ‖P θ - pStar‖ ≤ (θ - φStar) + (cuts θ).1 + (cuts θ).2 := by
      refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩ <;>
        simp [P, pStar, Real.norm_eq_abs] <;>
        [rw [abs_of_pos (by linarith)]; rw [abs_of_pos hφ]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    have hnpos : 0 < ‖P θ - pStar‖ := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      have := congrArg Prod.fst h
      simp [P, pStar] at this
      linarith
    simp only [Function.comp, hNP, hN0, sub_zero, zero_sub, norm_neg, ε, norm_div,
      Real.norm_of_nonneg hsum.le]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hnpos hnorm
  have hu := tendsto_phi_div_psi
  have hden : Tendsto (fun θ => e + b * ((cuts θ).1 / (cuts θ).2) -
      ε θ * (1 + (cuts θ).1 / (cuts θ).2)) (𝓝[>] φStar) (𝓝 e) := by
    simpa using (tendsto_const_nhds.add (hu.const_mul b)).sub
      (hε.mul (tendsto_const_nhds.add hu))
  have hlim := (hε.sub (tendsto_const_nhds (x := a))).div hden he0
  have hval : (0 - a) / e = deriv (fun θ => Nres θ 0 0) φStar / Lam1 φStar := by
    rw [← ha, he, zero_sub, neg_div_neg_eq]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_cutRoot, hden.eventually_ne he0] with θ hθ hD
  obtain ⟨h0, h1, hφ, hφψ, -, -, -⟩ := hθ
  have hψ : 0 < (cuts θ).2 := hφ.trans hφψ
  have hd : 0 < θ - φStar := by linarith
  have hsum : 0 < (θ - φStar) + (cuts θ).1 + (cuts θ).2 := by linarith
  have hL : L (P θ - pStar) = a * (θ - φStar) + b * (cuts θ).1 + e * (cuts θ).2 := by
    have : P θ - pStar = ((θ - φStar, (cuts θ).1, (cuts θ).2) : ℝ × ℝ × ℝ) := by
      simp [P, pStar]
    rw [this, vec_decomp, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hεθ : ε θ * ((θ - φStar) + (cuts θ).1 + (cuts θ).2) =
      a * (θ - φStar) + b * (cuts θ).1 + e * (cuts θ).2 := by
    simp only [ε]; rw [div_mul_cancel₀ _ hsum.ne', hL]
  rw [Pi.div_apply, div_eq_div_iff hD hd.ne']
  have hψ0 := hψ.ne'
  clear_value ε
  field_simp
  linear_combination hεθ

/-- The leading coefficient of `T` on the edge `φ = 0`: along the branch,
`T(θ, 0, ψ)/ψ² → −Λ₁(φ*)/4`. -/
theorem tendsto_Tres_edge_div_sq :
    Tendsto (fun θ => Tres θ 0 (cuts θ).2 / (cuts θ).2 ^ 2) (𝓝[>] φStar)
      (𝓝 (-Lam1 φStar / 4)) := by
  have hA := tendsto_avg (Θ := id) (Ψ := fun θ => (cuts θ).2)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_snd
    (eventually_cutRoot.mono fun θ h => h.2.2.1.trans h.2.2.2.1)
  have hv : (1 - F1 φStar 0) / 2 / 2 = -Lam1 φStar / 4 := by
    rw [Lam1_eq _ sinS.ne']; ring
  rw [← hv]
  refine (hA.div_const 2).congr' ?_
  filter_upwards [eventually_cutRoot] with θ hθ
  obtain ⟨h0, h1, hφ, hφψ, hsum, -, -⟩ := hθ
  rw [Tres_zero_eq (sin_ne_of h0 h1) (hφ.trans hφψ).le (by linarith)]
  simp only [id]; ring

theorem deriv_N1_neg : deriv (fun θ => Nres θ 0 0) φStar < 0 := by
  rw [deriv_N1]; exact LA12.deriv_Nres_origin_φStar_neg

/-- **Remark A.3.2** (Leading order), all its precise claims in one statement. With
`d = θ − φ*`, `Λ₁ = F₁(0) − 1 = (c − s²)/s² < 0`:
* on `φ = 0`, `T(0, ψ) = ½ ∫_0^ψ (1 − F₁(t)) sin t dt` (Step 4);
* at the origin `(θ, φ, ψ) = (φ*, 0, 0)`, the analytic extensions of `N` and `T`
  (Proposition A.1.1) have `N_θ = N₁'(φ*)`, `N_ψ = −Λ₁` and `T_φ = −2/s`;
* along the branch of cuts, `T(θ, 0, ψ)/ψ² → −Λ₁/4` (the coefficient of `ψ²` in `T`);
* along the branch, `φ/ψ → 0` (`φ = O(ψ²)`), `ψ/d → N₁'(φ*)/Λ₁(φ*)` and
  `φ/ψ² → (s² − c)/(8s)` at `θ = φ*`, and both limits are positive. -/
theorem remarkA32 :
    Lam1 φStar = F1 φStar 0 - 1 ∧ Lam1 φStar < 0 ∧
    (∀ θ ψ : ℝ, sin θ ≠ 0 → 0 ≤ ψ → ψ ≤ θ - ψ →
      Tres θ 0 ψ = (∫ y in (0 : ℝ)..ψ, (1 - F1 θ y) * sin y) / 2) ∧
    pStar ∈ UA ∧ NanA pStar = 0 ∧ TanA pStar = 0 ∧
    fderiv ℝ NanA pStar (1, 0, 0) = deriv (fun θ => Nres θ 0 0) φStar ∧
    fderiv ℝ NanA pStar (0, 0, 1) = -Lam1 φStar ∧
    fderiv ℝ TanA pStar (0, 1, 0) = -2 / sin φStar ∧
    Tendsto (fun θ => Tres θ 0 (cuts θ).2 / (cuts θ).2 ^ 2) (𝓝[>] φStar)
      (𝓝 (-Lam1 φStar / 4)) ∧
    Tendsto (fun θ => (cuts θ).1 / (cuts θ).2) (𝓝[>] φStar) (𝓝 0) ∧
    Tendsto (fun θ => (cuts θ).2 / (θ - φStar)) (𝓝[>] φStar)
      (𝓝 (deriv (fun θ => Nres θ 0 0) φStar / Lam1 φStar)) ∧
    Tendsto (fun θ => (cuts θ).1 / (cuts θ).2 ^ 2) (𝓝[>] φStar)
      (𝓝 ((sin φStar ^ 2 - cos φStar) / (8 * sin φStar))) ∧
    0 < deriv (fun θ => Nres θ 0 0) φStar / Lam1 φStar ∧
    0 < (sin φStar ^ 2 - cos φStar) / (8 * sin φStar) := by
  have hN0 : NanA pStar = 0 := by
    rw [← Nres_origin_phiStar]
    exact (Nres_eq_NanA sinS.ne' le_rfl (by simp [φStar_pos'.le])).symm
  have hT0 : TanA pStar = 0 := by
    have h := Tres_eq_TanA (θ := φStar) (φ := 0) (ψ := 0) sinS.ne' le_rfl
      (by simp [φStar_pos'.le])
    rw [Tres_zero_eq sinS.ne' le_rfl (by simp [φStar_pos'.le]),
      intervalIntegral.integral_same, zero_div] at h
    exact h.symm
  refine ⟨Lam1_eq _ sinS.ne', Lam1_neg, fun θ ψ hs h0 h1 => Tres_zero_eq hs h0 h1,
    pStar_mem_UA, hN0, hT0, by rw [deriv_N1]; exact fderiv_NanA_theta,
    by rw [← edgeDer_zero_eq]; exact fderiv_NanA_psi, fderiv_TanA_phi,
    tendsto_Tres_edge_div_sq, tendsto_phi_div_psi, tendsto_psi_div_d, tendsto_phi_div_psi_sq,
    div_pos_of_neg_of_neg deriv_N1_neg Lam1_neg, ?_⟩
  exact div_pos (by linarith [cos_lt_sin_sq_phiStar]) (by linarith [sinS])

end AngledSofa.Paper.RA32
