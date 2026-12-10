import SofaProof.FiveSofa.L1621Arm

/-!
# Step 1 for the first arm, and the endpoint formula (proof of Lemma 16.2.1)

* `dXθ_formula`: `P = sX` with `Ṗ = e^{-kx} ṗ - j` at every `x`. In θ-units and Lean's
  `k = cos θ/sin θ` this reads `s ∂θX + cos θ (X - e^{kx} u) = -jI/s`.
* The bridge from the `GainDir` direction `v` to the arm coordinates:
  `bridge_UP` (`U̇ = ∂θX(L) + e^{kL} u̇`) and `bridge_pP` (`ṗ = u cos θ + s u̇`).
* `endpointFormula1621 : EndpointFormula1621`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set Filter Topology Metric AngledSofa.FivePhase AngledSofa.ObtuseFive
  AngledSofa.FiveSofa.L1631

local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- A solution of `D' = kD` with `D(0) = 0` vanishes. -/
theorem l1621_ode_zero {k : ℝ} {D : ℝ → ℝ} (hD : ∀ x, HasDerivAt D (k * D x) x)
    (h0 : D 0 = 0) (x : ℝ) : D x = 0 := by
  have hG : ∀ y, HasDerivAt (fun y => exp (-k * y) * D y) 0 y := by
    intro y
    have he : HasDerivAt (fun y => exp (-k * y)) (exp (-k * y) * (-k)) y := by
      simpa using ((hasDerivAt_id y).const_mul (-k)).exp
    exact (he.mul (hD y)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun y => (hG y).differentiableAt)
    (fun y => (hG y).deriv) x 0
  simp only [mul_zero, exp_zero, h0, one_mul] at hc
  have := exp_pos (-k * x)
  exact (mul_eq_zero.mp hc).resolve_left this.ne'

/-- The first arm is affine in its initial value. -/
theorem Xf_affine {θ : ℝ} (hs : sin θ ≠ 0) (u x : ℝ) :
    Xf θ u x = Xf θ 0 x + u * exp (cos θ / sin θ * x) := by
  simp only [Xf]
  rw [fw_affine θ u x]
  field_simp
  ring

/-- `j` solves `j' = X + k j` (Lean's `k`). -/
theorem hasDerivAt_jI {θ : ℝ} (u x : ℝ) :
    HasDerivAt (jI θ u) (Xf θ u x + cos θ / sin θ * jI θ u x) x := by
  set k := cos θ / sin θ with hk
  have hic : Continuous fun y => exp (-k * y) * Xf θ u y :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_Xf θ u)
  have hI := intervalIntegral.integral_hasDerivAt_right (hic.intervalIntegrable 0 x)
    (hic.stronglyMeasurableAtFilter _ _) hic.continuousAt
  have hj : jI θ u = fun x => exp (k * x) * ∫ y in (0 : ℝ)..x, exp (-k * y) * Xf θ u y := by
    funext x
    simp only [jI]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Xf]
    rw [show k * (x - y) = k * x + -k * y by ring, exp_add]
    ring
  have he : HasDerivAt (fun y => exp (k * y)) (exp (k * x) * k) x := by
    simpa using ((hasDerivAt_id x).const_mul k).exp
  rw [hj]
  refine (he.mul hI).congr_deriv ?_
  have e : exp (k * x) * exp (-k * x) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  simp only
  linear_combination (Xf θ u x) * e

theorem jI_zero (θ u : ℝ) : jI θ u 0 = 0 := by simp [jI]

/-- **Step 1 for the first arm** (proof of Lemma 16.2.1, `Ṗ = e^{-kx} ṗ - j` with `P = sX`), at
fixed `u` and every `x`: `s ∂θX + cos θ (X - e^{kx} u) = -jI/s` (Lean's `k = cos θ/sin θ`). -/
theorem dXθ_formula {θ : ℝ} (hθ : θ ∈ AngW) (u x : ℝ) :
    sin θ * dXθ θ u x + cos θ * (Xf θ u x - exp (cos θ / sin θ * x) * u) =
      -(jI θ u x / sin θ) := by
  have hs := (sin_pos_W hθ).ne'
  set k := cos θ / sin θ with hk
  set D : ℝ → ℝ := fun x => sin θ * dXθ θ u x + cos θ * (Xf θ u x - exp (k * x) * u) +
    jI θ u x / sin θ with hD
  have hDd : ∀ x, HasDerivAt D (k * D x) x := by
    intro x
    have he : HasDerivAt (fun y => exp (k * y)) (exp (k * x) * k) x := by
      simpa using ((hasDerivAt_id x).const_mul k).exp
    have h := (((hasDerivAt_dXθ_x hθ u x).const_mul (sin θ)).add
      (((hasDerivAt_Xf_x hs u x).sub (he.mul_const u)).const_mul (cos θ))).add
      ((hasDerivAt_jI (θ := θ) u x).div_const (sin θ))
    refine h.congr_deriv ?_
    simp only [hD, hk]
    field_simp
    ring
  have h0 : D 0 = 0 := by
    simp only [hD, dXθ_zero hθ, Xf_zero hs, jI_zero, mul_zero, exp_zero, one_mul, sub_self,
      zero_div, add_zero]
  have := l1621_ode_zero hDd h0 x
  simp only [hD] at this
  linarith

/-! ### The bridge to the `GainDir` direction -/

theorem cd_uP : ContDiffOn ℝ 1 uP SP := by
  unfold uP uOf
  exact ((cd_fI cdP1 SP_W cdP4 cdP2).sub (cd_tan_half cdP1 SP_W)).div (cd_sin cdP1)
    fun p hp => (sin_pos_W (SP_W p hp)).ne'

theorem cd_vP : ContDiffOn ℝ 1 vP SP := by
  unfold vP vOf
  exact ((cd_gI cdP1 SP_W cdP4 cdP2).sub (cd_tan_half cdP1 SP_W)).div (cd_sin cdP1)
    fun p hp => (sin_pos_W (SP_W p hp)).ne'

/-- The length `L = θ - ψ - φ`. -/
def LP (p : P) : ℝ := p.1 - p.2.2.1 - p.2.1

/-- The linear map `p ↦ θ - ψ - φ`. -/
def lenCLM : P →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ) -
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) -
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

theorem lenCLM_apply (p : P) : lenCLM p = LP p := by
  simp [lenCLM, LP]

/-- The linear map `p ↦ (θ, L)`. -/
def thLCLM : P →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod lenCLM

theorem thLCLM_apply (p : P) : thLCLM p = (p.1, LP p) := by
  simp [thLCLM, lenCLM_apply]

theorem hasFDerivAt_thL (p : P) :
    HasFDerivAt (fun p : P => ((p.1, LP p) : ℝ × ℝ)) thLCLM p := by
  have e : (fun p : P => ((p.1, LP p) : ℝ × ℝ)) = ⇑thLCLM := by
    funext p; rw [thLCLM_apply]
  rw [e]; exact thLCLM.hasFDerivAt

theorem UP_eq {p : P} (hs : sin p.1 ≠ 0) : UP p = Xf p.1 (uP p) (LP p) := by
  have h := fMid_shift hs p.2.1 p.2.2.2 (p.1 - p.2.2.1 - p.2.1)
  rw [show p.2.1 + (p.1 - p.2.2.1 - p.2.1) = p.1 - p.2.2.1 by ring] at h
  simp only [UP, Xf, uP, LP]
  rw [h]

theorem continuousAt_Xf2 {u : ℝ} {p : P} (hp : p.1 ∈ AngW) :
    ContinuousAt (fun p : P => Xf p.1 u (LP p)) p := by
  have h : ContinuousAt (fun q : ℝ × ℝ => Xf q.1 u q.2) (p.1, LP p) :=
    (continuousOn_Xf2 u).continuousAt (isOpen_AngW2.mem_nhds ⟨hp, trivial⟩)
  have hc : ContinuousAt (fun p : P => ((p.1, LP p) : ℝ × ℝ)) p := (hasFDerivAt_thL p).continuousAt
  have := ContinuousAt.comp (f := fun p : P => ((p.1, LP p) : ℝ × ℝ)) (x := p) h hc
  exact this

/-- **The bridge for `U`**: `U̇ = ∂θX(L) + e^{kL} u̇` along a direction with `δθ = 1`,
`δL = 0`. -/
theorem bridge_UP {p0 v : P} (hW : p0.1 ∈ AngW) (hv1 : v.1 = 1)
    (hvL : v.1 - v.2.2.1 - v.2.1 = 0) :
    fderiv ℝ UP p0 v = dXθ p0.1 (uP p0) (LP p0) +
      exp (cos p0.1 / sin p0.1 * LP p0) * fderiv ℝ uP p0 v := by
  set u₀ := uP p0
  -- `U = X(θ, u₀, L) + (u - u₀)(X(θ, 1, L) - X(θ, 0, L))` near `p0`
  have hev : (fun p : P => Xf p.1 u₀ (LP p) +
      (uP p - u₀) * (Xf p.1 1 (LP p) - Xf p.1 0 (LP p))) =ᶠ[𝓝 p0] UP := by
    filter_upwards [isOpen_SP.mem_nhds hW] with p hp
    have hs := (sin_pos_W (SP_W p hp)).ne'
    rw [UP_eq hs, Xf_affine hs (uP p), Xf_affine hs u₀, Xf_affine hs 1]
    ring
  have hX2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => Xf q.1 u₀ q.2) (p0.1, LP p0) :=
    ((cdXf u₀).contDiffAt (isOpen_AngW2.mem_nhds ⟨hW, trivial⟩)).differentiableAt (by norm_num)
  have h1 := hX2.hasFDerivAt.comp p0 (hasFDerivAt_thL p0)
  have hu := (cd_uP.contDiffAt (isOpen_SP.mem_nhds hW)).differentiableAt (by norm_num)
  have h2 := hasFDerivAt_mul_vanish (hu.hasFDerivAt.sub_const u₀) (sub_self _)
    ((continuousAt_Xf2 (u := 1) hW).sub (continuousAt_Xf2 (u := 0) hW))
  have h := (h1.add h2).congr_of_eventuallyEq hev.symm
  rw [h.fderiv]
  have hs := (sin_pos_W hW).ne'
  have ev1 : thLCLM v = ((1, 0) : ℝ × ℝ) := by
    rw [thLCLM_apply, hv1]
    refine Prod.ext rfl ?_
    simp only [LP]
    linarith
  have hd : dXθ p0.1 u₀ (LP p0) =
      fderiv ℝ (fun q : ℝ × ℝ => Xf q.1 u₀ q.2) (p0.1, LP p0) (1, 0) :=
    (hasDerivAt_Xf_θ' hW u₀ (LP p0)).deriv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ev1, Pi.sub_apply]
  rw [hd, Xf_affine hs 1, Xf_affine hs 0 (LP p0)]
  ring

/-- **The bridge for `p = s u`**: `ṗ = u cos θ + s u̇`. -/
theorem bridge_pP {p0 v : P} (hW : p0.1 ∈ AngW) (hv1 : v.1 = 1) :
    fderiv ℝ pP p0 v = cos p0.1 * uP p0 + sin p0.1 * fderiv ℝ uP p0 v := by
  have hu := (cd_uP.contDiffAt (isOpen_SP.mem_nhds hW)).differentiableAt (by norm_num)
  have hsin : HasFDerivAt (fun p : P => sin p.1)
      (cos p0.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) p0 :=
    (hasDerivAt_sin p0.1).comp_hasFDerivAt p0
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt
  have h : HasFDerivAt pP _ p0 := hsin.mul hu.hasFDerivAt
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', hv1, uP]
  ring

/-- **The endpoint formula** (`EndpointFormula1621`): `s(rE ṗ - U̇) = jI/s - aU`. -/
theorem endpointFormula1621 : EndpointFormula1621 := by
  intro θ₀ c₀ v hd
  obtain ⟨hθ, -, -, hv1, hvL, -, -⟩ := hd
  have hW := Ico_sub_W hθ
  have hs := (sin_pos_W hW).ne'
  set p0 : P := (θ₀, c₀) with hp0
  have hU := bridge_UP (p0 := p0) hW hv1 hvL
  have hp := bridge_pP (p0 := p0) hW hv1
  have hF := dXθ_formula hW (uP p0) (LP p0)
  have hUe : UP p0 = Xf θ₀ (uP p0) (LP p0) := UP_eq hs
  have hL : LP p0 = θ₀ - c₀.2.1 - c₀.1 := rfl
  have hrE : rE p0 = exp (cos θ₀ / sin θ₀ * LP p0) / sin θ₀ := rfl
  have hp1 : p0.1 = θ₀ := rfl
  rw [hp1] at hU hp
  rw [hU, hp, hrE, hUe, ← hL]
  set E := rexp (cos θ₀ / sin θ₀ * LP p0) with hE
  clear_value E
  field_simp
  linear_combination (-(sin θ₀)) * hF + jI θ₀ (uP p0) (LP p0) * mul_inv_cancel₀ hs

end AngledSofa.FiveSofa.L1621
