import SofaProof.Obtuse.PatternI.C2078DispCalc
import SofaProof.Obtuse.PatternI.C2077Contact
import SofaProof.Obtuse.PatternI.C2077SurvFloor
import SofaProof.Obtuse.PatternI.C2087L2
import SofaProof.Obtuse.PatternI.Ch20ThetaPlusBounds

/-!
# The displacement of the inner wall in Theorem 20.7.5 (`Disp2075`)

The printed step (proof of Theorem 20.7.5, "Displacement of the inner wall"): "Write
`t = π/2 + x` and measure only the leftward motion of `Z`,
`X(x) = ∫_{x₀}^x (ρ_α(π/2 + y) − 1)⁺ cos(δ − y) dy`. Since `Z' = (ρ_α − 1) v_α`, we have
`w_p − ℓ_top ≤ X(δ)`. We need only consider times with `ρ_α > 1`. Then `0 ≤ q₂ ≤ 1` a.e. by (20.6)
and Lemma 20.7.1. By the refined law `F ≠ 0` there. The identity `q₂ = c_{β,2} − cos t + sG sin t`
and `0 ≤ c_{β,2} ≤ 1` give `F > 0 : ρ_α ≤ G ≤ D cot(t/2)`, `F < 0 : ρ_α ≤ −G ≤ D tan(t/2)`. …
For `F < 0`, (20.1) gives `Z₂ = q₂ − sF sin(θ − t) ≥ 0`. Testing the opposite support at `V_L`
yields `0 > s²F = b(t) − Z · u_β(t) − 1 ≥ (Z₁ − V_{L,1}) sin t − Z₂ cos t − 1`. … Since
`p₁ ≥ V_{R,1} > V_{L,1} + D`, the faster motion requires `X(x) > D − sec x`. … Together the two
signs give `X(δ) ≤ 3A`."

Here `Z(t) = c_α(t) − u_α(t)` is the inner wall point, with `c_α(t) = v⁺_K(α(t))` (a point,
by Proposition 20.6.7). The inputs:

* Theorem 20.2.3 (`Thm2023`) and Proposition 20.6.7 (`Prop2067`) give, by Theorem 20.4.2(a)
  (`thm2042a`), absolute continuity of `σ_K` on the open arcs, local integrability of `ρ_α`, the
  refined law and (20.6) a.e. on `(0, θ)`;
* Proposition 20.5.2 (`Prop2052`) gives `ℓ_bot > 1/s = D`;
* Lemma 20.7.1 (`lem2071`) gives `q₂ ≤ 1`.

`Z' = (ρ_α − 1) v_α` is used in integrated form: by Baek's Theorem 5.2.2,
`v⁺(b) − v⁺(a) = ∫_{(a, b]} v dσ_K`, so on `[u, t]`, `t < θ`,
`p₁ − Z₁(t) = ∫_u^t (ρ_α − 1) cos(θ − τ) dτ` (`p_sub_Z`). Letting `t ↑ θ`, `Z₁(t) → v⁻_K(π/2)₁
≤ T_{R,1}`, so `w_p − ℓ_top = p₁ − T_{R,1} ≤ sup_{t < θ} X ≤ 3A`. The comparison of the speeds is
`Disp.core` (`C2078DispCalc.lean`).

## Main statements

* `DispG.p_sub_Z`: `p₁ − Z₁(t) = ∫_u^t (ρ_α − 1) cos(θ − τ) dτ`.
* `DispG.fneg_test`: the test at `V_L` where `F < 0`, `Z₁ sin t < V_{L,1} sin t + 1`.
* `disp2075_of`: `Disp2075` from Theorem 20.2.3, Proposition 20.5.2 and Proposition 20.6.7.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace DispG

variable {θ : ℝ} {K : Set ℝ²}

/-- The normals `α((a, t])`, `0 < a ≤ t < θ`, are interior normals. -/
theorem Ioc_sub_arcs {a t : ℝ} (ha : 0 < a) (ht : t < θ) :
    Ioc (al θ a) (al θ t) ⊆ al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ := by
  intro ψ hψ
  simp only [al, mem_Ioc] at hψ
  left
  exact ⟨ψ - (π / 2 - θ), ⟨by linarith, by linarith⟩, by simp only [al]; ring⟩

/-- On a set where `μ ≪ λ`, integrals against `μ` are integrals against its density. -/
theorem setIntegral_eq_rnDeriv' (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] {s : Set ℝ}
    (hs : MeasurableSet s) (hac : μ.restrict s ≪ volume) (g : ℝ → ℝ) :
    ∫ ψ in s, g ψ ∂μ = ∫ ψ in s, g ψ * (μ.rnDeriv volume ψ).toReal := by
  have h1 : μ.restrict s = (volume.restrict s).withDensity (μ.rnDeriv volume) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
    rw [withDensity_congr_ae (Measure.rnDeriv_restrict μ volume hs), withDensity_indicator hs]
  rw [h1, integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _))]
  congr 1; funext ψ; rw [smul_eq_mul, mul_comm]

/-- **`Z' = (ρ_α − 1) v_α`, first coordinate of the contact**: by Baek's Theorem 5.2.2 and absolute
continuity, `v⁺(α(t))₁ − v⁺(α(a))₁ = −∫_a^t cos(θ − τ) ρ_α(τ) dτ`. -/
theorem vtx_formula (hO : Sec208Open θ K) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (ht : t < θ) :
    vtxP K (al θ t) 0 - vtxP K (al θ a) 0 = -∫ τ in a..t, cos (θ - τ) * rhoAl θ K τ := by
  have hKc := hO.isCap.isCompact
  have hne := hO.isCap.nonempty
  have hab : al θ a ≤ al θ t := by simp only [al]; linarith
  have h := inner_vtxP_sub_eq_setIntegral hKc hne (!₂[1, 0] : ℝ²) hab
  have hl : ⟪vtxP K (al θ t) - vtxP K (al θ a), (!₂[1, 0] : ℝ²)⟫ =
      vtxP K (al θ t) 0 - vtxP K (al θ a) 0 := by
    rw [inner_eq]; simp
  have hr : ∀ ψ, ⟪v ψ, (!₂[1, 0] : ℝ²)⟫ = -sin ψ := fun ψ => by rw [inner_eq]; simp
  rw [hl] at h
  rw [h, setIntegral_congr_fun measurableSet_Ioc (fun ψ _ => hr ψ)]
  have hac : (sigmaK K).restrict (Ioc (al θ a) (al θ t)) ≪ volume :=
    (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono (Ioc_sub_arcs ha ht) le_rfl)).trans hO.ac
  rw [setIntegral_eq_rnDeriv' _ measurableSet_Ioc hac, ← intervalIntegral.integral_of_le hab]
  have e : al θ = fun x => x + (π / 2 - θ) := rfl
  rw [e, ← intervalIntegral.integral_comp_add_right
    (fun ψ => -sin ψ * ((sigmaK K).rnDeriv volume ψ).toReal) (π / 2 - θ),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have hs : sin (τ + (π / 2 - θ)) = cos (θ - τ) := by
    have := L2066.sin_al θ τ; simpa only [al] using this
  simp only [rhoAl, al, hs]
  ring

/-- `∫_a^t cos(θ − τ) dτ = sin(θ − a) − sin(θ − t)`. -/
theorem integral_cos (a t : ℝ) :
    ∫ τ in a..t, cos (θ - τ) = sin (θ - a) - sin (θ - t) := by
  have h : ∀ x ∈ uIcc a t, HasDerivAt (fun τ => -sin (θ - τ)) (cos (θ - x)) x := by
    intro x _
    have := ((hasDerivAt_id' x).const_sub θ).sin.neg
    refine (this.congr_deriv ?_)
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => -sin (θ - τ)) h
    ((by fun_prop : Continuous fun τ => cos (θ - τ)).intervalIntegrable _ _)]
  ring

/-- **The integrated displacement**: `p₁ − Z₁(t) = ∫_u^t (ρ_α − 1) cos(θ − τ) dτ`, with
`Z₁(t) = v⁺(α(t))₁ − u_α(t)₁` and `Z(u) = p`. -/
theorem p_sub_Z (hO : Sec208Open θ K) {p : ℝ²} {u₀ t : ℝ} (hu0 : 0 < u₀) (hut : u₀ ≤ t)
    (ht : t < θ) (hr : vtxP K (al θ u₀) = p + u (al θ u₀)) :
    p 0 - (vtxP K (al θ t) 0 - sin (θ - t)) =
      ∫ τ in u₀..t, cos (θ - τ) * (rhoAl θ K τ - 1) := by
  have hv := vtx_formula hO hu0 hut ht
  have hr0 : vtxP K (al θ u₀) 0 = p 0 + sin (θ - u₀) := by
    rw [hr]; simp
  have hi : IntervalIntegrable (rhoAl θ K) volume u₀ t :=
    hO.intAl u₀ ⟨hu0, hut.trans_lt ht⟩ t ⟨hu0.trans_le hut, ht⟩
  have hi2 : IntervalIntegrable (fun τ => cos (θ - τ) * rhoAl θ K τ) volume u₀ t :=
    hi.continuousOn_mul (by fun_prop)
  have hi3 : IntervalIntegrable (fun τ => cos (θ - τ)) volume u₀ t :=
    (by fun_prop : Continuous fun τ => cos (θ - τ)).intervalIntegrable _ _
  have e : (fun τ => cos (θ - τ) * (rhoAl θ K τ - 1)) =
      fun τ => cos (θ - τ) * rhoAl θ K τ - cos (θ - τ) := by
    funext τ; ring
  rw [e, intervalIntegral.integral_sub hi2 hi3, integral_cos]
  linarith

/-- The excess speed `cos(θ − τ)(ρ_α − 1)⁺` is integrable on `[a, b] ⊂ (0, θ)`. -/
theorem int_exc (hO : Sec208Open θ K) {a b : ℝ} (ha : a ∈ Ioo 0 θ) (hb : b ∈ Ioo 0 θ) :
    IntervalIntegrable (fun τ => cos (θ - τ) * max (rhoAl θ K τ - 1) 0) volume a b := by
  have hi := hO.intAl a ha b hb
  have hi' : IntervalIntegrable (fun τ => max (rhoAl θ K τ - 1) 0) volume a b :=
    ⟨(hi.1.sub (integrableOn_const (by simp))).pos_part,
      (hi.2.sub (integrableOn_const (by simp))).pos_part⟩
  exact hi'.continuousOn_mul (by fun_prop)

/-- **The test at `V_L` where `F < 0`**: "`Z₂ = q₂ − sF sin(θ − t) ≥ 0`. Testing the opposite
support at `V_L` yields `0 > s²F = b(t) − Z · u_β(t) − 1 ≥ (Z₁ − V_{L,1}) sin t − Z₂ cos t − 1`",
hence `Z₁ sin t < V_{L,1} sin t + 1` since `cos t ≤ 0`. -/
theorem fneg_test (hπ : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) {t : ℝ}
    (ht1 : π / 2 ≤ t) (ht2 : t < θ) (hF : armF θ K t < 0) (hq : 0 ≤ cornerH θ K t)
    (hl : edgeLength K (al θ t) = 0) :
    (vtxP K (al θ t) 0 - sin (θ - t)) * sin t < floorL K * sin t + 1 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc1 : 1 + cos θ ≠ 0 := C2087L.one_add_cos_ne hπ (by linarith [pi_pos])
  have hKc := hK.isCompact
  have hA := inner_innerC_u_al hs.ne' hc1 K t
  rw [C2071.inner_u_al_coord] at hA
  have hB := inner_innerC_u_be hs.ne' hc1 K t
  rw [C2071.inner_u_be_coord] at hB
  have hM := C2087L.cornerH_eq_vtxM hs.ne' hc1 K t
  have hPM : vtxP K (al θ t) = vtxM K (al θ t) := by
    unfold edgeLength at hl
    unfold vtxP vtxM
    rw [show edgeMax K (al θ t) = edgeMin K (al θ t) by linarith]
  have hFd : armF θ K t * sin θ =
      -(innerC θ K t 0 * cos (θ - t)) + innerC θ K t 1 * sin (θ - t) - edgeMin K (al θ t) := by
    unfold armF; rw [C2087L.inner_v_al_coord]; field_simp
  have hc0 : vtxM K (al θ t) 0 =
      supportFn K (al θ t) * sin (θ - t) - edgeMin K (al θ t) * cos (θ - t) := by
    simp only [vtxM, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u_coord_zero, v_coord_zero,
      L2066.cos_al, L2066.sin_al]; ring
  have hc1' : vtxM K (al θ t) 1 =
      supportFn K (al θ t) * cos (θ - t) + edgeMin K (al θ t) * sin (θ - t) := by
    simp only [vtxM, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u_coord_one, v_coord_one,
      L2066.cos_al, L2066.sin_al]
  have hb := le_supportFn hKc (P2052.VL_mem hK hg) (be t)
  rw [L2066.inner_be] at hb
  have hVL0 : VL K 0 = floorL K := by simp [VL]
  have hVL1 : VL K 1 = 0 := by simp [VL]
  rw [hVL0, hVL1] at hb
  have hsθ := C2071.sin_eq_split θ t
  have pyth := sin_sq_add_cos_sq (θ - t)
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hct : cos t ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le ht1 (by linarith)
  have hS : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hPM, hc0]
  -- `Z₂ ≥ 0`
  have hZ2 : 0 ≤ vtxM K (al θ t) 1 - cos (θ - t) := by
    have : 0 < -(sin θ * armF θ K t * sin (θ - t)) := by
      have := mul_pos (mul_pos hs (neg_pos.2 hF)) hS; linarith
    linarith
  rw [hc1'] at hZ2
  set q0 := innerC θ K t 0
  set q1 := innerC θ K t 1
  set a := supportFn K (al θ t)
  set m := edgeMin K (al θ t)
  set S := sin (θ - t)
  set C := cos (θ - t)
  set σ := sin t
  set κ := cos t
  set s := sin θ
  -- the identity `−Z₁ sin t + Z₂ cos t = (b − 1) − s(sF)`
  have key : -((a * S - m * C - S) * σ) + (a * C + m * S - C) * κ =
      (supportFn K (be t) - 1) - s * (armF θ K t * s) := by
    linear_combination (-(C * κ - S * σ)) * hA + hB + s * hFd +
      (-(q0 * C) + q1 * S - m) * hsθ + (-(q0 * σ) + q1 * κ) * pyth
  have hneg : 0 < -(s * (armF θ K t * s)) := by
    have := mul_pos hs (mul_pos (neg_pos.2 hF) hs); nlinarith
  have hZκ : (a * C + m * S - C) * κ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hZ2 hct
  nlinarith

/-- `q₂ = c_{β,2} − cos t + sG sin t` with `0 ≤ c_{β,2} ≤ 1`: if `0 ≤ q₂ ≤ 1`, then
`sG sin t ≤ 1 + cos t` and `−sG sin t ≤ 1 − cos t`. -/
theorem armG_bounds (h0 : π / 2 < θ) (hπ : θ < π) (hK : IsCapI θ K) {t : ℝ}
    (hq0 : 0 ≤ cornerH θ K t) (hq1 : cornerH θ K t ≤ 1) :
    sin θ * armG θ K t * sin t ≤ 1 + cos t ∧ -(sin θ * armG θ K t * sin t) ≤ 1 - cos t := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc1 : 1 + cos θ ≠ 0 := C2087L.one_add_cos_ne hπ (by linarith [pi_pos])
  have hG := C2087L.cornerH_eq_vtxP hs.ne' hc1 K t
  have hc := hK.subset (vtxP_mem hK.isCompact hK.nonempty (be t))
  have hc0 : 0 ≤ vtxP K (be t) 1 := hc.1
  have hc1' : vtxP K (be t) 1 ≤ 1 := hc.2
  constructor <;> linarith

end DispG

open DispG Disp in
/-- **The displacement of the inner wall** (`Disp2075`), from Theorem 20.2.3, Proposition 20.5.2
and Proposition 20.6.7. -/
theorem disp2075_of (h2023 : Thm2023) (h2052 : Prop2052) (h2067 : Prop2067) : Disp2075 := by
  intro θ h0 h1 K S u₀ hA
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hπ
  obtain ⟨hK, hg, harea, hexp⟩ := h2023 θ h0 h1 K hA.seq
  obtain ⟨-, hlen, hzero⟩ := h2067 θ h0 h1 K S hA.unsep hA.seq
  have hO := thm2042a θ h0 h1 K hK hg hexp hzero
  have hfl : 1 / sin θ < floorLen K := ((h2052 θ h0 h1).2.2 K hK hg harea).1
  have hq1 := C2071.lem2071 θ h0 h1 K S hA.unsep
  have hp0 := SF2075.floorR_le_p0 h0 hπ hK hg
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hu := hA.mem
  set p := vtxP K (al θ 0) with hp
  set δ := θ - π / 2 with hδ
  set x₀ := u₀ - π / 2 with hx₀
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < π / 2 := by linarith
  have hx0 : 0 < x₀ := by linarith [hu.1]
  have hxδ : x₀ < δ := by linarith [hu.2]
  have hsδ : sin δ < √3 - 1 := T2075.sin_δ_lt bounds1527 h0 h1
  have hu0 : 0 < u₀ := by linarith [hu.1, pi_pos]
  have hr : vtxP K (al θ u₀) = p + u (al θ u₀) := by
    have := vtxP_mem_edge hKc hne (al θ u₀)
    rw [hA.chord] at this; exact this
  have hcδ : cos δ = sin θ := by rw [hδ, cos_sub_pi_div_two]
  -- the excess speed in both variables
  set e : ℝ → ℝ := fun τ => cos (θ - τ) * max (rhoAl θ K τ - 1) 0 with he
  set E : ℝ → ℝ := fun x => cos (δ - x) * max (rhoAl θ K (x + π / 2) - 1) 0 with hE
  have hEe : E = fun x => e (x + π / 2) := by
    funext x; simp only [hE, he]; congr 2; rw [hδ]; ring
  have hXeq : ∀ t, ∫ x in x₀..(t - π / 2), E x = ∫ τ in u₀..t, e τ := by
    intro t
    rw [hEe, intervalIntegral.integral_comp_add_right e (π / 2), hx₀, sub_add_cancel,
      sub_add_cancel]
  -- `p₁ − Z₁(t) ≤ ∫_u^t e`
  have hZX : ∀ t ∈ Ico u₀ θ, p 0 - (vtxP K (al θ t) 0 - sin (θ - t)) ≤ ∫ τ in u₀..t, e τ := by
    intro t ht
    rw [p_sub_Z hO hu0 ht.1 ht.2 hr]
    refine intervalIntegral.integral_mono_on ht.1 ?_ (int_exc hO ⟨hu0, hu.2⟩
      ⟨hu0.trans_le ht.1, ht.2⟩) fun τ hτ => ?_
    · exact (hO.intAl u₀ ⟨hu0, hu.2⟩ t ⟨hu0.trans_le ht.1, ht.2⟩).sub
        intervalIntegrable_const |>.continuousOn_mul (by fun_prop)
    · have hcos : 0 ≤ cos (θ - τ) :=
        cos_nonneg_of_mem_Icc ⟨by linarith [hτ.2, pi_pos, ht.2], by linarith [hτ.1, hu.1]⟩
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hcos
  -- integrability of `E`
  have hEi : ∀ y ∈ Ico x₀ δ, IntervalIntegrable E volume x₀ y := by
    intro y hy
    have h := (int_exc hO ⟨hu0, hu.2⟩ (⟨by linarith [hy.1], by linarith [hy.2]⟩ :
      y + π / 2 ∈ Ioo 0 θ)).comp_add_right (π / 2)
    rw [hEe]
    simpa [hx₀] using h
  -- the dichotomy almost everywhere
  have hlaw : ∀ᵐ x, x ∈ Ioo x₀ δ →
      E x ≤ cos (δ - x) * max (gp δ x - 1) 0 ∨
      (E x ≤ gm δ x - 1 ∧ 1 / cos δ - 1 / cos x < ∫ y in x₀..x, E y) := by
    filter_upwards [ae_comp_add (π / 2) hO.law.1, ae_comp_add (π / 2) hO.eq206]
      with x hLx hZx hx
    set t := x + π / 2 with htd
    have ht : t ∈ Ioo u₀ θ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have ht0 : t ∈ Ioo 0 θ := ⟨hu0.trans ht.1, ht.2⟩
    have hxπ : x < π / 2 := by linarith [hx.2]
    have hx0' : 0 < x := by linarith [hx.1]
    have hcosδx : 0 ≤ cos (δ - x) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hx.2, pi_pos], by linarith [hx.1, pi_pos]⟩
    have hcx : cos x = sin t := by rw [htd, sin_add_pi_div_two]
    have hsx : sin x = -cos t := by rw [htd, cos_add_pi_div_two]; ring
    have hst : 0 < sin t := by rw [← hcx]; exact cos_pos_of_mem_Ioo ⟨by linarith, hxπ⟩
    set R := rhoAl θ K t with hR
    have hEx : E x = cos (δ - x) * max (R - 1) 0 := rfl
    rcases le_or_gt R 1 with hR1 | hR1
    · left
      rw [hEx, max_eq_right (by linarith), mul_zero]
      exact mul_nonneg hcosδx (le_max_right _ _)
    -- `ρ_α > 1`: `0 ≤ q₂ ≤ 1` and `F ≠ 0`
    have hq0 : 0 ≤ cornerH θ K t := by
      by_contra hneg; push Not at hneg
      have := (hZx ht0 hneg).1
      linarith
    have hq1t : cornerH θ K t ≤ 1 := hq1 t ⟨ht0.1.le, ht0.2.le⟩
    obtain ⟨-, hFn, hFp, hFz⟩ := hLx ht0
    have hGb := armG_bounds h0 hπ hK hq0 hq1t
    have hEx' : E x = cos (δ - x) * (R - 1) := by rw [hEx, max_eq_left (by linarith)]
    rcases lt_trichotomy (armF θ K t) 0 with hF | hF | hF
    · -- the faster motion
      right
      have hRG : R ≤ -armG θ K t := by
        have := hFn hF
        rcases le_total (-armG θ K t) 0 with h | h
        · rw [max_eq_right h] at this; linarith
        · rwa [max_eq_left h] at this
      have hRgm : R ≤ gm δ x := by
        unfold gm
        rw [hcδ, hcx, hsx, le_div_iff₀ (mul_pos hs hst)]
        have := hGb.2
        nlinarith [mul_le_mul_of_nonneg_left hRG (mul_pos hs hst).le]
      refine ⟨?_, ?_⟩
      · rw [hEx']
        have := cos_le_one (δ - x)
        nlinarith
      · -- `X(x) ≥ p₁ − Z₁(t) > V_{R,1} − V_{L,1} − sec x > D − sec x`
        have hZ := hZX t ⟨ht.1.le, ht.2⟩
        rw [← hXeq t, show t - π / 2 = x by rw [htd]; ring] at hZ
        have htest := fneg_test hπ hK hg (by linarith) ht.2 hF hq0 (hlen t ht0).1
        have hZ1 : vtxP K (al θ t) 0 - sin (θ - t) < floorL K + 1 / sin t := by
          rw [← sub_lt_iff_lt_add', lt_div_iff₀ hst]
          linarith [show (vtxP K (al θ t) 0 - sin (θ - t) - floorL K) * sin t =
            (vtxP K (al θ t) 0 - sin (θ - t)) * sin t - floorL K * sin t by ring]
        rw [hcδ, hcx]
        unfold floorLen at hfl
        linarith
    · exfalso
      obtain ⟨h1', h2'⟩ := hFz hF
      linarith
    · -- the slower motion
      left
      have hRG : R ≤ armG θ K t := by
        have := hFp hF
        unfold lawPlus at this
        rcases le_or_gt (armG θ K t) 1 with h | h
        · exfalso
          have h1' : max (armG θ K t) 0 ≤ 1 := max_le h zero_le_one
          have : max (max (armG θ K t) 0) ((1 + max (armG θ K t) 0) / 2) ≤ 1 :=
            max_le h1' (by linarith)
          linarith
        · rw [max_eq_left (by linarith : (0 : ℝ) ≤ armG θ K t),
            max_eq_left (by linarith)] at this
          exact this
      have hRgp : R ≤ gp δ x := by
        unfold gp
        rw [hcδ, hcx, hsx, le_div_iff₀ (mul_pos hs hst)]
        have := hGb.1
        nlinarith [mul_le_mul_of_nonneg_left hRG (mul_pos hs hst).le]
      rw [hEx']
      exact mul_le_mul_of_nonneg_left ((sub_le_sub_right hRgp 1).trans (le_max_left _ _))
        hcosδx
  have hcore := core hδ0 hδ1 hsδ hx0 hxδ hEi hlaw
  -- the limit `t ↑ θ`
  have hbound : ∀ t ∈ Ioo u₀ θ, p 0 - (vtxP K (al θ t) 0 - sin (θ - t)) ≤
      3 * Acst δ x₀ := by
    intro t ht
    refine (hZX t ⟨ht.1.le, ht.2⟩).trans ?_
    rw [← hXeq t]
    exact hcore (t - π / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hal : Tendsto (al θ) (𝓝[<] θ) (𝓝[<] (π / 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (al θ) (𝓝 θ) (𝓝 (al θ θ)) :=
        ((continuous_id.add continuous_const).tendsto θ)
      have e : al θ θ = π / 2 := by simp only [al]; ring
      rw [e] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < θ)
      show al θ t < π / 2
      simp only [al]; linarith
  have hv := (tendsto_vtxP_left hKc hne (π / 2)).comp hal
  have hv0 : Tendsto (fun t => vtxP K (al θ t) 0) (𝓝[<] θ) (𝓝 (vtxM K (π / 2) 0)) :=
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).tendsto _).comp hv
  have hsin : Tendsto (fun t => sin (θ - t)) (𝓝[<] θ) (𝓝 0) := by
    have : Tendsto (fun t => sin (θ - t)) (𝓝 θ) (𝓝 (sin (θ - θ))) :=
      ((continuous_sin.comp (continuous_const.sub continuous_id)).tendsto θ)
    rw [sub_self, sin_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim := (tendsto_const_nhds (x := p 0)).sub (hv0.sub hsin)
  have hle : p 0 - (vtxM K (π / 2) 0 - 0) ≤ 3 * Acst δ x₀ := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hu.2] with t ht
    exact hbound t ht
  -- `v⁻_K(π/2)₁ ≤ T_{R,1}`
  have hM := vtxM_mem_edge hKc hne (π / 2)
  have hM1 : vtxM K (π / 2) 1 = 1 := by
    have := hM.2
    change ⟪vtxM K (π / 2), u (π / 2)⟫ = supportFn K (π / 2) at this
    rwa [inner_u_pi_div_two, hK.supp_top] at this
  have hMK : (!₂[vtxM K (π / 2) 0, 1] : ℝ²) ∈ K := by
    have e : vtxM K (π / 2) = !₂[vtxM K (π / 2) 0, 1] := by
      ext i; fin_cases i <;> simp [hM1]
    rw [← e]; exact hM.1
  have hTR : vtxM K (π / 2) 0 ≤ topR K := P2052.le_sliceR hKc hMK
  unfold topLen
  unfold Acst at hle
  linarith

end AngledSofa.Obtuse.PatternI.C2076
