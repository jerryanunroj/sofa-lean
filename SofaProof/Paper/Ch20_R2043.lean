import SofaProof.Obtuse.PatternI.S1911Eq1913
import SofaProof.Obtuse.PatternI.C2076Exp2023Ray
import SofaProof.Acute.Conc96Core

/-!
# Remark 20.4.3: an end atom changes the boundary value

Remark 20.4.3 states: "Suppose that the hypothesis of (a) holds but that `e_K(α(0)) = [V_R, p]`
has length `σ₀ > 0`. The lower end `V_R` is on the floor, so `f⁻(0) = 1/s` and
`F_l(0) = c/s²`, while `F` extends continuously from `(0, θ)` with
`F(0+) = F_r(0) = F_l(0) − σ₀/s = c/s² − σ₀/s`, and the `α`-height on the open interval is
`∫₀^θ sin(θ − r) ρ_α dr = 1 − σ₀ s`. A priori only `σ₀ ≤ 1/s` is known. So without the exclusion
of end atoms the boundary value `F(0+) = c/s²` of (19.5), on which all of Section 20.8 rests, is
not available."

Notation of the repository: `F = F_l = PatternI.armF` (`sF_l = q · v_α − e⁻_K(α)`),
`F_r = armFr` (`sF_r = q · v_α − e⁺_K(α)`, `C2076.E2023.sFr`), `f⁻ = Acute.armFm`,
`σ₀ = edgeLength K (al θ 0)`, `ρ_α = rhoAl θ K` (the density of `σ_K` at `α(t)`), and
`p = vtxP K (al θ 0)`, `V_R = VR K`.

* `vtxM_eq_VR`: the lower end `v⁻_K(α(0))` of the face is `V_R`, on the floor (Lemma 20.5.1
  gives `V_R ∈ e_K(α(0))`; it is the lowest point of the face). This needs only a grounded cap.
* `armFm_zero`, `armF_zero`: `f⁻(0) = 1/s` and `F_l(0) = c/s²`, for every grounded cap.
* `tendsto_armF_right`: for every compact nonempty `K`, `F(t) → F_r(0)` as `t ↓ 0` (the right
  limit of the lower face end, Theorem 2.1.3 of Baek, `tendsto_vtxM_right`).
* `armFr_zero`: `F_r(0) = F_l(0) − σ₀/s = c/s² − σ₀/s`.
* `vtxP_height`, `sigma0_le`: `p` is at height `σ₀ s`, and `σ₀ ≤ 1/s` since `p` lies below the
  top line.
* `alpha_height`: if `σ_K` is absolutely continuous on `α((0, θ))`, then
  `∫₀^θ sin(θ − r) ρ_α(r) dr = 1 − σ₀ s` (Baek's Theorem 5.2.2 in the direction `e₂`, between
  `p` and the top edge; the atom of the top edge at `π/2` carries no vertical displacement).
* `remark2043`: all of the above, for a cap with the conclusions of Theorem 20.4.2(a)
  (`Sec208Open`, which includes the continuity of `F` on `(0, θ)`), together with
  `F(0+) = c/s² ↔ σ₀ = 0`: the boundary value of (19.5) holds exactly when there is no end atom.
  `remark2043_of_thm2042a_hyp`: the same under the hypotheses of Theorem 20.4.2(a) themselves
  (`π/2 < θ ≤ θc`; via `C2076.thm2042a`).

Departures: the hypothesis `σ₀ > 0` is not needed (all identities hold for `σ₀ ≥ 0`); the last
two sentences of the remark are commentary, and their precise content is the equivalence
`F(0+) = c/s² ↔ σ₀ = 0` and the bound `σ₀ ≤ 1/s`. That no better a priori bound holds ("only")
is not formalized.
-/

noncomputable section

namespace AngledSofa.Paper.R2043

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
  C2076 C2076.Arms Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- `F_r = (f⁺ − τ)/s = (q · v_α − e⁺_K(α))/s`. -/
def armFr (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := C2076.E2023.sFr θ K t / sin θ

theorem v_al_zero_one (θ : ℝ) : v (al θ 0) 1 = sin θ := by
  simp [v, al, cos_pi_div_two_sub]

theorem vtxM_eq_VR (h1 : π / 2 < θ) (h2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    vtxM K (al θ 0) = VR K := by
  obtain ⟨-, hVR, -, -, -⟩ := lem2051 θ h1 h2 K hK hg
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h2
  have hM := vtxM_mem hK.isCompact hK.nonempty (al θ 0)
  have hy : 0 ≤ vtxM K (al θ 0) 1 := (hK.subset hM).1
  have hu : ⟪vtxM K (al θ 0) - VR K, u (al θ 0)⟫ = 0 := by
    rw [inner_sub_left, inner_vtxM_u, hVR.2, sub_self]
  have hdec := eq_smul_v_of_inner_u_eq_zero hu
  have hle : edgeMin K (al θ 0) ≤ ⟪VR K, v (al θ 0)⟫ := edgeMin_le_inner_v hK.isCompact hVR
  rw [inner_sub_left, inner_vtxM_v] at hdec
  have h1' := congrArg (fun p : ℝ² => p 1) hdec
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_al_zero_one] at h1'
  have hVy : VR K 1 = 0 := by simp [VR]
  have he : edgeMin K (al θ 0) - ⟪VR K, v (al θ 0)⟫ = 0 := by nlinarith
  rw [he, zero_smul, sub_eq_zero] at hdec
  exact hdec

theorem edgeMin_eq (h1 : π / 2 < θ) (h2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    edgeMin K (al θ 0) = ⟪VR K, v (al θ 0)⟫ := by
  rw [← inner_vtxM_v, vtxM_eq_VR h1 h2 hK hg]

theorem armF_zero (h1 : π / 2 < θ) (h2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    PatternI.armF θ K 0 = cos θ / sin θ ^ 2 := by
  have hs := sin_ne_zero_of_obtuse h1 h2
  have hc := one_add_cos_ne_zero_of_obtuse h1 h2
  obtain ⟨-, hVR, -, -, -⟩ := lem2051 θ h1 h2 K hK hg
  have hbe0 : be 0 = π / 2 := by simp [be]
  have htop := hK.supp_top
  have hd : ⟪innerC θ K 0 - VR K, v (al θ 0)⟫ = cos θ / sin θ := by
    rw [inner_v_al_eq hs, inner_sub_left, inner_sub_left, inner_innerC_u_al hs hc,
      inner_innerC_u_be hs hc, hVR.2, hbe0, htop, inner_u_pi_div_two]
    simp only [VR, vec_coord_one]
    ring
  rw [PatternI.armF, edgeMin_eq h1 h2 hK hg, ← inner_sub_left, hd]
  field_simp

theorem armFr_zero (h1 : π / 2 < θ) (h2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    armFr θ K 0 = cos θ / sin θ ^ 2 - edgeLength K (al θ 0) / sin θ := by
  have hs := sin_ne_zero_of_obtuse h1 h2
  have e := C2076.E2023.sFr_sub_sFl θ K 0
  have hF := armF_zero h1 h2 hK hg
  rw [C2076.E2023.armF_eq_sFl] at hF
  have hsFl : C2076.E2023.sFl θ K 0 = cos θ / sin θ := by
    rw [div_eq_iff hs] at hF; rw [hF]; field_simp
  rw [armFr, show C2076.E2023.sFr θ K 0 = C2076.E2023.sFl θ K 0 - edgeLength K (al θ 0) by
    linarith, hsFl]
  ring

theorem armFm_zero (h1 : π / 2 < θ) (h2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    AngledSofa.Acute.armFm θ K 0 = 1 / sin θ := by
  have hs := sin_ne_zero_of_obtuse h1 h2
  have hc := one_add_cos_ne_zero_of_obtuse h1 h2
  have hspos : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h2
  have hF := armF_zero h1 h2 hK hg
  rw [PatternI.armF, div_eq_iff hs] at hF
  have hw : ⟪wθ θ 0, v (al θ 0)⟫ = tan (θ / 2) := by
    rw [wθ_eq_u_al_add hs hc, inner_add_left, real_inner_smul_left, inner_u_v, inner_v_v]; ring
  have hq : ⟪innerC θ K 0, v (al θ 0)⟫ = ⟪outerC θ K 0, v (al θ 0)⟫ - tan (θ / 2) := by
    rw [innerC, inner_sub_left, hw]
  rw [AngledSofa.Acute.armFm, inner_sub_left, inner_vtxM_v]
  rw [hq, tan_half_eq_of_sin_ne_zero hs] at hF
  have e : cos θ / sin θ ^ 2 * sin θ = cos θ / sin θ := by field_simp
  rw [e] at hF
  have e2 : 1 / sin θ = cos θ / sin θ + (1 - cos θ) / sin θ := by field_simp; ring
  rw [e2]
  linarith

theorem tendsto_al (θ : ℝ) : Tendsto (al θ) (𝓝[>] 0) (𝓝[>] (al θ 0)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous (al θ) := by unfold al; fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show al θ 0 < al θ t
    simp only [al]; linarith

/-- `F(0+) = F_r(0)`: the left arm function has the right limit `F_r(0)` at `0`. -/
theorem tendsto_armF_right (hK : IsCompact K) (hne : K.Nonempty) :
    Tendsto (PatternI.armF θ K) (𝓝[>] 0) (𝓝 (armFr θ K 0)) := by
  have hal : Continuous (al θ) := by unfold al; fun_prop
  have hv : Continuous fun t => v (al θ t) := continuous_v.comp hal
  have h1 : Tendsto (fun t => ⟪innerC θ K t, v (al θ t)⟫) (𝓝[>] 0)
      (𝓝 ⟪innerC θ K 0, v (al θ 0)⟫) :=
    (((Conc96.continuous_innerC hK hne θ).inner hv).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => ⟪vtxM K (al θ t), v (al θ t)⟫) (𝓝[>] 0)
      (𝓝 ⟪vtxP K (al θ 0), v (al θ 0)⟫) :=
    ((tendsto_vtxM_right hK hne (al θ 0)).comp (tendsto_al θ)).inner
      ((hv.tendsto 0).mono_left nhdsWithin_le_nhds)
  have h := (h1.sub h2).div_const (sin θ)
  simp only [inner_vtxM_v, inner_vtxP_v] at h
  exact h

theorem VR_one : VR K 1 = 0 := by simp [VR]

/-- `σ₀ s ≤ 1`: the upper end `p` of the face `e_K(α(0)) = [V_R, p]` lies at height
`σ₀ s ≤ 1`. -/
theorem vtxP_height (h1 : π / 2 < θ) (h2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    vtxP K (al θ 0) 1 = edgeLength K (al θ 0) * sin θ := by
  have e := vtxP_sub_vtxM K (al θ 0)
  rw [vtxM_eq_VR h1 h2 hK hg] at e
  have := congrArg (fun p : ℝ² => p 1) e
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_al_zero_one, VR_one, sub_zero] at this
  exact this

theorem sigma0_le (h1 : π / 2 < θ) (h2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    edgeLength K (al θ 0) ≤ 1 / sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h2
  have := (hK.subset (vtxP_mem hK.isCompact hK.nonempty (al θ 0))).2
  rw [vtxP_height h1 h2 hK hg] at this
  rw [le_div_iff₀ hs]; exact this

theorem image_al_Ioo (θ : ℝ) : al θ '' Ioo 0 θ = Ioo (al θ 0) (π / 2) := by
  have e : al θ = fun t => t + (π / 2 - θ) := rfl
  rw [e, image_add_const_Ioo]
  congr 1
  ring

/-- Where `σ_K` is absolutely continuous on an open interval `S`, integrals of continuous
functions against `σ_K` over `S` are integrals against the density. -/
theorem setIntegral_sigmaK_eq {S : Set ℝ} (hS : MeasurableSet S)
    (hac : (sigmaK K).restrict S ≪ volume) (g : ℝ → ℝ) :
    ∫ x in S, g x ∂(sigmaK K) = ∫ x in S, C2076.Arms.dens K x * g x := by
  rw [← integral_toReal_rnDeriv_mul hac]
  have hae := Measure.rnDeriv_restrict (sigmaK K) volume hS
  rw [← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]
  by_cases hxS : x ∈ S
  · simp [indicator_of_mem hxS, C2076.Arms.dens]
  · simp [indicator_of_notMem hxS]

/-- **The α-height on the open interval**: `∫₀^θ sin(θ − r) ρ_α(r) dr = 1 − σ₀ s`, where
`σ₀ = |e_K(α(0))|`, if `σ_K` is absolutely continuous on `α((0, θ))`. -/
theorem alpha_height (h1 : π / 2 < θ) (h2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
    (hac : (sigmaK K).restrict (al θ '' Ioo 0 θ) ≪ volume) :
    ∫ r in (0 : ℝ)..θ, sin (θ - r) * rhoAl θ K r = 1 - edgeLength K (al θ 0) * sin θ := by
  have hKc := hK.isCompact
  have hne := hK.nonempty
  rw [image_al_Ioo] at hac
  set a := al θ 0 with ha
  have hab : a < π / 2 := by simp only [ha, al]; linarith
  set g : ℝ → ℝ := fun t => ⟪v t, u (π / 2)⟫ with hgdef
  have hg' : ∀ t, g t = cos t := fun t => by
    simp only [hgdef, inner_u_pi_div_two]; simp [v]
  have hgc : Continuous g := by
    have : g = cos := funext hg'
    rw [this]; exact continuous_cos
  -- Theorem 5.2.2 of Baek in the direction `u(π/2) = e₂`
  have I1 := inner_vtxP_sub_eq_setIntegral hKc hne (u (π / 2)) hab.le
  rw [inner_sub_left, inner_vtxP_u, hK.supp_top, inner_u_pi_div_two,
    vtxP_height h1 h2 hK hg] at I1
  -- the top edge `{π/2}` does not contribute
  have I2 : ∫ t in Ioc a (π / 2), g t ∂(sigmaK K) = ∫ t in Ioo a (π / 2), g t ∂(sigmaK K) := by
    rw [← Ioo_union_right hab, setIntegral_union (disjoint_singleton_right.2 (by simp))
      (measurableSet_singleton _)
      ((hgc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      (hgc.continuousOn.integrableOn_compact isCompact_singleton),
      integral_singleton, hg', cos_pi_div_two, smul_zero, add_zero]
  have I3 := setIntegral_sigmaK_eq measurableSet_Ioo hac g
  -- the change of variables `t = α(r)`
  have I4 : ∫ t in Ioo a (π / 2), C2076.Arms.dens K t * g t =
      ∫ r in (0 : ℝ)..θ, sin (θ - r) * rhoAl θ K r := by
    rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le hab.le]
    have e := intervalIntegral.integral_comp_add_right (fun t => C2076.Arms.dens K t * g t)
      (a := 0) (b := θ) (π / 2 - θ)
    rw [show (0 : ℝ) + (π / 2 - θ) = a by simp [ha, al], show θ + (π / 2 - θ) = π / 2 by ring]
      at e
    rw [← e]
    refine intervalIntegral.integral_congr fun r _ => ?_
    show C2076.Arms.dens K (r + (π / 2 - θ)) * g (r + (π / 2 - θ)) = _
    rw [hg', C2076.Arms.rhoAl_eq, show r + (π / 2 - θ) = π / 2 - (θ - r) by ring,
      cos_pi_div_two_sub]
    ring
  rw [← I4, ← I3, ← I2]
  linarith

/-- **Remark 20.4.3** (an end atom changes the boundary value), for a cap with the conclusions of
Theorem 20.4.2(a) (`Sec208Open`). Write `σ₀ = |e_K(α(0))|` (possibly positive). Then the lower
end of `e_K(α(0))` is `V_R`, on the floor; `f⁻(0) = 1/s` and `F_l(0) = c/s²`; `F` is continuous
on `(0, θ)` with right limit `F(0+) = F_r(0) = F_l(0) − σ₀/s = c/s² − σ₀/s` at `0`; the
`α`-height on the open interval is `∫₀^θ sin(θ − r) ρ_α dr = 1 − σ₀ s`; `σ₀ ≤ 1/s`; and
`F(0+) = c/s²` exactly when `σ₀ = 0`. -/
theorem remark2043 (h1 : π / 2 < θ) (h2 : θ < π) (hO : Sec208Open θ K) :
    vtxM K (al θ 0) = VR K ∧
    AngledSofa.Acute.armFm θ K 0 = 1 / sin θ ∧
    PatternI.armF θ K 0 = cos θ / sin θ ^ 2 ∧
    ContinuousOn (PatternI.armF θ K) (Ioo 0 θ) ∧
    Tendsto (PatternI.armF θ K) (𝓝[>] 0) (𝓝 (armFr θ K 0)) ∧
    armFr θ K 0 = PatternI.armF θ K 0 - edgeLength K (al θ 0) / sin θ ∧
    armFr θ K 0 = cos θ / sin θ ^ 2 - edgeLength K (al θ 0) / sin θ ∧
    ∫ r in (0 : ℝ)..θ, sin (θ - r) * rhoAl θ K r = 1 - edgeLength K (al θ 0) * sin θ ∧
    edgeLength K (al θ 0) ≤ 1 / sin θ ∧
    (armFr θ K 0 = cos θ / sin θ ^ 2 ↔ edgeLength K (al θ 0) = 0) := by
  have hK := hO.isCap
  have hg := hO.grounded
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h2
  have hac : (sigmaK K).restrict (al θ '' Ioo 0 θ) ≪ volume :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono subset_union_left le_rfl)).trans
      hO.ac
  have hFr := armFr_zero h1 h2 hK hg
  have hF := armF_zero h1 h2 hK hg
  refine ⟨vtxM_eq_VR h1 h2 hK hg, armFm_zero h1 h2 hK hg, hF, hO.contF,
    tendsto_armF_right hK.isCompact hK.nonempty, by rw [hFr, hF], hFr,
    alpha_height h1 h2 hK hg hac, sigma0_le h1 h2 hK hg, ?_⟩
  rw [hFr]
  constructor
  · intro h
    have : edgeLength K (al θ 0) / sin θ = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h' | h'
    · exact h'
    · exact absurd h' hs.ne'
  · intro h; rw [h, zero_div, sub_zero]

/-- **Remark 20.4.3** under the hypotheses of Theorem 20.4.2(a) itself: `π/2 < θ ≤ θc`, `K` a
grounded cap satisfying the refined law on the exposed set (the conclusion of Theorem 20.2.3
through which the hypotheses of that theorem enter, as in `Thm2042a`), and
`H¹(Γ°_K ∩ cl N(K)) = 0`. -/
theorem remark2043_of_thm2042a_hyp (h1 : π / 2 < θ) (hθc : θ ≤ θc) (hK : IsCapI θ K)
    (hg : IsGrounded K) (hexp : ExpLaw θ K)
    (hnull : Measure.hausdorffMeasure 1 (GammaO θ K ∩ closure (nicheI θ K)) = 0) :
    vtxM K (al θ 0) = VR K ∧
    AngledSofa.Acute.armFm θ K 0 = 1 / sin θ ∧
    PatternI.armF θ K 0 = cos θ / sin θ ^ 2 ∧
    ContinuousOn (PatternI.armF θ K) (Ioo 0 θ) ∧
    Tendsto (PatternI.armF θ K) (𝓝[>] 0) (𝓝 (armFr θ K 0)) ∧
    armFr θ K 0 = PatternI.armF θ K 0 - edgeLength K (al θ 0) / sin θ ∧
    armFr θ K 0 = cos θ / sin θ ^ 2 - edgeLength K (al θ 0) / sin θ ∧
    ∫ r in (0 : ℝ)..θ, sin (θ - r) * rhoAl θ K r = 1 - edgeLength K (al θ 0) * sin θ ∧
    edgeLength K (al θ 0) ≤ 1 / sin θ ∧
    (armFr θ K 0 = cos θ / sin θ ^ 2 ↔ edgeLength K (al θ 0) = 0) :=
  remark2043 h1 (hθc.trans_lt (θc_lt_θq.trans θq_lt_pi))
    (thm2042a θ h1 hθc K hK hg hexp hnull)

end AngledSofa.Paper.R2043
