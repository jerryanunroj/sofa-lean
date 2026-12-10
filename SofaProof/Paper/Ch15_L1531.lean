import SofaProof.ThreePhase.G3Mono

/-!
# Lemma 15.3.1 (Derivative of the three-phase area), as printed

On `I₃` the formal area satisfies `G₃'(θ) = −s ∫_{t₁}^{θ−t₁} F G dt < 0`. Both arms are positive
on the open core.

Here `G₃(θ) = threePhaseArea θ t₁(θ)` is the formal area (13.4) at the matching root
`t₁ = threePhaseAngle θ` of Theorem 13.6.1(a), `F = (f − τ)/s` is the normalized arm
(`f = threePhaseArm θ t₁`, `τ = tan(θ/2)`) and `G(t) = F(θ − t)` the reflected arm, so that on
the core `[t₁, θ − t₁]` the pair `(F, G)` is the solution of the middle equations of
Lemma 13.4.2.

The earlier forms (`ThreePhaseMatch.hasDerivAt_G3`, `FG_pos`) need `κ₃² ≠ 0`, i.e.
`θ ≠ 2π/3`, because they use the closed form of `F` with the factor `1/(2d)`. Here the arm is
written as `F(ξ) = [(b/s)(C₂(h) − C₂(ξ)) + S₁(h) + S₁(ξ)] / (2 D(h))` (`armU`), valid for all
`θ ∈ (π/2, π)` (`armF_eq`), and the identity at `θ = 2π/3` follows from the other angles by
continuity of `G₃` and of the right side (the printed proof uses real analyticity and the identity
theorem for the same purpose). The result holds on all of `(π/2, π) ⊇ I₃`, with a two-sided
derivative.

## Main results

* `L1531.armF`, `L1531.armG`: the arms `F`, `G`.
* `L1531.lemma_15_3_1_obtuse`: the statement for every `θ ∈ (π/2, π)`.
* `L1531.lemma_15_3_1`: **Lemma 15.3.1**, on `I₃`.
-/

noncomputable section

namespace AngledSofa.ThreePhaseMatch.L1531

open Real Set Filter Topology MeasureTheory

/-- The normalized arm `F = (f − τ)/s` at the matching root. -/
def armF (θ t : ℝ) : ℝ := (threePhaseArm θ (threePhaseAngle θ) t - tan (θ / 2)) / sin θ

/-- The reflected arm `G(t) = F(θ − t)`. -/
def armG (θ t : ℝ) : ℝ := armF θ (θ - t)

/-- The middle arm in local time `ξ = t − θ/2`:
`F(ξ) = [(b/s)(C₂(h) − C₂(ξ)) + S₁(h) + S₁(ξ)] / (2 D(h))`, `h = θ/2 − t₁`. -/
def armU (θ ξ : ℝ) : ℝ :=
  (bb θ / sin θ * (C₂ θ (hc θ) - C₂ θ ξ) + S₁ θ (hc θ) + S₁ θ ξ) / (2 * Dm θ (hc θ))

/-- `∫_{-h}^{h} F(ξ) F(−ξ) dξ`. -/
def coreFG (θ : ℝ) : ℝ := ∫ ξ in (-hc θ)..(hc θ), armU θ ξ * armU θ (-ξ)

theorem continuous_C₂ (θ : ℝ) : Continuous (C₂ θ) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_C₂ θ x).continuousAt

theorem continuous_armU_mul (θ : ℝ) : Continuous fun ξ => armU θ ξ * armU θ (-ξ) := by
  have h1 := continuous_C₂ θ
  have h2 := continuous_S₁ θ
  unfold armU
  fun_prop

/-- Joint continuity of `armU` on `(π/2, π) × ℝ`. -/
theorem continuous_armU_obt : Continuous fun p : Obt × ℝ => armU (p.1 : ℝ) p.2 := by
  have hx : Continuous fun p : Obt × ℝ => ((p.1 : Obt) : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hhc : Continuous fun p : Obt × ℝ => hc (p.1 : ℝ) := continuous_hc_obt.comp continuous_fst
  have hC₂h : Continuous fun p : Obt × ℝ => C₂ (p.1 : ℝ) (hc (p.1 : ℝ)) :=
    continuous_C₂_obt.comp (continuous_fst.prodMk hhc)
  have hS₁h : Continuous fun p : Obt × ℝ => S₁ (p.1 : ℝ) (hc (p.1 : ℝ)) :=
    continuous_S₁_obt₂.comp (continuous_fst.prodMk hhc)
  have hC₀h : Continuous fun p : Obt × ℝ => C₀ (p.1 : ℝ) (hc (p.1 : ℝ)) :=
    continuous_C₀hc_obt.comp continuous_fst
  have hC₂ : Continuous fun p : Obt × ℝ => C₂ (p.1 : ℝ) p.2 := continuous_C₂_obt
  have hS₁ : Continuous fun p : Obt × ℝ => S₁ (p.1 : ℝ) p.2 := continuous_S₁_obt₂
  have hs : Continuous fun p : Obt × ℝ => sin ((p.1 : Obt) : ℝ) := continuous_sin.comp hx
  have hbb : Continuous fun p : Obt × ℝ => bb ((p.1 : Obt) : ℝ) := by unfold bb; fun_prop
  have hdd : Continuous fun p : Obt × ℝ => dd ((p.1 : Obt) : ℝ) := by unfold dd; fun_prop
  have hD : Continuous fun p : Obt × ℝ => Dm (p.1 : ℝ) (hc (p.1 : ℝ)) := by
    unfold Dm; exact (hs.mul hC₀h).add (hdd.mul hS₁h)
  unfold armU
  refine Continuous.div ?_ (continuous_const.mul hD) fun p => ?_
  · exact (((hbb.div hs fun p => (sin_pos_obt p.1).ne').mul (hC₂h.sub hC₂)).add hS₁h).add hS₁
  · exact mul_ne_zero two_ne_zero (Dm_hc_pos p.1.2.1 p.1.2.2).ne'

/-- `coreFG` is continuous on `(π/2, π)`. -/
theorem continuousOn_coreFG : ContinuousOn coreFG (Ioo (π / 2) π) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hf : Continuous fun p : Obt × ℝ => armU (p.1 : ℝ) p.2 * armU (p.1 : ℝ) (-p.2) :=
    continuous_armU_obt.mul (continuous_armU_obt.comp (continuous_fst.prodMk continuous_snd.neg))
  have hfun : (Ioo (π / 2) π).domRestrict coreFG = fun x : Obt =>
      (∫ ξ in (0 : ℝ)..(hc (x : ℝ)), armU (x : ℝ) ξ * armU (x : ℝ) (-ξ)) -
        ∫ ξ in (0 : ℝ)..(-hc (x : ℝ)), armU (x : ℝ) ξ * armU (x : ℝ) (-ξ) := by
    funext x
    simp only [domRestrict_apply, coreFG]
    rw [intervalIntegral.integral_interval_sub_left
      ((continuous_armU_mul _).intervalIntegrable _ _) ((continuous_armU_mul _).intervalIntegrable _ _)]
  rw [hfun]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (x : Obt) (ξ : ℝ) => armU (x : ℝ) ξ * armU (x : ℝ) (-ξ)) hf continuous_hc_obt).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (x : Obt) (ξ : ℝ) => armU (x : ℝ) ξ * armU (x : ℝ) (-ξ)) hf continuous_hc_obt.neg)

section Obtuse

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

/-- The spec's middle arm in normalized form. -/
theorem armMiddle_eq (ξ : ℝ) :
    (armMiddle θ (hc θ) (P2c θ) ξ - tan (θ / 2)) / sin θ = armU θ ξ := by
  have hs := sin_pos' hθ1 hθ2
  have hD := Dm_hc_pos hθ1 hθ2
  have hC := C₀_hc_pos hθ1 hθ2
  have hc5 : cos θ - 1 / 2 ≠ 0 := by have := cos_neg' hθ1 hθ2; intro h; linarith
  have eP := P2c_eq hθ1 hθ2
  have eK0 : K₀ θ = (cos θ - 1 / 2) / (2 * sin θ) - kappa3Sq θ * tan (θ / 2) := by
    linarith [K_tan_add_K₀ hθ1 hθ2]
  have eC := kappa3Sq_mul_C₂ θ (hc θ)
  have eKs := kappa3Sq_mul θ hs.ne'
  have hc6 : -1 + cos θ * 2 ≠ 0 := by intro h; apply hc5; linarith
  have hc7 : 2 * cos θ - 1 ≠ 0 := by intro h; apply hc5; linarith
  unfold armU bb
  set P := P2c θ
  set h := hc θ
  set D := Dm θ h with hDdef
  set C := C₀ θ h
  set C2 := C₂ θ h
  set S := S₁ θ h
  set τ := tan (θ / 2)
  set K := kappa3Sq θ
  set K0 := K₀ θ
  have eD : D = sin θ * C + (-cos θ - 1 / 2) * S := rfl
  -- the coefficient of `C₂(ξ)` and `S₁(ξ)`
  have hX : K * P + K0 = -((1 / 2 - cos θ) * C / (2 * D)) := by
    have e : K * P + K0 + (1 / 2 - cos θ) * C / (2 * D) =
        (K * sin θ ^ 2 * S + (cos θ - 1 / 2) * D + (1 / 2 - cos θ) * sin θ * C) /
          (2 * sin θ * D) := by
      rw [eP, eK0]; field_simp; ring
    have e0 : K * sin θ ^ 2 * S + (cos θ - 1 / 2) * D + (1 / 2 - cos θ) * sin θ * C = 0 := by
      linear_combination S * eKs + (cos θ - 1 / 2) * eD
    rw [e0, zero_div] at e
    linarith
  -- the constant term
  have hY : (P - K0 * C2) / C - τ = ((1 / 2 - cos θ) * C2 + sin θ * S) / (2 * D) := by
    have e : (P - K0 * C2) / C - τ - ((1 / 2 - cos θ) * C2 + sin θ * S) / (2 * D) =
        (sin θ ^ 2 * S - C2 * (cos θ - 1 / 2) * D -
          sin θ * C * ((1 / 2 - cos θ) * C2 + sin θ * S) - 2 * sin θ * D * τ * (C - 1 - K * C2)) /
          (2 * sin θ * D * C) := by
      rw [eP, eK0]; field_simp; ring
    have e0 : sin θ ^ 2 * S - C2 * (cos θ - 1 / 2) * D -
        sin θ * C * ((1 / 2 - cos θ) * C2 + sin θ * S) - 2 * sin θ * D * τ * (C - 1 - K * C2) =
        0 := by
      have eC' : C = 1 + K * C2 := by linarith
      rw [eC', eD, eC']
      linear_combination (-(S * C2)) * eKs
    rw [e0, zero_div] at e
    linarith
  have e1 : (armMiddle θ h P ξ - τ) / sin θ =
      ((P - K0 * C2) / C - τ + (K * P + K0) / C * C₂ θ ξ +
        sin θ * ((K * P + K0) / C) / (cos θ - 1 / 2) * S₁ θ ξ) / sin θ := by
    unfold armMiddle; ring
  rw [e1, hX, hY]
  field_simp
  ring

theorem t₁_mem : 0 < threePhaseAngle θ ∧ threePhaseAngle θ < θ / 2 :=
  ((spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)).1

/-- On the core `(t₁, θ − t₁]`, `F(t) = armU(t − θ/2)`. -/
theorem armF_eq {t : ℝ} (ht : t ∈ Ioc (threePhaseAngle θ) (θ - threePhaseAngle θ)) :
    armF θ t = armU θ (t - θ / 2) := by
  rw [← armMiddle_eq hθ1 hθ2]
  unfold armF threePhaseArm
  rw [if_neg (not_le.2 ht.1), if_pos ht.2]
  rfl

/-- On the core `[t₁, θ − t₁)`, `G(t) = armU(−(t − θ/2))`. -/
theorem armG_eq {t : ℝ} (ht : t ∈ Ico (threePhaseAngle θ) (θ - threePhaseAngle θ)) :
    armG θ t = armU θ (-(t - θ / 2)) := by
  unfold armG
  rw [armF_eq hθ1 hθ2 ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  congr 1; ring

omit hθ1 hθ2 in
theorem C₂_neg (ξ : ℝ) : C₂ θ (-ξ) = C₂ θ ξ := by
  unfold C₂
  have := intervalIntegral.integral_comp_neg (a := 0) (b := ξ) (fun x => S₁ θ x)
  simp only [neg_zero] at this
  rw [intervalIntegral.integral_symm, ← this]
  have e : ∀ x, S₁ θ (-x) = -S₁ θ x := S₁_neg' θ
  simp only [e, intervalIntegral.integral_neg, neg_neg]

/-- `C₂` is nondecreasing in `|ξ|` on the core: `C₂(ξ) ≤ C₂(h)` for `|ξ| ≤ h`. -/
theorem C₂_le_hc {ξ : ℝ} (hξ : ξ ∈ Icc (-hc θ) (hc θ)) : C₂ θ ξ ≤ C₂ θ (hc θ) := by
  have hs := sin_pos' hθ1 hθ2
  have hlt := hc_lt hθ1 hθ2
  have hm : MonotoneOn (C₂ θ) (Icc 0 (hc θ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hasDerivAt_C₂ θ x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_C₂ θ x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_C₂ θ x).deriv]
    exact S₁_nonneg hs.ne' hx.1.le (by linarith [hx.2, pi_pos])
  have ha : |ξ| ∈ Icc 0 (hc θ) := ⟨abs_nonneg _, abs_le.2 ⟨hξ.1, hξ.2⟩⟩
  have e : C₂ θ ξ = C₂ θ |ξ| := by
    rcases le_total 0 ξ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, C₂_neg]
  rw [e]
  exact hm ha ⟨(hc_pos hθ1 hθ2).le, le_rfl⟩ ha.2

/-- **The arm is positive on the open core**: `F(ξ) > 0` for `|ξ| < h`. -/
theorem armU_pos {ξ : ℝ} (hξ : ξ ∈ Ioo (-hc θ) (hc θ)) : 0 < armU θ ξ := by
  have hs := sin_pos' hθ1 hθ2
  have hD := Dm_hc_pos hθ1 hθ2
  have hb : 0 < bb θ := by unfold bb; linarith [cos_neg' hθ1 hθ2]
  have hmem : -ξ ∈ Icc (-hc θ) (hc θ) := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  have hhc : hc θ ∈ Icc (-hc θ) (hc θ) := ⟨by linarith [hc_pos hθ1 hθ2], le_rfl⟩
  have hS : S₁ θ (-ξ) < S₁ θ (hc θ) :=
    S₁_strictMonoOn hθ1 hθ2 hmem hhc (by linarith [hξ.1])
  rw [S₁_neg'] at hS
  have hC := C₂_le_hc hθ1 hθ2 (Ioo_subset_Icc_self hξ)
  have : 0 ≤ bb θ / sin θ * (C₂ θ (hc θ) - C₂ θ ξ) :=
    mul_nonneg (div_pos hb hs).le (by linarith)
  unfold armU
  apply div_pos _ (by positivity)
  linarith

theorem coreFG_pos : 0 < coreFG θ := by
  have hpos := hc_pos hθ1 hθ2
  unfold coreFG
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (continuous_armU_mul θ).intervalIntegrable _ _
  · intro x hx
    have hx' : -x ∈ Ioo (-hc θ) (hc θ) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact mul_pos (armU_pos hθ1 hθ2 hx) (armU_pos hθ1 hθ2 hx')
  · linarith

/-- Off `θ = 2π/3` (`d ≠ 0`), `armU` is the closed form `Fc` of `G3Mono.lean`. -/
theorem armU_eq_Fc (hd : dd θ ≠ 0) (ξ : ℝ) : armU θ ξ = Fc θ ξ := by
  have hs := sin_pos' hθ1 hθ2
  have hD := Dm_hc_pos hθ1 hθ2
  have eh := kappa3Sq_mul_C₂ θ (hc θ)
  have eξ := kappa3Sq_mul_C₂ θ ξ
  have hKd : kappa3Sq θ * sin θ ^ 2 = bb θ * dd θ := by
    rw [kappa3Sq_mul θ hs.ne']; unfold bb dd; ring
  have key : ∀ D C0h C0x C2h C2x S1h S1x K b d s : ℝ, D ≠ 0 → d ≠ 0 → s ≠ 0 →
      D = s * C0h + d * S1h → K * C2h = C0h - 1 → K * C2x = C0x - 1 → K * s ^ 2 = b * d →
      (b / s * (C2h - C2x) + S1h + S1x) / (2 * D) =
        1 / (2 * d) - s * C0x / (2 * d * D) + S1x / (2 * D) := by
    intro D C0h C0x C2h C2x S1h S1x K b d s hD0 hd0 hs0 eD e1 e2 e3
    have e : (b / s * (C2h - C2x) + S1h + S1x) / (2 * D) -
        (1 / (2 * d) - s * C0x / (2 * d * D) + S1x / (2 * D)) =
        (b * d * (C2h - C2x) + s * d * S1h - s * D + s ^ 2 * C0x) / (2 * d * D * s) := by
      field_simp; ring
    have e0 : b * d * (C2h - C2x) + s * d * S1h - s * D + s ^ 2 * C0x = 0 := by
      rw [eD]; linear_combination (-(C2h - C2x)) * e3 + s ^ 2 * e1 - s ^ 2 * e2
    rw [e0, zero_div] at e
    linarith
  exact key _ _ _ _ _ _ _ _ _ _ _ hD.ne' hd hs.ne' rfl eh eξ hKd

/-- The integral of `F G` over the core, in local time. -/
theorem integral_armF_armG :
    ∫ t in (threePhaseAngle θ)..(θ - threePhaseAngle θ), armF θ t * armG θ t = coreFG θ := by
  obtain ⟨h1, h2⟩ := t₁_mem hθ1 hθ2
  have hle : threePhaseAngle θ ≤ θ - threePhaseAngle θ := by linarith
  have e : ∫ t in (threePhaseAngle θ)..(θ - threePhaseAngle θ), armF θ t * armG θ t =
      ∫ t in (threePhaseAngle θ)..(θ - threePhaseAngle θ),
        armU θ (t - θ / 2) * armU θ (-(t - θ / 2)) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [armF_eq hθ1 hθ2 ⟨ht.1, ht.2.le⟩, armG_eq hθ1 hθ2 ⟨ht.1.le, ht.2⟩]
  rw [e, intervalIntegral.integral_comp_sub_right (fun x => armU θ x * armU θ (-x))]
  unfold coreFG hc
  congr 1 <;> ring

/-- The derivative identity off `θ = 2π/3` (from `ThreePhaseMatch.hasDerivAt_G3`). -/
theorem hasDerivAt_G3_ne (hne : θ ≠ 2 * π / 3) :
    HasDerivAt G3 (-sin θ * coreFG θ) θ := by
  have hK := kappa3Sq_ne_of_ne hθ1 hθ2 hne
  have hd := dd_ne hθ1 hθ2 hK
  have e : coreFG θ = FG θ (threePhaseAngle θ) := by
    rw [← integral_Fc_mul hθ1 hθ2 hK, coreFG]
    congr 1; funext ξ
    rw [armU_eq_Fc hθ1 hθ2 hd, armU_eq_Fc hθ1 hθ2 hd]
  rw [e]
  exact hasDerivAt_G3 hθ1 hθ2 hK

end Obtuse

/-- The derivative identity at every `θ ∈ (π/2, π)`, including `θ = 2π/3`. -/
theorem hasDerivAt_G3_all {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) :
    HasDerivAt G3 (-sin θ * coreFG θ) θ := by
  by_cases hne : θ ≠ 2 * π / 3
  · exact hasDerivAt_G3_ne hθ1 hθ2 hne
  push Not at hne
  subst hne
  set a := 2 * π / 3
  have hmem : a ∈ Ioo (π / 2) π := ⟨hθ1, hθ2⟩
  have hg : ContinuousAt (fun x => -sin x * coreFG x) a :=
    (continuous_sin.continuousAt.neg).mul
      (continuousOn_coreFG.continuousAt (isOpen_Ioo.mem_nhds hmem))
  have hG : ContinuousAt G3 a := continuousOn_G3.continuousAt (isOpen_Ioo.mem_nhds hmem)
  have hder : ∀ x ∈ Ioo (π / 2) π, x ≠ a → HasDerivAt G3 (-sin x * coreFG x) x :=
    fun x hx hxa => hasDerivAt_G3_ne hx.1 hx.2 hxa
  have hR : HasDerivWithinAt G3 (-sin a * coreFG a) (Ici a) a := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo a π)
      (fun x hx => (hder x ⟨hθ1.trans hx.1, hx.2⟩ hx.1.ne').differentiableAt.differentiableWithinAt)
      hG.continuousWithinAt (Ioo_mem_nhdsGT hθ2) ?_
    refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hθ2] with x hx
    exact (hder x ⟨hθ1.trans hx.1, hx.2⟩ hx.1.ne').deriv.symm
  have hL : HasDerivWithinAt G3 (-sin a * coreFG a) (Iic a) a := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (π / 2) a)
      (fun x hx => (hder x ⟨hx.1, hx.2.trans hθ2⟩ hx.2.ne).differentiableAt.differentiableWithinAt)
      hG.continuousWithinAt (Ioo_mem_nhdsLT hθ1) ?_
    refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hθ1] with x hx
    exact (hder x ⟨hx.1, hx.2.trans hθ2⟩ hx.2.ne).deriv.symm
  have := hL.union hR
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- **Lemma 15.3.1** for every `θ ∈ (π/2, π)`: `G₃'(θ) = −s ∫_{t₁}^{θ−t₁} F G dt < 0`, and
`F, G > 0` on the open core `(t₁, θ − t₁)`. -/
theorem lemma_15_3_1_obtuse {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) :
    HasDerivAt G3 (-sin θ * ∫ t in (threePhaseAngle θ)..(θ - threePhaseAngle θ),
      armF θ t * armG θ t) θ ∧
    -sin θ * (∫ t in (threePhaseAngle θ)..(θ - threePhaseAngle θ), armF θ t * armG θ t) < 0 ∧
    ∀ t ∈ Ioo (threePhaseAngle θ) (θ - threePhaseAngle θ), 0 < armF θ t ∧ 0 < armG θ t := by
  have hs := sin_pos' hθ1 hθ2
  rw [integral_armF_armG hθ1 hθ2]
  refine ⟨hasDerivAt_G3_all hθ1 hθ2, by nlinarith [coreFG_pos hθ1 hθ2], fun t ht => ?_⟩
  have hξ : t - θ / 2 ∈ Ioo (-hc θ) (hc θ) := by
    unfold hc; constructor <;> linarith [ht.1, ht.2]
  have hξ' : -(t - θ / 2) ∈ Ioo (-hc θ) (hc θ) := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  rw [armF_eq hθ1 hθ2 ⟨ht.1, ht.2.le⟩, armG_eq hθ1 hθ2 ⟨ht.1.le, ht.2⟩]
  exact ⟨armU_pos hθ1 hθ2 hξ, armU_pos hθ1 hθ2 hξ'⟩

/-- **Lemma 15.3.1 (Derivative of the three-phase area).** On `I₃` the formal area satisfies
`G₃'(θ) = −s ∫_{t₁}^{θ−t₁} F G dt < 0`, where `F = (f − τ)/s` and `G(t) = F(θ − t)` are the
normalized arms at the matching root `t₁`. Both arms are positive on the open core
`(t₁, θ − t₁)`. -/
theorem lemma_15_3_1 {θ : ℝ} (hθ : θ ∈ threePhaseRange) :
    HasDerivAt G3 (-sin θ * ∫ t in (threePhaseAngle θ)..(θ - threePhaseAngle θ),
      armF θ t * armG θ t) θ ∧
    -sin θ * (∫ t in (threePhaseAngle θ)..(θ - threePhaseAngle θ), armF θ t * armG θ t) < 0 ∧
    ∀ t ∈ Ioo (threePhaseAngle θ) (θ - threePhaseAngle θ), 0 < armF θ t ∧ 0 < armG θ t := by
  obtain ⟨h1, h2, -⟩ := mem_range_bounds hθ
  exact lemma_15_3_1_obtuse h1 h2


end AngledSofa.ThreePhaseMatch.L1531
