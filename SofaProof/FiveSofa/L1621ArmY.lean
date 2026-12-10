import SofaProof.FiveSofa.L1621Arm

/-!
# The θ-derivative of the reflected arm and of the moments at fixed lengths

The reflected arm `Y = Yf θ u v` of the obtuse system (no cut on `[0, L]`) satisfies
`Y' = -kY - (1 + X)/(2s)` (Lean's `k = cos θ/sin θ`; this is `Y' = 𝗄Y - r(1 + X)/2`). Its
θ-partial `dYθ` at fixed `(u, v, x)` solves the variational equation
`(∂θY)' = -k ∂θY + Y/s² - ∂θX/(2s) + (1 + X) cos θ/(2s²)` with `∂θY(0) = 0`
(`hasDerivAt_dYθ_x`, `dYθ_zero`). The θ-partials of the two moments are the corresponding
moments of `∂θY` (`hasDerivAt_MIw_θ`, `hasDerivAt_MRw_θ`).
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set Filter Topology Metric AngledSofa.FivePhase AngledSofa.ObtuseFive

local notation "E3" => ℝ × ℝ × ℝ

/-- The equation of the reflected arm, `Y' = 𝗄Y - r(1 + X)/2`. -/
theorem hasDerivAt_Yf_x {θ : ℝ} (hs : sin θ ≠ 0) (u v x : ℝ) :
    HasDerivAt (Yf θ u v)
      (-(cos θ / sin θ) * Yf θ u v x - (1 + Xf θ u x) / (2 * sin θ)) x := by
  have h := ((hasDerivAt_gw θ u v x).sub_const (tan (θ / 2))).div_const (sin θ)
  refine h.congr_deriv ?_
  have e : -(cos θ / sin θ) * Yf θ u v x - (1 + Xf θ u x) / (2 * sin θ) =
      (-(cos θ / sin θ) * gw θ u v x +
        (1 / 2 - tan (θ / 2) / (2 * sin θ) - fw θ u x / (2 * sin θ))) / sin θ +
      (tan (θ / 2) * (1 + cos θ) - sin θ) / sin θ ^ 2 := by
    simp only [Yf, Xf]
    field_simp
    ring
  rw [e, tau_one_add_cos hs, sub_self, zero_div, add_zero]

theorem continuous_gw' (θ u v : ℝ) : Continuous (gw θ u v) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gw θ u v x).continuousAt

theorem continuous_Yf (θ u v : ℝ) : Continuous (Yf θ u v) :=
  ((continuous_gw' θ u v).sub continuous_const).div_const _

theorem Yf_zero {θ : ℝ} (hs : sin θ ≠ 0) (u v : ℝ) : Yf θ u v 0 = v := by
  simp only [Yf]
  rw [show gw θ u v 0 = tan (θ / 2) + sin θ * v from linODE_self _ _ _ _]
  field_simp; ring

/-- The reflected arm is `C¹` in `(θ, x)`. -/
theorem cdYf (u v : ℝ) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Yf q.1 u v q.2) (AngW ×ˢ univ) := by
  have hW : ∀ q ∈ AngW ×ˢ (univ : Set ℝ), q.1 ∈ AngW := fun q hq => hq.1
  exact ((cdθ_gw isOpen_AngW2 contDiffOn_fst hW contDiffOn_const contDiffOn_const
    contDiffOn_snd).sub (cd_tan_half contDiffOn_fst hW)).div (cd_sin contDiffOn_fst)
    fun q hq => (sin_pos_W (hW q hq)).ne'

theorem hasDerivAt_Yf_θ' {θ : ℝ} (hθ : θ ∈ AngW) (u v y : ℝ) :
    HasDerivAt (fun t => Yf t u v y)
      (fderiv ℝ (fun q : ℝ × ℝ => Yf q.1 u v q.2) (θ, y) (1, 0)) θ := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => Yf q.1 u v q.2) (θ, y) :=
    ((cdYf u v).contDiffAt (isOpen_AngW2.mem_nhds ⟨hθ, trivial⟩)).differentiableAt
      (by norm_num)
  exact hd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_line_fst θ y)

theorem hasDerivAt_Yf_θ {θ : ℝ} (hθ : θ ∈ AngW) (u v y : ℝ) :
    HasDerivAt (fun t => Yf t u v y) (dYθ θ u v y) θ := by
  have h := hasDerivAt_Yf_θ' hθ u v y
  rw [dYθ, h.deriv]; exact h

theorem continuousOn_dYθ (u v : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => dYθ q.1 u v q.2) (AngW ×ˢ univ) := by
  have h1 := (cdYf u v).continuousOn_fderiv_of_isOpen isOpen_AngW2 le_rfl
  have h2 : ContinuousOn (fun q : ℝ × ℝ =>
      fderiv ℝ (fun q : ℝ × ℝ => Yf q.1 u v q.2) q (1, 0)) (AngW ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp_continuousOn h1
  refine h2.congr fun q hq => ?_
  simp only [dYθ, (hasDerivAt_Yf_θ' hq.1 u v q.2).deriv]

/-- The integrand of `Y(x) = v + ∫₀^x (-kY - (1 + X)/(2s))` and its θ-derivative. -/
def FY (u v θ y : ℝ) : ℝ := -(cos θ / sin θ) * Yf θ u v y - (1 + Xf θ u y) / (2 * sin θ)

def FY' (u v θ y : ℝ) : ℝ :=
  -(cos θ / sin θ) * dYθ θ u v y + Yf θ u v y / sin θ ^ 2 - dXθ θ u y / (2 * sin θ) +
    (1 + Xf θ u y) * cos θ / (2 * sin θ ^ 2)

theorem hasDerivAt_FY {θ : ℝ} (hθ : θ ∈ AngW) (u v y : ℝ) :
    HasDerivAt (fun t => FY u v t y) (FY' u v θ y) θ := by
  have hs := (sin_pos_W hθ).ne'
  have h2 : HasDerivAt (fun t => 2 * sin t) (2 * cos θ) θ := (hasDerivAt_sin θ).const_mul 2
  have hk : HasDerivAt (fun t => -(cos t / sin t)) (-(-(1 / sin θ ^ 2))) θ :=
    (hasDerivAt_cot hs).neg
  have h := (hk.mul (hasDerivAt_Yf_θ hθ u v y)).sub
    (((hasDerivAt_Xf_θ hθ u y).const_add 1).div h2 (mul_ne_zero two_ne_zero hs))
  refine h.congr_deriv ?_
  simp only [FY']
  field_simp
  ring

theorem continuousOn_FY' (u v : ℝ) :
    ContinuousOn (Function.uncurry (FY' u v)) (AngW ×ˢ univ) := by
  have hs : ∀ q ∈ AngW ×ˢ (univ : Set ℝ), sin q.1 ^ 2 ≠ 0 := fun q hq =>
    pow_ne_zero _ (sin_pos_W hq.1).ne'
  have hs1 : ∀ q ∈ AngW ×ˢ (univ : Set ℝ), sin q.1 ≠ 0 := fun q hq => (sin_pos_W hq.1).ne'
  have hs2 : ∀ q ∈ AngW ×ˢ (univ : Set ℝ), 2 * sin q.1 ≠ 0 := fun q hq =>
    mul_ne_zero two_ne_zero (sin_pos_W hq.1).ne'
  have hs3 : ∀ q ∈ AngW ×ˢ (univ : Set ℝ), 2 * sin q.1 ^ 2 ≠ 0 := fun q hq =>
    mul_ne_zero two_ne_zero (pow_ne_zero _ (sin_pos_W hq.1).ne')
  have hc : ContinuousOn (fun q : ℝ × ℝ => cos q.1) (AngW ×ˢ univ) :=
    (continuous_cos.comp continuous_fst).continuousOn
  have hsn : ContinuousOn (fun q : ℝ × ℝ => sin q.1) (AngW ×ˢ univ) :=
    (continuous_sin.comp continuous_fst).continuousOn
  have hYc : ContinuousOn (fun q : ℝ × ℝ => Yf q.1 u v q.2) (AngW ×ˢ univ) :=
    (cdYf u v).continuousOn
  have e : Function.uncurry (FY' u v) = fun q : ℝ × ℝ =>
      -(cos q.1 / sin q.1) * dYθ q.1 u v q.2 + Yf q.1 u v q.2 / sin q.1 ^ 2 -
        dXθ q.1 u q.2 / (2 * sin q.1) + (1 + Xf q.1 u q.2) * cos q.1 / (2 * sin q.1 ^ 2) := by
    funext q; rfl
  rw [e]
  exact ((((hc.div hsn hs1).neg.mul (continuousOn_dYθ u v)).add (hYc.div (hsn.pow 2) hs)).sub
    ((continuousOn_dXθ u).div (continuousOn_const.mul hsn) hs2)).add
    (((continuousOn_const.add (continuousOn_Xf2 u)).mul hc).div
      (continuousOn_const.mul (hsn.pow 2)) hs3)

theorem continuous_FY {θ u v : ℝ} : Continuous (FY u v θ) := by
  unfold FY
  exact (continuous_const.mul (continuous_Yf θ u v)).sub
    ((continuous_const.add (continuous_Xf θ u)).div_const _)

theorem Yf_eq_integral {θ : ℝ} (hs : sin θ ≠ 0) (u v x : ℝ) :
    Yf θ u v x = v + ∫ y in (0 : ℝ)..x, FY u v θ y := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Yf θ u v) (f' := FY u v θ)
    (a := 0) (b := x) (fun y _ => hasDerivAt_Yf_x hs u v y)
    (continuous_FY.intervalIntegrable _ _)
  rw [h, Yf_zero hs]
  ring

/-- **The variational equation for `Y`, integral form.** -/
theorem dYθ_eq_integral {θ : ℝ} (hθ : θ ∈ AngW) (u v x : ℝ) :
    dYθ θ u v x = ∫ y in (0 : ℝ)..x, FY' u v θ y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_AngW θ hθ
  have hI := l1621_hasDerivAt_param (F := FY u v) (F' := FY' u v) (a := 0) (b := x) hε
    (fun t ht y => hasDerivAt_FY (hball ht) u v y) (fun t _ => continuous_FY)
    ((continuousOn_FY' u v).mono fun q hq => ⟨hball hq.1, trivial⟩)
  have hI' := hI.const_add v
  have hev : (fun t => v + ∫ y in (0 : ℝ)..x, FY u v t y) =ᶠ[𝓝 θ] fun t => Yf t u v x := by
    filter_upwards [isOpen_AngW.mem_nhds hθ] with t ht
    exact (Yf_eq_integral (sin_pos_W ht).ne' u v x).symm
  exact ((hI'.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_Yf_θ hθ u v x)).symm

theorem dYθ_zero {θ : ℝ} (hθ : θ ∈ AngW) (u v : ℝ) : dYθ θ u v 0 = 0 := by
  rw [dYθ_eq_integral hθ, intervalIntegral.integral_same]

theorem continuous_FY' {θ : ℝ} (hθ : θ ∈ AngW) (u v : ℝ) : Continuous (FY' u v θ) := by
  have h := (continuousOn_FY' u v).comp (continuousOn_const.prodMk continuousOn_id)
    (fun y (_ : y ∈ univ) => (⟨hθ, trivial⟩ : (θ, y) ∈ AngW ×ˢ (univ : Set ℝ)))
  simpa [continuousOn_univ, Function.comp_def] using h

/-- **The variational equation for `Y`**:
`(∂θY)' = -k ∂θY + Y/s² - ∂θX/(2s) + (1 + X) cos θ/(2s²)`. -/
theorem hasDerivAt_dYθ_x {θ : ℝ} (hθ : θ ∈ AngW) (u v x : ℝ) :
    HasDerivAt (dYθ θ u v)
      (-(cos θ / sin θ) * dYθ θ u v x + Yf θ u v x / sin θ ^ 2 - dXθ θ u x / (2 * sin θ) +
        (1 + Xf θ u x) * cos θ / (2 * sin θ ^ 2)) x := by
  have hc := continuous_FY' hθ u v
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have e : dYθ θ u v = fun x => ∫ y in (0 : ℝ)..x, FY' u v θ y :=
    funext (dYθ_eq_integral hθ u v)
  have h' : HasDerivAt (dYθ θ u v) (FY' u v θ x) x := by rw [e]; exact h
  exact h'

theorem continuous_dYθ {θ : ℝ} (hθ : θ ∈ AngW) (u v : ℝ) : Continuous (dYθ θ u v) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_dYθ_x hθ u v x).continuousAt

/-! ### The moments -/

theorem continuousOn_Yf2 (u v : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => Yf q.1 u v q.2) (AngW ×ˢ univ) := (cdYf u v).continuousOn

/-- The θ-partial of the sine moment: `∂θ ∫₀^L (Y - 1) sin = ∫₀^L ∂θY sin`. -/
theorem hasDerivAt_MIw_θ {θ : ℝ} (hθ : θ ∈ AngW) (w : E3) :
    HasDerivAt (fun t => MIw t w) (∫ x in (0 : ℝ)..w.1, dYθ θ w.2.1 w.2.2 x * sin x) θ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_AngW θ hθ
  have hc : ContinuousOn (Function.uncurry fun t x => dYθ t w.2.1 w.2.2 x * sin x)
      (ball θ ε ×ˢ univ) :=
    ((continuousOn_dYθ w.2.1 w.2.2).mul (continuous_sin.comp continuous_snd).continuousOn).mono
      fun q hq => ⟨hball hq.1, trivial⟩
  exact l1621_hasDerivAt_param (F := fun t x => Yw t w.2.1 w.2.2 x * sin x)
    (F' := fun t x => dYθ t w.2.1 w.2.2 x * sin x) (a := 0) (b := w.1) hε
    (fun t ht y => ((hasDerivAt_Yf_θ (hball ht) w.2.1 w.2.2 y).sub_const 1).mul_const _)
    (fun t _ => ((continuous_Yf t _ _).sub continuous_const).mul continuous_sin) hc

/-- The θ-partial of the cosine moment: `∂θ (∫₀^L (Y - 1) cos - s u) = ∫₀^L ∂θY cos - u cos θ`. -/
theorem hasDerivAt_MRw_θ {θ : ℝ} (hθ : θ ∈ AngW) (w : E3) :
    HasDerivAt (fun t => MRw t w)
      ((∫ x in (0 : ℝ)..w.1, dYθ θ w.2.1 w.2.2 x * cos x) - cos θ * w.2.1) θ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_AngW θ hθ
  have hc : ContinuousOn (Function.uncurry fun t x => dYθ t w.2.1 w.2.2 x * cos x)
      (ball θ ε ×ˢ univ) :=
    ((continuousOn_dYθ w.2.1 w.2.2).mul (continuous_cos.comp continuous_snd).continuousOn).mono
      fun q hq => ⟨hball hq.1, trivial⟩
  have h := l1621_hasDerivAt_param (F := fun t x => Yw t w.2.1 w.2.2 x * cos x)
    (F' := fun t x => dYθ t w.2.1 w.2.2 x * cos x) (a := 0) (b := w.1) hε
    (fun t ht y => ((hasDerivAt_Yf_θ (hball ht) w.2.1 w.2.2 y).sub_const 1).mul_const _)
    (fun t _ => ((continuous_Yf t _ _).sub continuous_const).mul continuous_cos) hc
  exact h.sub ((hasDerivAt_sin θ).mul_const w.2.1)

end AngledSofa.FiveSofa.L1621
