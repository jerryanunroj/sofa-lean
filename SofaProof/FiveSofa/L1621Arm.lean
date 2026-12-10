import SofaProof.FiveSofa.L1621Defs

/-!
# The θ-derivatives of the arms at fixed lengths (step 1 of Lemma 16.2.1)

We write `X = Xf θ u` and `Y = Yf θ u v` for the two arms of the obtuse system, normalized as in
Section 16.1 (`X(0) = u`, `Y(0) = v`, `X' = r - 𝗄X`, `Y' = 𝗄Y - r(1 + X)/2`). Lean's
`k = cos θ/sin θ` is the paper's `-𝗄`.

The θ-partials at fixed `(u, v, x)` are `dXθ` and `dYθ`. All derivatives here are in θ-units;
the paper's dot is `s² ∂θ`. This file covers `X`:

* `l1621_hasDerivAt_param`: differentiation under an interval integral, for a θ-derivative that
  is jointly continuous;
* `cdθ_fw`, `cdθ_gw`: the arms are `C¹` jointly in `(θ, u, v, x)`;
* `hasDerivAt_Xf_θ`, `continuousOn_dXθ`;
* `dXθ_eq_integral`, `dXθ_zero`, `hasDerivAt_dXθ_x`: `∂θX` solves the variational equation
  `(∂θX)' = k ∂θX - (cos θ + X)/s²` with `∂θX(0) = 0`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set Filter Topology Metric AngledSofa.FivePhase AngledSofa.ObtuseFive

/-- Differentiation under the integral sign, with a jointly continuous derivative. -/
theorem l1621_hasDerivAt_param {F F' : ℝ → ℝ → ℝ} {θ₀ ε a b : ℝ} (hε : 0 < ε)
    (hF : ∀ θ ∈ ball θ₀ ε, ∀ y, HasDerivAt (fun t => F t y) (F' θ y) θ)
    (hFc : ∀ θ ∈ ball θ₀ ε, Continuous (F θ))
    (hF'c : ContinuousOn (Function.uncurry F') (ball θ₀ ε ×ˢ univ)) :
    HasDerivAt (fun θ => ∫ y in a..b, F θ y) (∫ y in a..b, F' θ₀ y) θ₀ := by
  have hK : IsCompact (closedBall θ₀ (ε / 2) ×ˢ uIcc a b) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  have hsub : closedBall θ₀ (ε / 2) ×ˢ uIcc a b ⊆ ball θ₀ ε ×ˢ univ := fun p hp =>
    ⟨closedBall_subset_ball (by linarith) hp.1, trivial⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF'c.mono hsub)
  have hθ₀ : θ₀ ∈ ball θ₀ ε := mem_ball_self hε
  have hF'0 : Continuous (F' θ₀) := by
    have : ContinuousOn (fun y => Function.uncurry F' (θ₀, y)) univ :=
      hF'c.comp (continuousOn_const.prodMk continuousOn_id) fun y _ => ⟨hθ₀, trivial⟩
    simpa [continuousOn_univ] using this
  have hs : ball θ₀ (ε / 2) ∈ 𝓝 θ₀ := ball_mem_nhds _ (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) hs ?_ ((hFc θ₀ hθ₀).intervalIntegrable _ _)
    hF'0.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [ball_mem_nhds θ₀ hε] with θ hθ
    exact (hFc θ hθ).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y hy θ hθ => ?_
    exact hC (θ, y) ⟨ball_subset_closedBall hθ, uIoc_subset_uIcc hy⟩
  · refine Filter.Eventually.of_forall fun y _ θ hθ => ?_
    exact hF θ (ball_subset_ball (by linarith) hθ) y

section Smooth

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {S : Set Z}

/-- The first arm is `C¹` jointly in the angle and the data. -/
theorem cdθ_fw (hS : IsOpen S) {T U X : Z → ℝ} (hT : ContDiffOn ℝ 1 T S)
    (hW : ∀ z ∈ S, T z ∈ AngW) (hU : ContDiffOn ℝ 1 U S) (hX : ContDiffOn ℝ 1 X S) :
    ContDiffOn ℝ 1 (fun z => fw (T z) (U z) (X z)) S := by
  have hT' : ContDiffOn ℝ 1 (fun w : Z × ℝ => T w.1) (S ×ˢ univ) :=
    hT.comp contDiffOn_fst fun w hw => hw.1
  have hW' : ∀ w ∈ S ×ˢ (univ : Set ℝ), T w.1 ∈ AngW := fun w hw => hW _ hw.1
  have hk : ContDiffOn ℝ 1 (fun z => cos (T z) / sin (T z)) S :=
    (cd_cos hT).div (cd_sin hT) fun z hz => (sin_pos_W (hW z hz)).ne'
  have hR : ContDiffOn ℝ 1 (fun w : Z × ℝ => tan (T w.1 / 2) / sin (T w.1)) (S ×ˢ univ) :=
    (cd_tan_half hT' hW').div (cd_sin hT') fun w hw => (sin_pos_W (hW' w hw)).ne'
  have ha : ContDiffOn ℝ 1 (fun z => tan (T z / 2) + sin (T z) * U z) S :=
    (cd_tan_half hT hW).add ((cd_sin hT).mul hU)
  exact cd_linODE hS hk hR contDiffOn_const ha hX

/-- The reflected arm is `C¹` jointly in the angle and the data. -/
theorem cdθ_gw (hS : IsOpen S) {T U V X : Z → ℝ} (hT : ContDiffOn ℝ 1 T S)
    (hW : ∀ z ∈ S, T z ∈ AngW) (hU : ContDiffOn ℝ 1 U S) (hV : ContDiffOn ℝ 1 V S)
    (hX : ContDiffOn ℝ 1 X S) :
    ContDiffOn ℝ 1 (fun z => gw (T z) (U z) (V z) (X z)) S := by
  have hT' : ContDiffOn ℝ 1 (fun w : Z × ℝ => T w.1) (S ×ˢ univ) :=
    hT.comp contDiffOn_fst fun w hw => hw.1
  have hW' : ∀ w ∈ S ×ˢ (univ : Set ℝ), T w.1 ∈ AngW := fun w hw => hW _ hw.1
  have hU' : ContDiffOn ℝ 1 (fun w : Z × ℝ => U w.1) (S ×ˢ univ) :=
    hU.comp contDiffOn_fst fun w hw => hw.1
  have hs' : ∀ w ∈ S ×ˢ (univ : Set ℝ), 2 * sin (T w.1) ≠ 0 := fun w hw =>
    mul_ne_zero two_ne_zero (sin_pos_W (hW' w hw)).ne'
  have hk : ContDiffOn ℝ 1 (fun z => -(cos (T z) / sin (T z))) S :=
    ((cd_cos hT).div (cd_sin hT) fun z hz => (sin_pos_W (hW z hz)).ne').neg
  have hR : ContDiffOn ℝ 1 (fun w : Z × ℝ => 1 / 2 - tan (T w.1 / 2) / (2 * sin (T w.1)) -
      fw (T w.1) (U w.1) w.2 / (2 * sin (T w.1))) (S ×ˢ univ) :=
    (contDiffOn_const.sub ((cd_tan_half hT' hW').div (contDiffOn_const.mul (cd_sin hT')) hs')).sub
      ((cdθ_fw (hS.prod isOpen_univ) hT' hW' hU' contDiffOn_snd).div
        (contDiffOn_const.mul (cd_sin hT')) hs')
  have ha : ContDiffOn ℝ 1 (fun z => tan (T z / 2) + sin (T z) * V z) S :=
    (cd_tan_half hT hW).add ((cd_sin hT).mul hV)
  exact cd_linODE hS hk hR contDiffOn_const ha hX

end Smooth

/-- The first arm `X(x)`, with `X(0) = u`. -/
def Xf (θ u x : ℝ) : ℝ := (fw θ u x - tan (θ / 2)) / sin θ

/-- The reflected arm `Y(x)` of the obtuse system, with `Y(0) = v`. -/
def Yf (θ u v x : ℝ) : ℝ := (gw θ u v x - tan (θ / 2)) / sin θ

/-- The θ-partial of the first arm at fixed `(u, x)`. -/
def dXθ (θ u x : ℝ) : ℝ := deriv (fun t => Xf t u x) θ

/-- The θ-partial of the reflected arm at fixed `(u, v, x)`. -/
def dYθ (θ u v x : ℝ) : ℝ := deriv (fun t => Yf t u v x) θ

theorem isOpen_AngW : IsOpen AngW := isOpen_Ioo

theorem isOpen_AngW2 : IsOpen (AngW ×ˢ (univ : Set ℝ)) := isOpen_AngW.prod isOpen_univ

theorem tau_one_add_cos {θ : ℝ} (hs : sin θ ≠ 0) : tan (θ / 2) * (1 + cos θ) = sin θ := by
  have hτs : tan (θ / 2) * sin θ = 1 - cos θ := FiveSofa.tau_eq hs
  have hsc := sin_sq_add_cos_sq θ
  have : tan (θ / 2) * (1 + cos θ) * sin θ = sin θ * sin θ := by
    linear_combination (1 + cos θ) * hτs - hsc
  exact mul_right_cancel₀ hs this

/-- The equation of the first arm, `X' = r - 𝗄X` (`= 1/s + k X` in Lean's `k`). -/
theorem hasDerivAt_Xf_x {θ : ℝ} (hs : sin θ ≠ 0) (u x : ℝ) :
    HasDerivAt (Xf θ u) (1 / sin θ + cos θ / sin θ * Xf θ u x) x := by
  have h := ((hasDerivAt_fw θ u x).sub_const (tan (θ / 2))).div_const (sin θ)
  refine h.congr_deriv ?_
  have := tau_one_add_cos hs
  simp only [Xf]
  field_simp
  linear_combination this

theorem continuous_Xf (θ u : ℝ) : Continuous (Xf θ u) :=
  ((continuous_fw θ u).sub continuous_const).div_const _

theorem Xf_zero {θ : ℝ} (hs : sin θ ≠ 0) (u : ℝ) : Xf θ u 0 = u := by
  simp only [Xf]
  rw [show fw θ u 0 = tan (θ / 2) + sin θ * u from linODE_self _ _ _ _]
  field_simp; ring

/-- The first arm is `C¹` in `(θ, x)`. -/
theorem cdXf (u : ℝ) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Xf q.1 u q.2) (AngW ×ˢ univ) := by
  have hW : ∀ q ∈ AngW ×ˢ (univ : Set ℝ), q.1 ∈ AngW := fun q hq => hq.1
  exact ((cdθ_fw isOpen_AngW2 contDiffOn_fst hW contDiffOn_const contDiffOn_snd).sub
    (cd_tan_half contDiffOn_fst hW)).div (cd_sin contDiffOn_fst)
    fun q hq => (sin_pos_W (hW q hq)).ne'

theorem hasDerivAt_line_fst (θ y : ℝ) :
    HasDerivAt (fun t : ℝ => ((t, y) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) θ :=
  (hasDerivAt_id θ).prodMk (hasDerivAt_const θ y)

/-- `∂θX` as a directional derivative of the joint function. -/
theorem hasDerivAt_Xf_θ' {θ : ℝ} (hθ : θ ∈ AngW) (u y : ℝ) :
    HasDerivAt (fun t => Xf t u y)
      (fderiv ℝ (fun q : ℝ × ℝ => Xf q.1 u q.2) (θ, y) (1, 0)) θ := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => Xf q.1 u q.2) (θ, y) :=
    ((cdXf u).contDiffAt (isOpen_AngW2.mem_nhds ⟨hθ, trivial⟩)).differentiableAt (by norm_num)
  exact hd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_line_fst θ y)

theorem hasDerivAt_Xf_θ {θ : ℝ} (hθ : θ ∈ AngW) (u y : ℝ) :
    HasDerivAt (fun t => Xf t u y) (dXθ θ u y) θ := by
  have h := hasDerivAt_Xf_θ' hθ u y
  rw [dXθ, h.deriv]; exact h

theorem continuousOn_dXθ (u : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => dXθ q.1 u q.2) (AngW ×ˢ univ) := by
  have h1 := (cdXf u).continuousOn_fderiv_of_isOpen isOpen_AngW2 le_rfl
  have h2 : ContinuousOn (fun q : ℝ × ℝ =>
      fderiv ℝ (fun q : ℝ × ℝ => Xf q.1 u q.2) q (1, 0)) (AngW ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp_continuousOn h1
  refine h2.congr fun q hq => ?_
  simp only [dXθ, (hasDerivAt_Xf_θ' hq.1 u q.2).deriv]

theorem continuousOn_Xf2 (u : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => Xf q.1 u q.2) (AngW ×ˢ univ) := (cdXf u).continuousOn

/-- The integrand of `X(x) = u + ∫₀^x (1/s + k X)` and its θ-derivative. -/
def FX (u θ y : ℝ) : ℝ := 1 / sin θ + cos θ / sin θ * Xf θ u y

def FX' (u θ y : ℝ) : ℝ :=
  -(cos θ / sin θ ^ 2) - Xf θ u y / sin θ ^ 2 + cos θ / sin θ * dXθ θ u y

theorem hasDerivAt_inv_sin {θ : ℝ} (hs : sin θ ≠ 0) :
    HasDerivAt (fun t => 1 / sin t) (-(cos θ / sin θ ^ 2)) θ := by
  have h := (hasDerivAt_sin θ).inv hs
  simp only [one_div]
  exact h.congr_deriv (by ring)

theorem hasDerivAt_cot {θ : ℝ} (hs : sin θ ≠ 0) :
    HasDerivAt (fun t => cos t / sin t) (-(1 / sin θ ^ 2)) θ := by
  have h := (hasDerivAt_cos θ).div (hasDerivAt_sin θ) hs
  refine h.congr_deriv ?_
  have := sin_sq_add_cos_sq θ
  field_simp
  linear_combination -this

theorem hasDerivAt_FX {θ : ℝ} (hθ : θ ∈ AngW) (u y : ℝ) :
    HasDerivAt (fun t => FX u t y) (FX' u θ y) θ := by
  have hs := (sin_pos_W hθ).ne'
  have h := (hasDerivAt_inv_sin hs).add ((hasDerivAt_cot hs).mul (hasDerivAt_Xf_θ hθ u y))
  refine h.congr_deriv ?_
  simp only [FX']
  ring

theorem continuousOn_FX' (u : ℝ) :
    ContinuousOn (Function.uncurry (FX' u)) (AngW ×ˢ univ) := by
  have hs : ∀ q ∈ AngW ×ˢ (univ : Set ℝ), sin q.1 ^ 2 ≠ 0 := fun q hq =>
    pow_ne_zero _ (sin_pos_W hq.1).ne'
  have hs1 : ∀ q ∈ AngW ×ˢ (univ : Set ℝ), sin q.1 ≠ 0 := fun q hq => (sin_pos_W hq.1).ne'
  have hc : ContinuousOn (fun q : ℝ × ℝ => cos q.1) (AngW ×ˢ univ) :=
    (continuous_cos.comp continuous_fst).continuousOn
  have hsn : ContinuousOn (fun q : ℝ × ℝ => sin q.1) (AngW ×ˢ univ) :=
    (continuous_sin.comp continuous_fst).continuousOn
  have e : Function.uncurry (FX' u) = fun q : ℝ × ℝ =>
      -(cos q.1 / sin q.1 ^ 2) - Xf q.1 u q.2 / sin q.1 ^ 2 + cos q.1 / sin q.1 * dXθ q.1 u q.2 := by
    funext q; rfl
  rw [e]
  exact ((hc.div (hsn.pow 2) hs).neg.sub ((continuousOn_Xf2 u).div (hsn.pow 2) hs)).add
    ((hc.div hsn hs1).mul (continuousOn_dXθ u))

/-- The integral form `X(x) = u + ∫₀^x (1/s + kX)`. -/
theorem Xf_eq_integral {θ : ℝ} (hs : sin θ ≠ 0) (u x : ℝ) :
    Xf θ u x = u + ∫ y in (0 : ℝ)..x, FX u θ y := by
  have hc : Continuous (FX u θ) := by
    unfold FX; exact continuous_const.add (continuous_const.mul (continuous_Xf θ u))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Xf θ u) (f' := FX u θ) (a := 0) (b := x)
    (fun y _ => hasDerivAt_Xf_x hs u y) (hc.intervalIntegrable _ _)
  rw [h, Xf_zero hs]
  ring

/-- **The variational equation for `X`, integral form**: `∂θX(x) = ∫₀^x ∂θ(1/s + kX)`. -/
theorem dXθ_eq_integral {θ : ℝ} (hθ : θ ∈ AngW) (u x : ℝ) :
    dXθ θ u x = ∫ y in (0 : ℝ)..x, FX' u θ y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_AngW θ hθ
  have hI := l1621_hasDerivAt_param (F := FX u) (F' := FX' u) (a := 0) (b := x) hε
    (fun t ht y => hasDerivAt_FX (hball ht) u y)
    (fun t _ => continuous_const.add (continuous_const.mul (continuous_Xf t u)))
    ((continuousOn_FX' u).mono fun q hq => ⟨hball hq.1, trivial⟩)
  have hI' := hI.const_add u
  have hev : (fun t => u + ∫ y in (0 : ℝ)..x, FX u t y) =ᶠ[𝓝 θ] fun t => Xf t u x := by
    filter_upwards [isOpen_AngW.mem_nhds hθ] with t ht
    exact (Xf_eq_integral (sin_pos_W ht).ne' u x).symm
  exact ((hI'.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_Xf_θ hθ u x)).symm

theorem dXθ_zero {θ : ℝ} (hθ : θ ∈ AngW) (u : ℝ) : dXθ θ u 0 = 0 := by
  rw [dXθ_eq_integral hθ, intervalIntegral.integral_same]

theorem continuous_FX' {θ : ℝ} (hθ : θ ∈ AngW) (u : ℝ) : Continuous (FX' u θ) := by
  have h := (continuousOn_FX' u).comp (continuousOn_const.prodMk continuousOn_id)
    (fun y (_ : y ∈ univ) => (⟨hθ, trivial⟩ : (θ, y) ∈ AngW ×ˢ (univ : Set ℝ)))
  simpa [continuousOn_univ, Function.comp_def] using h

/-- **The variational equation for `X`**: `(∂θX)' = k ∂θX - (cos θ + X)/s²`. -/
theorem hasDerivAt_dXθ_x {θ : ℝ} (hθ : θ ∈ AngW) (u x : ℝ) :
    HasDerivAt (dXθ θ u) (cos θ / sin θ * dXθ θ u x - (cos θ + Xf θ u x) / sin θ ^ 2) x := by
  have hc := continuous_FX' hθ u
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have e : dXθ θ u = fun x => ∫ y in (0 : ℝ)..x, FX' u θ y := funext (dXθ_eq_integral hθ u)
  have h' : HasDerivAt (dXθ θ u) (FX' u θ x) x := by rw [e]; exact h
  refine h'.congr_deriv ?_
  have hs := (sin_pos_W hθ).ne'
  simp only [FX']
  field_simp
  ring

theorem continuous_dXθ {θ : ℝ} (hθ : θ ∈ AngW) (u : ℝ) : Continuous (dXθ θ u) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_dXθ_x hθ u x).continuousAt

end AngledSofa.FiveSofa.L1621
